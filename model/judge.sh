# shellcheck shell=bash
# Sourced by model/diff.sh, model/gen-diff.sh and model/matrices-diff.sh: one judgement of a
# program by `weir` and the kernel model (`kw`), the same for corpus cases and generated programs.
# Needs $weir, $kw and $jobs; with `excl_inv=1` exported, `kw` reads `ExclInv` too (`--excl-inv`).

# judge_one <file>: one record, fields split by \037 so empty ones survive `read`:
#   PARSE <file> | OUT <file> <reason> | FAIL <file> <what failed> |
#   IN <file> <weir verdict> <kw verdict> <exact 0|1> <proofs> <run> <at> <weir set> <kw set>
#      <prelude diags> <walk> <excl> <excl-gate>
# Verdicts are `accepts`/`rejects`; <proofs> is check₂'s verdict per proof level, `kw`'s
# `proof <level>: <verdict>` lines as space-separated `<level>=<verdict>`. The sets are weir's and
# kw's (rule, line) pairs over the user file. The run is kw's, and where kw's checker rejects, its
# unchecked run, so the stuck checks also judge programs that only check₂ accepts. The walk is kw's
# `walk:` lines for a program it accepts (`ok`, or its `unvisited <kind>@<line>` pairs), empty
# otherwise. <excl> and <excl-gate> are `kw --excl-inv`'s `excl:` and `excl-gate:` lines, of the
# same run (checked or unchecked), each `<reading> ok|<step>@<line>` pairs, empty without
# `excl_inv`.
judge_one() {
    local f=$1 w status=0 cstatus=0 xf=()
    [[ -z ${excl_inv:-} ]] || xf=(--excl-inv)
    w=$(mktemp -d)
    "$weir" kernel "$f" >"$w/json" 2>"$w/err" || status=$?
    # `weir kernel` exits 0 (inside), 1 (parse error) or 2 (outside); anything else is a crash,
    # never a verdict, as is a `weir check` exit other than 0 or 1.
    if [[ $status -eq 1 ]]; then
        printf 'PARSE\037%s\n' "$f"
    elif [[ $status -eq 2 ]]; then
        printf 'OUT\037%s\037%s\n' "$f" "$(sed -e 's/^outside the fragment: //' -e 's/ at [^ ]*:[0-9]*$//' \
            -e 's/ in the prelude$//' "$w/err" | paste -sd' ')"
    elif [[ $status -ne 0 ]]; then
        printf 'FAIL\037%s\037weir kernel exit %s: %s\n' "$f" "$status" "$(paste -sd' ' "$w/err")"
    elif ! "$kw" "${xf[@]}" <"$w/json" >"$w/kw" 2>"$w/kwerr"; then
        printf 'FAIL\037%s\037kw: %s\n' "$f" "$(paste -sd' ' "$w/kwerr")"
    elif "$weir" check --format short "$f" >/dev/null 2>"$w/diag" || cstatus=$?
        # Exit 1 exactly when some diagnostic is an error.
        [[ $cstatus -ne 0 && $cstatus -ne 1 ]] ||
            [[ $cstatus -ne $(grep -q ':[0-9]*:[0-9]*: error\[' "$w/diag" && echo 1 || echo 0) ]]
    then
        printf 'FAIL\037%s\037weir check exit %s: %s\n' "$f" "$cstatus" "$(paste -sd' ' "$w/diag")"
    else
        # User-file lines only, as tests/corpus.rs takes them; prelude diagnostics are reported apart.
        sed -n "s|^$f:\([0-9]*\):[0-9]*: error\[\([^]]*\)\]:.*|\2 @\1|p" "$w/diag" | sort -u >"$w/want"
        local prelude
        prelude=$(grep -c '^<prelude>:[0-9]*:[0-9]*: error\[' "$w/diag" || true)
        sed -n 's/^check: //p' "$w/kw" | { grep -vx ok || true; } | sort -u >"$w/got"
        local want_ok got_ok exact=0 proofs run at walk
        want_ok=$([[ -s $w/want || $prelude -ne 0 ]] && echo rejects || echo accepts)
        got_ok=$([[ -s $w/got ]] && echo rejects || echo accepts)
        cmp -s "$w/want" "$w/got" && exact=1
        proofs=$(sed -n 's/^proof \([^:]*\): /\1=/p' "$w/kw" | paste -sd' ')
        walk=$(sed -n 's/^walk: //p' "$w/kw" | paste -sd' ')
        [[ $got_ok == rejects ]] && "$kw" --unchecked "${xf[@]}" <"$w/json" >"$w/kw"
        run=$(sed -n 's/^run: //p' "$w/kw")
        at=$(sed -n 's/^at: //p' "$w/kw" | paste -sd' ')
        printf 'IN\037%s\037%s\037%s\037%s\037%s\037%s\037%s\037{%s}\037{%s}\037%s\037%s\037%s\037%s\n' \
            "$f" "$want_ok" "$got_ok" "$exact" "$proofs" "$run" "$at" \
            "$(paste -sd, "$w/want")" "$(paste -sd, "$w/got")" "$prelude" "$walk" \
            "$(sed -n 's/^excl: //p' "$w/kw")" "$(sed -n 's/^excl-gate: //p' "$w/kw")"
    fi
    rm -rf "$w"
}
export -f judge_one

# judge_files: judge_one over the NUL-separated file names on stdin, $jobs at a time; records
# sorted by file name so reports do not depend on scheduling.
judge_files() (
    # A diagnostic record can exceed PIPE_BUF; only one worker at a time owns each slot.
    local parts
    parts=$(mktemp -d) || return
    trap 'rm -rf "$parts"' EXIT
    xargs -0 -P "$jobs" --process-slot-var=slot -n 64 bash -c '
        out=$1/$slot; shift
        for f; do judge_one "$f"; done >>"$out"
    ' _ "$parts" || return
    sort -t $'\037' -k2,2 "$parts"/*
)

# accepted_stuck <kw verdict> <proofs> <run>: the model's checker or check₂ on some level accepted
# a program whose run reached a stuck state, a model bug (for check₂ a contradiction of that
# level's soundness theorem, or of the claim `KW.Soundness.WRSound`).
accepted_stuck() {
    [[ $1 == accepts || $2 == *=accepts* ]] && [[ $3 == violation* || $3 == ill-formed ]]
}

# walk_unvisited <weir verdict> <kw verdict> <walk>: a program weir and the model's checker accept
# whose explored paths released a region or ran a backing where `KW.check`'s walk never went
# (research/s6-kernel-regions.md §2.4), a model bug as a stuck accepted path is.
walk_unvisited() {
    [[ $1 == accepts && $2 == accepts && $3 == *unvisited* ]]
}

# check₂'s verdicts against weir's per proof level, in `kw`'s order (core.md §9 "Proofs"): counts
# keyed `<level> <verdict|stricter|laxer>`, and the stricter and laxer cases per level.
levels=()
declare -A tally=() stricter=() laxer=()

count() { tally[$1]=$((${tally[$1]:-0} + 1)); }

# tally_proofs <name> <weir verdict> <weir set> <proofs>
tally_proofs() {
    local lv l v
    for lv in $4; do
        l=${lv%=*} v=${lv#*=}
        [[ " ${levels[*]} " == *" $l "* ]] || levels+=("$l")
        count "$l $v"
        if [[ $2 == accepts && $v == rejects ]]; then
            count "$l stricter"
            stricter[$l]+="  $1"$'\n'
        elif [[ $2 == rejects && $v == accepts ]]; then
            count "$l laxer"
            laxer[$l]+="  $1 $3"$'\n'
        fi
    done
}

# print_proofs: tally_proofs' counts and classes.
print_proofs() {
    local l
    for l in "${levels[@]}"; do
        echo "check₂ on $l: ${tally[$l accepts]:-0} accept, ${tally[$l rejects]:-0} reject, ${tally[$l outside]:-0} outside $l"
        echo "$l stricter than weir: weir accepts, check₂ rejects (${tally[$l stricter]:-0}):"
        printf '%s' "${stricter[$l]:-}"
        echo "$l accepts what weir rejects (${tally[$l laxer]:-0}):"
        printf '%s' "${laxer[$l]:-}"
    done
}

# The at-use check of `ExclInv` (`kw --excl-inv`, model/KW/ExclRun.lean; decision 8489): a program
# `KW.check` accepts on whose default path a gating reading fails is a hole the monitors missed or a
# wrong invariant, and fails the run. Which readings gate is `KW.ExclRun.Reading.gates`', read off
# `kw`'s `excl-gate:` line, so no reading is named here. Rejected programs are tallied per reading
# against the default path's first noted frozen-referent or `noalias` hit.
excl_names=()
declare -A excl_n=() excl_gating=()
excl_acc=0 excl_rej=0 excl_hit=0 excl_ill=0
excl_fail=()

# excl_tally <name> <kw verdict> <excl> <excl-gate>; a record without readings is skipped. A
# program whose initial state `kw` cannot build has `ill-formed` for both: a failure when accepted.
excl_tally() {
    [[ -n $3 ]] || return 0
    local kv=($3) gv=($4) i r v m="" bad="" c
    if [[ $3 == ill-formed ]]; then
        if [[ $2 == accepts ]]; then
            excl_acc=$((excl_acc + 1))
            excl_fail+=("$1: ill-formed")
        else
            excl_rej=$((excl_rej + 1)) excl_ill=$((excl_ill + 1))
        fi
        return 0
    fi
    for ((i = 0; i < ${#gv[@]}; i += 2)); do
        excl_gating[${gv[i]}]=1
        [[ ${gv[i + 1]:-} == ok ]] || bad+=" ${gv[i]} ${gv[i + 1]:-}"
    done
    # The first step at which the default path has noted a monitor's hit.
    for ((i = 0; i < ${#kv[@]}; i += 2)); do
        r=${kv[i]} v=${kv[i + 1]:-}
        [[ ($r == frozen || $r == noalias) && $v == *@* ]] || continue
        if [[ -z $m ]] || ((${v%@*} < m)); then m=${v%@*}; fi
    done
    if [[ $2 == accepts ]]; then
        excl_acc=$((excl_acc + 1))
        if [[ -n $bad ]]; then excl_fail+=("$1:$bad"); fi
    else
        excl_rej=$((excl_rej + 1))
        if [[ -n $m ]]; then excl_hit=$((excl_hit + 1)); fi
    fi
    for ((i = 0; i < ${#kv[@]}; i += 2)); do
        r=${kv[i]} v=${kv[i + 1]:-}
        [[ $r != frozen && $r != noalias ]] || continue
        [[ " ${excl_names[*]} " == *" $r "* ]] || excl_names+=("$r")
        if [[ $2 == accepts ]]; then c=acc; elif [[ $v != ok ]]; then c=rej; else c=""; fi
        if [[ $v != ok && -n $c ]]; then excl_n[$r $c]=$((${excl_n[$r $c]:-0} + 1)); fi
        if [[ $2 != accepts && -n $m ]]; then
            if [[ $v == ok ]]; then c=never; elif ((${v%@*} <= m)); then c=first; else c=later; fi
            excl_n[$r $c]=$((${excl_n[$r $c]:-0} + 1))
        fi
    done
    return 0
}

# excl_report: excl_tally's counts, per reading, and the accepted programs failing a gating
# reading (program, reading, `<step>@<line>`); status 1 when there is one.
excl_report() {
    ((excl_acc + excl_rej)) || return 0
    local r gating=()
    for r in "${excl_names[@]}"; do [[ -z ${excl_gating[$r]:-} ]] || gating+=("$r"); done
    echo "excl at use: $excl_acc accepted programs, ${#excl_fail[@]} failing a gating reading (${gating[*]}); $excl_rej rejected, $excl_hit of them noting a frozen-referent or noalias hit on the default path, $excl_ill with no initial state"
    for r in "${excl_names[@]}"; do
        printf '  %-10s %-7s fails on %d accepted, %d rejected; of the %d noting a hit: %d no later than it, %d later, %d never\n' \
            "$r" "$([[ -n ${excl_gating[$r]:-} ]] && echo gates || echo reports)" "${excl_n[$r acc]:-0}" \
            "${excl_n[$r rej]:-0}" "$excl_hit" "${excl_n[$r first]:-0}" "${excl_n[$r later]:-0}" "${excl_n[$r never]:-0}"
    done
    ((${#excl_fail[@]})) || return 0
    echo "EXCL: accepted programs on which a gating reading of ExclInv fails, <reading> <step>@<line> (${#excl_fail[@]}):"
    printf '  %s\n' "${excl_fail[@]}"
    return 1
}

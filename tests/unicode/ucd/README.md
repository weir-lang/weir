# Unicode Character Database 18.0.0, as selfhost/unicode reads it

The files beside this one are from the Unicode Character Database 18.0.0. `just unicode --write` derives the tables of std/unicode.weir, std/debug.weir, std/ucd.weir, std/grapheme.weir and std/width.weir from them, and `just unicode` fails when a committed table differs from what they give. tests/unicode.rs computes the same tables but std/grapheme.weir's a second way, and fails when the Rust toolchain's Unicode version (`char::UNICODE_VERSION`) is not the one named here.

They are used under the Unicode License v3, [LICENSE-UNICODE](LICENSE-UNICODE) (from <https://www.unicode.org/license.txt>), Copyright © 1991-2026 Unicode, Inc.

## Reproducing them

Each file is transformed from the upstream file to keep the tree small (the 22 files are 5,591,657 bytes upstream, 1,637,263 here): every line but the first (which names the file and its version) loses its `#` comment with the blanks before it, and the lines left empty are dropped; data lines are otherwise unchanged. UnicodeData.txt has no comment lines and keeps only its fields 0 (code point), 3 (Canonical_Combining_Class), 5 (decomposition), 12 and 13 (the simple upper and lower case mappings), the ones the generator reads; General_Category comes from DerivedGeneralCategory.txt, which lists ranges UnicodeData.txt marks only in the dropped name field.

```sh
base=https://www.unicode.org/Public/18.0.0/ucd
curl -sSfO $base/UCD.zip && unzip -q UCD.zip -d upstream    # or fetch each file below
for f in <each path below but UnicodeData.txt>; do
  sed -E '1!{s/[[:space:]]*#.*//;/^$/d}' upstream/$f > $(basename $f)
done
cut -d';' -f1,4,6,13,14 upstream/UnicodeData.txt > UnicodeData.txt
```

The upstream path under `$base`, and the SHA-256 of the upstream file:

| file | upstream path | SHA-256 of the upstream file |
|---|---|---|
| CaseFolding.txt | CaseFolding.txt | a004797658a457bec4dc11683e39f69249ea3b595b752dbea6721c4c9f587b0d |
| DerivedAge.txt | DerivedAge.txt | 58b04334e3a31f9612694bbc3f6bff4a302b7d424565bca9c47e30aa74f8dbac |
| DerivedBinaryProperties.txt | extracted/DerivedBinaryProperties.txt | f4336d325727d94c31f06b660488f5213a5b6f6cf8bb55b090f87bac704805a5 |
| DerivedCoreProperties.txt | DerivedCoreProperties.txt | 09c928886a178fcafd93c29e4bd59073a058e5a100b716d425cb563ab50f68c9 |
| DerivedGeneralCategory.txt | extracted/DerivedGeneralCategory.txt | d6b151d2d40ee9b1876d26f417980f45ffae47b6055ccf7203cb31f07a030f94 |
| DerivedJoiningGroup.txt | extracted/DerivedJoiningGroup.txt | 325be8cd3a32a9cc2b80a1fe67e5c7ade3b58d8280fa9d49134edabed82832a1 |
| DerivedJoiningType.txt | extracted/DerivedJoiningType.txt | e2408ff2c92b175b0f7bf62c989bbb54c7b077528fe31f8d69b96fa09e7d61ed |
| EastAsianWidth.txt | EastAsianWidth.txt | a0cf29eacd00cfcaec4381c6b7c281685f18dbb4e7ff82b4076ccb342ca839aa |
| GraphemeBreakProperty.txt | auxiliary/GraphemeBreakProperty.txt | 0839dcb79e4ac639ecd538b1abf7c9d22e3f9dd265b7e182d33627aa4d75b45a |
| HangulSyllableType.txt | HangulSyllableType.txt | 0468ce5e735a6e3f0e9d12ec006410e86cedc515c34706704c756808a6cf740e |
| LineBreak.txt | LineBreak.txt | ae8cf1970c73f3f1a12d77852df96c4b2b1723ca8b388e36bb5739250c6849de |
| PropList.txt | PropList.txt | f438f532e8737bb8a2702126cdf9c4af5e357c58c7acf9d9eb2fc7c1a1d955d6 |
| PropertyAliases.txt | PropertyAliases.txt | 83b8df695f9da543dba02b0be2b8bd72f0b52836ad264be113c6d285021ef025 |
| PropertyValueAliases.txt | PropertyValueAliases.txt | 06c4c8eaf7b0bf34abe73b113da1215bd784ac254d4c223600b90267caa4bbbd |
| ScriptExtensions.txt | ScriptExtensions.txt | 5c9d34a922f687726f2a8bcf57d49f905987e51f1b21b58c95a00fbe255cec23 |
| Scripts.txt | Scripts.txt | 0071fd81b6aeae25f6e8bce8efec3066a6476a91b49bdb2f52dc76e817862a6a |
| SentenceBreakProperty.txt | auxiliary/SentenceBreakProperty.txt | 0ac10c9d6dca3b33ac695ff0968f26356465a51626950c463b3dce8fa07e61cc |
| SpecialCasing.txt | SpecialCasing.txt | 8538dea57c184f1ef3783885ea79677b10f6efa06423717157e63712f14d1ad2 |
| UnicodeData.txt | UnicodeData.txt | 0736451de439ae7baf1425136617da495e09ee5afbe6e394374db7009ea08950 |
| WordBreakProperty.txt | auxiliary/WordBreakProperty.txt | 8dbfa17063e11084201f33c3e76d485d3b9166930c71db8e39ed1c9234171aec |
| emoji-data.txt | emoji/emoji-data.txt | 80d00f8e616a0ef27fd6b8de3b758c06383b5d917e2977709578e68baf733bf1 |
| emoji-variation-sequences.txt | emoji/emoji-variation-sequences.txt | ff1707564aa1f1b2fcf4ec92d609d4cb26940bc0d4dcf07f5328ad6879e84da3 |

For a new version of Unicode, replace them all from its directory by the commands above, update this table, and run `just unicode --write`.

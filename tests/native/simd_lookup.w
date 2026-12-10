// `simd_lookup16` in each form the emitter chooses a target instruction for (`simd.rs`,
// decision 7490): variable and constant indices, one 16-lane table and one per 16 lanes, at 16,
// 32 and 64 lanes, with indices past 15 (masked), over values a `coin()` chooses, which -O2
// cannot fold; every lane of every result is mixed in, in order.
fn mix(acc: Int, v: Int) -> Int { acc *% 31 +% v }

fn var16(v: Simd[16] u8, t: Simd[16] u8) -> Simd[16] u8 { simd_lookup16(v, t) }
fn var32(v: Simd[32] u8, t: Simd[16] u8) -> Simd[32] u8 { simd_lookup16(v, t) }
fn var64(v: Simd[64] u8, t: Simd[16] u8) -> Simd[64] u8 { simd_lookup16(v, t) }
fn chunk32(v: Simd[32] u8, t: Simd[32] u8) -> Simd[32] u8 { simd_lookup16(v, t) }
fn chunk64(v: Simd[64] u8, t: Simd[64] u8) -> Simd[64] u8 { simd_lookup16(v, t) }
fn const16(t: Simd[16] u8) -> Simd[16] u8 {
    simd_lookup16(simd_from_array([3u8, 10u8, 17u8, 24u8, 31u8, 54u8, 61u8, 68u8, 75u8, 82u8, 105u8, 112u8, 119u8, 126u8, 133u8, 156u8]), t)
}
fn const32(t: Simd[16] u8) -> Simd[32] u8 {
    simd_lookup16(simd_from_array([3u8, 10u8, 17u8, 24u8, 31u8, 54u8, 61u8, 68u8, 75u8, 82u8, 105u8, 112u8, 119u8, 126u8, 133u8, 156u8, 168u8, 175u8, 182u8, 189u8, 212u8, 219u8, 226u8, 233u8, 240u8, 7u8, 14u8, 21u8, 28u8, 35u8, 58u8, 65u8]), t)
}
fn const64(t: Simd[16] u8) -> Simd[64] u8 {
    simd_lookup16(simd_from_array([3u8, 10u8, 17u8, 24u8, 31u8, 54u8, 61u8, 68u8, 75u8, 82u8, 105u8, 112u8, 119u8, 126u8, 133u8, 156u8, 168u8, 175u8, 182u8, 189u8, 212u8, 219u8, 226u8, 233u8, 240u8, 7u8, 14u8, 21u8, 28u8, 35u8, 58u8, 65u8, 77u8, 84u8, 91u8, 114u8, 121u8, 128u8, 135u8, 142u8, 165u8, 172u8, 179u8, 186u8, 193u8, 216u8, 223u8, 230u8, 242u8, 249u8, 16u8, 23u8, 30u8, 37u8, 44u8, 67u8, 74u8, 81u8, 88u8, 95u8, 118u8, 125u8, 132u8, 139u8]), t)
}
fn pack32(v: Simd[32] u8) -> Simd[32] u8 {
    simd_lookup16(simd_from_array([255u8, 250u8, 245u8, 240u8, 235u8, 230u8, 225u8, 220u8, 215u8, 210u8, 205u8, 200u8, 195u8, 190u8, 185u8, 180u8, 175u8, 170u8, 165u8, 160u8, 155u8, 150u8, 145u8, 140u8, 135u8, 130u8, 125u8, 120u8, 115u8, 110u8, 105u8, 100u8]), v)
}
fn pack64(v: Simd[64] u8) -> Simd[64] u8 {
    simd_lookup16(simd_from_array([255u8, 250u8, 245u8, 240u8, 235u8, 230u8, 225u8, 220u8, 215u8, 210u8, 205u8, 200u8, 195u8, 190u8, 185u8, 180u8, 175u8, 170u8, 165u8, 160u8, 155u8, 150u8, 145u8, 140u8, 135u8, 130u8, 125u8, 120u8, 115u8, 110u8, 105u8, 100u8, 95u8, 90u8, 85u8, 80u8, 75u8, 70u8, 65u8, 60u8, 55u8, 50u8, 45u8, 40u8, 35u8, 30u8, 25u8, 20u8, 15u8, 10u8, 5u8, 0u8, 251u8, 246u8, 241u8, 236u8, 231u8, 226u8, 221u8, 216u8, 211u8, 206u8, 201u8, 196u8]), v)
}

fn bytes16(s: u8) -> Simd[16] u8 {
    let v = simd_splat<Simd[16] u8>(0u8);
    let k = 0usize;
    loop { if k < 16usize { v = simd_with_lane(v, k, wrap<usize, u8>(k *% 37usize) +% s); k = k +% 1usize } else { break } };
    v
}
fn bytes32(s: u8) -> Simd[32] u8 {
    let v = simd_splat<Simd[32] u8>(0u8);
    let k = 0usize;
    loop { if k < 32usize { v = simd_with_lane(v, k, wrap<usize, u8>(k *% 37usize) +% s); k = k +% 1usize } else { break } };
    v
}
fn bytes64(s: u8) -> Simd[64] u8 {
    let v = simd_splat<Simd[64] u8>(0u8);
    let k = 0usize;
    loop { if k < 64usize { v = simd_with_lane(v, k, wrap<usize, u8>(k *% 37usize) +% s); k = k +% 1usize } else { break } };
    v
}
fn fold16(acc: Int, v: Simd[16] u8) -> Int {
    let a = simd_to_array(v);
    let k = 0usize;
    loop { if k < 16usize { acc = mix(acc, from<u8, Int>(array_get(&a, k))); k = k +% 1usize } else { break } };
    acc
}
fn fold32(acc: Int, v: Simd[32] u8) -> Int {
    let a = simd_to_array(v);
    let k = 0usize;
    loop { if k < 32usize { acc = mix(acc, from<u8, Int>(array_get(&a, k))); k = k +% 1usize } else { break } };
    acc
}
fn fold64(acc: Int, v: Simd[64] u8) -> Int {
    let a = simd_to_array(v);
    let k = 0usize;
    loop { if k < 64usize { acc = mix(acc, from<u8, Int>(array_get(&a, k))); k = k +% 1usize } else { break } };
    acc
}

fn main() -> Int {
    let s = if coin() { 100u8 } else { 249u8 };
    let r = s *% 5u8 +% 1u8;
    let t = bytes16(r);
    let acc = fold16(0, var16(bytes16(s), t));
    let acc = fold32(acc, var32(bytes32(s), t));
    let acc = fold64(acc, var64(bytes64(s), t));
    let acc = fold32(acc, chunk32(bytes32(s), bytes32(r)));
    let acc = fold64(acc, chunk64(bytes64(s), bytes64(r)));
    let acc = fold16(acc, const16(t));
    let acc = fold32(acc, const32(t));
    let acc = fold64(acc, const64(t));
    let acc = fold32(acc, pack32(bytes32(r)));
    fold64(acc, pack64(bytes64(s)))
}

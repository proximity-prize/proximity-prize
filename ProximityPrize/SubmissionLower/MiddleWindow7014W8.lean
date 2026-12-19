import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win8)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- 70.20 middle-window cover for win8 [2401, 2600] using
5-bucket Tier-B2 reverse cofactor stripping across stages 3..9 and
separate static/moving degree budgets. -/

private def moving_w8_0 := movingWindow win8 (60, 18, 8, 18) (164, 53, 25, 53)

private theorem guards_w8_0_ok : reverseGuardsBool moving_w8_0 = true := by decide +kernel

private def data_w8_0_n0 : FastRevData :=
  { B := 354071972068971016, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 28759, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 323, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 25171, b00 := 78047729375616, b01 := 0, b02 := 88268265365280, b03 := 331702849846368, b04 := 0, c10 := 697070137704955, c11 := 18047084578223, c12 := 622884494199711, c13 := 3022780660536127, c14 := 842810051, m00 := 0, m01 := 164064395417, m02 := 2470331999625, m03 := 12100005254018, m04 := 2008182, m10 := 164064395417, m11 := -58545478058267, m12 := 0, m13 := 58381413662851, m14 := 43, m20 := 2470331999625, m21 := 0, m22 := -143433169833359, m23 := 70481418916868, m24 := 2105701, m30 := 12100005254018, m31 := 58381413662851, m32 := 70481418916868, m33 := -70481418916867, m34 := 8979723, m40 := 2008182, m41 := 43, m42 := 2105701, m43 := 8979723, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8793876394667743, EB2 := 1405492563474134, p0 := ⟨0, 81, 36705343921773, 60, 302641365595164, 50, 38555487424362, 47, 0, 41, 0, 33, 0, 32, 0, 28⟩, p1 := ⟨2296907243142, 26, 2625023688891, 18, 142839443652823, 15, 4879849266097, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨103000655961895, 12, 0, 8, 0, 7, 1050731038794946, 7, 0, 5, 107672689992400, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 26, 281577837319918, 18, 1132907233076315, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private def tight_w8_0_n0 : FastRevData :=
  { B := 354071972068971016, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 28759, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 323, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 25171, b00 := 78047729375616, b01 := 0, b02 := 88268265365280, b03 := 331702849846368, b04 := 0, c10 := 697070137704955, c11 := 18047084578223, c12 := 622884494199711, c13 := 3022780660536127, c14 := 842810051, m00 := 0, m01 := 164064395417, m02 := 2464889745065, m03 := 11721417634483, m04 := 1932279, m10 := 164064395417, m11 := -58774156302196, m12 := 0, m13 := 58610091906780, m14 := 43, m20 := 2464889745065, m21 := 0, m22 := -143127908827589, m23 := 70331509541263, m24 := 2099813, m30 := 11721417634483, m31 := 58610091906780, m32 := 70331509541263, m33 := -70331509541262, m34 := 8795533, m40 := 1932279, m41 := 43, m42 := 2099813, m43 := 8795533, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8793876394667743, EB2 := 1405492563474134, p0 := ⟨0, 81, 36705343921773, 60, 302641365595164, 50, 38555487424362, 47, 0, 41, 0, 33, 0, 32, 0, 28⟩, p1 := ⟨2296907243142, 26, 2625023688891, 18, 142839443652823, 15, 4879849266097, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨103000655961895, 12, 0, 8, 0, 7, 1050731038794946, 7, 0, 5, 107672689992400, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 26, 281577837319918, 18, 1132907233076315, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private theorem hdata_w8_0_n0 : mkFastRevDataN2 { moving_w8_0 with tight := false } 0 = data_w8_0_n0 := by decide +kernel

private theorem htight_w8_0_n0 : mkFastRevDataN2 { moving_w8_0 with tight := true } 0 = tight_w8_0_n0 := by decide +kernel

private theorem rev_w8_0_n0_lo :
    checkBoxFuel data_w8_0_n0 301645122663216627 23 0 data_w8_0_n0.u1d 0 data_w8_0_n0.u1t 0 (cutLevel moving_w8_0 - 1) 0 data_w8_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w8_0_n0_hi :
    checkBoxFuel tight_w8_0_n0 301645122663216627 23 0 tight_w8_0_n0.u1d 0 tight_w8_0_n0.u1t (max 0 (cutLevel moving_w8_0)) tight_w8_0_n0.u1u 0 tight_w8_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w8_0_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w8_0) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w8_0.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w8_0 Xstar) n2 Xstar ≤ 301645122663216627 := by
  have hmax : maxN2 moving_w8_0 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w8_0) (n2 := 0) hdata_w8_0_n0 htight_w8_0_n0 rev_w8_0_n0_lo rev_w8_0_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w8_1 := movingWindow win8 (60, 18, 8, 18) (90, 23, 11, 23)

private theorem guards_w8_1_ok : reverseGuardsBool moving_w8_1 = true := by decide +kernel

private def data_w8_1_n0 : FastRevData :=
  { B := 305781798910702705, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 28759, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 323, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 25171, b00 := 78047729375616, b01 := 0, b02 := 88268265365280, b03 := 331702849846368, b04 := 0, c10 := 669626750879858, c11 := 18047084578223, c12 := 622507539558039, c13 := 2908189054376923, c14 := 716556922, m00 := 0, m01 := 164064395417, m02 := 2532122486210, m03 := 11543890874752, m04 := 1674037, m10 := 164064395417, m11 := -56877134920470, m12 := 0, m13 := 56713070525054, m14 := 43, m20 := 2532122486210, m21 := 0, m22 := -139046045285820, m23 := 68256961399806, m24 := 1858920, m30 := 11543890874752, m31 := 56713070525054, m32 := 68256961399806, m33 := -68256961399805, m34 := 7706669, m40 := 1674037, m41 := 43, m42 := 1858920, m43 := 7706669, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8549595124319061, EB2 := 1314854152968574, p0 := ⟨0, 81, 30904473835367, 60, 293805568689054, 50, 36578292193959, 47, 0, 41, 0, 33, 0, 32, 0, 28⟩, p1 := ⟨2296907243142, 26, 2625023688891, 18, 139502737798617, 15, 4879852270416, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨99574384279871, 12, 0, 8, 0, 7, 1034513545547100, 7, 0, 5, 108343712730142, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 26, 253800335970962, 18, 1103434178770600, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private def tight_w8_1_n0 : FastRevData :=
  { B := 305781798910702705, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 28759, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 323, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 25171, b00 := 78047729375616, b01 := 0, b02 := 88268265365280, b03 := 331702849846368, b04 := 0, c10 := 669626750879858, c11 := 18047084578223, c12 := 622507539558039, c13 := 2908189054376923, c14 := 716556922, m00 := 0, m01 := 164064395417, m02 := 2526680231650, m03 := 11165303255218, m04 := 1610731, m10 := 164064395417, m11 := -57105813164399, m12 := 0, m13 := 56941748768983, m14 := 43, m20 := 2526680231650, m21 := 0, m22 := -138740784280049, m23 := 68107052024201, m24 := 1853722, m30 := 11165303255218, m31 := 56941748768983, m32 := 68107052024201, m33 := -68107052024200, m34 := 7543146, m40 := 1610731, m41 := 43, m42 := 1853722, m43 := 7543146, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8549595124319061, EB2 := 1314854152968574, p0 := ⟨0, 81, 30904473835367, 60, 293805568689054, 50, 36578292193959, 47, 0, 41, 0, 33, 0, 32, 0, 28⟩, p1 := ⟨2296907243142, 26, 2625023688891, 18, 139502737798617, 15, 4879852270416, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨99574384279871, 12, 0, 8, 0, 7, 1034513545547100, 7, 0, 5, 108343712730142, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 26, 253800335970962, 18, 1103434178770600, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private theorem hdata_w8_1_n0 : mkFastRevDataN2 { moving_w8_1 with tight := false } 0 = data_w8_1_n0 := by decide +kernel

private theorem htight_w8_1_n0 : mkFastRevDataN2 { moving_w8_1 with tight := true } 0 = tight_w8_1_n0 := by decide +kernel

private theorem rev_w8_1_n0_lo :
    checkBoxFuel data_w8_1_n0 255294690854175838 23 0 data_w8_1_n0.u1d 0 data_w8_1_n0.u1t 0 (cutLevel moving_w8_1 - 1) 0 data_w8_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w8_1_n0_hi :
    checkBoxFuel tight_w8_1_n0 255294690854175838 23 0 tight_w8_1_n0.u1d 0 tight_w8_1_n0.u1t (max 0 (cutLevel moving_w8_1)) tight_w8_1_n0.u1u 0 tight_w8_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w8_1_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w8_1) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w8_1.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w8_1 Xstar) n2 Xstar ≤ 255294690854175838 := by
  have hmax : maxN2 moving_w8_1 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w8_1) (n2 := 0) hdata_w8_1_n0 htight_w8_1_n0 rev_w8_1_n0_lo rev_w8_1_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w8_2 := movingWindow (reuseWindow win8) (58, 13, 6, 13) (58, 13, 6, 13)

private theorem guards_w8_2_ok : reverseGuardsBool moving_w8_2 = true := by decide +kernel

private def data_w8_2_n0 : FastRevData :=
  { B := 299616599422366351, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 28759, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 323, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 25171, b00 := 78047729375616, b01 := 0, b02 := 88268265365280, b03 := 331702849846368, b04 := 0, c10 := 642356513503820, c11 := 37500434396156, c12 := 583818093814932, c13 := 2950784086404904, c14 := 134499304, m00 := 0, m01 := 340913029439, m02 := 2131881612024, m03 := 11028018134450, m04 := 275488, m10 := 340913029439, m11 := -61715490914516, m12 := 0, m13 := 61374577885078, m14 := 46, m20 := 2131881612024, m21 := 0, m22 := -146937073651077, m23 := 72402596019528, m24 := 319705, m30 := 11028018134450, m31 := 61374577885078, m32 := 72402596019528, m33 := -72402596019527, m34 := 1580675, m40 := 275488, m41 := 46, m42 := 319705, m43 := 1580675, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8277214836390049, EB2 := 1203499000508239, p0 := ⟨0, 81, 26168052480136, 60, 283155007238973, 50, 37393254082118, 47, 0, 41, 0, 33, 0, 32, 0, 28⟩, p1 := ⟨4772788517634, 26, 5454601370142, 18, 152456281471926, 15, 6286514459963, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨101724505639434, 12, 0, 8, 0, 7, 1046335938212814, 7, 0, 5, 103781733082257, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 26, 261687506838572, 18, 1124129216991649, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private def tight_w8_2_n0 : FastRevData :=
  { B := 299616599422366351, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 28759, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 323, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 25171, b00 := 78047729375616, b01 := 0, b02 := 88268265365280, b03 := 331702849846368, b04 := 0, c10 := 642356513503820, c11 := 37500434396156, c12 := 583818093814932, c13 := 2950784086404904, c14 := 134499304, m00 := 0, m01 := 340913029439, m02 := 2126972462685, m03 := 10651800872515, m04 := 264661, m10 := 340913029439, m11 := -61942470036540, m12 := 0, m13 := 61601557007102, m14 := 46, m20 := 2126972462685, m21 := 0, m22 := -146633688221916, m23 := 72253357879617, m24 := 318815, m30 := 10651800872515, m31 := 61601557007102, m32 := 72253357879617, m33 := -72253357879616, m34 := 1541452, m40 := 264661, m41 := 46, m42 := 318815, m43 := 1541452, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8277214836390049, EB2 := 1203499000508239, p0 := ⟨0, 81, 26168052480136, 60, 283155007238973, 50, 37393254082118, 47, 0, 41, 0, 33, 0, 32, 0, 28⟩, p1 := ⟨4772788517634, 26, 5454601370142, 18, 152456281471926, 15, 6286514459963, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨101724505639434, 12, 0, 8, 0, 7, 1046335938212814, 7, 0, 5, 103781733082257, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 26, 261687506838572, 18, 1124129216991649, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private theorem hdata_w8_2_n0 : mkFastRevDataN2 { moving_w8_2 with tight := false } 0 = data_w8_2_n0 := by decide +kernel

private theorem htight_w8_2_n0 : mkFastRevDataN2 { moving_w8_2 with tight := true } 0 = tight_w8_2_n0 := by decide +kernel

private theorem rev_w8_2_n0_lo :
    checkBoxFuel data_w8_2_n0 249069266842829783 23 0 data_w8_2_n0.u1d 0 data_w8_2_n0.u1t 0 (cutLevel moving_w8_2 - 1) 0 data_w8_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w8_2_n0_hi :
    checkBoxFuel tight_w8_2_n0 249069266842829783 23 0 tight_w8_2_n0.u1d 0 tight_w8_2_n0.u1t (max 0 (cutLevel moving_w8_2)) tight_w8_2_n0.u1u 0 tight_w8_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w8_2_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w8_2) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w8_2.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w8_2 Xstar) n2 Xstar ≤ 249069266842829783 := by
  have hmax : maxN2 moving_w8_2 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w8_2) (n2 := 0) hdata_w8_2_n0 htight_w8_2_n0 rev_w8_2_n0_lo rev_w8_2_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w8_3 := movingWindow (reuseWindow win8) (46, 10, 5, 10) (46, 10, 5, 10)

private theorem guards_w8_3_ok : reverseGuardsBool moving_w8_3 = true := by decide +kernel

private def data_w8_3_n0 : FastRevData :=
  { B := 276795354334629820, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 28759, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 323, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 25171, b00 := 78047729375616, b01 := 0, b02 := 88268265365280, b03 := 331702849846368, b04 := 0, c10 := 598766283411086, c11 := 37500434169617, c12 := 484913406089448, c13 := 2750261701682636, c14 := 101858325, m00 := 0, m01 := 340913029439, m02 := 1579866647862, m03 := 10444553932334, m04 := 206661, m10 := 340913029439, m11 := -56618414361445, m12 := 0, m13 := 56277501332007, m14 := 37, m20 := 1579866647862, m21 := 0, m22 := -135023977176541, m23 := 66722055264341, m24 := 142531, m30 := 10444553932334, m31 := 56277501332007, m32 := 66722055264341, m33 := -66722055264340, m34 := 1249167, m40 := 206661, m41 := 37, m42 := 142531, m43 := 1249167, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7859774037520555, EB2 := 1080938039154759, p0 := ⟨0, 81, 17847368981531, 60, 267227986433857, 50, 38253631099729, 47, 0, 41, 0, 33, 0, 32, 0, 28⟩, p1 := ⟨4772787323082, 26, 5454602759445, 18, 142190090004246, 15, 6257664866947, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨82120281563203, 12, 0, 8, 0, 7, 959877839626199, 7, 0, 5, 97613404813036, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 26, 219430888127176, 18, 1064155394065336, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private def tight_w8_3_n0 : FastRevData :=
  { B := 276795354334629820, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 28759, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 28, u9t := 9, u9u := 3, u9w := 9, u9a := 323, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 25171, b00 := 78047729375616, b01 := 0, b02 := 88268265365280, b03 := 331702849846368, b04 := 0, c10 := 598766283411086, c11 := 37500434169617, c12 := 484913406089448, c13 := 2750261701682636, c14 := 101858325, m00 := 0, m01 := 340913029439, m02 := 1575482930913, m03 := 10070580305058, m04 := 198384, m10 := 340913029439, m11 := -56849186568388, m12 := 0, m13 := 56508273538950, m14 := 37, m20 := 1575482930913, m21 := 0, m22 := -134733190618927, m23 := 66578853844008, m24 := 142135, m30 := 10070580305058, m31 := 56508273538950, m32 := 66578853844008, m33 := -66578853844007, m34 := 1217968, m40 := 198384, m41 := 37, m42 := 142135, m43 := 1217968, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7859774037520555, EB2 := 1080938039154759, p0 := ⟨0, 81, 17847368981531, 60, 267227986433857, 50, 38253631099729, 47, 0, 41, 0, 33, 0, 32, 0, 28⟩, p1 := ⟨4772787323082, 26, 5454602759445, 18, 142190090004246, 15, 6257664866947, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩, p2 := ⟨82120281563203, 12, 0, 8, 0, 7, 959877839626199, 7, 0, 5, 97613404813036, 4, 0, 4, 0, 3⟩, p3 := ⟨0, 26, 219430888127176, 18, 1064155394065336, 15, 0, 15, 0, 13, 0, 10, 0, 10, 0, 9⟩ }

private theorem hdata_w8_3_n0 : mkFastRevDataN2 { moving_w8_3 with tight := false } 0 = data_w8_3_n0 := by decide +kernel

private theorem htight_w8_3_n0 : mkFastRevDataN2 { moving_w8_3 with tight := true } 0 = tight_w8_3_n0 := by decide +kernel

private theorem rev_w8_3_n0_lo :
    checkBoxFuel data_w8_3_n0 232083781522578946 23 0 data_w8_3_n0.u1d 0 data_w8_3_n0.u1t 0 (cutLevel moving_w8_3 - 1) 0 data_w8_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w8_3_n0_hi :
    checkBoxFuel tight_w8_3_n0 232083781522578946 23 0 tight_w8_3_n0.u1d 0 tight_w8_3_n0.u1t (max 0 (cutLevel moving_w8_3)) tight_w8_3_n0.u1u 0 tight_w8_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w8_3_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w8_3) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w8_3.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w8_3 Xstar) n2 Xstar ≤ 232083781522578946 := by
  have hmax : maxN2 moving_w8_3 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w8_3) (n2 := 0) hdata_w8_3_n0 htight_w8_3_n0 rev_w8_3_n0_lo rev_w8_3_n0_hi hch hlb hle
  | _ + 1 => omega

theorem price_w8 : AdaptiveCover win8 274454637009550341 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (60, 18, 8, 18) at h₀
  change leCap4 (addCap4 s₁ m₁) (164, 53, 25, 53) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h_0 : s₁.1 ≤ 73
  · left
    refine ⟨(60, 18, 8, 18), (164, 53, 25, 53), (60, 18, 8, 18), (73, 53, 25, 53),
      301645122663216627, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w8_0_ok, fun hn2 hch hlb hle => rev_w8_0_ok hn2 hch hlb hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (60, 18, 8, 18)
      simp only [leCap4]; omega
    · change leCap4 m₁ (164, 53, 25, 53)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · by_cases h_2 : s₁.2.2.2 ≤ 29
    · left
      refine ⟨(60, 18, 8, 18), (164, 53, 25, 53), (60, 18, 8, 18), (164, 29, 14, 29),
        301645122663216627, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w8_0_ok, fun hn2 hch hlb hle => rev_w8_0_ok hn2 hch hlb hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (60, 18, 8, 18)
        simp only [leCap4]; omega
      · change leCap4 m₁ (164, 53, 25, 53)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · by_cases h_4 : s₁.1 ≤ 105
      · left
        refine ⟨(60, 18, 8, 18), (90, 23, 11, 23), (60, 18, 8, 18), (105, 53, 25, 53),
          255294690854175838, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w8_1_ok, fun hn2 hch hlb hle => rev_w8_1_ok hn2 hch hlb hle⟩
        · simp only [leCap4]; omega
        · simp only [leCap4]; omega
        · change leCap4 m₀ (60, 18, 8, 18)
          simp only [leCap4]; omega
        · change leCap4 m₁ (90, 23, 11, 23)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      · by_cases h_6 : s₁.2.2.2 ≤ 39
        · left
          refine ⟨(60, 18, 8, 18), (90, 23, 11, 23), (60, 18, 8, 18), (164, 39, 19, 39),
            255294690854175838, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w8_1_ok, fun hn2 hch hlb hle => rev_w8_1_ok hn2 hch hlb hle⟩
          · simp only [leCap4]; omega
          · simp only [leCap4]; omega
          · change leCap4 m₀ (60, 18, 8, 18)
            simp only [leCap4]; omega
          · change leCap4 m₁ (90, 23, 11, 23)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        · by_cases h_8 : s₁.1 ≤ 117
          · right
            refine ⟨(58, 13, 6, 13), (58, 13, 6, 13), (0, 0, 0, 0), (117, 53, 25, 53),
              249069266842829783, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
              by decide +kernel, guards_w8_2_ok, fun hn2 hch hlb hle => rev_w8_2_ok hn2 hch hlb hle⟩
            · exact Koala7014.Bezout4Cap.leCap4_refl _
            · simp only [leCap4]; omega
            · change leCap4 m₁ (58, 13, 6, 13)
              simp only [leCap4]; omega
            · change leCap4 m₁ (58, 13, 6, 13)
              simp only [leCap4]; omega
            · unfold Chamber4; decide
            · unfold Chamber4; decide
          · by_cases h_10 : s₁.2.2.2 ≤ 42
            · right
              refine ⟨(58, 13, 6, 13), (58, 13, 6, 13), (0, 0, 0, 0), (164, 42, 21, 42),
                249069266842829783, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w8_2_ok, fun hn2 hch hlb hle => rev_w8_2_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (58, 13, 6, 13)
                simp only [leCap4]; omega
              · change leCap4 m₁ (58, 13, 6, 13)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            · right
              refine ⟨(46, 10, 5, 10), (46, 10, 5, 10), (0, 0, 0, 0), (164, 53, 25, 53),
                232083781522578946, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w8_3_ok, fun hn2 hch hlb hle => rev_w8_3_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (46, 10, 5, 10)
                simp only [leCap4]; omega
              · change leCap4 m₁ (46, 10, 5, 10)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts

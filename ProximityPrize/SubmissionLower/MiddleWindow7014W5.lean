import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win5)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- 70.20 middle-window cover for win5 [1601, 1840] using
5-bucket Tier-B2 reverse cofactor stripping across stages 3..9 and
separate static/moving degree budgets. -/

private def moving_w5_0 := movingWindow win5 (78, 24, 11, 24) (178, 57, 27, 57)

private theorem guards_w5_0_ok : reverseGuardsBool moving_w5_0 = true := by decide +kernel

private def data_w5_0_n0 : FastRevData :=
  { B := 376404114486486606, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 684424110805517, c11 := 19329770398295, c12 := 600558635691305, c13 := 3001755548512597, c14 := 1107064224, m00 := 0, m01 := 178979340455, m02 := 2312836771915, m03 := 12443974127864, m04 := 2741017, m10 := 178979340455, m11 := -59797681210795, m12 := 0, m13 := 59618701870341, m14 := 55, m20 := 2312836771915, m21 := 0, m22 := -146438188768324, m23 := 72062675998205, m24 := 2530890, m30 := 12443974127864, m31 := 59618701870341, m32 := 72062675998205, m33 := -72062675998204, m34 := 12315410, m40 := 2741017, m41 := 55, m42 := 2530890, m43 := 12315410, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6934451126080947, EB2 := 246693192627679, p0 := ⟨0, 79, 65173070782598, 57, 165568578738500, 47, 163313505106914, 44, 157716342055366, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨1789835801850, 25, 54602446979012, 17, 6442129422700, 15, 0, 14, 0, 13, 15024254979512, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 144667261152080, 7, 0, 6, 129923954674849, 6, 1073677313746336, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 401290899077214, 17, 502381398382029, 15, 951163799811316, 14, 353309200863057, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_0_n0 : FastRevData :=
  { B := 376404114486486606, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 684424110805517, c11 := 19329770398295, c12 := 600558635691305, c13 := 3001755548512597, c14 := 1107064224, m00 := 0, m01 := 178979340455, m02 := 2307980461023, m03 := 12105293744865, m04 := 2640827, m10 := 178979340455, m11 := -59997294509155, m12 := 0, m13 := 59818315168701, m14 := 55, m20 := 2307980461023, m21 := 0, m22 := -146155198288153, m23 := 71923608913566, m24 := 2523813, m30 := 12105293744865, m31 := 59818315168701, m32 := 71923608913566, m33 := -71923608913565, m34 := 12075313, m40 := 2640827, m41 := 55, m42 := 2523813, m43 := 12075313, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6934451126080947, EB2 := 246693192627679, p0 := ⟨0, 79, 65173070782598, 57, 165568578738500, 47, 163313505106914, 44, 157716342055366, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨1789835801850, 25, 54602446979012, 17, 6442129422700, 15, 0, 14, 0, 13, 15024254979512, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 144667261152080, 7, 0, 6, 129923954674849, 6, 1073677313746336, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 401290899077214, 17, 502381398382029, 15, 951163799811316, 14, 353309200863057, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_0_n0 : mkFastRevDataN2 { moving_w5_0 with tight := false } 0 = data_w5_0_n0 := by decide +kernel

private theorem htight_w5_0_n0 : mkFastRevDataN2 { moving_w5_0 with tight := true } 0 = tight_w5_0_n0 := by decide +kernel

private theorem rev_w5_0_n0_lo :
    checkBoxFuel data_w5_0_n0 310717345733532055 23 0 data_w5_0_n0.u1d 0 data_w5_0_n0.u1t 0 (cutLevel moving_w5_0 - 1) 0 data_w5_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_0_n0_hi :
    checkBoxFuel tight_w5_0_n0 310717345733532055 23 0 tight_w5_0_n0.u1d 0 tight_w5_0_n0.u1t (max 0 (cutLevel moving_w5_0)) tight_w5_0_n0.u1u 0 tight_w5_0_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_0_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w5_0) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_0.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w5_0 Xstar) n2 Xstar ≤ 310717345733532055 := by
  have hmax : maxN2 moving_w5_0 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w5_0) (n2 := 0) hdata_w5_0_n0 htight_w5_0_n0 rev_w5_0_n0_lo rev_w5_0_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w5_1 := movingWindow win5 (78, 24, 11, 24) (105, 27, 13, 27)

private theorem guards_w5_1_ok : reverseGuardsBool moving_w5_1 = true := by decide +kernel

private def data_w5_1_n0 : FastRevData :=
  { B := 325285731426913751, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 668211989831140, c11 := 19329770398295, c12 := 605048885879532, c13 := 2933625525749534, c14 := 994352979, m00 := 0, m01 := 178979340455, m02 := 2384215437453, m03 := 12087080800174, m04 := 2431645, m10 := 178979340455, m11 := -58869758558801, m12 := 0, m13 := 58690779218347, m14 := 55, m20 := 2384215437453, m21 := 0, m22 := -143939935474492, m23 := 70777860018520, m24 := 2307882, m30 := 12087080800174, m31 := 58690779218347, m32 := 70777860018520, m33 := -70777860018519, m34 := 11141383, m40 := 2431645, m41 := 55, m42 := 2307882, m43 := 11141383, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6795736103343360, EB2 := 222694403724737, p0 := ⟨0, 79, 61470191571764, 57, 162142557725923, 47, 160886648054206, 44, 155003917774369, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨1789835801850, 25, 53674524327017, 17, 6442129422700, 15, 0, 14, 0, 13, 15024254979512, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 145958554947234, 7, 0, 6, 132279443112618, 6, 1063826854643372, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 384835814565643, 17, 491960747577506, 15, 936102965445589, 14, 348241205689385, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_1_n0 : FastRevData :=
  { B := 325285731426913751, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 668211989831140, c11 := 19329770398295, c12 := 605048885879532, c13 := 2933625525749534, c14 := 994352979, m00 := 0, m01 := 178979340455, m02 := 2379359126561, m03 := 11748400417175, m04 := 2342755, m10 := 178979340455, m11 := -59069371857160, m12 := 0, m13 := 58890392516706, m14 := 55, m20 := 2379359126561, m21 := 0, m22 := -143656944994321, m23 := 70638792933881, m24 := 2301428, m30 := 11748400417175, m31 := 58890392516706, m32 := 70638792933881, m33 := -70638792933880, m34 := 10919525, m40 := 2342755, m41 := 55, m42 := 2301428, m43 := 10919525, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6795736103343360, EB2 := 222694403724737, p0 := ⟨0, 79, 61470191571764, 57, 162142557725923, 47, 160886648054206, 44, 155003917774369, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨1789835801850, 25, 53674524327017, 17, 6442129422700, 15, 0, 14, 0, 13, 15024254979512, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 145958554947234, 7, 0, 6, 132279443112618, 6, 1063826854643372, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 384835814565643, 17, 491960747577506, 15, 936102965445589, 14, 348241205689385, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_1_n0 : mkFastRevDataN2 { moving_w5_1 with tight := false } 0 = data_w5_1_n0 := by decide +kernel

private theorem htight_w5_1_n0 : mkFastRevDataN2 { moving_w5_1 with tight := true } 0 = tight_w5_1_n0 := by decide +kernel

private theorem rev_w5_1_n0_lo :
    checkBoxFuel data_w5_1_n0 260942971249841102 23 0 data_w5_1_n0.u1d 0 data_w5_1_n0.u1t 0 (cutLevel moving_w5_1 - 1) 0 data_w5_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_1_n0_hi :
    checkBoxFuel tight_w5_1_n0 260942971249841102 23 0 tight_w5_1_n0.u1d 0 tight_w5_1_n0.u1t (max 0 (cutLevel moving_w5_1)) tight_w5_1_n0.u1u 0 tight_w5_1_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_1_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w5_1) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_1.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w5_1 Xstar) n2 Xstar ≤ 260942971249841102 := by
  have hmax : maxN2 moving_w5_1 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w5_1) (n2 := 0) hdata_w5_1_n0 htight_w5_1_n0 rev_w5_1_n0_lo rev_w5_1_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w5_2 := movingWindow (reuseWindow win5) (66, 16, 8, 16) (66, 16, 8, 16)

private theorem guards_w5_2_ok : reverseGuardsBool moving_w5_2 = true := by decide +kernel

private def data_w5_2_n0 : FastRevData :=
  { B := 299673676941456755, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 609632714675476, c11 := 39349887933675, c12 := 475895393875464, c13 := 2849026866455663, c14 := 139340231, m00 := 0, m01 := 364350800213, m02 := 1410324593460, m03 := 11179372289349, m04 := 307031, m10 := 364350800213, m11 := -60559035494651, m12 := 0, m13 := 60194684694439, m14 := 51, m20 := 1410324593460, m21 := 0, m22 := -144158438561032, m23 := 71374056983787, m24 := 180475, m30 := 11179372289349, m31 := 60194684694439, m32 := 71374056983787, m33 := -71374056983786, m34 := 1733520, m40 := 307031, m41 := 51, m42 := 180475, m43 := 1733520, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6323785763448874, EB2 := 146954803232531, p0 := ⟨0, 79, 46630409805911, 57, 152418505286861, 47, 148670888878380, 44, 146512604625058, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨3643547315990, 25, 57288058258860, 17, 10494513337827, 15, 0, 14, 0, 13, 23487510509486, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 96513000109367, 7, 0, 6, 98597844121534, 6, 1043036744498330, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 375381449303551, 17, 471793660632471, 15, 922065757710959, 14, 341187093317286, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_2_n0 : FastRevData :=
  { B := 299673676941456755, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 609632714675476, c11 := 39349887933675, c12 := 475895393875464, c13 := 2849026866455663, c14 := 139340231, m00 := 0, m01 := 364350800213, m02 := 1406412614981, m03 := 10844668865358, m04 := 295146, m10 := 364350800213, m11 := -60759862321830, m12 := 0, m13 := 60395511521618, m14 := 51, m20 := 1406412614981, m21 := 0, m22 := -143886773388930, m23 := 71240180386975, m24 := 179974, m30 := 10844668865358, m31 := 60395511521618, m32 := 71240180386975, m33 := -71240180386974, m34 := 1694234, m40 := 295146, m41 := 51, m42 := 179974, m43 := 1694234, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6323785763448874, EB2 := 146954803232531, p0 := ⟨0, 79, 46630409805911, 57, 152418505286861, 47, 148670888878380, 44, 146512604625058, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨3643547315990, 25, 57288058258860, 17, 10494513337827, 15, 0, 14, 0, 13, 23487510509486, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 96513000109367, 7, 0, 6, 98597844121534, 6, 1043036744498330, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 375381449303551, 17, 471793660632471, 15, 922065757710959, 14, 341187093317286, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_2_n0 : mkFastRevDataN2 { moving_w5_2 with tight := false } 0 = data_w5_2_n0 := by decide +kernel

private theorem htight_w5_2_n0 : mkFastRevDataN2 { moving_w5_2 with tight := true } 0 = tight_w5_2_n0 := by decide +kernel

private theorem rev_w5_2_n0_lo :
    checkBoxFuel data_w5_2_n0 245722744940711204 23 0 data_w5_2_n0.u1d 0 data_w5_2_n0.u1t 0 (cutLevel moving_w5_2 - 1) 0 data_w5_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_2_n0_hi :
    checkBoxFuel tight_w5_2_n0 245722744940711204 23 0 tight_w5_2_n0.u1d 0 tight_w5_2_n0.u1t (max 0 (cutLevel moving_w5_2)) tight_w5_2_n0.u1u 0 tight_w5_2_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_2_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w5_2) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_2.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w5_2 Xstar) n2 Xstar ≤ 245722744940711204 := by
  have hmax : maxN2 moving_w5_2 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w5_2) (n2 := 0) hdata_w5_2_n0 htight_w5_2_n0 rev_w5_2_n0_lo rev_w5_2_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w5_3 := movingWindow (reuseWindow win5) (89, 10, 5, 10) (89, 10, 5, 10)

private theorem guards_w5_3_ok : reverseGuardsBool moving_w5_3 = true := by decide +kernel

private def data_w5_3_n0 : FastRevData :=
  { B := 295079894964157841, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 527010563580031, c11 := 39349888792684, c12 := 534272041915643, c13 := 3004364996632738, c14 := 129323085, m00 := 0, m01 := 364350800213, m02 := 1412579733994, m03 := 9525966084361, m04 := 181813, m10 := 364350800213, m11 := -76729890520748, m12 := 0, m13 := 76365539720536, m14 := 80, m20 := 1412579733994, m21 := 0, m22 := -173195591343784, m23 := 85891505804896, m24 := 261795, m30 := 9525966084361, m31 := 76365539720536, m32 := 85891505804896, m33 := -85891505804895, m34 := 1891429, m40 := 181813, m41 := 80, m42 := 261795, m43 := 1891429, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6108937527853311, EB2 := 75975875468325, p0 := ⟨0, 79, 27321433829051, 57, 135741127842622, 47, 135232877004829, 44, 133117741094957, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨3643569670930, 25, 73339768235716, 17, 10540834893652, 15, 0, 14, 0, 13, 23574809858354, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 125113077024374, 7, 0, 6, 99170132587126, 6, 1174429899459834, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 440191866087471, 17, 465197221038310, 15, 996471060939098, 14, 359428368216293, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_3_n0 : FastRevData :=
  { B := 295079894964157841, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 527010563580031, c11 := 39349888792684, c12 := 534272041915643, c13 := 3004364996632738, c14 := 129323085, m00 := 0, m01 := 364350800213, m02 := 1408652414424, m03 := 9191987100829, m04 := 174401, m10 := 364350800213, m11 := -76918122311336, m12 := 0, m13 := 76553771511124, m14 := 80, m20 := 1408652414424, m21 := 0, m22 := -172900169638326, m23 := 85745758611952, m24 := 261067, m30 := 9191987100829, m31 := 76553771511124, m32 := 85745758611952, m33 := -85745758611951, m34 := 1831609, m40 := 174401, m41 := 80, m42 := 261067, m43 := 1831609, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6108937527853311, EB2 := 75975875468325, p0 := ⟨0, 79, 27321433829051, 57, 135741127842622, 47, 135232877004829, 44, 133117741094957, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨3643569670930, 25, 73339768235716, 17, 10540834893652, 15, 0, 14, 0, 13, 23574809858354, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 125113077024374, 7, 0, 6, 99170132587126, 6, 1174429899459834, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 440191866087471, 17, 465197221038310, 15, 996471060939098, 14, 359428368216293, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_3_n0 : mkFastRevDataN2 { moving_w5_3 with tight := false } 0 = data_w5_3_n0 := by decide +kernel

private theorem htight_w5_3_n0 : mkFastRevDataN2 { moving_w5_3 with tight := true } 0 = tight_w5_3_n0 := by decide +kernel

private theorem rev_w5_3_n0_lo :
    checkBoxFuel data_w5_3_n0 236938358813159489 23 0 data_w5_3_n0.u1d 0 data_w5_3_n0.u1t 0 (cutLevel moving_w5_3 - 1) 0 data_w5_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_3_n0_hi :
    checkBoxFuel tight_w5_3_n0 236938358813159489 23 0 tight_w5_3_n0.u1d 0 tight_w5_3_n0.u1t (max 0 (cutLevel moving_w5_3)) tight_w5_3_n0.u1u 0 tight_w5_3_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_3_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w5_3) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_3.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w5_3 Xstar) n2 Xstar ≤ 236938358813159489 := by
  have hmax : maxN2 moving_w5_3 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w5_3) (n2 := 0) hdata_w5_3_n0 htight_w5_3_n0 rev_w5_3_n0_lo rev_w5_3_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w5_4 := movingWindow (reuseWindow win5) (44, 22, 11, 22) (44, 22, 11, 22)

private theorem guards_w5_4_ok : reverseGuardsBool moving_w5_4 = true := by decide +kernel

private def data_w5_4_n0 : FastRevData :=
  { B := 304023945234483057, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 692284112257279, c11 := 39349887104287, c12 := 419874553830116, c13 := 2707027682743713, c14 := 146819493, m00 := 0, m01 := 364350800213, m02 := 1408391615859, m03 := 12833208044915, m04 := 444376, m10 := 364350800213, m11 := -44965804822527, m12 := 0, m13 := 44601454022315, m14 := 23, m20 := 1408391615859, m21 := 0, m22 := -116277715750316, m23 := 57434662067230, m24 := 102543, m30 := 12833208044915, m31 := 44601454022315, m32 := 57434662067230, m33 := -57434662067229, m34 := 1484972, m40 := 444376, m41 := 23, m42 := 102543, m43 := 1484972, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6548128368918399, EB2 := 218113386447971, p0 := ⟨0, 79, 65924317262845, 57, 169105890869313, 47, 162128351936661, 44, 159929502286485, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨3643525731910, 25, 41807985401840, 17, 10450313965734, 15, 0, 14, 0, 13, 23405449291697, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 69039789247557, 7, 0, 6, 98074442787619, 6, 916950030986783, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 314417416346613, 17, 479609323354950, 15, 851835638121227, 14, 324209304098139, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_4_n0 : FastRevData :=
  { B := 304023945234483057, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 692284112257279, c11 := 39349887104287, c12 := 419874553830116, c13 := 2707027682743713, c14 := 146819493, m00 := 0, m01 := 364350800213, m02 := 1404479637380, m03 := 12497630178676, m04 := 427992, m10 := 364350800213, m11 := -45178372698838, m12 := 0, m13 := 44814021898626, m14 := 23, m20 := 1404479637380, m21 := 0, m22 := -116027783791982, m23 := 57311652077302, m24 := 102258, m30 := 12497630178676, m31 := 44814021898626, m32 := 57311652077302, m33 := -57311652077301, m34 := 1465698, m40 := 427992, m41 := 23, m42 := 102258, m43 := 1465698, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6548128368918399, EB2 := 218113386447971, p0 := ⟨0, 79, 65924317262845, 57, 169105890869313, 47, 162128351936661, 44, 159929502286485, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨3643525731910, 25, 41807985401840, 17, 10450313965734, 15, 0, 14, 0, 13, 23405449291697, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 69039789247557, 7, 0, 6, 98074442787619, 6, 916950030986783, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 314417416346613, 17, 479609323354950, 15, 851835638121227, 14, 324209304098139, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_4_n0 : mkFastRevDataN2 { moving_w5_4 with tight := false } 0 = data_w5_4_n0 := by decide +kernel

private theorem htight_w5_4_n0 : mkFastRevDataN2 { moving_w5_4 with tight := true } 0 = tight_w5_4_n0 := by decide +kernel

private theorem rev_w5_4_n0_lo :
    checkBoxFuel data_w5_4_n0 243064442951324591 23 0 data_w5_4_n0.u1d 0 data_w5_4_n0.u1t 0 (cutLevel moving_w5_4 - 1) 0 data_w5_4_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_4_n0_hi :
    checkBoxFuel tight_w5_4_n0 243064442951324591 23 0 tight_w5_4_n0.u1d 0 tight_w5_4_n0.u1t (max 0 (cutLevel moving_w5_4)) tight_w5_4_n0.u1u 0 tight_w5_4_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_4_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w5_4) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_4.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w5_4 Xstar) n2 Xstar ≤ 243064442951324591 := by
  have hmax : maxN2 moving_w5_4 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w5_4) (n2 := 0) hdata_w5_4_n0 htight_w5_4_n0 rev_w5_4_n0_lo rev_w5_4_n0_hi hch hlb hle
  | _ + 1 => omega

private def moving_w5_5 := movingWindow (reuseWindow win5) (44, 10, 5, 10) (44, 10, 5, 10)

private theorem guards_w5_5_ok : reverseGuardsBool moving_w5_5 = true := by decide +kernel

private def data_w5_5_n0 : FastRevData :=
  { B := 254349504663682413, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 522953318041480, c11 := 39349887459739, c12 := 430606819120175, c13 := 2411094065912872, c14 := 83959430, m00 := 0, m01 := 364350800213, m02 := 1398573316933, m03 := 9451265193366, m04 := 180010, m10 := 364350800213, m11 := -51362049776956, m12 := 0, m13 := 50997698976744, m14 := 35, m20 := 1398573316933, m21 := 0, m22 := -122296501657151, m23 := 60448964170110, m24 := 120343, m30 := 9451265193366, m31 := 50997698976744, m32 := 60448964170110, m33 := -60448964170109, m34 := 1054965, m40 := 180010, m41 := 35, m42 := 120343, m43 := 1054965, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 5633131655715581, EB2 := 76562466476895, p0 := ⟨0, 79, 27397807200758, 57, 134615562980840, 47, 134044597005035, 44, 131948717272224, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨3643534982230, 25, 48211618582591, 17, 10449345764340, 15, 0, 14, 0, 13, 23386779187673, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 75339330074779, 7, 0, 6, 97441470278258, 6, 941297717778284, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 269407200951971, 17, 410007285164328, 15, 812694914672568, 14, 304785674467771, 13, 0, 12, 0, 10, 0, 7⟩ }

private def tight_w5_5_n0 : FastRevData :=
  { B := 254349504663682413, n2 := 0, u0d := 147, u0t := 47, u0u := 21, u0w := 47, u0a := 19682, u1d := 79, u1t := 25, u1u := 11, u1w := 25, u9d := 25, u9t := 7, u9u := 3, u9w := 7, u9a := 95, q1d := 158, q1t := 50, q1u := 23, q1w := 50, A1 := 29621, b00 := 77162759122176, b01 := 0, b02 := 87267406150080, b03 := 327941726269248, b04 := 0, c10 := 522953318041480, c11 := 39349887459739, c12 := 430606819120175, c13 := 2411094065912872, c14 := 83959430, m00 := 0, m01 := 364350800213, m02 := 1394707361731, m03 := 9120712387064, m04 := 172675, m10 := 364350800213, m11 := -51568462466215, m12 := 0, m13 := 51204111666003, m14 := 35, m20 := 1394707361731, m21 := 0, m22 := -122044355467861, m23 := 60324824053066, m24 := 120010, m30 := 9120712387064, m31 := 51204111666003, m32 := 60324824053066, m33 := -60324824053065, m34 := 1028800, m40 := 172675, m41 := 35, m42 := 120010, m43 := 1028800, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 5633131655715581, EB2 := 76562466476895, p0 := ⟨0, 79, 27397807200758, 57, 134615562980840, 47, 134044597005035, 44, 131948717272224, 41, 0, 37, 0, 35, 0, 25⟩, p1 := ⟨3643534982230, 25, 48211618582591, 17, 10449345764340, 15, 0, 14, 0, 13, 23386779187673, 12, 0, 10, 0, 7⟩, p2 := ⟨0, 11, 0, 8, 75339330074779, 7, 0, 6, 97441470278258, 6, 941297717778284, 5, 0, 4, 0, 3⟩, p3 := ⟨0, 25, 269407200951971, 17, 410007285164328, 15, 812694914672568, 14, 304785674467771, 13, 0, 12, 0, 10, 0, 7⟩ }

private theorem hdata_w5_5_n0 : mkFastRevDataN2 { moving_w5_5 with tight := false } 0 = data_w5_5_n0 := by decide +kernel

private theorem htight_w5_5_n0 : mkFastRevDataN2 { moving_w5_5 with tight := true } 0 = tight_w5_5_n0 := by decide +kernel

private theorem rev_w5_5_n0_lo :
    checkBoxFuel data_w5_5_n0 212928527841625352 23 0 data_w5_5_n0.u1d 0 data_w5_5_n0.u1t 0 (cutLevel moving_w5_5 - 1) 0 data_w5_5_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_5_n0_hi :
    checkBoxFuel tight_w5_5_n0 212928527841625352 23 0 tight_w5_5_n0.u1d 0 tight_w5_5_n0.u1t (max 0 (cutLevel moving_w5_5)) tight_w5_5_n0.u1u 0 tight_w5_5_n0.u1w = true := by
  decide +kernel

private theorem rev_w5_5_ok {n2 : ℕ} {Xstar : Cap4}
    (hn2 : n2 ≤ maxN2 moving_w5_5) (hch : Chamber4 Xstar)
    (hlb : leCap4 (x9Lb n2) Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w5_5.ones ⟨1, by decide⟩).1) :
    reverseExprN2 (priceAt moving_w5_5 Xstar) n2 Xstar ≤ 212928527841625352 := by
  have hmax : maxN2 moving_w5_5 = 0 := by decide
  rw [hmax] at hn2
  match n2 with
  | 0 => exact reverse_check_cut_n2 (W := moving_w5_5) (n2 := 0) hdata_w5_5_n0 htight_w5_5_n0 rev_w5_5_n0_lo rev_w5_5_n0_hi hch hlb hle
  | _ + 1 => omega

theorem price_w5 : AdaptiveCover win5 274454637009550341 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (78, 24, 11, 24) at h₀
  change leCap4 (addCap4 s₁ m₁) (178, 57, 27, 57) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h_0 : s₁.1 ≤ 72
  · left
    refine ⟨(78, 24, 11, 24), (178, 57, 27, 57), (78, 24, 11, 24), (72, 57, 27, 57),
      310717345733532055, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w5_0_ok, fun hn2 hch hlb hle => rev_w5_0_ok hn2 hch hlb hle⟩
    · simp only [leCap4]; omega
    · simp only [leCap4]; omega
    · change leCap4 m₀ (78, 24, 11, 24)
      simp only [leCap4]; omega
    · change leCap4 m₁ (178, 57, 27, 57)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  · by_cases h_2 : s₁.2.2.2 ≤ 29
    · left
      refine ⟨(78, 24, 11, 24), (178, 57, 27, 57), (78, 24, 11, 24), (178, 29, 14, 29),
        310717345733532055, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w5_0_ok, fun hn2 hch hlb hle => rev_w5_0_ok hn2 hch hlb hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (78, 24, 11, 24)
        simp only [leCap4]; omega
      · change leCap4 m₁ (178, 57, 27, 57)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · by_cases h_4 : s₁.1 ≤ 88
      · left
        refine ⟨(78, 24, 11, 24), (105, 27, 13, 27), (78, 24, 11, 24), (88, 57, 27, 57),
          260942971249841102, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
          by decide +kernel, guards_w5_1_ok, fun hn2 hch hlb hle => rev_w5_1_ok hn2 hch hlb hle⟩
        · simp only [leCap4]; omega
        · simp only [leCap4]; omega
        · change leCap4 m₀ (78, 24, 11, 24)
          simp only [leCap4]; omega
        · change leCap4 m₁ (105, 27, 13, 27)
          simp only [leCap4]; omega
        · unfold Chamber4; decide
        · unfold Chamber4; decide
      · by_cases h_6 : s₁.2.2.2 ≤ 34
        · left
          refine ⟨(78, 24, 11, 24), (105, 27, 13, 27), (78, 24, 11, 24), (178, 34, 17, 34),
            260942971249841102, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
            by decide +kernel, guards_w5_1_ok, fun hn2 hch hlb hle => rev_w5_1_ok hn2 hch hlb hle⟩
          · simp only [leCap4]; omega
          · simp only [leCap4]; omega
          · change leCap4 m₀ (78, 24, 11, 24)
            simp only [leCap4]; omega
          · change leCap4 m₁ (105, 27, 13, 27)
            simp only [leCap4]; omega
          · unfold Chamber4; decide
          · unfold Chamber4; decide
        · by_cases h_8 : s₁.1 ≤ 133
          · by_cases h_9 : s₁.2.2.2 ≤ 46
            · by_cases h_10 : s₁.1 ≤ 111
              · left
                refine ⟨(78, 24, 11, 24), (105, 27, 13, 27), (78, 24, 11, 24), (111, 46, 23, 46),
                  260942971249841102, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                  by decide +kernel, guards_w5_1_ok, fun hn2 hch hlb hle => rev_w5_1_ok hn2 hch hlb hle⟩
                · simp only [leCap4]; omega
                · simp only [leCap4]; omega
                · change leCap4 m₀ (78, 24, 11, 24)
                  simp only [leCap4]; omega
                · change leCap4 m₁ (105, 27, 13, 27)
                  simp only [leCap4]; omega
                · unfold Chamber4; decide
                · unfold Chamber4; decide
              · by_cases h_12 : s₁.2.2.2 ≤ 40
                · left
                  refine ⟨(78, 24, 11, 24), (105, 27, 13, 27), (78, 24, 11, 24), (133, 40, 20, 40),
                    260942971249841102, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w5_1_ok, fun hn2 hch hlb hle => rev_w5_1_ok hn2 hch hlb hle⟩
                  · simp only [leCap4]; omega
                  · simp only [leCap4]; omega
                  · change leCap4 m₀ (78, 24, 11, 24)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (105, 27, 13, 27)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
                · right
                  refine ⟨(66, 16, 8, 16), (66, 16, 8, 16), (0, 0, 0, 0), (133, 46, 23, 46),
                    245722744940711204, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                    by decide +kernel, guards_w5_2_ok, fun hn2 hch hlb hle => rev_w5_2_ok hn2 hch hlb hle⟩
                  · exact Koala7014.Bezout4Cap.leCap4_refl _
                  · simp only [leCap4]; omega
                  · change leCap4 m₁ (66, 16, 8, 16)
                    simp only [leCap4]; omega
                  · change leCap4 m₁ (66, 16, 8, 16)
                    simp only [leCap4]; omega
                  · unfold Chamber4; decide
                  · unfold Chamber4; decide
            · right
              refine ⟨(89, 10, 5, 10), (89, 10, 5, 10), (0, 0, 0, 0), (133, 57, 27, 57),
                236938358813159489, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w5_3_ok, fun hn2 hch hlb hle => rev_w5_3_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (89, 10, 5, 10)
                simp only [leCap4]; omega
              · change leCap4 m₁ (89, 10, 5, 10)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
          · by_cases h_16 : s₁.2.2.2 ≤ 46
            · right
              refine ⟨(44, 22, 11, 22), (44, 22, 11, 22), (0, 0, 0, 0), (178, 46, 23, 46),
                243064442951324591, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w5_4_ok, fun hn2 hch hlb hle => rev_w5_4_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (44, 22, 11, 22)
                simp only [leCap4]; omega
              · change leCap4 m₁ (44, 22, 11, 22)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide
            · right
              refine ⟨(44, 10, 5, 10), (44, 10, 5, 10), (0, 0, 0, 0), (178, 57, 27, 57),
                212928527841625352, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
                by decide +kernel, guards_w5_5_ok, fun hn2 hch hlb hle => rev_w5_5_ok hn2 hch hlb hle⟩
              · exact Koala7014.Bezout4Cap.leCap4_refl _
              · simp only [leCap4]; omega
              · change leCap4 m₁ (44, 10, 5, 10)
                simp only [leCap4]; omega
              · change leCap4 m₁ (44, 10, 5, 10)
                simp only [leCap4]; omega
              · unfold Chamber4; decide
              · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts

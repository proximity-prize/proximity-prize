import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win12)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w12_0 := movingWindow win12 (53, 16, 7, 16) (139, 45, 21, 45)

private def data_w12_0 : FastRevData :=
  { B := 345791302273753577, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 60813, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 4, u9w := 9, u9a := 208, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 46548, b00 := 75360618278400, b01 := 0, b02 := 69475312850944, b03 := 327065083328256, b04 := 0, c10 := 684142997822367, c11 := 17265116003415, c12 := 520885198479336, c13 := 3058952687923996, c14 := 699786545, m00 := 0, m01 := 155541569681, m02 := 2230874208265, m03 := 12207665743420, m04 := 1685226, m10 := 155541569681, m11 := -58929137421263, m12 := 0, m13 := 58773595851583, m14 := 38, m20 := 2230874208265, m21 := 0, m22 := -144193397398268, m23 := 70981261595003, m24 := 1735262, m30 := 12207665743420, m31 := 58773595851583, m32 := 70981261595003, m33 := -70981261595002, m34 := 7551606, m40 := 1685226, m41 := 38, m42 := 1735262, m43 := 7551606, m44 := 0, e0 := 98515383006907, e1 := 0, e2 := 18235556285369, e3 := 391796041001037, e4 := 100001917, EB := 9932411496841160, p0 := ⟨0, 81, 32917141160171, 59, 145492175393615, 48, 18201568073008, 44, 469872394434452, 36, 25164362539699, 36, 0, 36, 0, 29⟩, p1 := ⟨1710960375689, 25, 1710952821593, 18, 56379107753561, 15, 0, 14, 0, 12, 0, 12, 0, 11, 0, 9⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 0, 7, 485956121518609, 5, 160130473969283, 5, 104090436392976, 5, 0, 4⟩, p3 := ⟨0, 25, 147041688914767, 18, 745517955525971, 15, 0, 14, 1643151827913101, 12, 209594188110024, 12, 0, 11, 0, 9⟩ }

private def tight_w12_0 : FastRevData :=
  { B := 345791302273753577, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 60813, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 4, u9w := 9, u9a := 208, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 46548, b00 := 75360618278400, b01 := 0, b02 := 69475312850944, b03 := 327065083328256, b04 := 0, c10 := 684142997822367, c11 := 17265116003415, c12 := 520885198479336, c13 := 3058952687923996, c14 := 699786545, m00 := 0, m01 := 155541569681, m02 := 2216204285129, m03 := 10959571694698, m04 := 1488967, m10 := 155541569681, m11 := -59694753997974, m12 := 0, m13 := 59539212428294, m14 := 38, m20 := 2216204285129, m21 := 0, m22 := -143213772531110, m23 := 70498784122991, m24 := 1720817, m30 := 10959571694698, m31 := 59539212428294, m32 := 70498784122991, m33 := -70498784122990, m34 := 7080306, m40 := 1488967, m41 := 38, m42 := 1720817, m43 := 7080306, m44 := 0, e0 := 98515383006907, e1 := 0, e2 := 18235556285369, e3 := 391796041001037, e4 := 100001917, EB := 9932411496841160, p0 := ⟨0, 81, 32917141160171, 59, 145492175393615, 48, 18201568073008, 44, 469872394434452, 36, 25164362539699, 36, 0, 36, 0, 29⟩, p1 := ⟨1710960375689, 25, 1710952821593, 18, 56379107753561, 15, 0, 14, 0, 12, 0, 12, 0, 11, 0, 9⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 0, 7, 485956121518609, 5, 160130473969283, 5, 104090436392976, 5, 0, 4⟩, p3 := ⟨0, 25, 147041688914767, 18, 745517955525971, 15, 0, 14, 1643151827913101, 12, 209594188110024, 12, 0, 11, 0, 9⟩ }

private theorem hdata_w12_0 : mkFastRevData { moving_w12_0 with tight := false } = data_w12_0 := by decide +kernel

private theorem htight_w12_0 : mkFastRevData { moving_w12_0 with tight := true } = tight_w12_0 := by decide +kernel

private theorem guards_w12_0_ok : reverseGuardsBool moving_w12_0 = true := by decide +kernel

private theorem rev_w12_0_lo :
    checkBoxFuel data_w12_0 287631277474437274 23 0 data_w12_0.u1d 0 data_w12_0.u1t 0 (cutLevel moving_w12_0 - 1) 0 data_w12_0.u1w = true := by
  decide +kernel

private theorem rev_w12_0_hi :
    checkBoxFuel tight_w12_0 287631277474437274 23 0 tight_w12_0.u1d 0 tight_w12_0.u1t (cutLevel moving_w12_0) tight_w12_0.u1u 0 tight_w12_0.u1w = true := by
  decide +kernel

private theorem rev_w12_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w12_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w12_0 Xstar) Xstar ≤ 287631277474437274 :=
  reverse_check_cut (W := moving_w12_0) hdata_w12_0 htight_w12_0 rev_w12_0_lo rev_w12_0_hi hch hle

private def moving_w12_1 := movingWindow win12 (37, 16, 7, 16) (139, 45, 21, 45)

private def data_w12_1 : FastRevData :=
  { B := 336104948471835715, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 60813, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 4, u9w := 9, u9a := 208, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 46548, b00 := 75360618278400, b01 := 0, b02 := 69475312850944, b03 := 327065083328256, b04 := 0, c10 := 682137976631890, c11 := 17265115258647, c12 := 502732698910770, c13 := 2916805624955470, c14 := 626263015, m00 := 0, m01 := 155541569681, m02 := 2224469300647, m03 := 12171371266922, m04 := 1679101, m10 := 155541569681, m11 := -53213033774714, m12 := 0, m13 := 53057492205034, m14 := 22, m20 := 2224469300647, m21 := 0, m22 := -132682196244556, m23 := 65228863471955, m24 := 1489753, m30 := 12171371266922, m31 := 53057492205034, m32 := 65228863471955, m33 := -65228863471954, m34 := 6244973, m40 := 1679101, m41 := 22, m42 := 1489753, m43 := 6244973, m44 := 0, e0 := 98186996306802, e1 := 0, e2 := 22735610011624, e3 := 376115755801785, e4 := 89641105, EB := 9725590897630918, p0 := ⟨0, 81, 32931078138227, 59, 145050562444368, 48, 18136295428837, 44, 468318195574722, 36, 25068523959337, 36, 0, 36, 0, 29⟩, p1 := ⟨1710959066553, 25, 1710954693129, 18, 50731129365220, 15, 0, 14, 0, 12, 0, 12, 0, 11, 0, 9⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 0, 7, 467722695882080, 5, 153970151265479, 5, 92984998887183, 5, 0, 4⟩, p3 := ⟨0, 25, 121329258457026, 18, 715160327820763, 15, 0, 14, 1579637973099675, 12, 208447913831457, 12, 0, 11, 0, 9⟩ }

private def tight_w12_1 : FastRevData :=
  { B := 336104948471835715, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 60813, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 4, u9w := 9, u9a := 208, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 46548, b00 := 75360618278400, b01 := 0, b02 := 69475312850944, b03 := 327065083328256, b04 := 0, c10 := 682137976631890, c11 := 17265115258647, c12 := 502732698910770, c13 := 2916805624955470, c14 := 626263015, m00 := 0, m01 := 155541569681, m02 := 2209876082992, m03 := 10927930684014, m04 := 1483575, m10 := 155541569681, m11 := -54002463141688, m12 := 0, m13 := 53846921572008, m14 := 22, m20 := 2209876082992, m21 := 0, m22 := -131759580595033, m23 := 64774852256021, m24 := 1477371, m30 := 10927930684014, m31 := 53846921572008, m32 := 64774852256021, m33 := -64774852256020, m34 := 5909884, m40 := 1483575, m41 := 22, m42 := 1477371, m43 := 5909884, m44 := 0, e0 := 98186996306802, e1 := 0, e2 := 22735610011624, e3 := 376115755801785, e4 := 89641105, EB := 9725590897630918, p0 := ⟨0, 81, 32931078138227, 59, 145050562444368, 48, 18136295428837, 44, 468318195574722, 36, 25068523959337, 36, 0, 36, 0, 29⟩, p1 := ⟨1710959066553, 25, 1710954693129, 18, 50731129365220, 15, 0, 14, 0, 12, 0, 12, 0, 11, 0, 9⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 0, 7, 467722695882080, 5, 153970151265479, 5, 92984998887183, 5, 0, 4⟩, p3 := ⟨0, 25, 121329258457026, 18, 715160327820763, 15, 0, 14, 1579637973099675, 12, 208447913831457, 12, 0, 11, 0, 9⟩ }

private theorem hdata_w12_1 : mkFastRevData { moving_w12_1 with tight := false } = data_w12_1 := by decide +kernel

private theorem htight_w12_1 : mkFastRevData { moving_w12_1 with tight := true } = tight_w12_1 := by decide +kernel

private theorem guards_w12_1_ok : reverseGuardsBool moving_w12_1 = true := by decide +kernel

private theorem rev_w12_1_lo :
    checkBoxFuel data_w12_1 286193394532776187 23 0 data_w12_1.u1d 0 data_w12_1.u1t 0 (cutLevel moving_w12_1 - 1) 0 data_w12_1.u1w = true := by
  decide +kernel

private theorem rev_w12_1_hi :
    checkBoxFuel tight_w12_1 286193394532776187 23 0 tight_w12_1.u1d 0 tight_w12_1.u1t (cutLevel moving_w12_1) tight_w12_1.u1u 0 tight_w12_1.u1w = true := by
  decide +kernel

private theorem rev_w12_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w12_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w12_1 Xstar) Xstar ≤ 286193394532776187 :=
  reverse_check_cut (W := moving_w12_1) hdata_w12_1 htight_w12_1 rev_w12_1_lo rev_w12_1_hi hch hle

private def moving_w12_2 := movingWindow (reuseWindow win12) (55, 13, 6, 13) (55, 13, 6, 13)

private def data_w12_2 : FastRevData :=
  { B := 318205537498401314, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 60813, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 4, u9w := 9, u9a := 208, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 46548, b00 := 75360618278400, b01 := 0, b02 := 69475312850944, b03 := 327065083328256, b04 := 0, c10 := 659296059576959, c11 := 33820705228335, c12 := 483802254351881, c13 := 3085844024080386, c14 := 141962486, m00 := 0, m01 := 304691020061, m02 := 1890297198897, m03 := 11732855828789, m04 := 301571, m10 := 304691020061, m11 := -62880943426079, m12 := 0, m13 := 62576252406019, m14 := 43, m20 := 1890297198897, m21 := 0, m22 := -150508513668510, m23 := 74309108234808, m24 := 298965, m30 := 11732855828789, m31 := 62576252406019, m32 := 74309108234808, m33 := -74309108234807, m34 := 1684916, m40 := 301571, m41 := 43, m42 := 298965, m43 := 1684916, m44 := 0, e0 := 92965423262826, e1 := 0, e2 := 1114112806926, e3 := 381150109918227, e4 := 20496533, EB := 9740654051874502, p0 := ⟨0, 81, 28226763868017, 59, 140276056186084, 48, 18000858725175, 44, 458909603826584, 36, 24733312262149, 36, 0, 36, 0, 29⟩, p1 := ⟨3351604738974, 25, 3351596190918, 18, 63008412284083, 15, 0, 14, 0, 12, 0, 12, 0, 11, 0, 9⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 0, 7, 462589857840592, 5, 159826472722929, 5, 116999709191245, 5, 0, 4⟩, p3 := ⟨0, 25, 154208816427168, 18, 752920986519672, 15, 0, 14, 1659971587368714, 12, 205133114302433, 12, 0, 11, 0, 9⟩ }

private def tight_w12_2 : FastRevData :=
  { B := 318205537498401314, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 60813, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 4, u9w := 9, u9a := 208, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 46548, b00 := 75360618278400, b01 := 0, b02 := 69475312850944, b03 := 327065083328256, b04 := 0, c10 := 659296059576959, c11 := 33820705228335, c12 := 483802254351881, c13 := 3085844024080386, c14 := 141962486, m00 := 0, m01 := 304691020061, m02 := 1877274317093, m03 := 10488007250399, m04 := 265643, m10 := 304691020061, m11 := -63637433936807, m12 := 0, m13 := 63332742916747, m14 := 43, m20 := 1877274317093, m21 := 0, m22 := -149518774651382, m23 := 73820750167146, m24 := 296476, m30 := 10488007250399, m31 := 63332742916747, m32 := 73820750167146, m33 := -73820750167145, m34 := 1562924, m40 := 265643, m41 := 43, m42 := 296476, m43 := 1562924, m44 := 0, e0 := 92965423262826, e1 := 0, e2 := 1114112806926, e3 := 381150109918227, e4 := 20496533, EB := 9740654051874502, p0 := ⟨0, 81, 28226763868017, 59, 140276056186084, 48, 18000858725175, 44, 458909603826584, 36, 24733312262149, 36, 0, 36, 0, 29⟩, p1 := ⟨3351604738974, 25, 3351596190918, 18, 63008412284083, 15, 0, 14, 0, 12, 0, 12, 0, 11, 0, 9⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 0, 7, 462589857840592, 5, 159826472722929, 5, 116999709191245, 5, 0, 4⟩, p3 := ⟨0, 25, 154208816427168, 18, 752920986519672, 15, 0, 14, 1659971587368714, 12, 205133114302433, 12, 0, 11, 0, 9⟩ }

private theorem hdata_w12_2 : mkFastRevData { moving_w12_2 with tight := false } = data_w12_2 := by decide +kernel

private theorem htight_w12_2 : mkFastRevData { moving_w12_2 with tight := true } = tight_w12_2 := by decide +kernel

private theorem guards_w12_2_ok : reverseGuardsBool moving_w12_2 = true := by decide +kernel

private theorem rev_w12_2_lo :
    checkBoxFuel data_w12_2 260709439764553053 23 0 data_w12_2.u1d 0 data_w12_2.u1t 0 (cutLevel moving_w12_2 - 1) 0 data_w12_2.u1w = true := by
  decide +kernel

private theorem rev_w12_2_hi :
    checkBoxFuel tight_w12_2 260709439764553053 23 0 tight_w12_2.u1d 0 tight_w12_2.u1t (cutLevel moving_w12_2) tight_w12_2.u1u 0 tight_w12_2.u1w = true := by
  decide +kernel

private theorem rev_w12_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w12_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w12_2 Xstar) Xstar ≤ 260709439764553053 :=
  reverse_check_cut (W := moving_w12_2) hdata_w12_2 htight_w12_2 rev_w12_2_lo rev_w12_2_hi hch hle

private def moving_w12_3 := movingWindow (reuseWindow win12) (44, 10, 5, 10) (44, 10, 5, 10)

private def data_w12_3 : FastRevData :=
  { B := 297055299417227662, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 60813, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 4, u9w := 9, u9a := 208, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 46548, b00 := 75360618278400, b01 := 0, b02 := 69475312850944, b03 := 327065083328256, b04 := 0, c10 := 617961182707055, c11 := 33820704855951, c12 := 396212331484664, c13 := 2904962867290188, c14 := 107884515, m00 := 0, m01 := 304691020061, m02 := 1362945162707, m03 := 11170602810276, m04 := 225863, m10 := 304691020061, m11 := -58507565643416, m12 := 0, m13 := 58202874623356, m14 := 35, m20 := 1362945162707, m21 := 0, m22 := -140109900029968, m23 := 69373477433632, m24 := 117443, m30 := 11170602810276, m31 := 58202874623356, m32 := 69373477433632, m33 := -69373477433631, m34 := 1342635, m40 := 225863, m41 := 35, m42 := 117443, m43 := 1342635, m44 := 0, e0 := 88702884799343, e1 := 0, e2 := 0, e3 := 364497709069518, e4 := 15764589, EB := 9330612125527305, p0 := ⟨0, 81, 20308309555394, 59, 131892238008137, 48, 17426317894581, 44, 440461294695172, 36, 24026460682213, 36, 0, 36, 0, 29⟩, p1 := ⟨3351604084406, 25, 3351597126686, 18, 58683593385279, 15, 0, 14, 0, 12, 0, 12, 0, 11, 0, 9⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 0, 7, 395967617368226, 5, 149121366535319, 5, 116825177530657, 5, 0, 4⟩, p3 := ⟨0, 25, 121015875664790, 18, 716582036728489, 15, 0, 14, 1587358776980186, 12, 199255045479132, 12, 0, 11, 0, 9⟩ }

private def tight_w12_3 : FastRevData :=
  { B := 297055299417227662, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 60813, u1d := 81, u1t := 25, u1u := 12, u1w := 25, u9d := 29, u9t := 9, u9u := 4, u9w := 9, u9a := 208, q1d := 162, q1t := 51, q1u := 24, q1w := 51, A1 := 46548, b00 := 75360618278400, b01 := 0, b02 := 69475312850944, b03 := 327065083328256, b04 := 0, c10 := 617961182707055, c11 := 33820704855951, c12 := 396212331484664, c13 := 2904962867290188, c14 := 107884515, m00 := 0, m01 := 304691020061, m02 := 1351639630826, m03 := 9932917669162, m04 := 198392, m10 := 304691020061, m11 := -59275263673498, m12 := 0, m13 := 58970572653438, m14 := 35, m20 := 1351639630826, m21 := 0, m22 := -139158620276022, m23 := 68903490322599, m24 := 116469, m30 := 9932917669162, m31 := 58970572653438, m32 := 68903490322599, m33 := -68903490322598, m34 := 1244466, m40 := 198392, m41 := 35, m42 := 116469, m43 := 1244466, m44 := 0, e0 := 88702884799343, e1 := 0, e2 := 0, e3 := 364497709069518, e4 := 15764589, EB := 9330612125527305, p0 := ⟨0, 81, 20308309555394, 59, 131892238008137, 48, 17426317894581, 44, 440461294695172, 36, 24026460682213, 36, 0, 36, 0, 29⟩, p1 := ⟨3351604084406, 25, 3351597126686, 18, 58683593385279, 15, 0, 14, 0, 12, 0, 12, 0, 11, 0, 9⟩, p2 := ⟨0, 12, 0, 9, 0, 7, 0, 7, 395967617368226, 5, 149121366535319, 5, 116825177530657, 5, 0, 4⟩, p3 := ⟨0, 25, 121015875664790, 18, 716582036728489, 15, 0, 14, 1587358776980186, 12, 199255045479132, 12, 0, 11, 0, 9⟩ }

private theorem hdata_w12_3 : mkFastRevData { moving_w12_3 with tight := false } = data_w12_3 := by decide +kernel

private theorem htight_w12_3 : mkFastRevData { moving_w12_3 with tight := true } = tight_w12_3 := by decide +kernel

private theorem guards_w12_3_ok : reverseGuardsBool moving_w12_3 = true := by decide +kernel

private theorem rev_w12_3_lo :
    checkBoxFuel data_w12_3 250028033609414796 23 0 data_w12_3.u1d 0 data_w12_3.u1t 0 (cutLevel moving_w12_3 - 1) 0 data_w12_3.u1w = true := by
  decide +kernel

private theorem rev_w12_3_hi :
    checkBoxFuel tight_w12_3 250028033609414796 23 0 tight_w12_3.u1d 0 tight_w12_3.u1t (cutLevel moving_w12_3) tight_w12_3.u1u 0 tight_w12_3.u1w = true := by
  decide +kernel

private theorem rev_w12_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w12_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w12_3 Xstar) Xstar ≤ 250028033609414796 :=
  reverse_check_cut (W := moving_w12_3) hdata_w12_3 htight_w12_3 rev_w12_3_lo rev_w12_3_hi hch hle

theorem price_w12 : AdaptiveCover win12 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (53, 16, 7, 16) at h₀
  change leCap4 (addCap4 s₁ m₁) (139, 45, 21, 45) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 83
  · by_cases hc : s₀.1 ≤ 15
    · left
      refine ⟨(53, 16, 7, 16), (139, 45, 21, 45), (16, 16, 7, 16), (83, 45, 21, 45),
        287631277474437274, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w12_0_ok, fun hch hle => rev_w12_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (53, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(37, 16, 7, 16), (139, 45, 21, 45), (53, 16, 7, 16), (83, 45, 21, 45),
        286193394532776187, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w12_1_ok, fun hch hle => rev_w12_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (37, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 31
  · by_cases hc : s₀.1 ≤ 15
    · left
      refine ⟨(53, 16, 7, 16), (139, 45, 21, 45), (16, 16, 7, 16), (139, 31, 15, 31),
        287631277474437274, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w12_0_ok, fun hch hle => rev_w12_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (53, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(37, 16, 7, 16), (139, 45, 21, 45), (53, 16, 7, 16), (139, 31, 15, 31),
        286193394532776187, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w12_1_ok, fun hch hle => rev_w12_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (37, 16, 7, 16)
        simp only [leCap4]; omega
      · change leCap4 m₁ (139, 45, 21, 45)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 94
  · right
    refine ⟨(55, 13, 6, 13), (55, 13, 6, 13), (0, 0, 0, 0), (94, 45, 21, 45),
      260709439764553053, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w12_2_ok, fun hch hle => rev_w12_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (55, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (55, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 34
  · right
    refine ⟨(55, 13, 6, 13), (55, 13, 6, 13), (0, 0, 0, 0), (139, 34, 17, 34),
      260709439764553053, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w12_2_ok, fun hch hle => rev_w12_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (55, 13, 6, 13)
      simp only [leCap4]; omega
    · change leCap4 m₁ (55, 13, 6, 13)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(44, 10, 5, 10), (44, 10, 5, 10), (0, 0, 0, 0), (139, 45, 21, 45),
    250028033609414796, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w12_3_ok, fun hch hle => rev_w12_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (44, 10, 5, 10)
    simp only [leCap4]; omega
  · change leCap4 m₁ (44, 10, 5, 10)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts

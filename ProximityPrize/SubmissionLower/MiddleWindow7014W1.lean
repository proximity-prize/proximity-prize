import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win1)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w1_0 := movingWindow win1 (103, 33, 15, 33) (173, 56, 26, 56)

private def data_w1_0 : FastRevData :=
  { B := 394601497842750993, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 21685, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 38, q1d := 151, q1t := 48, q1u := 22, q1w := 48, A1 := 11175, b00 := 73371082730400, b01 := 0, b02 := 67641150555264, b03 := 318430499049936, b04 := 0, c10 := 701188387377810, c11 := 20848963250012, c12 := 635755593184995, c13 := 3021823297394435, c14 := 878937446, m00 := 0, m01 := 202417111229, m02 := 2588239290251, m03 := 13218859774734, m04 := 2311631, m10 := 202417111229, m11 := -62445754982913, m12 := 0, m13 := 62243337871685, m14 := 71, m20 := 2588239290251, m21 := 0, m22 := -153512634583087, m23 := 75462197646419, m24 := 2141760, m30 := 13218859774734, m31 := 62243337871685, m32 := 75462197646419, m33 := -75462197646418, m34 := 10057484, m40 := 2311631, m41 := 71, m42 := 2141760, m43 := 10057484, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8643597876479330, p0 := ⟨113802382673809, 75, 218220377151986, 59, 152604396551082, 54, 16376084592981, 47, 21167680384403, 40, 22871451520324, 38, 0, 32, 0, 21⟩, p1 := ⟨3238673396619, 24, 146100259596461, 19, 0, 17, 0, 16, 20176898543251, 13, 0, 11, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 921933985257442, 9, 370761176223217, 7, 0, 6, 0, 5, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨521107569481946, 24, 323090327603784, 19, 592880634116445, 18, 103158793204515, 16, 294463313377491, 13, 178742081973329, 12, 0, 10, 0, 6⟩ }

private def tight_w1_0 : FastRevData :=
  { B := 394601497842750993, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 21685, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 38, q1d := 151, q1t := 48, q1u := 22, q1w := 48, A1 := 11175, b00 := 73371082730400, b01 := 0, b02 := 67641150555264, b03 := 318430499049936, b04 := 0, c10 := 701188387377810, c11 := 20848963250012, c12 := 635755593184995, c13 := 3021823297394435, c14 := 878937446, m00 := 0, m01 := 202417111229, m02 := 2583973612713, m03 := 12919868592249, m04 := 2230858, m10 := 202417111229, m11 := -62617939205871, m12 := 0, m13 := 62415522094643, m14 := 71, m20 := 2583973612713, m21 := 0, m22 := -153254754986493, m23 := 75335390686891, m24 := 2135778, m30 := 12919868592249, m31 := 62415522094643, m32 := 75335390686891, m33 := -75335390686890, m34 := 9872308, m40 := 2230858, m41 := 71, m42 := 2135778, m43 := 9872308, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8643597876479330, p0 := ⟨113802382673809, 75, 218220377151986, 59, 152604396551082, 54, 16376084592981, 47, 21167680384403, 40, 22871451520324, 38, 0, 32, 0, 21⟩, p1 := ⟨3238673396619, 24, 146100259596461, 19, 0, 17, 0, 16, 20176898543251, 13, 0, 11, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 921933985257442, 9, 370761176223217, 7, 0, 6, 0, 5, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨521107569481946, 24, 323090327603784, 19, 592880634116445, 18, 103158793204515, 16, 294463313377491, 13, 178742081973329, 12, 0, 10, 0, 6⟩ }

private theorem hdata_w1_0 : mkFastRevData { moving_w1_0 with tight := false } = data_w1_0 := by decide +kernel

private theorem htight_w1_0 : mkFastRevData { moving_w1_0 with tight := true } = tight_w1_0 := by decide +kernel

private theorem guards_w1_0_ok : reverseGuardsBool moving_w1_0 = true := by decide +kernel

private theorem rev_w1_0_lo :
    checkBoxFuel data_w1_0 312873637810192419 23 0 data_w1_0.u1d 0 data_w1_0.u1t 0 (cutLevel moving_w1_0 - 1) 0 data_w1_0.u1w = true := by
  decide +kernel

private theorem rev_w1_0_hi :
    checkBoxFuel tight_w1_0 312873637810192419 23 0 tight_w1_0.u1d 0 tight_w1_0.u1t (cutLevel moving_w1_0) tight_w1_0.u1u 0 tight_w1_0.u1w = true := by
  decide +kernel

private theorem rev_w1_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w1_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w1_0 Xstar) Xstar ≤ 312873637810192419 :=
  reverse_check_cut (W := moving_w1_0) hdata_w1_0 htight_w1_0 rev_w1_0_lo rev_w1_0_hi hch hle

private def moving_w1_1 := movingWindow win1 (51, 33, 15, 33) (173, 56, 26, 56)

private def data_w1_1 : FastRevData :=
  { B := 349658192488291429, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 21685, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 38, q1d := 151, q1t := 48, q1u := 22, q1w := 48, A1 := 11175, b00 := 73371082730400, b01 := 0, b02 := 67641150555264, b03 := 318430499049936, b04 := 0, c10 := 696515454405228, c11 := 20848962668912, c12 := 533497367239592, c13 := 2462439168772436, c14 := 690750856, m00 := 0, m01 := 202417111229, m02 := 2570979702676, m03 := 13129423730025, m04 := 2285510, m10 := 202417111229, m11 := -37529154533125, m12 := 0, m13 := 37326737421897, m14 := 19, m20 := 2570979702676, m21 := 0, m22 := -103483302006516, m23 := 50456161151921, m24 := 1462281, m30 := 13129423730025, m31 := 37326737421897, m32 := 50456161151921, m33 := -50456161151920, m34 := 6530581, m40 := 2285510, m41 := 19, m42 := 1462281, m43 := 6530581, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7916749043117987, p0 := ⟨113343481639022, 75, 216609330605517, 59, 151374201498600, 54, 16276548720168, 47, 21036249873049, 40, 22705832243572, 38, 0, 32, 0, 21⟩, p1 := ⟨3238673677159, 24, 96181003687343, 19, 0, 17, 0, 16, 19893539152576, 13, 0, 11, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 695484531013102, 9, 317636456299014, 7, 0, 6, 22268613438956, 5, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨350567531814222, 24, 343220856119874, 19, 464205181746284, 18, 78361818655303, 16, 316027688123052, 13, 104192344683251, 12, 0, 10, 0, 6⟩ }

private def tight_w1_1 : FastRevData :=
  { B := 349658192488291429, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 21685, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 38, q1d := 151, q1t := 48, q1u := 22, q1w := 48, A1 := 11175, b00 := 73371082730400, b01 := 0, b02 := 67641150555264, b03 := 318430499049936, b04 := 0, c10 := 696515454405228, c11 := 20848962668912, c12 := 533497367239592, c13 := 2462439168772436, c14 := 690750856, m00 := 0, m01 := 202417111229, m02 := 2566796057398, m03 := 12833980815673, m04 := 2205700, m10 := 202417111229, m11 := -37720006315544, m12 := 0, m13 := 37517589204316, m14 := 19, m20 := 2566796057398, m21 := 0, m22 := -103269936097373, m23 := 50351570019988, m24 := 1458230, m30 := 12833980815673, m31 := 37517589204316, m32 := 50351570019988, m33 := -50351570019987, m34 := 6445937, m40 := 2205700, m41 := 19, m42 := 1458230, m43 := 6445937, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 7916749043117987, p0 := ⟨113343481639022, 75, 216609330605517, 59, 151374201498600, 54, 16276548720168, 47, 21036249873049, 40, 22705832243572, 38, 0, 32, 0, 21⟩, p1 := ⟨3238673677159, 24, 96181003687343, 19, 0, 17, 0, 16, 19893539152576, 13, 0, 11, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 695484531013102, 9, 317636456299014, 7, 0, 6, 22268613438956, 5, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨350567531814222, 24, 343220856119874, 19, 464205181746284, 18, 78361818655303, 16, 316027688123052, 13, 104192344683251, 12, 0, 10, 0, 6⟩ }

private theorem hdata_w1_1 : mkFastRevData { moving_w1_1 with tight := false } = data_w1_1 := by decide +kernel

private theorem htight_w1_1 : mkFastRevData { moving_w1_1 with tight := true } = tight_w1_1 := by decide +kernel

private theorem guards_w1_1_ok : reverseGuardsBool moving_w1_1 = true := by decide +kernel

private theorem rev_w1_1_lo :
    checkBoxFuel data_w1_1 301100714101461299 23 0 data_w1_1.u1d 0 data_w1_1.u1t 0 (cutLevel moving_w1_1 - 1) 0 data_w1_1.u1w = true := by
  decide +kernel

private theorem rev_w1_1_hi :
    checkBoxFuel tight_w1_1 301100714101461299 23 0 tight_w1_1.u1d 0 tight_w1_1.u1t (cutLevel moving_w1_1) tight_w1_1.u1u 0 tight_w1_1.u1w = true := by
  decide +kernel

private theorem rev_w1_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w1_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w1_1 Xstar) Xstar ≤ 301100714101461299 :=
  reverse_check_cut (W := moving_w1_1) hdata_w1_1 htight_w1_1 rev_w1_1_lo rev_w1_1_hi hch hle

private def moving_w1_2 := movingWindow (reuseWindow win1) (108, 25, 12, 25) (108, 25, 12, 25)

private def data_w1_2 : FastRevData :=
  { B := 336665394630490387, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 21685, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 38, q1d := 151, q1t := 48, q1u := 22, q1w := 48, A1 := 11175, b00 := 73371082730400, b01 := 0, b02 := 67641150555264, b03 := 318430499049936, b04 := 0, c10 := 627833284337031, c11 := 35114042970917, c12 := 539033131248263, c13 := 3049336403704175, c14 := 202634468, m00 := 0, m01 := 340913029439, m02 := 1622095514873, m03 := 11995381735992, m04 := 450494, m10 := 340913029439, m11 := -70790197089629, m12 := 0, m13 := 70449284060191, m14 := 84, m20 := 1622095514873, m21 := 0, m22 := -166511427107237, m23 := 82444665796183, m24 := 371065, m30 := 11995381735992, m31 := 70449284060191, m32 := 82444665796183, m33 := -82444665796182, m34 := 2634218, m40 := 450494, m41 := 84, m42 := 371065, m43 := 2634218, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8140163399949592, p0 := ⟨95825254698024, 75, 201427147397031, 59, 140838760193870, 54, 13302702987683, 47, 18738527533542, 40, 20039072405609, 38, 0, 32, 0, 21⟩, p1 := ⟨5454608017844, 24, 166311602466907, 19, 0, 17, 0, 16, 25285718430978, 13, 0, 11, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 927699517024346, 9, 367364875149110, 7, 0, 6, 0, 5, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨551472139496946, 24, 281741859783854, 19, 615025415093827, 18, 107734498312384, 16, 256629218043916, 13, 206983729900935, 12, 0, 10, 0, 6⟩ }

private def tight_w1_2 : FastRevData :=
  { B := 336665394630490387, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 21685, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 38, q1d := 151, q1t := 48, q1u := 22, q1w := 48, A1 := 11175, b00 := 73371082730400, b01 := 0, b02 := 67641150555264, b03 := 318430499049936, b04 := 0, c10 := 627833284337031, c11 := 35114042970917, c12 := 539033131248263, c13 := 3049336403704175, c14 := 202634468, m00 := 0, m01 := 340913029439, m02 := 1618632263407, m03 := 11698714425002, m04 := 433836, m10 := 340913029439, m11 := -70957184873499, m12 := 0, m13 := 70616271844061, m14 := 84, m20 := 1618632263407, m21 := 0, m22 := -166248604801531, m23 := 82314986269063, m24 := 370033, m30 := 11698714425002, m31 := 70616271844061, m32 := 82314986269063, m33 := -82314986269062, m34 := 2575745, m40 := 433836, m41 := 84, m42 := 370033, m43 := 2575745, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 8140163399949592, p0 := ⟨95825254698024, 75, 201427147397031, 59, 140838760193870, 54, 13302702987683, 47, 18738527533542, 40, 20039072405609, 38, 0, 32, 0, 21⟩, p1 := ⟨5454608017844, 24, 166311602466907, 19, 0, 17, 0, 16, 25285718430978, 13, 0, 11, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 927699517024346, 9, 367364875149110, 7, 0, 6, 0, 5, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨551472139496946, 24, 281741859783854, 19, 615025415093827, 18, 107734498312384, 16, 256629218043916, 13, 206983729900935, 12, 0, 10, 0, 6⟩ }

private theorem hdata_w1_2 : mkFastRevData { moving_w1_2 with tight := false } = data_w1_2 := by decide +kernel

private theorem htight_w1_2 : mkFastRevData { moving_w1_2 with tight := true } = tight_w1_2 := by decide +kernel

private theorem guards_w1_2_ok : reverseGuardsBool moving_w1_2 = true := by decide +kernel

private theorem rev_w1_2_lo :
    checkBoxFuel data_w1_2 257620172775034268 23 0 data_w1_2.u1d 0 data_w1_2.u1t 0 (cutLevel moving_w1_2 - 1) 0 data_w1_2.u1w = true := by
  decide +kernel

private theorem rev_w1_2_hi :
    checkBoxFuel tight_w1_2 257620172775034268 23 0 tight_w1_2.u1d 0 tight_w1_2.u1t (cutLevel moving_w1_2) tight_w1_2.u1u 0 tight_w1_2.u1w = true := by
  decide +kernel

private theorem rev_w1_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w1_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w1_2 Xstar) Xstar ≤ 257620172775034268 :=
  reverse_check_cut (W := moving_w1_2) hdata_w1_2 htight_w1_2 rev_w1_2_lo rev_w1_2_hi hch hle

private def moving_w1_3 := movingWindow (reuseWindow win1) (55, 12, 6, 12) (55, 12, 6, 12)

private def data_w1_3 : FastRevData :=
  { B := 235747297387191609, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 21685, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 38, q1d := 151, q1t := 48, q1u := 22, q1w := 48, A1 := 11175, b00 := 73371082730400, b01 := 0, b02 := 67641150555264, b03 := 318430499049936, b04 := 0, c10 := 461537621921122, c11 := 35114042523917, c12 := 371935417355506, c13 := 2179381129255592, c14 := 86611021, m00 := 0, m01 := 340913029439, m02 := 1085667315077, m03 := 8776812537211, m04 := 189154, m10 := 340913029439, m11 := -49534851969245, m12 := 0, m13 := 49193938939807, m14 := 44, m20 := 1085667315077, m21 := 0, m22 := -117027170269109, m23 := 57970751477017, m24 := 118820, m30 := 8776812537211, m31 := 49193938939807, m32 := 57970751477017, m33 := -57970751477016, m34 := 1154849, m40 := 189154, m41 := 44, m42 := 118820, m43 := 1154849, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6454818604972588, p0 := ⟨58522749222134, 75, 154867137162526, 59, 112208699201867, 54, 9179337387172, 47, 12164599098919, 40, 15774639672950, 38, 0, 32, 0, 21⟩, p1 := ⟨5454608233644, 24, 123576434108886, 19, 0, 17, 0, 16, 24933047228266, 13, 0, 11, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 674831197175461, 9, 305005347576562, 7, 0, 6, 0, 5, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨337463849863314, 24, 212922145180774, 19, 456251152608964, 18, 77409991583057, 16, 198733483783748, 13, 152761479549311, 12, 0, 10, 0, 6⟩ }

private def tight_w1_3 : FastRevData :=
  { B := 235747297387191609, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 21685, u1d := 75, u1t := 24, u1u := 11, u1w := 24, u9d := 21, u9t := 6, u9u := 2, u9w := 6, u9a := 38, q1d := 151, q1t := 48, q1u := 22, q1w := 48, A1 := 11175, b00 := 73371082730400, b01 := 0, b02 := 67641150555264, b03 := 318430499049936, b04 := 0, c10 := 461537621921122, c11 := 35114042523917, c12 := 371935417355506, c13 := 2179381129255592, c14 := 86611021, m00 := 0, m01 := 340913029439, m02 := 1082684325011, m03 := 8488244044249, m04 := 181380, m10 := 340913029439, m11 := -49714914198572, m12 := 0, m13 := 49374001169134, m14 := 44, m20 := 1082684325011, m21 := 0, m22 := -116807174751774, m23 := 57862245213383, m24 := 118493, m30 := 8488244044249, m31 := 49374001169134, m32 := 57862245213383, m33 := -57862245213382, m34 := 1125680, m40 := 181380, m41 := 44, m42 := 118493, m43 := 1125680, m44 := 0, e0 := 0, e1 := 0, e2 := 0, e3 := 0, e4 := 0, EB := 6454818604972588, p0 := ⟨58522749222134, 75, 154867137162526, 59, 112208699201867, 54, 9179337387172, 47, 12164599098919, 40, 15774639672950, 38, 0, 32, 0, 21⟩, p1 := ⟨5454608233644, 24, 123576434108886, 19, 0, 17, 0, 16, 24933047228266, 13, 0, 11, 0, 10, 0, 6⟩, p2 := ⟨0, 11, 674831197175461, 9, 305005347576562, 7, 0, 6, 0, 5, 0, 5, 0, 4, 0, 2⟩, p3 := ⟨337463849863314, 24, 212922145180774, 19, 456251152608964, 18, 77409991583057, 16, 198733483783748, 13, 152761479549311, 12, 0, 10, 0, 6⟩ }

private theorem hdata_w1_3 : mkFastRevData { moving_w1_3 with tight := false } = data_w1_3 := by decide +kernel

private theorem htight_w1_3 : mkFastRevData { moving_w1_3 with tight := true } = tight_w1_3 := by decide +kernel

private theorem guards_w1_3_ok : reverseGuardsBool moving_w1_3 = true := by decide +kernel

private theorem rev_w1_3_lo :
    checkBoxFuel data_w1_3 228533769117462378 23 0 data_w1_3.u1d 0 data_w1_3.u1t 0 (cutLevel moving_w1_3 - 1) 0 data_w1_3.u1w = true := by
  decide +kernel

private theorem rev_w1_3_hi :
    checkBoxFuel tight_w1_3 228533769117462378 23 0 tight_w1_3.u1d 0 tight_w1_3.u1t (cutLevel moving_w1_3) tight_w1_3.u1u 0 tight_w1_3.u1w = true := by
  decide +kernel

private theorem rev_w1_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w1_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w1_3 Xstar) Xstar ≤ 228533769117462378 :=
  reverse_check_cut (W := moving_w1_3) hdata_w1_3 htight_w1_3 rev_w1_3_lo rev_w1_3_hi hch hle

theorem price_w1 : AdaptiveCover win1 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (103, 33, 15, 33) at h₀
  change leCap4 (addCap4 s₁ m₁) (173, 56, 26, 56) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 64
  · by_cases hc : s₀.1 ≤ 51
    · left
      refine ⟨(103, 33, 15, 33), (173, 56, 26, 56), (51, 33, 15, 33), (64, 56, 26, 56),
        312873637810192419, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w1_0_ok, fun hch hle => rev_w1_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (103, 33, 15, 33)
        simp only [leCap4]; omega
      · change leCap4 m₁ (173, 56, 26, 56)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(51, 33, 15, 33), (173, 56, 26, 56), (103, 33, 15, 33), (64, 56, 26, 56),
        301100714101461299, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w1_1_ok, fun hch hle => rev_w1_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (51, 33, 15, 33)
        simp only [leCap4]; omega
      · change leCap4 m₁ (173, 56, 26, 56)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 30
  · by_cases hc : s₀.1 ≤ 51
    · left
      refine ⟨(103, 33, 15, 33), (173, 56, 26, 56), (51, 33, 15, 33), (173, 30, 15, 30),
        312873637810192419, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w1_0_ok, fun hch hle => rev_w1_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (103, 33, 15, 33)
        simp only [leCap4]; omega
      · change leCap4 m₁ (173, 56, 26, 56)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(51, 33, 15, 33), (173, 56, 26, 56), (103, 33, 15, 33), (173, 30, 15, 30),
        301100714101461299, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w1_1_ok, fun hch hle => rev_w1_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (51, 33, 15, 33)
        simp only [leCap4]; omega
      · change leCap4 m₁ (173, 56, 26, 56)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 117
  · right
    refine ⟨(108, 25, 12, 25), (108, 25, 12, 25), (0, 0, 0, 0), (117, 56, 26, 56),
      257620172775034268, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w1_2_ok, fun hch hle => rev_w1_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (108, 25, 12, 25)
      simp only [leCap4]; omega
    · change leCap4 m₁ (108, 25, 12, 25)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 43
  · right
    refine ⟨(108, 25, 12, 25), (108, 25, 12, 25), (0, 0, 0, 0), (173, 43, 21, 43),
      257620172775034268, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w1_2_ok, fun hch hle => rev_w1_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (108, 25, 12, 25)
      simp only [leCap4]; omega
    · change leCap4 m₁ (108, 25, 12, 25)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(55, 12, 6, 12), (55, 12, 6, 12), (0, 0, 0, 0), (173, 56, 26, 56),
    228533769117462378, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w1_3_ok, fun hch hle => rev_w1_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (55, 12, 6, 12)
    simp only [leCap4]; omega
  · change leCap4 m₁ (55, 12, 6, 12)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts

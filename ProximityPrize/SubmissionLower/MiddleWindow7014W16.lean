import ProximityPrize.SubmissionLower.AdaptiveMiddle

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 64000000
set_option maxRecDepth 24000

namespace Koala7014.MiddleWindowCerts

open Koala7000.MiddleBanks (win16)
open Koala7014.Bezout4Cap (Cap4 Chamber4 leCap4 addCap4 cap4OfRow)
open Koala7014.ReverseCheck

/- Adapted from RKursatV 6235e6d6-824c-4261-ba34-5b5b8fb9b73b and
jonashertner 22378562-11d8-401a-b77d-04949e35212d. The 70.19 cover separately
budgets static content and the remaining moving degrees. -/

private def moving_w16_0 := movingWindow win16 (52, 15, 7, 15) (140, 44, 21, 44)

private def data_w16_0 : FastRevData :=
  { B := 340696497642636385, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 66279, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 336, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 88099, b00 := 75619634756400, b01 := 0, b02 := 69714101375424, b03 := 328189214842776, b04 := 0, c10 := 690435269710394, c11 := 16875198304932, c12 := 562371534861610, c13 := 3040236925940900, c14 := 677750111, m00 := 0, m01 := 153410863247, m02 := 2022544367170, m03 := 12188009864479, m04 := 1592834, m10 := 153410863247, m11 := -58752735572431, m12 := 0, m13 := 58599324709185, m14 := 38, m20 := 2022544367170, m21 := 0, m22 := -143597213514495, m23 := 70787334573664, m24 := 1260785, m30 := 12188009864479, m31 := 58599324709185, m32 := 70787334573664, m33 := -70787334573663, m34 := 7489428, m40 := 1592834, m41 := 38, m42 := 1260785, m43 := 7489428, m44 := 0, e0 := 191702652762146, e1 := 2147827966176, e2 := 83370113134268, e3 := 698333756984123, e4 := 196133152, EB := 10784124197645391, p0 := ⟨0, 81, 33217333782852, 59, 87719404787291, 49, 145797969831716, 43, 234214504248717, 41, 89876925106948, 38, 13364738075315, 35, 0, 30⟩, p1 := ⟨1687517837815, 26, 1994342131779, 19, 1994338983897, 15, 3375038771034, 13, 1534108643110, 12, 1534108613166, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 204249877592674, 9, 0, 7, 0, 6, 0, 6, 304615501256771, 6, 0, 5, 210771107384649, 4⟩, p3 := ⟨0, 26, 83657172608512, 19, 502510034146566, 15, 767269550553533, 13, 898009738637119, 12, 207713694005200, 12, 0, 11, 0, 10⟩ }

private def tight_w16_0 : FastRevData :=
  { B := 340696497642636385, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 66279, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 336, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 88099, b00 := 75619634756400, b01 := 0, b02 := 69714101375424, b03 := 328189214842776, b04 := 0, c10 := 690435269710394, c11 := 16875198304932, c12 := 562371534861610, c13 := 3040236925940900, c14 := 677750111, m00 := 0, m01 := 153410863247, m02 := 2007836091490, m03 := 10939404462530, m04 := 1407964, m10 := 153410863247, m11 := -59519236382658, m12 := 0, m13 := 59365825519412, m14 := 38, m20 := 2007836091490, m21 := 0, m22 := -142618296055372, m23 := 70305229981942, m24 := 1250265, m30 := 10939404462530, m31 := 59365825519412, m32 := 70305229981942, m33 := -70305229981941, m34 := 7019865, m40 := 1407964, m41 := 38, m42 := 1250265, m43 := 7019865, m44 := 0, e0 := 191702652762146, e1 := 2147827966176, e2 := 83370113134268, e3 := 698333756984123, e4 := 196133152, EB := 10784124197645391, p0 := ⟨0, 81, 33217333782852, 59, 87719404787291, 49, 145797969831716, 43, 234214504248717, 41, 89876925106948, 38, 13364738075315, 35, 0, 30⟩, p1 := ⟨1687517837815, 26, 1994342131779, 19, 1994338983897, 15, 3375038771034, 13, 1534108643110, 12, 1534108613166, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 204249877592674, 9, 0, 7, 0, 6, 0, 6, 304615501256771, 6, 0, 5, 210771107384649, 4⟩, p3 := ⟨0, 26, 83657172608512, 19, 502510034146566, 15, 767269550553533, 13, 898009738637119, 12, 207713694005200, 12, 0, 11, 0, 10⟩ }

private theorem hdata_w16_0 : mkFastRevData { moving_w16_0 with tight := false } = data_w16_0 := by decide +kernel

private theorem htight_w16_0 : mkFastRevData { moving_w16_0 with tight := true } = tight_w16_0 := by decide +kernel

private theorem guards_w16_0_ok : reverseGuardsBool moving_w16_0 = true := by decide +kernel

private theorem rev_w16_0_lo :
    checkBoxFuel data_w16_0 286887032634855903 23 0 data_w16_0.u1d 0 data_w16_0.u1t 0 (cutLevel moving_w16_0 - 1) 0 data_w16_0.u1w = true := by
  decide +kernel

private theorem rev_w16_0_hi :
    checkBoxFuel tight_w16_0 286887032634855903 23 0 tight_w16_0.u1d 0 tight_w16_0.u1t (cutLevel moving_w16_0) tight_w16_0.u1u 0 tight_w16_0.u1w = true := by
  decide +kernel

private theorem rev_w16_0_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w16_0.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w16_0 Xstar) Xstar ≤ 286887032634855903 :=
  reverse_check_cut (W := moving_w16_0) hdata_w16_0 htight_w16_0 rev_w16_0_lo rev_w16_0_hi hch hle

private def moving_w16_1 := movingWindow win16 (29, 15, 7, 15) (140, 44, 21, 44)

private def data_w16_1 : FastRevData :=
  { B := 326898932888715969, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 66279, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 336, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 88099, b00 := 75619634756400, b01 := 0, b02 := 69714101375424, b03 := 328189214842776, b04 := 0, c10 := 687476869821977, c11 := 16875196278655, c12 := 528005872807552, c13 := 2835943821311312, c14 := 572655855, m00 := 0, m01 := 153410863247, m02 := 2013263004160, m03 := 12135415474087, m04 := 1584447, m10 := 153410863247, m11 := -50540970850375, m12 := 0, m13 := 50387559987129, m14 := 15, m20 := 2013263004160, m21 := 0, m22 := -127059213926590, m23 := 62522975461216, m24 := 949800, m30 := 12135415474087, m31 := 50387559987129, m32 := 62522975461216, m33 := -62522975461215, m34 := 5638068, m40 := 1584447, m41 := 15, m42 := 949800, m43 := 5638068, m44 := 0, e0 := 190748952318960, e1 := 2147782038373, e2 := 96589334120053, e3 := 657454023626899, e4 := 164896151, EB := 10464757613457338, p0 := ⟨0, 81, 33235255335453, 59, 87333139438155, 49, 145120556852478, 43, 233090929382274, 41, 89434542146078, 38, 13321823972398, 35, 0, 30⟩, p1 := ⟨1687518841282, 26, 1994341581251, 19, 1994340338666, 15, 3375038904434, 13, 1534108636670, 12, 1534108624850, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 180244550924628, 9, 0, 7, 0, 6, 0, 6, 294287209858209, 6, 0, 5, 186970089123023, 4⟩, p3 := ⟨0, 26, 54761419977979, 19, 468446584510142, 15, 730759343082348, 13, 844209359094654, 12, 205736591098944, 12, 0, 11, 0, 10⟩ }

private def tight_w16_1 : FastRevData :=
  { B := 326898932888715969, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 66279, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 336, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 88099, b00 := 75619634756400, b01 := 0, b02 := 69714101375424, b03 := 328189214842776, b04 := 0, c10 := 687476869821977, c11 := 16875196278655, c12 := 528005872807552, c13 := 2835943821311312, c14 := 572655855, m00 := 0, m01 := 153410863247, m02 := 1998708139439, m03 := 10893764702273, m04 := 1400611, m10 := 153410863247, m11 := -51342741266184, m12 := 0, m13 := 51189330402938, m14 := 15, m20 := 1998708139439, m21 := 0, m22 := -126164898349856, m23 := 62083095105210, m24 := 941916, m30 := 10893764702273, m31 := 51189330402938, m32 := 62083095105210, m33 := -62083095105209, m34 := 5361500, m40 := 1400611, m41 := 15, m42 := 941916, m43 := 5361500, m44 := 0, e0 := 190748952318960, e1 := 2147782038373, e2 := 96589334120053, e3 := 657454023626899, e4 := 164896151, EB := 10464757613457338, p0 := ⟨0, 81, 33235255335453, 59, 87333139438155, 49, 145120556852478, 43, 233090929382274, 41, 89434542146078, 38, 13321823972398, 35, 0, 30⟩, p1 := ⟨1687518841282, 26, 1994341581251, 19, 1994340338666, 15, 3375038904434, 13, 1534108636670, 12, 1534108624850, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 180244550924628, 9, 0, 7, 0, 6, 0, 6, 294287209858209, 6, 0, 5, 186970089123023, 4⟩, p3 := ⟨0, 26, 54761419977979, 19, 468446584510142, 15, 730759343082348, 13, 844209359094654, 12, 205736591098944, 12, 0, 11, 0, 10⟩ }

private theorem hdata_w16_1 : mkFastRevData { moving_w16_1 with tight := false } = data_w16_1 := by decide +kernel

private theorem htight_w16_1 : mkFastRevData { moving_w16_1 with tight := true } = tight_w16_1 := by decide +kernel

private theorem guards_w16_1_ok : reverseGuardsBool moving_w16_1 = true := by decide +kernel

private theorem rev_w16_1_lo :
    checkBoxFuel data_w16_1 285604521231625194 23 0 data_w16_1.u1d 0 data_w16_1.u1t 0 (cutLevel moving_w16_1 - 1) 0 data_w16_1.u1w = true := by
  decide +kernel

private theorem rev_w16_1_hi :
    checkBoxFuel tight_w16_1 285604521231625194 23 0 tight_w16_1.u1d 0 tight_w16_1.u1t (cutLevel moving_w16_1) tight_w16_1.u1u 0 tight_w16_1.u1w = true := by
  decide +kernel

private theorem rev_w16_1_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w16_1.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w16_1 Xstar) Xstar ≤ 285604521231625194 :=
  reverse_check_cut (W := moving_w16_1) hdata_w16_1 htight_w16_1 rev_w16_1_lo rev_w16_1_hi hch hle

private def moving_w16_2 := movingWindow (reuseWindow win16) (55, 12, 6, 12) (55, 12, 6, 12)

private def data_w16_2 : FastRevData :=
  { B := 314012110498045517, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 66279, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 336, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 88099, b00 := 75619634756400, b01 := 0, b02 := 69714101375424, b03 := 328189214842776, b04 := 0, c10 := 663793944236876, c11 := 33516016083066, c12 := 514654452424604, c13 := 3083251874472573, c14 := 138229808, m00 := 0, m01 := 304691020061, m02 := 1565083218398, m03 := 11737756474442, m04 := 280109, m10 := 304691020061, m11 := -63231444732298, m12 := 0, m13 := 62926753712238, m14 := 44, m20 := 1565083218398, m21 := 0, m22 := -150894103591757, m23 := 74664510186680, m24 := 169441, m30 := 11737756474442, m31 := 62926753712238, m32 := 74664510186680, m33 := -74664510186679, m34 := 1707373, m40 := 280109, m41 := 44, m42 := 169441, m43 := 1707373, m44 := 0, e0 := 184655036270815, e1 := 4265762142738, e2 := 45731233287191, e3 := 694717354763376, e4 := 40897480, EB := 10599578390116376, p0 := ⟨0, 81, 28633795415856, 59, 84129138384702, 49, 141387476993254, 43, 227850168566377, 41, 88491683344116, 38, 12609007279688, 35, 0, 30⟩, p1 := ⟨3351599300995, 26, 3960984313977, 19, 3960980669061, 15, 6703202186142, 13, 3046910212930, 12, 3046910178258, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 202353636229212, 9, 0, 7, 0, 6, 0, 6, 275618880018949, 6, 0, 5, 240408832135686, 4⟩, p3 := ⟨0, 26, 89094359702921, 19, 512349058678109, 15, 772699487134839, 13, 916382290506758, 12, 203064957574606, 12, 0, 11, 0, 10⟩ }

private def tight_w16_2 : FastRevData :=
  { B := 314012110498045517, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 66279, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 336, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 88099, b00 := 75619634756400, b01 := 0, b02 := 69714101375424, b03 := 328189214842776, b04 := 0, c10 := 663793944236876, c11 := 33516016083066, c12 := 514654452424604, c13 := 3083251874472573, c14 := 138229808, m00 := 0, m01 := 304691020061, m02 := 1552043290937, m03 := 10492226069780, m04 := 246913, m10 := 304691020061, m11 := -63987977857168, m12 := 0, m13 := 63683286837108, m14 := 44, m20 := 1552043290937, m21 := 0, m22 := -149903069104711, m23 := 74175512906888, m24 := 168029, m30 := 10492226069780, m31 := 63683286837108, m32 := 74175512906888, m33 := -74175512906887, m34 := 1582557, m40 := 246913, m41 := 44, m42 := 168029, m43 := 1582557, m44 := 0, e0 := 184655036270815, e1 := 4265762142738, e2 := 45731233287191, e3 := 694717354763376, e4 := 40897480, EB := 10599578390116376, p0 := ⟨0, 81, 28633795415856, 59, 84129138384702, 49, 141387476993254, 43, 227850168566377, 41, 88491683344116, 38, 12609007279688, 35, 0, 30⟩, p1 := ⟨3351599300995, 26, 3960984313977, 19, 3960980669061, 15, 6703202186142, 13, 3046910212930, 12, 3046910178258, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 202353636229212, 9, 0, 7, 0, 6, 0, 6, 275618880018949, 6, 0, 5, 240408832135686, 4⟩, p3 := ⟨0, 26, 89094359702921, 19, 512349058678109, 15, 772699487134839, 13, 916382290506758, 12, 203064957574606, 12, 0, 11, 0, 10⟩ }

private theorem hdata_w16_2 : mkFastRevData { moving_w16_2 with tight := false } = data_w16_2 := by decide +kernel

private theorem htight_w16_2 : mkFastRevData { moving_w16_2 with tight := true } = tight_w16_2 := by decide +kernel

private theorem guards_w16_2_ok : reverseGuardsBool moving_w16_2 = true := by decide +kernel

private theorem rev_w16_2_lo :
    checkBoxFuel data_w16_2 260970661104817245 23 0 data_w16_2.u1d 0 data_w16_2.u1t 0 (cutLevel moving_w16_2 - 1) 0 data_w16_2.u1w = true := by
  decide +kernel

private theorem rev_w16_2_hi :
    checkBoxFuel tight_w16_2 260970661104817245 23 0 tight_w16_2.u1d 0 tight_w16_2.u1t (cutLevel moving_w16_2) tight_w16_2.u1u 0 tight_w16_2.u1w = true := by
  decide +kernel

private theorem rev_w16_2_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w16_2.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w16_2 Xstar) Xstar ≤ 260970661104817245 :=
  reverse_check_cut (W := moving_w16_2) hdata_w16_2 htight_w16_2 rev_w16_2_lo rev_w16_2_hi hch hle

private def moving_w16_3 := movingWindow (reuseWindow win16) (45, 11, 5, 11) (45, 11, 5, 11)

private def data_w16_3 : FastRevData :=
  { B := 300904520678240056, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 66279, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 336, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 88099, b00 := 75619634756400, b01 := 0, b02 := 69714101375424, b03 := 328189214842776, b04 := 0, c10 := 647630944493777, c11 := 33516015290175, c12 := 564433120375973, c13 := 2893701190345113, c14 := 117340118, m00 := 0, m01 := 304691020061, m02 := 2081653876655, m03 := 11188560429048, m04 := 251718, m10 := 304691020061, m11 := -58401181658705, m12 := 0, m13 := 58096490638645, m14 := 35, m20 := 2081653876655, m21 := 0, m22 := -140651756012038, m23 := 69285051067693, m24 := 280153, m30 := 11188560429048, m31 := 58096490638645, m32 := 69285051067693, m33 := -69285051067692, m34 := 1343007, m40 := 251718, m41 := 35, m42 := 280153, m43 := 1343007, m44 := 0, e0 := 181383416501663, e1 := 4265744170989, e2 := 86506358832951, e3 := 662890177032395, e4 := 34610005, EB := 10344632467281391, p0 := ⟨0, 81, 25137679711226, 59, 82872455111626, 49, 138882717693117, 43, 224558430544659, 41, 86132742934550, 38, 12589222033802, 35, 0, 30⟩, p1 := ⟨3351599693656, 26, 3960984098553, 19, 3960981199188, 15, 6703202238342, 13, 3046910210410, 12, 3046910182830, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 202057090921621, 9, 0, 7, 0, 6, 0, 6, 306700410496650, 6, 0, 5, 204003147684573, 4⟩, p3 := ⟨0, 26, 57566486774684, 19, 483471234556356, 15, 737741106677409, 13, 876441731968099, 12, 196755579264761, 12, 0, 11, 0, 10⟩ }

private def tight_w16_3 : FastRevData :=
  { B := 300904520678240056, u0d := 144, u0t := 46, u0u := 21, u0w := 46, u0a := 66279, u1d := 81, u1t := 26, u1u := 12, u1w := 26, u9d := 30, u9t := 10, u9u := 4, u9w := 10, u9a := 336, q1d := 162, q1t := 52, q1u := 24, q1w := 52, A1 := 88099, b00 := 75619634756400, b01 := 0, b02 := 69714101375424, b03 := 328189214842776, b04 := 0, c10 := 647630944493777, c11 := 33516015290175, c12 := 564433120375973, c13 := 2893701190345113, c14 := 117340118, m00 := 0, m01 := 304691020061, m02 := 2067060663717, m03 := 9948401536988, m04 := 221416, m10 := 304691020061, m11 := -59171114800537, m12 := 0, m13 := 58866423780477, m14 := 35, m20 := 2067060663717, m21 := 0, m22 := -139696711298644, m23 := 68814825317464, m24 := 277824, m30 := 9948401536988, m31 := 58866423780477, m32 := 68814825317464, m33 := -68814825317463, m34 := 1244650, m40 := 221416, m41 := 35, m42 := 277824, m43 := 1244650, m44 := 0, e0 := 181383416501663, e1 := 4265744170989, e2 := 86506358832951, e3 := 662890177032395, e4 := 34610005, EB := 10344632467281391, p0 := ⟨0, 81, 25137679711226, 59, 82872455111626, 49, 138882717693117, 43, 224558430544659, 41, 86132742934550, 38, 12589222033802, 35, 0, 30⟩, p1 := ⟨3351599693656, 26, 3960984098553, 19, 3960981199188, 15, 6703202238342, 13, 3046910210410, 12, 3046910182830, 12, 0, 11, 0, 10⟩, p2 := ⟨0, 12, 202057090921621, 9, 0, 7, 0, 6, 0, 6, 306700410496650, 6, 0, 5, 204003147684573, 4⟩, p3 := ⟨0, 26, 57566486774684, 19, 483471234556356, 15, 737741106677409, 13, 876441731968099, 12, 196755579264761, 12, 0, 11, 0, 10⟩ }

private theorem hdata_w16_3 : mkFastRevData { moving_w16_3 with tight := false } = data_w16_3 := by decide +kernel

private theorem htight_w16_3 : mkFastRevData { moving_w16_3 with tight := true } = tight_w16_3 := by decide +kernel

private theorem guards_w16_3_ok : reverseGuardsBool moving_w16_3 = true := by decide +kernel

private theorem rev_w16_3_lo :
    checkBoxFuel data_w16_3 250869598854433817 23 0 data_w16_3.u1d 0 data_w16_3.u1t 0 (cutLevel moving_w16_3 - 1) 0 data_w16_3.u1w = true := by
  decide +kernel

private theorem rev_w16_3_hi :
    checkBoxFuel tight_w16_3 250869598854433817 23 0 tight_w16_3.u1d 0 tight_w16_3.u1t (cutLevel moving_w16_3) tight_w16_3.u1u 0 tight_w16_3.u1w = true := by
  decide +kernel

private theorem rev_w16_3_ok {Xstar : Cap4} (hch : Chamber4 Xstar)
    (hle : leCap4 Xstar (curOfOnes moving_w16_3.ones ⟨1, by decide⟩).1) :
    reverseExpr (priceAt moving_w16_3 Xstar) Xstar ≤ 250869598854433817 :=
  reverse_check_cut (W := moving_w16_3) hdata_w16_3 htight_w16_3 rev_w16_3_lo rev_w16_3_hi hch hle

theorem price_w16 : AdaptiveCover win16 274473304723012459 := by
  intro s₀ m₀ s₁ m₁ hs₀ hm₀ hs₁ hm₁ h₀ h₁
  change leCap4 (addCap4 s₀ m₀) (52, 15, 7, 15) at h₀
  change leCap4 (addCap4 s₁ m₁) (140, 44, 21, 44) at h₁
  simp only [Chamber4, leCap4, addCap4] at hs₀ hm₀ hs₁ hm₁ h₀ h₁
  by_cases h0_0 : s₁.1 ≤ 84
  · by_cases hc : s₀.1 ≤ 22
    · left
      refine ⟨(52, 15, 7, 15), (140, 44, 21, 44), (22, 15, 7, 15), (84, 44, 21, 44),
        286887032634855903, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w16_0_ok, fun hch hle => rev_w16_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (52, 15, 7, 15)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 44, 21, 44)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(29, 15, 7, 15), (140, 44, 21, 44), (52, 15, 7, 15), (84, 44, 21, 44),
        285604521231625194, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w16_1_ok, fun hch hle => rev_w16_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (29, 15, 7, 15)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 44, 21, 44)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h0_1 : s₁.2.2.2 ≤ 31
  · by_cases hc : s₀.1 ≤ 22
    · left
      refine ⟨(52, 15, 7, 15), (140, 44, 21, 44), (22, 15, 7, 15), (140, 31, 15, 31),
        286887032634855903, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w16_0_ok, fun hch hle => rev_w16_0_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (52, 15, 7, 15)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 44, 21, 44)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
    · left
      refine ⟨(29, 15, 7, 15), (140, 44, 21, 44), (52, 15, 7, 15), (140, 31, 15, 31),
        285604521231625194, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
        by decide +kernel, guards_w16_1_ok, fun hch hle => rev_w16_1_ok hch hle⟩
      · simp only [leCap4]; omega
      · simp only [leCap4]; omega
      · change leCap4 m₀ (29, 15, 7, 15)
        simp only [leCap4]; omega
      · change leCap4 m₁ (140, 44, 21, 44)
        simp only [leCap4]; omega
      · unfold Chamber4; decide
      · unfold Chamber4; decide
  by_cases h1_0 : s₁.1 ≤ 94
  · right
    refine ⟨(55, 12, 6, 12), (55, 12, 6, 12), (0, 0, 0, 0), (94, 44, 21, 44),
      260970661104817245, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w16_2_ok, fun hch hle => rev_w16_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (55, 12, 6, 12)
      simp only [leCap4]; omega
    · change leCap4 m₁ (55, 12, 6, 12)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  by_cases h1_1 : s₁.2.2.2 ≤ 32
  · right
    refine ⟨(55, 12, 6, 12), (55, 12, 6, 12), (0, 0, 0, 0), (140, 32, 16, 32),
      260970661104817245, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
      by decide +kernel, guards_w16_2_ok, fun hch hle => rev_w16_2_ok hch hle⟩
    · exact Koala7014.Bezout4Cap.leCap4_refl _
    · simp only [leCap4]; omega
    · change leCap4 m₁ (55, 12, 6, 12)
      simp only [leCap4]; omega
    · change leCap4 m₁ (55, 12, 6, 12)
      simp only [leCap4]; omega
    · unfold Chamber4; decide
    · unfold Chamber4; decide
  right
  refine ⟨(45, 11, 5, 11), (45, 11, 5, 11), (0, 0, 0, 0), (140, 44, 21, 44),
    250869598854433817, ?_, ?_, ?_, ?_, ?_, ?_, by decide, by decide,
    by decide +kernel, guards_w16_3_ok, fun hch hle => rev_w16_3_ok hch hle⟩
  · exact Koala7014.Bezout4Cap.leCap4_refl _
  · simp only [leCap4]; omega
  · change leCap4 m₁ (45, 11, 5, 11)
    simp only [leCap4]; omega
  · change leCap4 m₁ (45, 11, 5, 11)
    simp only [leCap4]; omega
  · unfold Chamber4; decide
  · unfold Chamber4; decide

end Koala7014.MiddleWindowCerts

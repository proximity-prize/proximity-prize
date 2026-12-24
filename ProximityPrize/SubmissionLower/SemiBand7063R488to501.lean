import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan488to501
theorem fp : FracPrice 488 48237 1464 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,107360,589057,589057⟩
def g1 : Grid := ⟨5336,1756,3922,⟨3445206219,21309015887826,7866237951086,305102996346958368⟩,46549083676500⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 301465925455660992
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5866,1724995,1749041⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 488 501 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5336 1756 1438 107360 30205348558975734912 := approveClipFast 5336 1756 1438 107360 0 2830 3770 30205348558975734912 (by decide +kernel)
theorem e1 : Band.Earn 5336 1756 1438 5866 1007312515374218400 := approveClipFast 5336 1756 1438 5866 0 2287 3770 1007312515374218400 (by decide +kernel)
theorem e2 : Band.Earn 5336 1756 946 107360 44577110164787447832 := approveClipFast 5336 1756 946 107360 113 1354 4262 44577110164787447832 (by decide +kernel)
theorem e3 : Band.Earn 5336 1756 946 5866 1650177840826248120 := approveClipFast 5336 1756 946 5866 113 1354 4262 1650177840826248120 (by decide +kernel)
def r0 : Suite := ⟨⟨5336,1756,107360,5866,33,1359,645,1002,1438,946,1756,4⟩,1335,1359,1009,10,9,0,2709,359038,9322770,282947,7987553,242423,7357,⟨2212,6,890,83,27,58,11,113,24,58,608,188⟩,⟨72875,6,890,157,803,312,32,855,108,54,1794,420⟩,5336,1756,2415,219⟩
theorem ts0 : SoundFracSemi r0 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 488 501 g1 g1 g1loss 30205348558975734912 1007312515374218400 44577110164787447832 1650177840826248120 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨668,220⟩) 488 501 48237 1464 559116) 14 132486510942901287 := ⟨r0,357,714,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5336,1756,107360,5866,33,1359,641,987,1438,946,1756,4⟩,1335,1359,994,11,10,0,2589,342801,9798574,297388,8368180,253975,7708,⟨2105,6,890,76,28,55,11,108,23,55,561,173⟩,⟨69336,6,890,152,832,312,32,855,108,54,1764,410⟩,5336,1756,2355,213⟩
theorem ts1 : SoundFracSemi r1 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 488 501 g1 g1 g1loss 30205348558975734912 1007312515374218400 44577110164787447832 1650177840826248120 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨668,220⟩) 488 501 48237 1464 559116) 13 126523476008678709 := ⟨r1,372,744,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨668,220⟩) 501 205107036447364739 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨668,220⟩) 488 501 48237 1464 559116) := schedule (strip auxSeed0 empty ⟨668,220⟩) 501 205107036447364739 5838569038687620 [⟨14,6675925,132486510942901287⟩,⟨13,100000000,126523476008678709⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨668,220⟩) 488 501 48237 1464 559116) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4668,1536,3431,⟨2306899261,12482019842636,4607192639744,156363941143116192⟩,27268397299572⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 154500181759043688
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4668 1536 1276 107360 17289961611427553112 := approveClipFast 4668 1536 1276 107360 0 2530 3280 17289961611427553112 (by decide +kernel)
theorem e5 : Band.Earn 4668 1536 1276 5866 592813784624287464 := approveClipFast 4668 1536 1276 5866 0 2530 3280 592813784624287464 (by decide +kernel)
theorem e6 : Band.Earn 4668 1536 827 107360 26183486838776813136 := approveClipFast 4668 1536 827 107360 99 1183 3729 26183486838776813136 (by decide +kernel)
theorem e7 : Band.Earn 4668 1536 827 5866 1028086015382390304 := approveClipFast 4668 1536 827 5866 99 1183 3729 1028086015382390304 (by decide +kernel)
def r2 : Suite := ⟨⟨4668,1536,107360,5866,33,1207,570,882,1276,827,1536,4⟩,1183,1207,888,9,8,0,1823,276351,6636986,201433,5763622,174926,5309,⟨2080,6,778,80,26,55,11,107,23,2002900730055,542,169⟩,⟨68519,6,778,152,786,312,32,855,108,54,1764,410⟩,4668,1536,2504,224⟩
theorem ts2 : SoundFracSemi r2 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 488 501 g2 g2 g2loss 17289961611427553112 592813784624287464 26183486838776813136 1028086015382390304 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 559116) 16 123352035100348711 := ⟨r2,325,650,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4668,1536,107360,5866,33,1207,570,835,1276,827,1536,4⟩,1183,1207,843,11,10,0,1911,222353,7670346,232796,6593937,200126,6073,⟨1800,6,778,67,27,59,10,104,22,59,503,154⟩,⟨59288,6,778,140,814,312,32,855,108,54,1692,386⟩,4668,1536,2329,209⟩
theorem ts3 : SoundFracSemi r3 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 488 501 g2 g2 g2loss 17289961611427553112 592813784624287464 26183486838776813136 1028086015382390304 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 559116) 13 108156424209344331 := ⟨r3,372,744,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨668,220⟩ ⟨1336,440⟩) 501 205107036447364739 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 559116) := schedule (strip auxSeed0 ⟨668,220⟩ ⟨1336,440⟩) 501 205107036447364739 23177281632451837 [⟨16,17802226,123352035100348711⟩,⟨13,100000000,108156424209344331⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 559116) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1106 107360 9148008746460036096 := approveClipFast 4000 1316 1106 107360 0 2206 2798 9148008746460036096 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1106 5866 339523935986171232 := approveClipFast 4000 1316 1106 5866 0 2206 2798 339523935986171232 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 709 107360 14149908511835152032 := approveClipFast 4000 1316 709 107360 85 1015 3195 14149908511835152032 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 709 5866 587114348232142080 := approveClipFast 4000 1316 709 5866 85 1015 3195 587114348232142080 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1316,107360,5866,33,1048,562,805,1106,709,1316,4⟩,1024,1048,812,7,6,0,1499,196644,3156107,95788,2859107,86774,2633,⟨2751,6,667,86,32,62,12,124,26,3003600770062,583,183⟩,⟨90636,6,667,174,944,312,33,876,112,56,1917,458⟩,5314,1668,3111,272⟩
theorem ts4 : SoundFracSemi r4 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 488 501 g0 g0 g0loss 9148008746460036096 339523935986171232 14149908511835152032 587114348232142080 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1336,440⟩ (finish auxSeed0)) 488 501 48237 1464 559116) 21 190483507597484523 := ⟨r4,243,486,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,107360,5866,33,1048,496,694,1106,709,1316,4⟩,1024,1048,703,10,9,0,1344,138291,5424580,164636,4723594,143361,4351,⟨1601,6,667,63,26,59,10,104,22,2002600620059,473,144⟩,⟨52734,6,667,132,767,312,32,855,108,54,1644,370⟩,4000,1316,2373,211⟩
theorem ts5 : SoundFracSemi r5 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 488 501 g0 g0 g0loss 9148008746460036096 339523935986171232 14149908511835152032 587114348232142080 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1336,440⟩ (finish auxSeed0)) 488 501 48237 1464 559116) 14 95905952944920799 := ⟨r5,354,708,t5,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1336,440⟩ (finish auxSeed0)) 501 205107036447364739 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1336,440⟩ (finish auxSeed0)) 488 501 48237 1464 559116) := schedule (strip auxSeed0 ⟨1336,440⟩ (finish auxSeed0)) 501 205107036447364739 100574173835414179 [⟨21,32616055,190483507597484523⟩,⟨14,100000000,95905952944920799⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1336,440⟩ (finish auxSeed0)) 488 501 48237 1464 559116) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
theorem f0 : windowSemantic d0 488 501 48237 1464 559116 205107036447364739 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨668,220⟩ sched0_0 (WindowCoverSemantic.more ⟨668,220⟩ ⟨1336,440⟩ sched0_1 (WindowCoverSemantic.last ⟨1336,440⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,5866,1724995,1749041⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 488 501 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨5336,1756,107360,5866,33,1359,645,1088,1438,946,1756,4⟩,1335,1359,1093,8,7,0,2708,483467,6922905,210111,6068295,184173,5589,⟨2979,6,890,101,30,66,12,129,28,3003300910066,672,213⟩,⟨98137,6,890,185,862,319,34,909,117,57,2016,485⟩,6170,1956,2802,251⟩
theorem ts6 : SoundFracSemi r6 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 488 501 g1 g1 g1loss 30205348558975734912 1007312515374218400 44577110164787447832 1650177840826248120 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨668,220⟩) 488 501 48237 1464 407313) 14 190768001626552797 := ⟨r6,271,714,t6,by decide +kernel⟩
def r7 : Suite := ⟨⟨5336,1756,107360,5866,33,1359,641,1088,1438,946,1756,4⟩,1335,1359,1093,8,7,0,2732,487823,6963036,211329,6102290,185205,5621,⟨2962,6,890,101,29,66,12,128,27,2003200920066,677,211⟩,⟨97572,6,890,184,869,318,34,908,116,57,2009,482⟩,6214,1938,2794,250⟩
theorem ts7 : SoundFracSemi r7 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 488 501 g1 g1 g1loss 30205348558975734912 1007312515374218400 44577110164787447832 1650177840826248120 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨668,220⟩) 488 501 48237 1464 407313) 13 189333107425348275 := ⟨r7,271,718,t7,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨668,220⟩) 501 240234911149544917 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨668,220⟩) 488 501 48237 1464 407313) := schedule (strip auxSeed1 empty ⟨668,220⟩) 501 240234911149544917 5838569038687620 [⟨14,6675925,190768001626552797⟩,⟨13,100000000,189333107425348275⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨668,220⟩) 488 501 48237 1464 407313) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r8 : Suite := ⟨⟨4668,1536,107360,5866,33,1207,622,936,1276,827,1536,4⟩,1183,1207,942,8,7,0,1946,295125,4988820,151411,4416728,134048,4068,⟨2767,6,778,89,31,62,12,124,26,3003500800062,601,189⟩,⟨91156,6,778,175,923,314,33,878,112,56,1925,460⟩,5397,1698,2888,256⟩
theorem ts8 : SoundFracSemi r8 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 488 501 g2 g2 g2loss 17289961611427553112 592813784624287464 26183486838776813136 1028086015382390304 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 407313) 18 175582509412515801 := ⟨r8,271,585,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4668,1536,107360,5866,33,1207,570,936,1276,827,1536,4⟩,1183,1207,941,8,7,0,1931,343844,5450680,165428,4808467,145937,4429,⟨2533,6,778,89,29,65,11,118,26,2003200800065,598,187⟩,⟨83432,6,778,169,830,312,32,855,108,54,1866,444⟩,5340,1670,2763,246⟩
theorem ts9 : SoundFracSemi r9 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 488 501 g2 g2 g2loss 17289961611427553112 592813784624287464 26183486838776813136 1028086015382390304 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 407313) 16 159417400842652006 := ⟨r9,271,637,t9,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨668,220⟩ ⟨1336,440⟩) 501 240234911149544917 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 407313) := schedule (strip auxSeed1 ⟨668,220⟩ ⟨1336,440⟩) 501 240234911149544917 16601543178340265 [⟨18,10561466,175582509412515801⟩,⟨16,100000000,159417400842652006⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 407313) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1336,440⟩ (finish auxSeed1)) 488 501 48237 1464 407313) 21 190483507597484523 := ⟨r4,243,486,t4,by decide +kernel⟩
def r10 : Suite := ⟨⟨4000,1316,107360,5866,33,1048,496,777,1106,709,1316,4⟩,1024,1048,783,8,7,0,1451,219374,4064752,123365,3618973,109836,3333,⟨2136,6,667,76,28,56,11,109,23,2003100690056,520,161⟩,⟨70375,6,667,154,798,312,32,855,108,54,1776,414⟩,4529,1404,2741,241⟩
theorem ts10 : SoundFracSemi r10 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 488 501 g0 g0 g0loss 9148008746460036096 339523935986171232 14149908511835152032 587114348232142080 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1336,440⟩ (finish auxSeed1)) 488 501 48237 1464 407313) 19 132465910621633622 := ⟨r10,271,552,t10,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1336,440⟩ (finish auxSeed1)) 501 240234911149544917 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1336,440⟩ (finish auxSeed1)) 488 501 48237 1464 407313) := schedule (strip auxSeed1 ⟨1336,440⟩ (finish auxSeed1)) 501 240234911149544917 100574173835414179 [⟨21,9113855,190483507597484523⟩,⟨19,100000000,132465910621633622⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1336,440⟩ (finish auxSeed1)) 488 501 48237 1464 407313) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 488 501 48237 1464 407313 240234911149544917 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨668,220⟩ sched1_0 (WindowCoverSemantic.more ⟨668,220⟩ ⟨1336,440⟩ sched1_1 (WindowCoverSemantic.last ⟨1336,440⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5866,1724995,1749041⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 488 501 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r11 : Suite := ⟨⟨5336,1756,107360,5866,33,1359,645,1122,1438,946,1756,4⟩,1335,1359,1126,7,6,0,2495,536740,5973855,181307,5309758,161151,4890,⟨3452,6,890,114,30,68,13,138,29,3003401030068,753,239⟩,⟨113728,6,890,201,894,333,36,974,126,60,2177,526⟩,7273,2310,3017,269⟩
theorem ts11 : SoundFracSemi r11 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 488 501 g1 g1 g1loss 30205348558975734912 1007312515374218400 44577110164787447832 1650177840826248120 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨668,220⟩) 488 501 48237 1464 356211) 14 247691092927008157 := ⟨r11,237,714,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨5336,1756,107360,5866,33,1359,641,1122,1438,946,1756,4⟩,1335,1359,1126,7,6,0,2516,541231,6008484,182358,5339503,162054,4918,⟨3432,6,890,114,30,67,13,138,29,3003401030067,753,239⟩,⟨113073,6,890,201,882,331,36,973,126,60,2176,526⟩,7271,2308,3008,268⟩
theorem ts12 : SoundFracSemi r12 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 488 501 g1 g1 g1loss 30205348558975734912 1007312515374218400 44577110164787447832 1650177840826248120 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨668,220⟩) 488 501 48237 1464 356211) 13 246180951727974961 := ⟨r12,237,718,t12,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨668,220⟩) 501 265295089562553524 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨668,220⟩) 488 501 48237 1464 356211) := schedule (strip auxSeed2 empty ⟨668,220⟩) 501 265295089562553524 5838569038687620 [⟨14,6675925,247691092927008157⟩,⟨13,100000000,246180951727974961⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨668,220⟩) 488 501 48237 1464 356211) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def r13 : Suite := ⟨⟨4668,1536,107360,5866,33,1207,590,970,1276,827,1536,4⟩,1183,1207,975,7,6,0,2076,369914,4550018,138093,4075651,123696,3754,⟨3034,6,778,100,30,67,12,130,28,3003400900067,667,211⟩,⟨99947,6,778,186,885,325,34,920,118,57,2033,488⟩,6242,1976,3024,267⟩
theorem ts13 : SoundFracSemi r13 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 488 501 g2 g2 g2loss 17289961611427553112 592813784624287464 26183486838776813136 1028086015382390304 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 356211) 17 213084238140598022 := ⟨r13,237,617,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4668,1536,107360,5866,33,1207,570,970,1276,827,1536,4⟩,1183,1207,974,7,6,0,1813,389332,4703455,142750,4207408,127695,3875,⟨2935,6,778,100,29,65,12,127,27,3003300900065,664,211⟩,⟨96686,6,778,183,869,315,34,905,116,57,2000,480⟩,6201,1972,2974,263⟩
theorem ts14 : SoundFracSemi r14 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 488 501 g2 g2 g2loss 17289961611427553112 592813784624287464 26183486838776813136 1028086015382390304 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 356211) 16 205729226053978607 := ⟨r14,237,637,t14,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨668,220⟩ ⟨1336,440⟩) 501 265295089562553524 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 356211) := schedule (strip auxSeed2 ⟨668,220⟩ ⟨1336,440⟩) 501 265295089562553524 19525031663277756 [⟨17,5560970,213084238140598022⟩,⟨16,100000000,205729226053978607⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨668,220⟩ ⟨1336,440⟩) 488 501 48237 1464 356211) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def r15 : Suite := ⟨⟨4000,1316,107360,5866,33,1048,595,822,1106,709,1316,4⟩,1024,1048,829,6,5,0,1433,187625,2704343,82077,2479968,75267,2284,⟨3211,6,667,98,33,71,12,133,28,3003700880070,658,207⟩,⟨105777,6,667,190,945,326,35,942,121,58,2079,499⟩,6275,1974,3361,292⟩
theorem ts15 : SoundFracSemi r15 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 488 501 g0 g0 g0loss 9148008746460036096 339523935986171232 14149908511835152032 587114348232142080 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1336,440⟩ (finish auxSeed2)) 488 501 48237 1464 356211) 22 250674395072671604 := ⟨r15,226,453,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4000,1316,107360,5866,33,1048,496,811,1106,709,1316,4⟩,1024,1048,816,7,6,0,1445,256566,3507521,106453,3166602,96106,2916,⟨2476,6,667,86,29,64,11,117,25,2003200780064,582,181⟩,⟨81556,6,667,166,853,312,32,855,108,54,1848,438⟩,5279,1642,2951,258⟩
theorem ts16 : SoundFracSemi r16 501 48237 1464 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 488 501 48237 1464 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 488 501 g0 g0 g0loss 9148008746460036096 339523935986171232 14149908511835152032 587114348232142080 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1336,440⟩ (finish auxSeed2)) 488 501 48237 1464 356211) 19 170082361744101762 := ⟨r16,237,552,t16,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1336,440⟩ (finish auxSeed2)) 501 265295089562553524 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1336,440⟩ (finish auxSeed2)) 488 501 48237 1464 356211) := schedule (strip auxSeed2 ⟨1336,440⟩ (finish auxSeed2)) 501 265295089562553524 88017901125954646 [⟨22,13108822,250674395072671604⟩,⟨19,100000000,170082361744101762⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1336,440⟩ (finish auxSeed2)) 488 501 48237 1464 356211) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem f2 : windowSemantic d0 488 501 48237 1464 356211 265295089562553524 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨668,220⟩ sched2_0 (WindowCoverSemantic.more ⟨668,220⟩ ⟨1336,440⟩ sched2_1 (WindowCoverSemantic.last ⟨1336,440⟩ sched2_2))⟩
def stops : List Stop := [⟨559116,60632066960810972,205107036447364739⟩,⟨407313,25504192258630794,240234911149544917⟩,⟨356211,444013845622187,265295089562553524⟩]
theorem gate : doorsSemantic d0 488 501 48237 1464 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨450903548414947610305,342674309938168945,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 488 501 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 501 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[9701],[38134,37910],[50979,50854,42457]],[(0,356211),(356211,47749),(403960,3353),(407313,44396),(451709,3353),(455062,44396),(499458,3353),(502811,44396),(547207,3353),(550560,8556),(559116,35840),(594956,3353),(598309,8556),(606865,35840),(642705,3353),(646058,8556),(654614,35840),(690454,3353),(693807,8556),(702363,35840),(738203,3353),(741556,8556),(750112,35840),(785952,3353),(789305,8556),(797861,35840),(833701,3353),(837054,8556),(845610,35840),(881450,3353),(884803,8556),(893359,35840),(929199,3353),(932552,8556),(941108,35840),(976948,3353),(980301,8556),(988857,35840),(1024697,3353),(1028050,8556),(1036606,35840),(1072446,3353),(1075799,8556),(1084355,35840),(1120195,3353),(1123548,8556),(1132104,35840),(1167944,3353),(1171297,8556),(1179853,35840),(1215693,3353),(1219046,8556),(1227602,35840),(1263442,3353),(1266795,8556),(1275351,35840),(1311191,3353),(1314544,8556),(1323100,35840),(1358940,3353),(1362293,8556),(1370849,35840),(1406689,3353),(1410042,8556),(1418598,35840),(1454438,3353),(1457791,8556),(1466347,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 488 501 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 488 501 48237 1464 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan488to501

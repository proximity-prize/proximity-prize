import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan525to550
theorem fp : FracPrice 525 48274 1575 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,115500,588862,588862⟩
def g1 : Grid := ⟨5110,1682,3756,⟨3027276280,17931549601558,6620620628856,245861670039835536⟩,39171570530172⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 242929341083356944
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5370,1685848,1728763⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 525 550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5110 1682 1318 115500 29468380301071538544 := approveClipFast 5110 1682 1318 115500 0 2533 3669 29468380301071538544 (by decide +kernel)
theorem e1 : Band.Earn 5110 1682 1318 5370 824987286640902312 := approveClipFast 5110 1682 1318 5370 0 1943 3669 824987286640902312 (by decide +kernel)
theorem e2 : Band.Earn 5110 1682 866 115500 41350274919035056440 := approveClipFast 5110 1682 866 115500 125 1177 4121 41350274919035056440 (by decide +kernel)
theorem e3 : Band.Earn 5110 1682 866 5370 1281447425426809320 := approveClipFast 5110 1682 866 5370 125 1177 4121 1281447425426809320 (by decide +kernel)
def r0 : Suite := ⟨⟨5110,1682,115500,5370,31,1245,587,912,1318,866,1682,4⟩,1222,1245,919,10,9,0,2599,297608,7852639,256202,6972803,227496,7422,⟨2308,6,852,80,29,60,11,113,24,2003000770060,572,176⟩,⟨70711,6,852,154,815,312,32,855,108,54,1776,414⟩,5110,1682,2325,207⟩
theorem ts0 : SoundFracSemi r0 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 525 550 g1 g1 g1loss 29468380301071538544 824987286640902312 41350274919035056440 1281447425426809320 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨555,184⟩) 525 550 48274 1575 570900) 13 122172863845613238 := ⟨r0,333,666,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5110,1682,115500,5370,31,1245,587,899,1318,866,1682,4⟩,1222,1245,906,11,10,0,2462,281671,8181729,266939,7243814,236338,7710,⟨2215,6,852,73,31,58,11,113,24,58,548,168⟩,⟨67867,6,852,150,851,312,32,855,108,54,1752,406⟩,5110,1682,2278,203⟩
theorem ts1 : SoundFracSemi r1 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 525 550 g1 g1 g1loss 29468380301071538544 824987286640902312 41350274919035056440 1281447425426809320 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨555,184⟩) 525 550 48274 1575 570900) 12 117680371940355860 := ⟨r1,346,692,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨555,184⟩) 550 201420933128596366 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨555,184⟩) 525 550 48274 1575 570900) := schedule (strip auxSeed0 empty ⟨555,184⟩) 550 201420933128596366 4826930301601343 [⟨13,7154193,122172863845613238⟩,⟨12,100000000,117680371940355860⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨555,184⟩) 525 550 48274 1575 570900) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4555,1498,3348,⟨2141437500,11305450218750,4170983076750,138220528983751200⟩,24703439239032⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 136574682730078944
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4555 1498 1192 115500 18204346229262588576 := approveClipFast 4555 1498 1192 115500 0 2310 3254 18204346229262588576 (by decide +kernel)
theorem e5 : Band.Earn 4555 1498 1192 5370 518588593804334736 := approveClipFast 4555 1498 1192 5370 0 2310 3254 518588593804334736 (by decide +kernel)
theorem e6 : Band.Earn 4555 1498 772 115500 26120326340515005720 := approveClipFast 4555 1498 772 115500 111 1050 3674 26120326340515005720 (by decide +kernel)
theorem e7 : Band.Earn 4555 1498 772 5370 854020083557176200 := approveClipFast 4555 1498 772 5370 111 1050 3674 854020083557176200 (by decide +kernel)
def r2 : Suite := ⟨⟨4555,1498,115500,5370,31,1126,532,822,1192,772,1498,4⟩,1103,1126,829,9,8,0,2097,239469,5778219,188521,5197900,169588,5533,⟨2218,6,760,78,29,58,11,113,24,2003200700058,530,167⟩,⟨67956,6,760,151,797,312,32,855,108,54,1758,408⟩,4693,1498,2415,213⟩
theorem ts2 : SoundFracSemi r2 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 525 550 g2 g2 g2loss 18204346229262588576 518588593804334736 26120326340515005720 854020083557176200 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨555,184⟩ ⟨1110,366⟩) 525 550 48274 1575 570900) 15 117287214421129272 := ⟨r2,304,608,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4555,1498,115500,5370,31,1126,532,780,1192,772,1498,4⟩,1103,1126,788,11,10,0,1933,194449,6641250,216679,5914710,192974,6296,⟨1930,6,760,66,30,59,10,104,22,59,497,152⟩,⟨59125,6,760,140,790,312,32,855,108,54,1692,386⟩,4555,1498,2253,199⟩
theorem ts3 : SoundFracSemi r3 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 525 550 g2 g2 g2loss 18204346229262588576 518588593804334736 26120326340515005720 854020083557176200 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨555,184⟩ ⟨1110,366⟩) 525 550 48274 1575 570900) 12 102518007721933271 := ⟨r3,346,692,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨555,184⟩ ⟨1110,366⟩) 550 201420933128596366 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨555,184⟩ ⟨1110,366⟩) 525 550 48274 1575 570900) := schedule (strip auxSeed0 ⟨555,184⟩ ⟨1110,366⟩) 550 201420933128596366 16860281219231245 [⟨15,18934261,117287214421129272⟩,⟨12,100000000,102518007721933271⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨555,184⟩ ⟨1110,366⟩) 525 550 48274 1575 570900) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1060 115500 10646734633193780640 := approveClipFast 4000 1316 1060 115500 0 2068 2844 10646734633193780640 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1060 5370 325483065408541680 := approveClipFast 4000 1316 1060 5370 0 2068 2844 325483065408541680 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 678 115500 15578112214816692192 := approveClipFast 4000 1316 678 115500 97 922 3226 15578112214816692192 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 678 5370 535874186113657632 := approveClipFast 4000 1316 678 5370 97 922 3226 535874186113657632 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1316,115500,5370,31,1002,545,774,1060,678,1316,4⟩,979,1002,781,7,6,0,1571,178232,2845671,92843,2670527,87129,2842,⟨3051,6,667,86,36,68,12,130,28,3004100770068,589,185⟩,⟨93511,6,667,177,946,322,33,890,114,56,1949,466⟩,5578,1752,3024,260⟩
theorem ts4 : SoundFracSemi r4 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 525 550 g0 g0 g0loss 10646734633193780640 325483065408541680 15578112214816692192 535874186113657632 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1110,366⟩ (finish auxSeed0)) 525 550 48274 1575 570900) 20 193783380652914401 := ⟨r4,228,457,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,115500,5370,31,1002,473,713,1060,678,1316,4⟩,979,1002,720,9,8,0,1515,172056,4302851,140385,3916251,127772,4168,⟨2018,6,667,69,30,53,11,106,23,3003400610053,469,149⟩,⟨61843,6,667,143,831,312,32,855,108,54,1710,392⟩,4099,1316,2458,214⟩
theorem ts5 : SoundFracSemi r5 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 525 550 g0 g0 g0loss 10646734633193780640 325483065408541680 15578112214816692192 535874186113657632 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1110,366⟩ (finish auxSeed0)) 525 550 48274 1575 570900) 16 105915336494180084 := ⟨r5,289,578,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,115500,5370,31,1002,473,664,1060,678,1316,4⟩,979,1002,673,10,9,0,1434,127667,5094882,166226,4579119,149399,4874,⟨1705,6,667,63,27,59,10,104,22,2002900600059,461,140⟩,⟨52229,6,667,132,713,312,32,855,108,54,1644,370⟩,4000,1316,2259,198⟩
theorem ts6 : SoundFracSemi r6 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 525 550 g0 g0 g0loss 10646734633193780640 325483065408541680 15578112214816692192 535874186113657632 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1110,366⟩ (finish auxSeed0)) 525 550 48274 1575 570900) 12 90564304072740249 := ⟨r6,338,676,t6,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1110,366⟩ (finish auxSeed0)) 550 201420933128596366 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1110,366⟩ (finish auxSeed0)) 525 550 48274 1575 570900) := schedule (strip auxSeed0 ⟨1110,366⟩ (finish auxSeed0)) 550 201420933128596366 101673806646311914 [⟨20,19240273,193783380652914401⟩,⟨16,39382191,105915336494180084⟩,⟨12,100000000,90564304072740249⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1110,366⟩ (finish auxSeed0)) 525 550 48274 1575 570900) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,leaf0_2_2,trivial⟩
theorem f0 : windowSemantic d0 525 550 48274 1575 570900 201420933128596366 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨555,184⟩ sched0_0 (WindowCoverSemantic.more ⟨555,184⟩ ⟨1110,366⟩ sched0_1 (WindowCoverSemantic.last ⟨1110,366⟩ sched0_2))⟩
def g3 : Grid := ⟨5330,1754,3918,⟨3433517336,21212798542790,7830622217360,303385309342262832⟩,46350649458900⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 299769074952197064
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g3,5700,1773096,1818419⟩
theorem auxSeed1s : SafePlus auxSeed1 g3loss 525 550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 5330 1754 1380 115500 34623943434265751136 := approveClipFast 5330 1754 1380 115500 0 2658 3822 34623943434265751136 (by decide +kernel)
theorem e13 : Band.Earn 5330 1754 1380 5700 1036535986426166568 := approveClipFast 5330 1754 1380 5700 0 2125 3822 1036535986426166568 (by decide +kernel)
theorem e14 : Band.Earn 5330 1754 903 115500 48891471115802952744 := approveClipFast 5330 1754 903 115500 130 1227 4299 48891471115802952744 (by decide +kernel)
theorem e15 : Band.Earn 5330 1754 903 5700 1624069425177898344 := approveClipFast 5330 1754 903 5700 130 1227 4299 1624069425177898344 (by decide +kernel)
def r7 : Suite := ⟨⟨5330,1754,115500,5700,31,1304,615,1052,1380,903,1754,4⟩,1281,1304,1057,8,7,0,2984,461167,6380595,208174,5788279,188849,6161,⟨3221,6,889,101,32,71,12,133,29,3003600900070,670,213⟩,⟨98714,6,889,185,876,321,34,911,117,57,2018,485⟩,6365,2024,2772,244⟩
theorem ts7 : SoundFracSemi r7 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 525 550 g3 g3 g3loss 34623943434265751136 1036535986426166568 48891471115802952744 1624069425177898344 g3ok g3ok g3lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨665,220⟩) 525 550 48274 1575 415800) 14 198653643457952109 := ⟨r7,252,689,t7,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨665,220⟩) 550 234957713225406235 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨665,220⟩) 525 550 48274 1575 415800) := schedule (strip auxSeed1 empty ⟨665,220⟩) 550 234957713225406235 5836210113354477 [⟨14,100000000,198653643457952109⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨665,220⟩) 525 550 48274 1575 415800) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g4 : Grid := ⟨4665,1534,3429,⟨2299723776,12434117591040,4586972199680,155693112749930496⟩,27173250996876⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 153839776131381360
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e16 : Band.Earn 4665 1534 1228 115500 19822100551768661544 := approveClipFast 4665 1534 1228 115500 0 2388 3325 19822100551768661544 (by decide +kernel)
theorem e17 : Band.Earn 4665 1534 1228 5700 611967950044133544 := approveClipFast 4665 1534 1228 5700 0 2388 3325 611967950044133544 (by decide +kernel)
theorem e18 : Band.Earn 4665 1534 790 115500 28729354728847324608 := approveClipFast 4665 1534 790 115500 114 1074 3763 28729354728847324608 (by decide +kernel)
theorem e19 : Band.Earn 4665 1534 790 5700 1013015677074556608 := approveClipFast 4665 1534 790 5700 114 1074 3763 1013015677074556608 (by decide +kernel)
def r8 : Suite := ⟨⟨4665,1534,115500,5700,31,1160,586,908,1228,790,1534,4⟩,1137,1160,914,8,7,0,2234,293577,4685862,152882,4290032,139967,4566,⟨2937,6,778,89,33,65,12,127,27,3003700800065,604,189⟩,⟨89997,6,778,174,912,310,33,874,111,55,1915,457⟩,5614,1758,2830,247⟩
theorem ts8 : SoundFracSemi r8 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 525 550 g4 g4 g4loss 19822100551768661544 611967950044133544 28729354728847324608 1013015677074556608 g4ok g4ok g4lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨665,220⟩ ⟨1330,438⟩) 525 550 48274 1575 415800) 18 180012483350347496 := ⟨r8,252,574,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4665,1534,115500,5700,31,1160,548,908,1228,790,1534,4⟩,1137,1160,913,8,7,0,2129,328116,5008994,163424,4574015,149233,4868,⟨2747,6,778,89,31,62,12,123,26,3003500800062,600,189⟩,⟨84192,6,778,169,856,312,32,855,108,54,1866,444⟩,5557,1752,2738,239⟩
theorem ts9 : SoundFracSemi r9 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 525 550 g4 g4 g4loss 19822100551768661544 611967950044133544 28729354728847324608 1013015677074556608 g4ok g4ok g4lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨665,220⟩ ⟨1330,438⟩) 525 550 48274 1575 415800) 16 167932606875134199 := ⟨r9,252,612,t9,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨665,220⟩ ⟨1330,438⟩) 550 234957713225406235 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨665,220⟩ ⟨1330,438⟩) 525 550 48274 1575 415800) := schedule (strip auxSeed1 ⟨665,220⟩ ⟨1330,438⟩) 550 234957713225406235 16418712143350565 [⟨18,10561466,180012483350347496⟩,⟨16,100000000,167932606875134199⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨665,220⟩ ⟨1330,438⟩) 525 550 48274 1575 415800) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem e20 : Band.Earn 4000 1316 1068 115500 10512023274504005112 := approveClipFast 4000 1316 1068 115500 0 2092 2836 10512023274504005112 (by decide +kernel)
theorem e21 : Band.Earn 4000 1316 1068 5700 350980575053693112 := approveClipFast 4000 1316 1068 5700 0 2092 2836 350980575053693112 (by decide +kernel)
theorem e22 : Band.Earn 4000 1316 678 5700 580947631582394592 := approveClipFast 4000 1316 678 5700 97 922 3226 580947631582394592 (by decide +kernel)
def r10 : Suite := ⟨⟨4000,1316,115500,5700,31,1009,558,784,1068,678,1316,4⟩,986,1009,791,7,6,0,1571,178177,2785416,90877,2619004,85448,2787,⟨3117,6,667,86,37,69,12,131,28,3004200770069,590,185⟩,⟨95534,6,667,179,952,311,34,896,115,57,1967,471⟩,5599,1756,3149,270⟩
theorem ts10 : SoundFracSemi r10 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 525 550 g0 g0 g0loss 10512023274504005112 350980575053693112 15578112214816692192 580947631582394592 g0ok g0ok g0lossok fp e20 e21 e10 e22 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1330,438⟩ (finish auxSeed1)) 525 550 48274 1575 415800) 22 210299073859782414 := ⟨r10,225,451,t10,by decide +kernel⟩
def r11 : Suite := ⟨⟨4000,1316,115500,5700,31,1009,476,757,1068,678,1316,4⟩,986,1009,763,8,7,0,1632,213734,3761579,122726,3465072,113052,3688,⟨2309,6,667,77,30,60,11,113,24,3003400690060,524,165⟩,⟨70742,6,667,154,817,312,32,855,108,54,1776,414⟩,4739,1494,2709,235⟩
theorem ts11 : SoundFracSemi r11 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 525 550 g0 g0 g0loss 10512023274504005112 350980575053693112 15578112214816692192 580947631582394592 g0ok g0ok g0lossok fp e20 e21 e10 e22 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1330,438⟩ (finish auxSeed1)) 525 550 48274 1575 415800) 19 139984422201219418 := ⟨r11,252,533,t11,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1330,438⟩ (finish auxSeed1)) 550 234957713225406235 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1330,438⟩ (finish auxSeed1)) 525 550 48274 1575 415800) := schedule (strip auxSeed1 ⟨1330,438⟩ (finish auxSeed1)) 550 234957713225406235 87784369732179363 [⟨22,13108822,210299073859782414⟩,⟨19,100000000,139984422201219418⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1330,438⟩ (finish auxSeed1)) 525 550 48274 1575 415800) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 525 550 48274 1575 415800 234957713225406235 := ⟨auxSeed1,g3loss,g3ok,g3lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨665,220⟩ sched1_0 (WindowCoverSemantic.more ⟨665,220⟩ ⟨1330,438⟩ sched1_1 (WindowCoverSemantic.last ⟨1330,438⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5370,1685848,1728763⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 525 550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r12 : Suite := ⟨⟨5110,1682,115500,5370,31,1245,587,1014,1318,866,1682,4⟩,1222,1245,1019,7,6,0,2811,434376,5271797,171999,4839316,157888,5151,⟨3437,6,852,109,32,67,13,138,29,3003500980067,723,229⟩,⟨105328,6,852,194,851,325,35,941,121,58,2102,507⟩,7113,2254,2838,249⟩
theorem ts12 : SoundFracSemi r12 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 525 550 g1 g1 g1loss 29468380301071538544 824987286640902312 41350274919035056440 1281447425426809320 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨555,184⟩) 525 550 48274 1575 381150) 13 221987343938509998 := ⟨r12,231,658,t12,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨555,184⟩) 550 261159931044549208 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨555,184⟩) 525 550 48274 1575 381150) := schedule (strip auxSeed2 empty ⟨555,184⟩) 550 261159931044549208 4826930301601343 [⟨13,100000000,221987343938509998⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨555,184⟩) 525 550 48274 1575 381150) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r13 : Suite := ⟨⟨4555,1498,115500,5370,31,1126,547,895,1192,772,1498,4⟩,1103,1126,900,7,6,0,2029,312672,4166805,135947,3851618,125663,4099,⟨3075,6,760,98,32,68,12,131,28,3003500880068,656,207⟩,⟨94236,6,760,181,850,307,34,892,114,56,1975,474⟩,6304,1990,2845,248⟩
theorem ts13 : SoundFracSemi r13 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 525 550 g2 g2 g2loss 18204346229262588576 518588593804334736 26120326340515005720 854020083557176200 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨555,184⟩ ⟨1110,366⟩) 525 550 48274 1575 381150) 16 196579602422503211 := ⟨r13,231,579,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4555,1498,115500,5370,31,1126,532,895,1192,772,1498,4⟩,1103,1126,900,7,6,0,2115,326111,4279208,139614,3951392,128919,4206,⟨2994,6,760,97,31,67,12,129,27,3003500870067,648,205⟩,⟨91761,6,760,179,831,316,33,883,112,56,1954,468⟩,6201,1962,2807,244⟩
theorem ts14 : SoundFracSemi r14 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 525 550 g2 g2 g2loss 18204346229262588576 518588593804334736 26120326340515005720 854020083557176200 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨555,184⟩ ⟨1110,366⟩) 525 550 48274 1575 381150) 15 189318389688006262 := ⟨r14,231,594,t14,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨555,184⟩ ⟨1110,366⟩) 550 261159931044549208 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨555,184⟩ ⟨1110,366⟩) 525 550 48274 1575 381150) := schedule (strip auxSeed2 ⟨555,184⟩ ⟨1110,366⟩) 550 261159931044549208 14056525925904982 [⟨16,5888760,196579602422503211⟩,⟨15,100000000,189318389688006262⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨555,184⟩ ⟨1110,366⟩) 525 550 48274 1575 381150) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def r15 : Suite := ⟨⟨4000,1316,115500,5370,31,1002,576,789,1060,678,1316,4⟩,979,1002,796,6,5,0,1492,169043,2449643,79922,2326089,75891,2476,⟨3545,6,667,98,37,69,13,142,30,3004100880069,667,209⟩,⟨108629,6,667,192,974,335,35,955,123,59,2104,505⟩,6610,2072,3259,279⟩
theorem ts15 : SoundFracSemi r15 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 525 550 g0 g0 g0loss 10646734633193780640 325483065408541680 15578112214816692192 535874186113657632 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1110,366⟩ (finish auxSeed2)) 525 550 48274 1575 381150) 21 254512165522144218 := ⟨r15,213,426,t15,by decide +kernel⟩
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1110,366⟩ (finish auxSeed2)) 525 550 48274 1575 381150) 20 193783380652914401 := ⟨r4,228,457,t4,by decide +kernel⟩
def r16 : Suite := ⟨⟨4000,1316,115500,5370,31,1002,484,771,1060,678,1316,4⟩,979,1002,776,7,6,0,1448,222313,3292982,107437,3066691,100054,3264,⟨2637,6,667,86,31,59,12,120,26,3003500770059,579,183⟩,⟨80809,6,667,166,825,312,32,855,108,54,1848,438⟩,5422,1714,2811,243⟩
theorem ts16 : SoundFracSemi r16 550 48274 1575 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 525 550 48274 1575 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 525 550 g0 g0 g0loss 10646734633193780640 325483065408541680 15578112214816692192 535874186113657632 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1110,366⟩ (finish auxSeed2)) 525 550 48274 1575 381150) 18 165287155220854304 := ⟨r16,231,518,t16,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1110,366⟩ (finish auxSeed2)) 550 261159931044549208 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1110,366⟩ (finish auxSeed2)) 525 550 48274 1575 381150) := schedule (strip auxSeed2 ⟨1110,366⟩ (finish auxSeed2)) 550 261159931044549208 88429857564941270 [⟨21,4548449,254512165522144218⟩,⟨20,13710624,193783380652914401⟩,⟨18,100000000,165287155220854304⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1110,366⟩ (finish auxSeed2)) 525 550 48274 1575 381150) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,leaf2_2_2,trivial⟩
theorem f2 : windowSemantic d0 525 550 48274 1575 381150 261159931044549208 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨555,184⟩ sched2_0 (WindowCoverSemantic.more ⟨555,184⟩ ⟨1110,366⟩ sched2_1 (WindowCoverSemantic.last ⟨1110,366⟩ sched2_2))⟩
def stops : List Stop := [⟨570900,64318170279579345,201420933128596366⟩,⟨415800,30781390182769476,234957713225406235⟩,⟨381150,4579172363626503,261159931044549208⟩]
theorem gate : doorsSemantic d0 525 550 48274 1575 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨451239442845135160609,342929548866882889,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 525 550 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 550 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[21399],[40607,38472],[51984,50714,41792]],[(0,381150),(381150,34650),(415800,13099),(428899,34650),(463549,13099),(476648,34650),(511298,13099),(524397,34650),(559047,11853),(570900,1246),(572146,34650),(606796,11853),(618649,1246),(619895,34650),(654545,11853),(666398,1246),(667644,34650),(702294,11853),(714147,1246),(715393,34650),(750043,11853),(761896,1246),(763142,34650),(797792,11853),(809645,1246),(810891,34650),(845541,11853),(857394,1246),(858640,34650),(893290,11853),(905143,1246),(906389,34650),(941039,11853),(952892,1246),(954138,34650),(988788,11853),(1000641,1246),(1001887,34650),(1036537,11853),(1048390,1246),(1049636,34650),(1084286,11853),(1096139,1246),(1097385,34650),(1132035,11853),(1143888,1246),(1145134,34650),(1179784,11853),(1191637,1246),(1192883,34650),(1227533,11853),(1239386,1246),(1240632,34650),(1275282,11853),(1287135,1246),(1288381,34650),(1323031,11853),(1334884,1246),(1336130,34650),(1370780,11853),(1382633,1246),(1383879,34650),(1418529,11853),(1430382,1246),(1431628,34650),(1466278,11853),(1478131,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 525 550 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 525 550 48274 1575 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan525to550

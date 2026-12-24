import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan362to364
theorem fp : FracPrice 362 48111 1086 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,77106,585865,585865⟩
def g1 : Grid := ⟨6482,2132,4764,⟨6167194913,46333961192552,17097173579486,805920436453139040⟩,101211645886632⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 796328492341328256
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,7045,1820821,1825279⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 362 364 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6482 2132 1998 77106 33330320380969776576 := approveClipFast 6482 2132 1998 77106 0 4192 4328 33330320380969776576 (by decide +kernel)
theorem e1 : Band.Earn 6482 2132 1998 7045 1856615673812086728 := approveClipFast 6482 2132 1998 7045 0 2696 4328 1856615673812086728 (by decide +kernel)
theorem e2 : Band.Earn 6482 2132 1416 77106 60026521523848887384 := approveClipFast 6482 2132 1416 77106 31 2446 4910 60026521523848887384 (by decide +kernel)
theorem e3 : Band.Earn 6482 2132 1416 7045 3526747476016309848 := approveClipFast 6482 2132 1416 7045 31 2446 4910 3526747476016309848 (by decide +kernel)
def r0 : Suite := ⟨⟨6482,2132,77106,7045,45,1902,904,1479,1998,1416,2132,4⟩,1869,1902,1484,9,8,0,2631,852394,15880739,358472,13912517,314044,7088,⟨2326,6,1081,110,21,60,11,114,24,2002301000060,711,227⟩,⟨103013,6,1081,191,856,500,48,1800,200,100,2943,580⟩,6642,2132,2856,252⟩
theorem ts0 : SoundFracSemi r0 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 362 364 g1 g1 g1loss 33330320380969776576 1856615673812086728 60026521523848887384 3526747476016309848 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 362 364 48111 1086 461916) 15 164621677094119222 := ⟨r0,423,998,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 364 222177143385738355 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 362 364 48111 1086 461916) := schedule (strip auxSeed0 empty ⟨340,112⟩) 364 222177143385738355 1529950599125699 [⟨15,100000000,164621677094119222⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 362 364 48111 1086 461916) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6142,2020,4514,⟨5246547093,37349183089716,13780709612430,615598794697665792⟩,81583583069988⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 608272111370117160
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6142 2020 1903 77106 26464016266374196512 := approveClipFast 6142 2020 1903 77106 0 4002 4092 26464016266374196512 (by decide +kernel)
theorem e5 : Band.Earn 6142 2020 1903 7045 1529241974167393152 := approveClipFast 6142 2020 1903 7045 0 2924 4092 1529241974167393152 (by decide +kernel)
theorem e6 : Band.Earn 6142 2020 1342 77106 48472804164973755744 := approveClipFast 6142 2020 1342 77106 29 2319 4653 48472804164973755744 (by decide +kernel)
theorem e7 : Band.Earn 6142 2020 1342 7045 2933363386997462664 := approveClipFast 6142 2020 1342 7045 29 2319 4653 2933363386997462664 (by decide +kernel)
def r1 : Suite := ⟨⟨6142,2020,77106,7045,45,1813,891,1390,1903,1342,2020,4⟩,1780,1813,1396,9,8,0,2514,695430,13933378,314515,12251631,276553,6242,⟨2255,6,1024,104,21,59,11,111,24,2002400940059,672,215⟩,⟨99871,6,1024,187,862,500,48,1800,200,100,2919,572⟩,6193,2020,2889,254⟩
theorem ts1 : SoundFracSemi r1 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 362 364 g2 g2 g2loss 26464016266374196512 1529241974167393152 48472804164973755744 2933363386997462664 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 362 364 48111 1086 461916) 17 158529000577548589 := ⟨r1,423,922,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6142,2020,77106,7045,45,1813,863,1390,1903,1342,2020,4⟩,1780,1813,1395,9,8,0,2268,734374,14372219,324421,12623693,284952,6432,⟨2186,6,1024,104,21,57,11,111,23,2002300940057,672,215⟩,⟨96822,6,1024,185,832,500,48,1800,200,100,2907,568⟩,6186,2020,2844,250⟩
theorem ts2 : SoundFracSemi r2 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 362 364 g2 g2 g2loss 26464016266374196512 1529241974167393152 48472804164973755744 2933363386997462664 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 362 364 48111 1086 461916) 16 153754070193577079 := ⟨r2,423,950,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 364 222177143385738355 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 362 364 48111 1086 461916) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 364 222177143385738355 6628043827381104 [⟨17,5560970,158529000577548589⟩,⟨16,100000000,153754070193577079⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 362 364 48111 1086 461916) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5632,1852,4139,⟨4044861603,26403128147322,9740616261966,399084445810398816⟩,57671446322700⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 394335418705263144
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5632 1852 1757 77106 18328753376813083680 := approveClipFast 5632 1852 1757 77106 0 3706 3740 18328753376813083680 (by decide +kernel)
theorem e9 : Band.Earn 5632 1852 1757 7045 1080669584627933544 := approveClipFast 5632 1852 1757 7045 0 3266 3740 1080669584627933544 (by decide +kernel)
theorem e10 : Band.Earn 5632 1852 1230 77106 34375841042667619464 := approveClipFast 5632 1852 1230 77106 27 2125 4267 34375841042667619464 (by decide +kernel)
theorem e11 : Band.Earn 5632 1852 1230 7045 2171331660584307096 := approveClipFast 5632 1852 1230 7045 27 2125 4267 2171331660584307096 (by decide +kernel)
def r3 : Suite := ⟨⟨5632,1852,77106,7045,45,1676,842,1259,1757,1230,1852,4⟩,1643,1676,1265,9,8,0,1908,526627,11409695,257548,10099579,227975,5146,⟨2123,6,939,96,22,56,11,109,23,2002500860056,622,199⟩,⟨94009,6,939,179,893,500,48,1800,200,100,2871,556⟩,5645,1852,2927,256⟩
theorem ts3 : SoundFracSemi r3 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 362 364 g3 g3 g3loss 18328753376813083680 1080669584627933544 34375841042667619464 2171331660584307096 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1732,570⟩) 362 364 48111 1086 461916) 19 148407349353932126 := ⟨r3,417,834,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5632,1852,77106,7045,45,1676,799,1253,1757,1230,1852,4⟩,1643,1676,1259,9,8,0,2065,570512,12209986,275613,10773064,243178,5489,⟨1983,6,939,95,21,52,11,105,23,2002300860052,618,197⟩,⟨87847,6,939,174,837,500,48,1800,200,100,2841,546⟩,5632,1852,2829,247⟩
theorem ts4 : SoundFracSemi r4 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 362 364 g3 g3 g3loss 18328753376813083680 1080669584627933544 34375841042667619464 2171331660584307096 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1732,570⟩) 362 364 48111 1086 461916) 18 138947525801693207 := ⟨r4,423,877,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1732,570⟩) 364 222177143385738355 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1732,570⟩) 362 364 48111 1086 461916) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1732,570⟩) 364 222177143385738355 29833040854498781 [⟨19,5003968,148407349353932126⟩,⟨18,100000000,138947525801693207⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1732,570⟩) 362 364 48111 1086 461916) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1497 77106 8997271568573702544 := approveClipFast 4750 1562 1497 77106 0 3171 3139 8997271568573702544 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1497 7045 555729712905857760 := approveClipFast 4750 1562 1497 7045 0 3171 3139 555729712905857760 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1038 77106 17481109051333803024 := approveClipFast 4750 1562 1038 77106 22 1794 3598 17481109051333803024 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1038 7045 1183252417628435568 := approveClipFast 4750 1562 1038 7045 22 1794 3598 1183252417628435568 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,77106,7045,45,1431,685,1058,1497,1038,1562,4⟩,1398,1431,1064,8,7,0,1438,396026,7651831,172723,6899678,155745,3515,⟨1899,6,792,90,21,59,10,104,22,2002300810059,587,187⟩,⟨84098,6,792,170,825,500,48,1800,200,100,2817,538⟩,5342,1702,3015,260⟩
theorem ts5 : SoundFracSemi r5 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 362 364 g4 g4 g4loss 8997271568573702544 555729712905857760 17481109051333803024 1183252417628435568 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,570⟩ ⟨2502,822⟩) 362 364 48111 1086 461916) 21 140767396215564876 := ⟨r5,373,746,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,77106,7045,45,1431,683,1008,1497,1038,1562,4⟩,1398,1431,1015,9,8,0,1373,328901,8801362,198671,7845278,177089,3997,⟨1651,6,792,81,20,59,10,104,22,2002300730059,539,169⟩,⟨73114,6,792,157,813,500,48,1800,200,100,2739,512⟩,4750,1562,2811,243⟩
theorem ts6 : SoundFracSemi r6 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 362 364 g4 g4 g4loss 8997271568573702544 555729712905857760 17481109051333803024 1183252417628435568 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,570⟩ ⟨2502,822⟩) 362 364 48111 1086 461916) 18 115319470372811833 := ⟨r6,423,846,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1732,570⟩ ⟨2502,822⟩) 364 222177143385738355 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,570⟩ ⟨2502,822⟩) 362 364 48111 1086 461916) := schedule (strip auxSeed0 ⟨1732,570⟩ ⟨2502,822⟩) 364 222177143385738355 47656416648375093 [⟨21,13710624,140767396215564876⟩,⟨18,100000000,115319470372811833⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,570⟩ ⟨2502,822⟩) 362 364 48111 1086 461916) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1263 77106 4361393225777962464 := approveClipFast 3980 1310 1263 77106 0 2682 2621 4361393225777962464 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1263 7045 291010100884213248 := approveClipFast 3980 1310 1263 7045 0 2682 2621 291010100884213248 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 869 77106 8679143533322522016 := approveClipFast 3980 1310 869 77106 19 1500 3015 8679143533322522016 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 869 7045 621672716332093680 := approveClipFast 3980 1310 869 7045 19 1500 3015 621672716332093680 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,77106,7045,45,1209,596,903,1263,869,1310,4⟩,1176,1209,909,6,6,0,1015,278404,4206078,94942,3931120,88736,2003,⟨2035,6,664,96,21,53,11,106,23,2002400860053,619,199⟩,⟨90151,6,664,174,919,500,48,1800,200,100,2841,546⟩,5927,1906,3409,287⟩
theorem ts7 : SoundFracSemi r7 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 362 364 g0 g0 g0loss 4361393225777962464 291010100884213248 8679143533322522016 621672716332093680 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2502,822⟩ ⟨5769,1898⟩) 362 364 48111 1086 461916) 24 182547663615018241 := ⟨r7,306,613,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,77106,7045,45,1209,578,786,1263,869,1310,4⟩,1176,1209,796,9,8,0,973,164466,6192231,139776,5591451,126214,2849,⟨1383,6,664,68,20,59,10,104,22,2002300600059,461,143⟩,⟨61235,6,664,143,771,500,48,1800,200,100,2655,484⟩,3980,1310,2809,240⟩
theorem ts8 : SoundFracSemi r8 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 362 364 g0 g0 g0loss 4361393225777962464 291010100884213248 8679143533322522016 621672716332093680 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2502,822⟩ ⟨5769,1898⟩) 362 364 48111 1086 461916) 18 96708717749459852 := ⟨r8,423,846,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2502,822⟩ ⟨5769,1898⟩) 364 222177143385738355 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2502,822⟩ ⟨5769,1898⟩) 362 364 48111 1086 461916) := schedule (strip auxSeed0 ⟨2502,822⟩ ⟨5769,1898⟩) 364 222177143385738355 106362843517415589 [⟨24,24368365,182547663615018241⟩,⟨18,100000000,96708717749459852⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2502,822⟩ ⟨5769,1898⟩) 362 364 48111 1086 461916) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
def r9 : Suite := ⟨⟨3980,1310,77106,7045,45,1209,640,925,1263,869,1310,4⟩,1176,1209,931,6,5,0,966,264809,3573999,80675,3386789,76449,1725,⟨2395,6,664,97,25,62,11,116,25,2002800870062,635,203⟩,⟨106093,6,664,190,955,500,48,1800,200,100,2937,578⟩,6204,1984,3698,310⟩
theorem ts9 : SoundFracSemi r9 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 362 364 g0 g0 g0loss 4361393225777962464 291010100884213248 8679143533322522016 621672716332093680 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5769,1898⟩ (finish auxSeed0)) 362 364 48111 1086 461916) 25 219401739789396011 := ⟨r9,284,569,t9,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5769,1898⟩ (finish auxSeed0)) 362 364 48111 1086 461916) 24 182547663615018241 := ⟨r7,306,613,t7,by decide +kernel⟩
def r10 : Suite := ⟨⟨3980,1310,77106,7045,45,1209,578,814,1263,869,1310,4⟩,1176,1209,823,8,7,0,1028,193135,5747783,129743,5221426,117862,2660,⟨1490,6,664,75,20,59,10,104,22,2002300660059,497,157⟩,⟨65970,6,664,149,776,500,48,1800,200,100,2691,496⟩,4381,1384,2915,249⟩
theorem ts10 : SoundFracSemi r10 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 362 364 g0 g0 g0loss 4361393225777962464 291010100884213248 8679143533322522016 621672716332093680 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5769,1898⟩ (finish auxSeed0)) 362 364 48111 1086 461916) 20 108686910927769725 := ⟨r10,395,790,t10,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5769,1898⟩ (finish auxSeed0)) 364 222177143385738355 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5769,1898⟩ (finish auxSeed0)) 362 364 48111 1086 461916) := schedule (strip auxSeed0 ⟨5769,1898⟩ (finish auxSeed0)) 364 222177143385738355 108891404219761000 [⟨25,3847981,219401739789396011⟩,⟨24,19428704,182547663615018241⟩,⟨20,100000000,108686910927769725⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5769,1898⟩ (finish auxSeed0)) 362 364 48111 1086 461916) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,leaf0_5_2,trivial⟩
theorem f0 : windowSemantic d0 362 364 48111 1086 461916 222177143385738355 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1732,570⟩ sched0_2 (WindowCoverSemantic.more ⟨1732,570⟩ ⟨2502,822⟩ sched0_3 (WindowCoverSemantic.more ⟨2502,822⟩ ⟨5769,1898⟩ sched0_4 (WindowCoverSemantic.last ⟨5769,1898⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6379,2098,4688,⟨5877427500,43454947278750,16033998200850,743851858723471680⟩,94910415407808⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 734999021701429872
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,7045,1799343,1803779⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 362 364 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6379 2098 1970 77106 31080907152899364672 := approveClipFast 6379 2098 1970 77106 0 4137 4256 31080907152899364672 (by decide +kernel)
theorem e21 : Band.Earn 6379 2098 1970 7045 1753984925824090608 := approveClipFast 6379 2098 1970 7045 0 2765 4256 1753984925824090608 (by decide +kernel)
theorem e22 : Band.Earn 6379 2098 1393 77106 56351510554613006808 := approveClipFast 6379 2098 1393 77106 30 2406 4833 56351510554613006808 (by decide +kernel)
theorem e23 : Band.Earn 6379 2098 1393 7045 3341418655785837840 := approveClipFast 6379 2098 1393 7045 30 2406 4833 3341418655785837840 (by decide +kernel)
def r11 : Suite := ⟨⟨6379,2098,77106,7045,45,1875,892,1511,1970,1393,2098,4⟩,1842,1875,1516,8,7,0,2891,937346,13077725,295200,11625148,262412,5923,⟨2691,6,1064,120,22,60,12,121,26,2002501090060,772,247⟩,⟨119211,6,1064,208,881,500,48,1800,200,100,3045,614⟩,7527,2408,3097,271⟩
theorem ts11 : SoundFracSemi r11 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 362 364 g5 g5 g5loss 31080907152899364672 1753984925824090608 56351510554613006808 3341418655785837840 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 362 364 48111 1086 397488) 15 208424702618414626 := ⟨r11,364,983,t11,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 364 238742190888396993 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 362 364 48111 1086 397488) := schedule (strip auxSeed1 empty ⟨340,112⟩) 364 238742190888396993 1505427581633225 [⟨15,100000000,208424702618414626⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 362 364 48111 1086 397488) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨6039,1986,4438,⟨4986617692,34903193251934,12877498398338,565651513449844416⟩,76230204278808⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 558921036355922592
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 6039 1986 1874 77106 24614786929944231504 := approveClipFast 6039 1986 1874 77106 0 3944 4020 24614786929944231504 (by decide +kernel)
theorem e25 : Band.Earn 6039 1986 1874 7045 1433174399712255528 := approveClipFast 6039 1986 1874 7045 0 2993 4020 1433174399712255528 (by decide +kernel)
theorem e26 : Band.Earn 6039 1986 1319 77106 45343317721939275456 := approveClipFast 6039 1986 1319 77106 28 2279 4575 45343317721939275456 (by decide +kernel)
theorem e27 : Band.Earn 6039 1986 1319 7045 2768502085467933384 := approveClipFast 6039 1986 1319 7045 28 2279 4575 2768502085467933384 (by decide +kernel)
def r12 : Suite := ⟨⟨6039,1986,77106,7045,45,1785,883,1421,1874,1319,1986,4⟩,1752,1785,1426,8,7,0,2367,766381,11378197,256837,10155213,229231,5174,⟨2624,6,1007,114,23,59,12,119,26,2002501030059,734,235⟩,⟨116236,6,1007,203,908,500,48,1800,200,100,3015,604⟩,7062,2262,3143,274⟩
theorem ts12 : SoundFracSemi r12 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 362 364 g6 g6 g6loss 24614786929944231504 1433174399712255528 45343317721939275456 2768502085467933384 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 362 364 48111 1086 397488) 17 201455391427261489 := ⟨r12,364,902,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨6039,1986,77106,7045,45,1785,850,1421,1874,1319,1986,4⟩,1752,1785,1426,8,7,0,2510,813302,11810275,266590,10526740,237618,5363,⟨2528,6,1007,114,22,65,11,118,26,2002401030065,733,235⟩,⟨111984,6,1007,200,878,500,48,1800,200,100,2997,598⟩,7041,2258,3085,269⟩
theorem ts13 : SoundFracSemi r13 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 362 364 g6 g6 g6loss 24614786929944231504 1433174399712255528 45343317721939275456 2768502085467933384 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 362 364 48111 1086 397488) 16 193946389064075671 := ⟨r13,364,935,t13,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 364 238742190888396993 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 362 364 48111 1086 397488) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 364 238742190888396993 6428612562794359 [⟨17,5560970,201455391427261489⟩,⟨16,100000000,193946389064075671⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 362 364 48111 1086 397488) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def g7 : Grid := ⟨5529,1820,4064,⟨3834235020,24573844621060,9073544294360,364539118940761296⟩,53680532169888⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 360191705510853672
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5529 1820 1728 77106 16990085520896731632 := approveClipFast 5529 1820 1728 77106 0 3646 3668 16990085520896731632 (by decide +kernel)
theorem e29 : Band.Earn 5529 1820 1728 7045 1000236950574300936 := approveClipFast 5529 1820 1728 7045 0 3337 3668 1000236950574300936 (by decide +kernel)
theorem e30 : Band.Earn 5529 1820 1208 77106 32004930142923278832 := approveClipFast 5529 1820 1208 77106 26 2086 4188 32004930142923278832 (by decide +kernel)
theorem e31 : Band.Earn 5529 1820 1208 7045 2038694944100876856 := approveClipFast 5529 1820 1208 7045 26 2086 4188 2038694944100876856 (by decide +kernel)
def r14 : Suite := ⟨⟨5529,1820,77106,7045,45,1648,878,1284,1728,1208,1820,4⟩,1615,1648,1290,8,7,0,1895,522942,8895304,200791,8003747,180666,4078,⟨2581,6,922,104,25,66,11,119,26,2002700940065,680,217⟩,⟨114298,6,922,198,970,500,48,1800,200,100,2985,594⟩,6434,2054,3256,282⟩
theorem ts14 : SoundFracSemi r14 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 362 364 g7 g7 g7loss 16990085520896731632 1000236950574300936 32004930142923278832 2038694944100876856 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1629,536⟩) 362 364 48111 1086 397488) 20 196020049304729180 := ⟨r14,364,770,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨5529,1820,77106,7045,45,1648,834,1284,1728,1208,1820,4⟩,1615,1648,1290,8,7,0,2097,579477,9426359,212779,8461097,190990,4311,⟨2435,6,922,104,23,63,11,117,25,2002600930063,672,215⟩,⟨107859,6,922,193,925,500,48,1800,200,100,2955,584⟩,6322,2024,3163,274⟩
theorem ts15 : SoundFracSemi r15 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 362 364 g7 g7 g7loss 16990085520896731632 1000236950574300936 32004930142923278832 2038694944100876856 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1629,536⟩) 362 364 48111 1086 397488) 19 183099150423227220 := ⟨r15,364,814,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨5529,1820,77106,7045,45,1648,790,1284,1728,1208,1820,4⟩,1615,1648,1289,8,7,0,1966,636011,9957414,224766,8918447,201314,4544,⟨2305,6,922,104,22,60,11,113,24,2002400940060,674,215⟩,⟨102107,6,922,189,873,500,48,1800,200,100,2931,576⟩,6330,2020,3077,267⟩
theorem ts16 : SoundFracSemi r16 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 362 364 g7 g7 g7loss 16990085520896731632 1000236950574300936 32004930142923278832 2038694944100876856 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1629,536⟩) 362 364 48111 1086 397488) 18 173515473831265781 := ⟨r16,364,858,t16,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,278⟩ ⟨1629,536⟩) 364 238742190888396993 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1629,536⟩) 362 364 48111 1086 397488) := schedule (strip auxSeed1 ⟨850,278⟩ ⟨1629,536⟩) 364 238742190888396993 22008299612671789 [⟨20,4765341,196020049304729180⟩,⟨19,9550086,183099150423227220⟩,⟨18,100000000,173515473831265781⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1629,536⟩) 362 364 48111 1086 397488) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,leaf1_2_2,trivial⟩
def r17 : Suite := ⟨⟨4750,1562,77106,7045,45,1431,705,1068,1497,1038,1562,4⟩,1398,1431,1074,8,7,0,1413,389077,7218525,162942,6534736,147507,3329,⟨2013,6,792,90,22,53,11,106,23,2002500800053,586,187⟩,⟨89146,6,792,174,879,500,48,1800,200,100,2841,546⟩,5352,1708,3104,267⟩
theorem ts17 : SoundFracSemi r17 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 362 364 g4 g4 g4loss 8997271568573702544 555729712905857760 17481109051333803024 1183252417628435568 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1629,536⟩ ⟨2399,788⟩) 362 364 48111 1086 397488) 21 148992596345740881 := ⟨r17,363,726,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨4750,1562,77106,7045,45,1431,683,1067,1497,1038,1562,4⟩,1398,1431,1073,8,7,0,1492,411138,7470242,168624,6751297,152395,3439,⟨1945,6,792,90,21,59,10,104,22,2002400810059,587,187⟩,⟨86143,6,792,171,865,500,48,1800,200,100,2823,540⟩,5354,1706,3051,262⟩
theorem ts18 : SoundFracSemi r18 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 362 364 g4 g4 g4loss 8997271568573702544 555729712905857760 17481109051333803024 1183252417628435568 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1629,536⟩ ⟨2399,788⟩) 362 364 48111 1086 397488) 20 144084914255766617 := ⟨r18,364,748,t18,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1629,536⟩ ⟨2399,788⟩) 364 238742190888396993 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1629,536⟩ ⟨2399,788⟩) 362 364 48111 1086 397488) := schedule (strip auxSeed1 ⟨1629,536⟩ ⟨2399,788⟩) 364 238742190888396993 43384768023174101 [⟨21,4548449,148992596345740881⟩,⟨20,100000000,144084914255766617⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1629,536⟩ ⟨2399,788⟩) 362 364 48111 1086 397488) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r19 : Suite := ⟨⟨3980,1310,77106,7045,45,1209,616,913,1263,869,1310,4⟩,1176,1209,919,6,5,0,993,272344,3912399,88313,3678671,83037,1874,⟨2188,6,664,97,22,57,11,111,23,2002500870057,630,201⟩,⟨96918,6,664,183,875,500,48,1800,200,100,2895,564⟩,6092,1944,3534,297⟩
theorem ts19 : SoundFracSemi r19 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 362 364 g0 g0 g0loss 4361393225777962464 291010100884213248 8679143533322522016 621672716332093680 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2399,788⟩ ⟨5677,1868⟩) 362 364 48111 1086 397488) 24 198742513198239778 := ⟨r19,296,593,t19,by decide +kernel⟩
def r20 : Suite := ⟨⟨3980,1310,77106,7045,45,1209,578,845,1263,869,1310,4⟩,1176,1209,852,8,7,0,952,226705,5255716,118636,4811755,108614,2451,⟨1629,6,664,75,22,59,10,104,22,2002500660059,497,157⟩,⟨72146,6,664,155,852,500,48,1800,200,100,2727,508⟩,4416,1396,3049,259⟩
theorem ts20 : SoundFracSemi r20 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 362 364 g0 g0 g0loss 4361393225777962464 291010100884213248 8679143533322522016 621672716332093680 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2399,788⟩ ⟨5677,1868⟩) 362 364 48111 1086 397488) 20 118392385786889802 := ⟨r20,364,728,t20,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2399,788⟩ ⟨5677,1868⟩) 364 238742190888396993 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2399,788⟩ ⟨5677,1868⟩) 362 364 48111 1086 397488) := schedule (strip auxSeed1 ⟨2399,788⟩ ⟨5677,1868⟩) 364 238742190888396993 101354929953047377 [⟨24,16117396,198742513198239778⟩,⟨20,100000000,118392385786889802⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2399,788⟩ ⟨5677,1868⟩) 362 364 48111 1086 397488) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5677,1868⟩ (finish auxSeed1)) 362 364 48111 1086 397488) 24 198742513198239778 := ⟨r19,296,593,t19,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5677,1868⟩ (finish auxSeed1)) 362 364 48111 1086 397488) 20 118392385786889802 := ⟨r20,364,728,t20,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5677,1868⟩ (finish auxSeed1)) 364 238742190888396993 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5677,1868⟩ (finish auxSeed1)) 362 364 48111 1086 397488) := schedule (strip auxSeed1 ⟨5677,1868⟩ (finish auxSeed1)) 364 238742190888396993 116728992361152542 [⟨24,16117396,198742513198239778⟩,⟨20,100000000,118392385786889802⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5677,1868⟩ (finish auxSeed1)) 362 364 48111 1086 397488) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 362 364 48111 1086 397488 238742190888396993 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,278⟩ sched1_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1629,536⟩ sched1_2 (WindowCoverSemantic.more ⟨1629,536⟩ ⟨2399,788⟩ sched1_3 (WindowCoverSemantic.more ⟨2399,788⟩ ⟨5677,1868⟩ sched1_4 (WindowCoverSemantic.last ⟨5677,1868⟩ sched1_5)))))⟩
def g8 : Grid := ⟨6241,2054,4587,⟨5511128560,39868750479768,14719045038516,667579450741716576⟩,87078536462940⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 659622648144291624
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,6250,1705669,1709712⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 362 364 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 6241 2054 1902 77106 29827862484088577328 := approveClipFast 6241 2054 1902 77106 0 3970 4189 29827862484088577328 (by decide +kernel)
theorem e33 : Band.Earn 6241 2054 1902 6250 1333067396509462680 := approveClipFast 6241 2054 1902 6250 0 2064 4189 1333067396509462680 (by decide +kernel)
theorem e34 : Band.Earn 6241 2054 1363 77106 51731852493689342136 := approveClipFast 6241 2054 1363 77106 30 2353 4728 51731852493689342136 (by decide +kernel)
theorem e35 : Band.Earn 6241 2054 1363 6250 2600195235856955928 := approveClipFast 6241 2054 1363 6250 30 2034 4728 2600195235856955928 (by decide +kernel)
def r21 : Suite := ⟨⟨6241,2054,77106,6250,45,1810,862,1491,1902,1363,2054,4⟩,1777,1810,1495,7,6,0,2410,939866,10503518,237093,9485021,214103,4832,⟨3142,6,1041,132,24,70,12,132,28,2002601200070,849,271⟩,⟨139170,6,1041,227,923,500,48,1800,200,100,3159,652⟩,8713,2782,3185,278⟩
theorem ts21 : SoundFracSemi r21 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 362 364 g8 g8 g8loss 29827862484088577328 1333067396509462680 51731852493689342136 2600195235856955928 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 362 364 48111 1086 348348) 14 241832712326034924 := ⟨r21,319,948,t21,by decide +kernel⟩
def r22 : Suite := ⟨⟨6241,2054,77106,6250,45,1810,860,1491,1902,1363,2054,4⟩,1777,1810,1495,7,6,0,2418,942849,10526477,237612,9505032,214555,4843,⟨3135,6,1041,132,23,69,12,131,28,2002601200069,851,271⟩,⟨138866,6,1041,226,931,500,48,1800,200,100,3153,650⟩,8737,2784,3182,278⟩
theorem ts22 : SoundFracSemi r22 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 362 364 g8 g8 g8loss 29827862484088577328 1333067396509462680 51731852493689342136 2600195235856955928 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 362 364 48111 1086 348348) 13 241614088327296111 := ⟨r22,319,950,t22,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 364 264096447205078230 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 362 364 48111 1086 348348) := schedule (strip auxSeed2 empty ⟨340,112⟩) 364 264096447205078230 1787156404080523 [⟨14,6675925,241832712326034924⟩,⟨13,100000000,241614088327296111⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 362 364 48111 1086 348348) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def g9 : Grid := ⟨5901,1942,4337,⟨4658729904,31866022589976,11763914698476,504533266203312288⟩,69597486109872⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 498519678021388704
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5901 1942 1810 77106 23412165310414387800 := approveClipFast 5901 1942 1810 77106 0 3789 3949 23412165310414387800 (by decide +kernel)
theorem e37 : Band.Earn 5901 1942 1810 6250 1123454185284222936 := approveClipFast 5901 1942 1810 6250 0 2292 3949 1123454185284222936 (by decide +kernel)
theorem e38 : Band.Earn 5901 1942 1289 77106 41421834570287527344 := approveClipFast 5901 1942 1289 77106 28 2226 4470 41421834570287527344 (by decide +kernel)
theorem e39 : Band.Earn 5901 1942 1289 6250 2117984908207370544 := approveClipFast 5901 1942 1289 6250 28 2226 4470 2117984908207370544 (by decide +kernel)
def r23 : Suite := ⟨⟨5901,1942,77106,6250,45,1722,819,1403,1810,1289,1942,4⟩,1689,1722,1407,7,6,0,2107,821257,9492390,214269,8595530,194025,4379,⟨2939,6,984,125,23,65,12,127,27,2002601130065,802,257⟩,⟨130160,6,984,218,912,500,48,1800,200,100,3105,634⟩,8079,2590,3168,275⟩
theorem ts23 : SoundFracSemi r23 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 362 364 g9 g9 g9loss 23412165310414387800 1123454185284222936 41421834570287527344 2117984908207370544 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 362 364 48111 1086 348348) 15 222766982829837498 := ⟨r23,319,903,t23,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 364 264096447205078230 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 362 364 48111 1086 348348) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 364 264096447205078230 9078575845273982 [⟨15,100000000,222766982829837498⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 362 364 48111 1086 348348) (by decide +kernel) ⟨leaf2_1_0,trivial⟩
def g10 : Grid := ⟨5391,1774,3962,⟨3552390720,22198275464928,8194138435816,321114517935340992⟩,48480009544572⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 317287232588689968
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5391 1774 1667 77106 15935096534996353032 := approveClipFast 5391 1774 1667 77106 0 3502 3594 15935096534996353032 (by decide +kernel)
theorem e41 : Band.Earn 5391 1774 1667 6250 816343567054079112 := approveClipFast 5391 1774 1667 6250 0 2634 3594 816343567054079112 (by decide +kernel)
theorem e42 : Band.Earn 5391 1774 1178 77106 28926187351930296144 := approveClipFast 5391 1774 1178 77106 26 2035 4083 28926187351930296144 (by decide +kernel)
theorem e43 : Band.Earn 5391 1774 1178 6250 1555881110043268176 := approveClipFast 5391 1774 1178 6250 26 2035 4083 1555881110043268176 (by decide +kernel)
def r24 : Suite := ⟨⟨5391,1774,77106,6250,45,1588,816,1269,1667,1178,1774,4⟩,1555,1588,1274,7,6,0,1783,576522,7423398,167566,6776738,152969,3452,⟨2865,6,899,114,25,64,12,124,27,2002801030064,739,237⟩,⟨126886,6,899,211,969,500,48,1800,200,100,3063,620⟩,7290,2338,3273,282⟩
theorem ts24 : SoundFracSemi r24 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 362 364 g10 g10 g10loss 15935096534996353032 816343567054079112 28926187351930296144 1555881110043268176 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 362 364 48111 1086 348348) 18 213947761287265175 := ⟨r24,319,772,t24,by decide +kernel⟩
def r25 : Suite := ⟨⟨5391,1774,77106,6250,45,1588,756,1269,1667,1178,1774,4⟩,1555,1588,1274,7,6,0,2017,652714,8026100,181171,7303420,164858,3721,⟨2650,6,899,114,23,60,12,120,26,2002601030060,735,235⟩,⟨117357,6,899,204,912,500,48,1800,200,100,3021,606⟩,7211,2306,3148,272⟩
theorem ts25 : SoundFracSemi r25 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 362 364 g10 g10 g10loss 15935096534996353032 816343567054079112 28926187351930296144 1555881110043268176 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 362 364 48111 1086 348348) 16 196427683723918734 := ⟨r25,319,832,t25,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 364 264096447205078230 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 362 364 48111 1086 348348) := schedule (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 364 264096447205078230 23536471241866527 [⟨18,10561466,213947761287265175⟩,⟨16,100000000,196427683723918734⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 362 364 48111 1086 348348) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1482 77106 9334866242169602208 := approveClipFast 4750 1562 1482 77106 0 3126 3154 9334866242169602208 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1482 6250 481387173294023712 := approveClipFast 4750 1562 1482 6250 0 3063 3154 481387173294023712 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 1038 6250 998316490025407248 := approveClipFast 4750 1562 1038 6250 22 1794 3598 998316490025407248 (by decide +kernel)
def r26 : Suite := ⟨⟨4750,1562,77106,6250,45,1413,773,1094,1482,1038,1562,4⟩,1380,1413,1101,7,6,0,1472,352554,5411248,122147,4998926,112839,2547,⟨2685,6,792,101,27,60,12,121,26,2003000910060,664,211⟩,⟨118920,6,792,201,1017,500,48,1800,200,100,3003,600⟩,6400,2034,3377,288⟩
theorem ts26 : SoundFracSemi r26 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t26 : PreparedSemantic r26 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r26 362 364 g4 g4 g4loss 9334866242169602208 481387173294023712 17481109051333803024 998316490025407248 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts26.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 362 364 48111 1086 348348) 21 197725552232261151 := ⟨r26,319,640,t26,by decide +kernel⟩
def r27 : Suite := ⟨⟨4750,1562,77106,6250,45,1413,674,1094,1482,1038,1562,4⟩,1380,1413,1099,7,6,0,1428,460948,6293792,142068,5772184,130294,2941,⟨2308,6,792,101,23,60,11,113,24,2002500910060,656,209⟩,⟨102245,6,792,188,898,500,48,1800,200,100,2925,574⟩,6258,1994,3131,268⟩
theorem ts27 : SoundFracSemi r27 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t27 : PreparedSemantic r27 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r27 362 364 g4 g4 g4loss 9334866242169602208 481387173294023712 17481109051333803024 998316490025407248 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts27.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 362 364 48111 1086 348348) 18 168153522894173603 := ⟨r27,319,739,t27,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 364 264096447205078230 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 362 364 48111 1086 348348) := schedule (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 364 264096447205078230 38010937543685070 [⟨21,13710624,197725552232261151⟩,⟨18,100000000,168153522894173603⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 362 364 48111 1086 348348) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1251 77106 4522340930361931368 := approveClipFast 3980 1310 1251 77106 0 2646 2633 4522340930361931368 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1251 6250 253608759503097768 := approveClipFast 3980 1310 1251 6250 0 2646 2633 253608759503097768 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 869 6250 530242544060681760 := approveClipFast 3980 1310 869 6250 19 1500 3015 530242544060681760 (by decide +kernel)
def r28 : Suite := ⟨⟨3980,1310,77106,6250,45,1197,646,922,1251,869,1310,4⟩,1164,1197,929,6,5,0,1072,255645,3296250,74405,3144272,70975,1602,⟨2597,6,664,97,27,59,12,119,26,2003000870059,638,203⟩,⟨115034,6,664,197,1024,500,48,1800,200,100,2979,592⟩,6279,1998,3627,303⟩
theorem ts28 : SoundFracSemi r28 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t28 : PreparedSemantic r28 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r28 362 364 g0 g0 g0loss 4522340930361931368 253608759503097768 8679143533322522016 530242544060681760 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts28.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 362 364 48111 1086 348348) 23 211070113076162689 := ⟨r28,275,551,t28,by decide +kernel⟩
def r29 : Suite := ⟨⟨3980,1310,77106,6250,45,1197,572,878,1251,869,1310,4⟩,1164,1197,884,7,6,0,983,269826,4451488,100482,4135514,93350,2107,⟨1923,6,664,85,22,59,10,104,22,2002500760059,557,177⟩,⟨85180,6,664,170,861,500,48,1800,200,100,2817,538⟩,5154,1638,3121,264⟩
theorem ts29 : SoundFracSemi r29 364 48111 1086 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t29 : PreparedSemantic r29 362 364 48111 1086 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r29 362 364 g0 g0 g0loss 4522340930361931368 253608759503097768 8679143533322522016 530242544060681760 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts29.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 362 364 48111 1086 348348) 21 137185463332467662 := ⟨r29,319,638,t29,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 364 264096447205078230 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 362 364 48111 1086 348348) := schedule (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 364 264096447205078230 107408396671410347 [⟨23,8351133,211070113076162689⟩,⟨21,100000000,137185463332467662⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 362 364 48111 1086 348348) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 362 364 48111 1086 348348) 23 211070113076162689 := ⟨r28,275,551,t28,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 362 364 48111 1086 348348) 21 137185463332467662 := ⟨r29,319,638,t29,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 364 264096447205078230 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 362 364 48111 1086 348348) := schedule (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 364 264096447205078230 123708279267099154 [⟨23,8351133,211070113076162689⟩,⟨21,100000000,137185463332467662⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 362 364 48111 1086 348348) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 362 364 48111 1086 348348 264096447205078230 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched2_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1491,492⟩ sched2_2 (WindowCoverSemantic.more ⟨1491,492⟩ ⟨2261,744⟩ sched2_3 (WindowCoverSemantic.more ⟨2261,744⟩ ⟨5554,1828⟩ sched2_4 (WindowCoverSemantic.last ⟨5554,1828⟩ sched2_5)))))⟩
def stops : List Stop := [⟨461916,43628488017313356,222177143385738355⟩,⟨397488,27063440514654718,238742190888396993⟩,⟨348348,1709184197973481,264096447205078230⟩]
theorem gate : doorsSemantic d0 362 364 48111 1086 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443603359810191525001,338670513190327501,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 362 364 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 364 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[15426],[39113,38267],[45906,45295,33172]],[(0,348348),(348348,47749),(396097,1391),(397488,46358),(443846,1391),(445237,16679),(461916,29679),(491595,1391),(492986,16679),(509665,29679),(539344,1391),(540735,16679),(557414,29679),(587093,1391),(588484,16679),(605163,29679),(634842,1391),(636233,16679),(652912,29679),(682591,1391),(683982,16679),(700661,29679),(730340,1391),(731731,16679),(748410,29679),(778089,1391),(779480,16679),(796159,29679),(825838,1391),(827229,16679),(843908,29679),(873587,1391),(874978,16679),(891657,29679),(921336,1391),(922727,16679),(939406,29679),(969085,1391),(970476,16679),(987155,29679),(1016834,1391),(1018225,16679),(1034904,29679),(1064583,1391),(1065974,16679),(1082653,29679),(1112332,1391),(1113723,16679),(1130402,29679),(1160081,1391),(1161472,16679),(1178151,29679),(1207830,1391),(1209221,16679),(1225900,29679),(1255579,1391),(1256970,16679),(1273649,29679),(1303328,1391),(1304719,16679),(1321398,29679),(1351077,1391),(1352468,16679),(1369147,29679),(1398826,1391),(1400217,16679),(1416896,29679),(1446575,1391),(1447966,16679),(1464645,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 362 364 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 362 364 48111 1086 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan362to364

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan403to409
theorem fp : FracPrice 403 48152 1209 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,85839,585775,585775⟩
def g1 : Grid := ⟨6195,2038,4553,⟨5386150800,38675286684600,14273363110580,642902398581961632⟩,84474793948932⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 635246397313708128
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6758,1826769,1839586⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 403 409 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6195 2038 1816 85839 36131919376321499688 := approveClipFast 6195 2038 1816 85839 0 3726 4230 36131919376321499688 (by decide +kernel)
theorem e1 : Band.Earn 6195 2038 1816 6758 1736514506764384056 := approveClipFast 6195 2038 1816 6758 0 2602 4230 1736514506764384056 (by decide +kernel)
theorem e2 : Band.Earn 6195 2038 1285 85839 58286450053697613840 := approveClipFast 6195 2038 1285 85839 57 2133 4761 58286450053697613840 (by decide +kernel)
theorem e3 : Band.Earn 6195 2038 1285 6758 2997182565214103952 := approveClipFast 6195 2038 1285 6758 57 2133 4761 2997182565214103952 (by decide +kernel)
def r0 : Suite := ⟨⟨6195,2038,85839,6758,40,1722,816,1339,1816,1285,2038,4⟩,1693,1722,1344,9,8,0,2684,702089,13202003,331475,11304702,283838,7126,⟨2443,6,1033,105,23,63,11,117,25,2002600950063,684,217⟩,⟨97285,6,1033,185,842,500,48,1800,200,100,2907,568⟩,6195,2038,2780,248⟩
theorem ts0 : SoundFracSemi r0 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 403 409 g1 g1 g1loss 36131919376321499688 1736514506764384056 58286450053697613840 2997182565214103952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 403 409 48152 1209 469941) 15 168324264339344506 := ⟨r0,383,906,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 409 214278529026447725 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 403 409 48152 1209 469941) := schedule (strip auxSeed0 empty ⟨340,112⟩) 409 214278529026447725 1462620430538132 [⟨15,100000000,168324264339344506⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 403 409 48152 1209 469941) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨5855,1926,4303,⟨4547045328,30857823358584,11387434917372,484825952108644320⟩,67397977236360⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 479053559939736576
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 5855 1926 1726 85839 28465563537861387264 := approveClipFast 5855 1926 1726 85839 0 3551 3988 28465563537861387264 (by decide +kernel)
theorem e5 : Band.Earn 5855 1926 1726 6758 1400832714606870168 := approveClipFast 5855 1926 1726 6758 0 2830 3988 1400832714606870168 (by decide +kernel)
theorem e6 : Band.Earn 5855 1926 1214 85839 46594936705895604360 := approveClipFast 5855 1926 1214 85839 54 2015 4500 46594936705895604360 (by decide +kernel)
theorem e7 : Band.Earn 5855 1926 1214 6758 2467994160943702728 := approveClipFast 5855 1926 1214 6758 54 2015 4500 2467994160943702728 (by decide +kernel)
def r1 : Suite := ⟨⟨5855,1926,85839,6758,40,1638,806,1255,1726,1214,1926,4⟩,1609,1638,1261,9,8,0,2532,565143,11488371,288449,9875029,247942,6225,⟨2370,6,976,99,24,61,11,116,25,2002600900061,653,205⟩,⟨94368,6,976,181,854,500,48,1800,200,100,2883,560⟩,5855,1926,2817,250⟩
theorem ts1 : SoundFracSemi r1 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 403 409 g2 g2 g2loss 28465563537861387264 1400832714606870168 46594936705895604360 2467994160943702728 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 403 409 48152 1209 469941) 17 162943501679108816 := ⟨r1,383,832,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨5855,1926,85839,6758,40,1638,777,1255,1726,1214,1926,4⟩,1609,1638,1260,9,8,0,2302,601563,11903229,298866,10219199,256583,6442,⟨2287,6,976,99,23,59,11,112,24,2002500910059,655,205⟩,⟨91079,6,976,178,834,500,48,1800,200,100,2865,554⟩,5855,1926,2767,246⟩
theorem ts2 : SoundFracSemi r2 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 403 409 g2 g2 g2loss 28465563537861387264 1400832714606870168 46594936705895604360 2467994160943702728 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 403 409 48152 1209 469941) 16 157397647862836780 := ⟨r2,383,861,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 409 214278529026447725 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 403 409 48152 1209 469941) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 409 214278529026447725 6332432898608985 [⟨17,5560970,162943501679108816⟩,⟨16,100000000,157397647862836780⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 403 409 48152 1209 469941) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5345,1758,3928,⟨3459244800,21430390537600,7907419844720,307405958110593408⟩,46804838661300⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 303746436595825728
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5345 1758 1588 85839 19415814085551689640 := approveClipFast 5345 1758 1588 85839 0 3278 3629 19415814085551689640 (by decide +kernel)
theorem e9 : Band.Earn 5345 1758 1588 6758 957556270480271760 := approveClipFast 5345 1758 1588 6758 0 3172 3629 957556270480271760 (by decide +kernel)
theorem e10 : Band.Earn 5345 1758 1108 85839 32446954046288640888 := approveClipFast 5345 1758 1108 85839 49 1838 4109 32446954046288640888 (by decide +kernel)
theorem e11 : Band.Earn 5345 1758 1108 6758 1793440443155551416 := approveClipFast 5345 1758 1108 6758 49 1838 4109 1793440443155551416 (by decide +kernel)
def r3 : Suite := ⟨⟨5345,1758,85839,6758,40,1509,756,1133,1588,1108,1758,4⟩,1480,1509,1139,9,8,0,1925,428609,9339454,234494,8083170,202952,5095,⟨2217,6,891,91,24,58,11,113,24,2002700820058,602,191⟩,⟨88291,6,891,173,879,500,48,1800,200,100,2835,544⟩,5345,1758,2852,252⟩
theorem ts3 : SoundFracSemi r3 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 403 409 g3 g3 g3loss 19415814085551689640 957556270480271760 32446954046288640888 1793440443155551416 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1445,476⟩) 403 409 48152 1209 469941) 19 151856226608210133 := ⟨r3,376,753,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5345,1758,85839,6758,40,1509,716,1126,1588,1108,1758,4⟩,1480,1509,1132,9,8,0,2078,463150,10054124,252438,8670931,217709,5466,⟨2060,6,891,91,22,54,11,106,23,2002400840054,607,189⟩,⟨82015,6,891,168,812,500,48,1800,200,100,2805,534⟩,5345,1758,2748,243⟩
theorem ts4 : SoundFracSemi r4 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 403 409 g3 g3 g3loss 19415814085551689640 957556270480271760 32446954046288640888 1793440443155551416 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1445,476⟩) 403 409 48152 1209 469941) 17 141479876640121342 := ⟨r4,383,793,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1445,476⟩) 409 214278529026447725 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1445,476⟩) 403 409 48152 1209 469941) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1445,476⟩) 409 214278529026447725 18558123960922418 [⟨19,10030284,151856226608210133⟩,⟨17,100000000,141479876640121342⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1445,476⟩) 403 409 48152 1209 469941) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1422 85839 11895800138478311688 := approveClipFast 4750 1562 1422 85839 0 2946 3214 11895800138478311688 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1422 6758 618636033953422776 := approveClipFast 4750 1562 1422 6758 0 2946 3214 618636033953422776 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 985 85839 20291171321049597216 := approveClipFast 4750 1562 985 85839 43 1635 3651 20291171321049597216 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 985 6758 1175604095595113064 := approveClipFast 4750 1562 985 6758 43 1635 3651 1175604095595113064 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,85839,6758,40,1353,679,1016,1422,985,1562,4⟩,1324,1353,1022,8,7,0,1547,343711,6607542,165902,5814899,146000,3665,⟨2199,6,792,90,24,57,11,112,23,2002700810057,595,189⟩,⟨87556,6,792,173,854,500,48,1800,200,100,2835,544⟩,5302,1684,3013,263⟩
theorem ts5 : SoundFracSemi r5 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 403 409 g4 g4 g4loss 11895800138478311688 618636033953422776 20291171321049597216 1175604095595113064 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1445,476⟩ ⟨2215,728⟩) 403 409 48152 1209 469941) 21 158729635989266208 := ⟨r5,337,674,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,85839,6758,40,1353,643,970,1422,985,1562,4⟩,1324,1353,977,9,8,0,1646,318456,8017332,201299,6960888,174773,4388,⟨1812,6,792,81,22,59,10,104,22,2002400750059,551,170⟩,⟨72160,6,792,156,807,500,48,1800,200,100,2733,510⟩,4750,1562,2735,240⟩
theorem ts6 : SoundFracSemi r6 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 403 409 g4 g4 g4loss 11895800138478311688 618636033953422776 20291171321049597216 1175604095595113064 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1445,476⟩ ⟨2215,728⟩) 403 409 48152 1209 469941) 18 124244251479840095 := ⟨r6,383,766,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1445,476⟩ ⟨2215,728⟩) 409 214278529026447725 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1445,476⟩ ⟨2215,728⟩) 403 409 48152 1209 469941) := schedule (strip auxSeed0 ⟨1445,476⟩ ⟨2215,728⟩) 409 214278529026447725 36293545610225070 [⟨21,13710624,158729635989266208⟩,⟨18,100000000,124244251479840095⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1445,476⟩ ⟨2215,728⟩) 403 409 48152 1209 469941) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1203 85839 5749467208185955968 := approveClipFast 3980 1310 1203 85839 0 2502 2681 5749467208185955968 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1203 6758 324104699200253832 := approveClipFast 3980 1310 1203 6758 0 2502 2681 324104699200253832 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 825 85839 10063214400119080536 := approveClipFast 3980 1310 825 85839 37 1368 3059 10063214400119080536 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 825 6758 617690489908656096 := approveClipFast 3980 1310 825 6758 37 1368 3059 617690489908656096 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,85839,6758,40,1146,591,869,1203,825,1310,4⟩,1117,1146,875,6,6,0,1097,242705,3661081,91922,3334100,83712,2101,⟨2338,6,664,97,24,61,11,114,24,2002600890061,645,201⟩,⟨93113,6,664,176,981,500,48,1800,200,100,2853,550⟩,6064,1890,3393,290⟩
theorem ts7 : SoundFracSemi r7 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 403 409 g0 g0 g0loss 5749467208185955968 324104699200253832 10063214400119080536 617690489908656096 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2215,728⟩ ⟨5514,1814⟩) 403 409 48152 1209 469941) 24 206616970007148687 := ⟨r7,277,555,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,85839,6758,40,1146,552,849,1203,825,1310,4⟩,1117,1146,855,7,6,0,1143,253274,4249431,106694,3825855,96059,2411,⟨2015,6,664,85,24,53,11,106,23,2002700760053,559,179⟩,⟨80221,6,664,165,834,500,48,1800,200,100,2787,528⟩,5022,1608,3149,271⟩
theorem ts8 : SoundFracSemi r8 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 403 409 g0 g0 g0loss 5749467208185955968 324104699200253832 10063214400119080536 617690489908656096 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2215,728⟩ ⟨5514,1814⟩) 403 409 48152 1209 469941) 23 157323843383390473 := ⟨r8,297,594,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨3980,1310,85839,6758,40,1146,545,770,1203,825,1310,4⟩,1117,1146,779,9,8,0,1149,174228,5569554,139840,4900090,123031,3089,⟨1537,6,664,68,23,59,10,104,22,2002500610059,467,143⟩,⟨61207,6,664,143,769,500,48,1800,200,100,2655,484⟩,3980,1310,2750,239⟩
theorem ts9 : SoundFracSemi r9 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 403 409 g0 g0 g0loss 5749467208185955968 324104699200253832 10063214400119080536 617690489908656096 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2215,728⟩ ⟨5514,1814⟩) 403 409 48152 1209 469941) 19 105162063952652071 := ⟨r9,376,752,t9,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2215,728⟩ ⟨5514,1814⟩) 409 214278529026447725 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2215,728⟩ ⟨5514,1814⟩) 403 409 48152 1209 469941) := schedule (strip auxSeed0 ⟨2215,728⟩ ⟨5514,1814⟩) 409 214278529026447725 92955679621145496 [⟨24,4002052,206616970007148687⟩,⟨23,20221098,157323843383390473⟩,⟨19,100000000,105162063952652071⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2215,728⟩ ⟨5514,1814⟩) 403 409 48152 1209 469941) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,leaf0_4_2,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5514,1814⟩ (finish auxSeed0)) 403 409 48152 1209 469941) 24 206616970007148687 := ⟨r7,277,555,t7,by decide +kernel⟩
def r10 : Suite := ⟨⟨3980,1310,85839,6758,40,1146,545,763,1203,825,1310,4⟩,1117,1146,772,9,8,0,1105,167299,5681863,142660,4991281,125321,3146,⟨1507,6,664,68,22,59,10,104,22,2002400620059,473,144⟩,⟨59997,6,664,141,799,500,48,1800,200,100,2643,480⟩,3980,1310,2723,236⟩
theorem ts10 : SoundFracSemi r10 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 403 409 g0 g0 g0loss 5749467208185955968 324104699200253832 10063214400119080536 617690489908656096 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5514,1814⟩ (finish auxSeed0)) 403 409 48152 1209 469941) 18 103329112433160151 := ⟨r10,383,766,t10,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5514,1814⟩ (finish auxSeed0)) 409 214278529026447725 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5514,1814⟩ (finish auxSeed0)) 403 409 48152 1209 469941) := schedule (strip auxSeed0 ⟨5514,1814⟩ (finish auxSeed0)) 409 214278529026447725 107038620181710488 [⟨24,24368365,206616970007148687⟩,⟨18,100000000,103329112433160151⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5514,1814⟩ (finish auxSeed0)) 403 409 48152 1209 469941) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 403 409 48152 1209 469941 214278529026447725 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1445,476⟩ sched0_2 (WindowCoverSemantic.more ⟨1445,476⟩ ⟨2215,728⟩ sched0_3 (WindowCoverSemantic.more ⟨2215,728⟩ ⟨5514,1814⟩ sched0_4 (WindowCoverSemantic.last ⟨5514,1814⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6092,2004,4477,⟨5121591819,36163896846974,13345836811162,591175606921341120⟩,78978543102972⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 584136987203996232
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,6758,1804735,1817481⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 403 409 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6092 2004 1789 85839 33648872441667074064 := approveClipFast 6092 2004 1789 85839 0 3674 4157 33648872441667074064 (by decide +kernel)
theorem e21 : Band.Earn 6092 2004 1789 6758 1631730605713153488 := approveClipFast 6092 2004 1789 6758 0 2671 4157 1631730605713153488 (by decide +kernel)
theorem e22 : Band.Earn 6092 2004 1263 85839 54550453533290366904 := approveClipFast 6092 2004 1263 85839 56 2096 4683 54550453533290366904 (by decide +kernel)
theorem e23 : Band.Earn 6092 2004 1263 6758 2830953890946682152 := approveClipFast 6092 2004 1263 6758 56 2096 4683 2830953890946682152 (by decide +kernel)
def r11 : Suite := ⟨⟨6092,2004,85839,6758,40,1697,805,1369,1789,1263,2004,4⟩,1668,1697,1374,8,7,0,2957,773972,10811606,271457,9393917,235862,5922,⟨2837,6,1016,115,24,63,12,127,27,2002701050063,754,237⟩,⟨112955,6,1016,201,880,500,48,1800,200,100,3003,600⟩,7108,2234,3021,268⟩
theorem ts11 : SoundFracSemi r11 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 403 409 g5 g5 g5loss 33648872441667074064 1631730605713153488 54550453533290366904 2830953890946682152 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 403 409 48152 1209 402456) 15 211801057256178745 := ⟨r11,328,892,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨6092,2004,85839,6758,40,1697,804,1369,1789,1263,2004,4⟩,1668,1697,1374,8,7,0,2962,775342,10824133,271772,9404448,236126,5928,⟨2833,6,1016,115,24,63,12,127,27,2002701050063,754,237⟩,⟨112824,6,1016,201,878,500,48,1800,200,100,3003,600⟩,7108,2234,3019,267⟩
theorem ts12 : SoundFracSemi r12 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 403 409 g5 g5 g5loss 33648872441667074064 1631730605713153488 54550453533290366904 2830953890946682152 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 403 409 48152 1209 402456) 14 211561775352946642 := ⟨r12,328,893,t12,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 409 231419765789099055 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 403 409 48152 1209 402456) := schedule (strip auxSeed1 empty ⟨340,112⟩) 409 231419765789099055 1438080618998593 [⟨15,6257659,211801057256178745⟩,⟨14,100000000,211561775352946642⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 403 409 48152 1209 402456) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def g6 : Grid := ⟨5752,1892,4228,⟨4310960863,28740771612762,10605593305626,443632392971310048⟩,62800144274736⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 438350662602784872
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5752 1892 1698 85839 26429932928488901184 := approveClipFast 5752 1892 1698 85839 0 3495 3916 26429932928488901184 (by decide +kernel)
theorem e25 : Band.Earn 5752 1892 1698 6758 1305496640210365080 := approveClipFast 5752 1892 1698 6758 0 2899 3916 1305496640210365080 (by decide +kernel)
theorem e26 : Band.Earn 5752 1892 1193 85839 43410244836520428552 := approveClipFast 5752 1892 1193 85839 53 1980 4421 43410244836520428552 (by decide +kernel)
theorem e27 : Band.Earn 5752 1892 1193 6758 2319377504283310752 := approveClipFast 5752 1892 1193 6758 53 1980 4421 2319377504283310752 (by decide +kernel)
def r13 : Suite := ⟨⟨5752,1892,85839,6758,40,1612,764,1284,1698,1193,1892,4⟩,1583,1612,1289,8,7,0,2559,669418,9737565,244490,8483264,212997,5347,⟨2651,6,959,108,24,60,12,120,26,2002700980060,705,225⟩,⟨105550,6,959,193,872,500,48,1800,200,100,2955,584⟩,6532,2086,3006,265⟩
theorem ts13 : SoundFracSemi r13 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 403 409 g6 g6 g6loss 26429932928488901184 1305496640210365080 43410244836520428552 2319377504283310752 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 403 409 48152 1209 402456) 16 195023046591832914 := ⟨r13,328,848,t13,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 409 231419765789099055 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 403 409 48152 1209 402456) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 409 231419765789099055 7389075817072136 [⟨16,100000000,195023046591832914⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 403 409 48152 1209 402456) (by decide +kernel) ⟨leaf1_1_0,trivial⟩
def g7 : Grid := ⟨5242,1724,3853,⟨3262832989,19823885878424,7314185707122,278891042303112096⟩,43315892336688⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 275571129693818496
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5242 1724 1560 85839 17887796309823728256 := approveClipFast 5242 1724 1560 85839 0 3223 3556 17887796309823728256 (by decide +kernel)
theorem e29 : Band.Earn 5242 1724 1560 6758 880326624211271352 := approveClipFast 5242 1724 1560 6758 0 3223 3556 880326624211271352 (by decide +kernel)
theorem e30 : Band.Earn 5242 1724 1087 85839 30022351644117258072 := approveClipFast 5242 1724 1087 85839 48 1804 4029 30022351644117258072 (by decide +kernel)
theorem e31 : Band.Earn 5242 1724 1087 6758 1673160317680171104 := approveClipFast 5242 1724 1087 6758 48 1804 4029 1673160317680171104 (by decide +kernel)
def r14 : Suite := ⟨⟨5242,1724,85839,6758,40,1482,747,1154,1560,1087,1724,4⟩,1453,1482,1160,8,7,0,2114,471192,7704820,193452,6759955,169728,4261,⟨2535,6,874,99,26,65,11,118,26,2002900890065,649,207⟩,⟨100941,6,874,186,912,500,48,1800,200,100,2913,570⟩,5906,1884,3079,270⟩
theorem ts14 : SoundFracSemi r14 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 403 409 g7 g7 g7loss 17887796309823728256 880326624211271352 30022351644117258072 1673160317680171104 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1342,442⟩) 403 409 48152 1209 402456) 19 184565095517469870 := ⟨r14,328,735,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨5242,1724,85839,6758,40,1482,703,1154,1560,1087,1724,4⟩,1453,1482,1159,8,7,0,1999,522007,8184956,205507,7164591,179888,4516,⟨2386,6,874,99,24,62,11,116,25,2002600900062,653,205⟩,⟨95020,6,874,182,849,500,48,1800,200,100,2889,562⟩,5927,1862,2987,262⟩
theorem ts15 : SoundFracSemi r15 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 403 409 g7 g7 g7loss 17887796309823728256 880326624211271352 30022351644117258072 1673160317680171104 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1342,442⟩) 403 409 48152 1209 402456) 17 173311772351762549 := ⟨r15,328,779,t15,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1342,442⟩) 409 231419765789099055 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1342,442⟩) 403 409 48152 1209 402456) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1342,442⟩) 409 231419765789099055 15159128230278190 [⟨19,10030284,184565095517469870⟩,⟨17,100000000,173311772351762549⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1342,442⟩) 403 409 48152 1209 402456) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
def r16 : Suite := ⟨⟨4750,1562,85839,6758,40,1353,697,1025,1422,985,1562,4⟩,1324,1353,1031,8,7,0,1520,337520,6235571,156562,5508545,138308,3472,⟨2330,6,792,90,26,60,11,114,24,2002900810060,597,189⟩,⟨92779,6,792,177,914,500,48,1800,200,100,2859,552⟩,5342,1692,3101,270⟩
theorem ts16 : SoundFracSemi r16 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 403 409 g4 g4 g4loss 11895800138478311688 618636033953422776 20291171321049597216 1175604095595113064 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1342,442⟩ ⟨2112,694⟩) 403 409 48152 1209 402456) 21 168334618081990311 := ⟨r16,328,656,t16,by decide +kernel⟩
def r17 : Suite := ⟨⟨4750,1562,85839,6758,40,1353,643,1025,1422,985,1562,4⟩,1324,1353,1030,8,7,0,1508,392918,6772193,170036,5961647,149684,3758,⟨2145,6,792,90,24,56,11,110,23,2002600820056,599,187⟩,⟨85427,6,792,171,840,500,48,1800,200,100,2823,540⟩,5337,1668,2976,260⟩
theorem ts17 : SoundFracSemi r17 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 403 409 g4 g4 g4loss 11895800138478311688 618636033953422776 20291171321049597216 1175604095595113064 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1342,442⟩ ⟨2112,694⟩) 403 409 48152 1209 402456) 19 154344523834538508 := ⟨r17,328,710,t17,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1342,442⟩ ⟨2112,694⟩) 409 231419765789099055 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1342,442⟩ ⟨2112,694⟩) 403 409 48152 1209 402456) := schedule (strip auxSeed1 ⟨1342,442⟩ ⟨2112,694⟩) 409 231419765789099055 32569288546984291 [⟨21,9113855,168334618081990311⟩,⟨19,100000000,154344523834538508⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1342,442⟩ ⟨2112,694⟩) 403 409 48152 1209 402456) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r18 : Suite := ⟨⟨3980,1310,85839,6758,40,1146,610,878,1203,825,1310,4⟩,1117,1146,884,6,5,0,1069,236427,3400872,85389,3115414,78221,1963,⟨2517,6,664,97,26,65,11,118,25,2002900870065,637,203⟩,⟨100236,6,664,186,892,500,48,1800,200,100,2913,570⟩,6020,1920,3520,300⟩
theorem ts18 : SoundFracSemi r18 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 403 409 g0 g0 g0loss 5749467208185955968 324104699200253832 10063214400119080536 617690489908656096 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2112,694⟩ ⟨5422,1784⟩) 403 409 48152 1209 402456) 24 222336396035991427 := ⟨r18,268,536,t18,by decide +kernel⟩
def r19 : Suite := ⟨⟨3980,1310,85839,6758,40,1146,570,858,1203,825,1310,4⟩,1117,1146,864,7,6,0,1121,248226,3975989,99829,3597571,90327,2267,⟨2153,6,664,85,25,56,11,110,23,2002900760056,563,179⟩,⟨85738,6,664,170,883,500,48,1800,200,100,2817,538⟩,5088,1618,3256,279⟩
theorem ts19 : SoundFracSemi r19 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 403 409 g0 g0 g0loss 5749467208185955968 324104699200253832 10063214400119080536 617690489908656096 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2112,694⟩ ⟨5422,1784⟩) 403 409 48152 1209 402456) 23 168520456652503605 := ⟨r19,288,576,t19,by decide +kernel⟩
def r20 : Suite := ⟨⟨3980,1310,85839,6758,40,1146,545,818,1203,825,1310,4⟩,1117,1146,825,8,7,0,1165,224383,4799436,120504,4274779,107331,2694,⟨1784,6,664,76,23,59,10,104,22,2002600680059,509,159⟩,⟨71028,6,664,154,833,500,48,1800,200,100,2721,506⟩,4417,1380,2963,256⟩
theorem ts20 : SoundFracSemi r20 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 403 409 g0 g0 g0loss 5749467208185955968 324104699200253832 10063214400119080536 617690489908656096 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2112,694⟩ ⟨5422,1784⟩) 403 409 48152 1209 402456) 21 126629918211949618 := ⟨r20,328,656,t20,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2112,694⟩ ⟨5422,1784⟩) 409 231419765789099055 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2112,694⟩ ⟨5422,1784⟩) 403 409 48152 1209 402456) := schedule (strip auxSeed1 ⟨2112,694⟩ ⟨5422,1784⟩) 409 231419765789099055 88380321850220747 [⟨24,4002052,222336396035991427⟩,⟨23,12051372,168520456652503605⟩,⟨21,100000000,126629918211949618⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2112,694⟩ ⟨5422,1784⟩) 403 409 48152 1209 402456) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,leaf1_4_2,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5422,1784⟩ (finish auxSeed1)) 403 409 48152 1209 402456) 24 222336396035991427 := ⟨r18,268,536,t18,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5422,1784⟩ (finish auxSeed1)) 403 409 48152 1209 402456) 21 126629918211949618 := ⟨r20,328,656,t20,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5422,1784⟩ (finish auxSeed1)) 409 231419765789099055 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5422,1784⟩ (finish auxSeed1)) 403 409 48152 1209 402456) := schedule (strip auxSeed1 ⟨5422,1784⟩ (finish auxSeed1)) 409 231419765789099055 101777338962760107 [⟨24,12051372,222336396035991427⟩,⟨21,100000000,126629918211949618⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5422,1784⟩ (finish auxSeed1)) 403 409 48152 1209 402456) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 403 409 48152 1209 402456 231419765789099055 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1342,442⟩ sched1_2 (WindowCoverSemantic.more ⟨1342,442⟩ ⟨2112,694⟩ sched1_3 (WindowCoverSemantic.more ⟨2112,694⟩ ⟨5422,1784⟩ sched1_4 (WindowCoverSemantic.last ⟨5422,1784⟩ sched1_5)))))⟩
def g8 : Grid := ⟨5838,1920,4291,⟨4505858959,30488680850962,11249201840320,477665006769699456⟩,66614421512412⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 471980331702837840
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,5908,1674096,1685532⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 403 409 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 5838 1920 1690 85839 29455099512356659968 := approveClipFast 5838 1920 1690 85839 0 3448 4008 29455099512356659968 (by decide +kernel)
theorem e33 : Band.Earn 5838 1920 1690 5908 1159700859042177816 := approveClipFast 5838 1920 1690 5908 0 1991 4008 1159700859042177816 (by decide +kernel)
theorem e34 : Band.Earn 5838 1920 1211 85839 46031338516047998328 := approveClipFast 5838 1920 1211 85839 53 2011 4487 46031338516047998328 (by decide +kernel)
theorem e35 : Band.Earn 5838 1920 1211 5908 1981180859077432296 := approveClipFast 5838 1920 1211 5908 53 1938 4487 1981180859077432296 (by decide +kernel)
def r21 : Suite := ⟨⟨5838,1920,85839,5908,40,1602,758,1315,1690,1211,1920,4⟩,1573,1602,1319,7,6,0,2332,734254,8309079,208624,7342462,184354,4628,⟨3247,6,973,124,26,72,12,133,29,2002901120070,802,257⟩,⟨129292,6,973,216,927,500,48,1800,200,100,3093,630⟩,7886,2528,3088,272⟩
theorem ts21 : SoundFracSemi r21 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 403 409 g8 g8 g8loss 29455099512356659968 1159700859042177816 46031338516047998328 1981180859077432296 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 403 409 48152 1209 352149) 13 235558048902816129 := ⟨r21,287,844,t21,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 409 262826385087284803 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 403 409 48152 1209 352149) := schedule (strip auxSeed2 empty ⟨340,112⟩) 409 262826385087284803 2056306889875623 [⟨13,100000000,235558048902816129⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 403 409 48152 1209 352149) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def g9 : Grid := ⟨5498,1808,4041,⟨3763419875,23981613851150,8847497381000,353860403423228448⟩,52396664324832⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 349649419533633048
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5498 1808 1602 85839 22843108633209045696 := approveClipFast 5498 1808 1602 85839 0 3278 3764 22843108633209045696 (by decide +kernel)
theorem e37 : Band.Earn 5498 1808 1602 5908 946794305749443768 := approveClipFast 5498 1808 1602 5908 0 2219 3764 946794305749443768 (by decide +kernel)
theorem e38 : Band.Earn 5498 1808 1140 85839 36278033173985305224 := approveClipFast 5498 1808 1140 85839 50 1892 4226 36278033173985305224 (by decide +kernel)
theorem e39 : Band.Earn 5498 1808 1140 5908 1611330359008534704 := approveClipFast 5498 1808 1140 5908 50 1892 4226 1611330359008534704 (by decide +kernel)
def r22 : Suite := ⟨⟨5498,1808,85839,5908,40,1520,736,1233,1602,1140,1808,4⟩,1491,1520,1238,7,6,0,2351,614470,7296162,183191,6471419,162484,4079,⟨3088,6,917,117,26,69,12,131,28,2002901060069,764,243⟩,⟨122964,6,917,209,930,500,48,1800,200,100,3051,616⟩,7399,2354,3103,272⟩
theorem ts22 : SoundFracSemi r22 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 403 409 g9 g9 g9loss 22843108633209045696 946794305749443768 36278033173985305224 1611330359008534704 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 403 409 48152 1209 352149) 15 222049566428730332 := ⟨r22,287,784,t22,by decide +kernel⟩
def r23 : Suite := ⟨⟨5498,1808,85839,5908,40,1520,720,1233,1602,1140,1808,4⟩,1491,1520,1237,7,6,0,2016,634212,7450767,187073,6603476,165800,4162,⟨3024,6,917,117,26,67,12,130,28,2002901060067,763,243⟩,⟨120412,6,917,207,918,500,48,1800,200,100,3039,612⟩,7382,2352,3070,270⟩
theorem ts23 : SoundFracSemi r23 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 403 409 g9 g9 g9loss 22843108633209045696 946794305749443768 36278033173985305224 1611330359008534704 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 403 409 48152 1209 352149) 14 217327863852961383 := ⟨r23,287,800,t23,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 409 262826385087284803 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 403 409 48152 1209 352149) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 409 262826385087284803 8365390186302364 [⟨15,6257659,222049566428730332⟩,⟨14,100000000,217327863852961383⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 403 409 48152 1209 352149) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def g10 : Grid := ⟨4988,1642,3666,⟨2816250912,16283510182446,6012591657676,217932416777541360⟩,35563061693700⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 215332408840899096
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 4988 1642 1469 85839 15154517100315038184 := approveClipFast 4988 1642 1469 85839 0 3020 3399 15154517100315038184 (by decide +kernel)
theorem e41 : Band.Earn 4988 1642 1469 5908 651753824935291128 := approveClipFast 4988 1642 1469 5908 0 2563 3399 651753824935291128 (by decide +kernel)
theorem e42 : Band.Earn 4988 1642 1034 85839 24695149632181915248 := approveClipFast 4988 1642 1034 85839 46 1715 3834 24695149632181915248 (by decide +kernel)
theorem e43 : Band.Earn 4988 1642 1034 5908 1154358219948968664 := approveClipFast 4988 1642 1034 5908 46 1715 3834 1154358219948968664 (by decide +kernel)
def r24 : Suite := ⟨⟨4988,1642,85839,5908,40,1394,688,1107,1469,1034,1642,4⟩,1365,1394,1112,7,6,0,1783,465313,5989581,150386,5344563,134191,3369,⟨2814,6,832,106,26,63,12,126,26,2002900960063,699,221⟩,⟨112061,6,832,197,937,500,48,1800,200,100,2979,592⟩,6607,2090,3108,271⟩
theorem ts24 : SoundFracSemi r24 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 403 409 g10 g10 g10loss 15154517100315038184 651753824935291128 24695149632181915248 1154358219948968664 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1088,358⟩) 403 409 48152 1209 352149) 17 198509710833589437 := ⟨r24,287,706,t24,by decide +kernel⟩
def r25 : Suite := ⟨⟨4988,1642,85839,5908,40,1394,661,1107,1469,1034,1642,4⟩,1365,1394,1112,7,6,0,1897,495226,6228430,156383,5548937,139322,3498,⟨2706,6,832,106,25,61,12,122,26,2002800960061,695,221⟩,⟨107764,6,832,194,901,500,48,1800,200,100,2961,586⟩,6553,2084,3048,266⟩
theorem ts25 : SoundFracSemi r25 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 403 409 g10 g10 g10loss 15154517100315038184 651753824935291128 24695149632181915248 1154358219948968664 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1088,358⟩) 403 409 48152 1209 352149) 16 190379788580445456 := ⟨r25,287,733,t25,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,278⟩ ⟨1088,358⟩) 409 262826385087284803 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1088,358⟩) 403 409 48152 1209 352149) := schedule (strip auxSeed2 ⟨850,278⟩ ⟨1088,358⟩) 409 262826385087284803 11416136502320635 [⟨17,5560970,198509710833589437⟩,⟨16,100000000,190379788580445456⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1088,358⟩) 403 409 48152 1209 352149) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1404 85839 12323863035472553928 := approveClipFast 4750 1562 1404 85839 0 2892 3232 12323863035472553928 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1404 5908 529885507601934504 := approveClipFast 4750 1562 1404 5908 0 2721 3232 529885507601934504 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 985 5908 970140935776239864 := approveClipFast 4750 1562 985 5908 43 1635 3651 970140935776239864 (by decide +kernel)
def r26 : Suite := ⟨⟨4750,1562,85839,5908,40,1333,706,1046,1404,985,1562,4⟩,1304,1333,1052,7,6,0,1606,356991,5054566,126910,4539111,113967,2861,⟨2874,6,792,101,28,64,12,125,27,2003200910064,671,211⟩,⟨114457,6,792,197,1004,500,48,1800,200,100,2979,592⟩,6299,1982,3221,279⟩
theorem ts26 : SoundFracSemi r26 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t26 : PreparedSemantic r26 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r26 403 409 g4 g4 g4loss 12323863035472553928 529885507601934504 20291171321049597216 970140935776239864 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts26.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1088,358⟩ ⟨1858,610⟩) 403 409 48152 1209 352149) 19 201684324490520627 := ⟨r26,287,627,t26,by decide +kernel⟩
def r27 : Suite := ⟨⟨4750,1562,85839,5908,40,1333,633,1046,1404,985,1562,4⟩,1304,1333,1051,7,6,0,1662,433414,5671484,142399,5067263,127228,3194,⟨2562,6,792,101,25,66,11,118,26,2002800910065,661,211⟩,⟨102007,6,792,188,892,500,48,1800,200,100,2925,574⟩,6159,1966,3040,264⟩
theorem ts27 : SoundFracSemi r27 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t27 : PreparedSemantic r27 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r27 403 409 g4 g4 g4loss 12323863035472553928 529885507601934504 20291171321049597216 970140935776239864 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts27.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1088,358⟩ ⟨1858,610⟩) 403 409 48152 1209 352149) 17 178494122911107128 := ⟨r27,287,700,t27,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1088,358⟩ ⟨1858,610⟩) 409 262826385087284803 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1088,358⟩ ⟨1858,610⟩) 403 409 48152 1209 352149) := schedule (strip auxSeed2 ⟨1088,358⟩ ⟨1858,610⟩) 409 262826385087284803 32193452365126865 [⟨19,10030284,201684324490520627⟩,⟨17,100000000,178494122911107128⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1088,358⟩ ⟨1858,610⟩) 403 409 48152 1209 352149) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1190 85839 5934262809197255184 := approveClipFast 3980 1310 1190 85839 0 2463 2694 5934262809197255184 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1190 5908 274798692643665744 := approveClipFast 3980 1310 1190 5908 0 2463 2694 274798692643665744 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 825 5908 516165530390202096 := approveClipFast 3980 1310 825 5908 37 1368 3059 516165530390202096 (by decide +kernel)
def r28 : Suite := ⟨⟨3980,1310,85839,5908,40,1131,623,877,1190,825,1310,4⟩,1102,1131,884,6,5,0,1164,223867,2984367,74931,2761907,69345,1741,⟨2868,6,664,97,30,64,12,124,27,3003300870064,643,205⟩,⟨114226,6,664,197,996,500,48,1800,200,100,2979,592⟩,6156,1964,3514,299⟩
theorem ts28 : SoundFracSemi r28 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t28 : PreparedSemantic r28 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r28 403 409 g0 g0 g0loss 5934262809197255184 274798692643665744 10063214400119080536 516165530390202096 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts28.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1858,610⟩ ⟨5196,1708⟩) 403 409 48152 1209 352149) 22 223155299895708357 := ⟨r28,254,508,t28,by decide +kernel⟩
def r29 : Suite := ⟨⟨3980,1310,85839,5908,40,1131,537,844,1190,825,1310,4⟩,1102,1131,850,7,6,0,1174,260233,4036018,101336,3648709,91611,2300,⟨2121,6,664,85,25,56,11,108,23,2002800760056,561,179⟩,⟨84463,6,664,169,867,500,48,1800,200,100,2811,536⟩,5063,1616,3021,260⟩
theorem ts29 : SoundFracSemi r29 409 48152 1209 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t29 : PreparedSemantic r29 403 409 48152 1209 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r29 403 409 g0 g0 g0loss 5934262809197255184 274798692643665744 10063214400119080536 516165530390202096 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts29.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1858,610⟩ ⟨5196,1708⟩) 403 409 48152 1209 352149) 19 144725110511894541 := ⟨r29,287,594,t29,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨1858,610⟩ ⟨5196,1708⟩) 409 262826385087284803 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1858,610⟩ ⟨5196,1708⟩) 403 409 48152 1209 352149) := schedule (strip auxSeed2 ⟨1858,610⟩ ⟨5196,1708⟩) 409 262826385087284803 99846489895220750 [⟨22,13108822,223155299895708357⟩,⟨19,100000000,144725110511894541⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1858,610⟩ ⟨5196,1708⟩) 403 409 48152 1209 352149) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5196,1708⟩ (finish auxSeed2)) 403 409 48152 1209 352149) 22 223155299895708357 := ⟨r28,254,508,t28,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5196,1708⟩ (finish auxSeed2)) 403 409 48152 1209 352149) 19 144725110511894541 := ⟨r29,287,594,t29,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5196,1708⟩ (finish auxSeed2)) 409 262826385087284803 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5196,1708⟩ (finish auxSeed2)) 403 409 48152 1209 352149) := schedule (strip auxSeed2 ⟨5196,1708⟩ (finish auxSeed2)) 409 262826385087284803 114979031564246972 [⟨22,13108822,223155299895708357⟩,⟨19,100000000,144725110511894541⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5196,1708⟩ (finish auxSeed2)) 403 409 48152 1209 352149) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 403 409 48152 1209 352149 262826385087284803 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,278⟩ sched2_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1088,358⟩ sched2_2 (WindowCoverSemantic.more ⟨1088,358⟩ ⟨1858,610⟩ sched2_3 (WindowCoverSemantic.more ⟨1858,610⟩ ⟨5196,1708⟩ sched2_4 (WindowCoverSemantic.last ⟨5196,1708⟩ sched2_5)))))⟩
def stops : List Stop := [⟨469941,51527102376603986,214278529026447725⟩,⟨402456,34385865613952656,231419765789099055⟩,⟨352149,2979246315766908,262826385087284803⟩]
theorem gate : doorsSemantic d0 403 409 48152 1209 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443907151776447450001,338902415454645001,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 403 409 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 409 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[18611],[42375,41106],[48527,47568,33547]],[(0,352149),(352149,47749),(399898,2558),(402456,45191),(447647,2558),(450205,19736),(469941,25455),(495396,2558),(497954,19736),(517690,25455),(543145,2558),(545703,19736),(565439,25455),(590894,2558),(593452,19736),(613188,25455),(638643,2558),(641201,19736),(660937,25455),(686392,2558),(688950,19736),(708686,25455),(734141,2558),(736699,19736),(756435,25455),(781890,2558),(784448,19736),(804184,25455),(829639,2558),(832197,19736),(851933,25455),(877388,2558),(879946,19736),(899682,25455),(925137,2558),(927695,19736),(947431,25455),(972886,2558),(975444,19736),(995180,25455),(1020635,2558),(1023193,19736),(1042929,25455),(1068384,2558),(1070942,19736),(1090678,25455),(1116133,2558),(1118691,19736),(1138427,25455),(1163882,2558),(1166440,19736),(1186176,25455),(1211631,2558),(1214189,19736),(1233925,25455),(1259380,2558),(1261938,19736),(1281674,25455),(1307129,2558),(1309687,19736),(1329423,25455),(1354878,2558),(1357436,19736),(1377172,25455),(1402627,2558),(1405185,19736),(1424921,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 403 409 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 403 409 48152 1209 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan403to409

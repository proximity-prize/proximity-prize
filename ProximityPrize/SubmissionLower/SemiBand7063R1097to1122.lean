import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1097to1122
theorem fp : FracPrice 1097 48846 3291 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,241340,589093,589093⟩
def g1 : Grid := ⟨4300,1414,3160,⟨1801542816,8978447363640,3312154024200,103632852608679840⟩,19611269636100⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 102398950936903416
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4800,2299892,2337524⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1097 1122 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4300 1414 890 241340 38960192506332737952 := approveClipFast 4300 1414 890 241340 40 1475 3307 38960192506332737952 (by decide +kernel)
theorem e1 : Band.Earn 4300 1414 890 4800 501893707126080672 := approveClipFast 4300 1414 890 4800 40 1475 3307 501893707126080672 (by decide +kernel)
theorem e2 : Band.Earn 4300 1414 707 241340 44303496343066665936 := approveClipFast 4300 1414 707 241340 113 926 3490 44303496343066665936 (by decide +kernel)
theorem e3 : Band.Earn 4300 1414 707 4800 602545025004818256 := approveClipFast 4300 1414 707 4800 113 926 3490 602545025004818256 (by decide +kernel)
def r0 : Suite := ⟨⟨4300,1414,241340,4800,15,855,412,702,890,707,1414,5⟩,844,855,705,10,9,0,3750,204552,3489313,235092,3157583,212742,14333,⟨3089,6,717,69,46,69,12,131,28,3005300620069,500,155⟩,⟨45837,6,717,125,618,312,32,855,108,54,1602,356⟩,4399,1414,1930,170⟩
theorem ts0 : SoundFracSemi r0 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1097 1122 g1 g1 g1loss 38960192506332737952 501893707126080672 44303496343066665936 602545025004818256 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨300,98⟩) 1097 1122 48846 3291 514998) 17 143648357655770240 := ⟨r0,153,443,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨300,98⟩) 1122 177803901048437900 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨300,98⟩) 1097 1122 48846 3291 514998) := schedule (strip auxSeed0 empty ⟨300,98⟩) 1122 177803901048437900 550529903277320 [⟨17,100000000,143648357655770240⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨300,98⟩) 1097 1122 48846 3291 514998) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 838 241340 28976854538787174288 := approveClipFast 4000 1316 838 241340 33 1402 3066 28976854538787174288 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 838 4800 386174401890390288 := approveClipFast 4000 1316 838 4800 33 1402 3066 386174401890390288 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 241340 33219351039442032288 := approveClipFast 4000 1316 658 241340 105 862 3246 33219351039442032288 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4800 466448241055524768 := approveClipFast 4000 1316 658 4800 105 862 3246 466448241055524768 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,241340,4800,15,805,448,652,838,658,1316,5⟩,794,805,656,10,9,0,3097,133851,2629126,177137,2395797,161416,10875,⟨3303,6,667,65,54,73,12,134,29,3005900600071,491,149⟩,⟨49012,6,667,128,683,312,32,855,108,54,1620,362⟩,4325,1316,2069,182⟩
theorem ts1 : SoundFracSemi r1 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1097 1122 g0 g0 g0loss 28976854538787174288 386174401890390288 33219351039442032288 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1097 1122 48846 3291 514998) 23 155650553367985200 := ⟨r1,153,357,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,241340,4800,15,805,387,652,838,658,1316,5⟩,794,805,655,10,9,0,3187,173680,3092637,208366,2805159,188997,12733,⟨2808,6,667,64,46,63,12,126,26,3005100580063,471,145⟩,⟨41667,6,667,119,593,312,32,855,108,54,1566,344⟩,4101,1316,1907,168⟩
theorem ts2 : SoundFracSemi r2 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1097 1122 g0 g0 g0loss 28976854538787174288 386174401890390288 33219351039442032288 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1097 1122 48846 3291 514998) 18 130623296573530224 := ⟨r2,153,418,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1122 177803901048437900 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1097 1122 48846 3291 514998) := schedule (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1122 177803901048437900 40867444032407970 [⟨23,21081349,155650553367985200⟩,⟨18,100000000,130623296573530224⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1097 1122 48846 3291 514998) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 1097 1122 48846 3291 514998 177803901048437900 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨300,98⟩ sched0_0 (WindowCoverSemantic.last ⟨300,98⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4800,2299892,2337524⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1097 1122 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4300,1414,241340,4800,15,855,412,733,890,707,1414,5⟩,844,855,736,8,7,0,4329,236324,2727850,183788,2518036,169652,11430,⟨3951,6,717,84,49,77,13,148,31,3005400760075,604,185⟩,⟨58632,6,717,144,644,312,32,855,108,54,1716,394⟩,5659,1734,2183,191⟩
theorem ts3 : SoundFracSemi r3 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1097 1122 g1 g1 g1loss 38960192506332737952 501893707126080672 44303496343066665936 602545025004818256 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨300,98⟩) 1097 1122 48846 3291 410652) 17 212992573877007723 := ⟨r3,122,443,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨300,98⟩) 1122 244357837484750478 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨300,98⟩) 1097 1122 48846 3291 410652) := schedule (strip auxSeed1 empty ⟨300,98⟩) 1122 244357837484750478 550529903277320 [⟨17,100000000,212992573877007723⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨300,98⟩) 1097 1122 48846 3291 410652) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,241340,4800,15,805,433,683,838,658,1316,5⟩,794,805,686,8,7,0,3151,171666,2144484,144484,1990819,134131,9037,⟨4049,6,667,78,54,78,13,147,32,3005900720076,576,175⟩,⟨60089,6,667,143,713,312,32,855,108,54,1710,392⟩,5358,1628,2291,199⟩
theorem ts4 : SoundFracSemi r4 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1097 1122 g0 g0 g0loss 28976854538787174288 386174401890390288 33219351039442032288 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1097 1122 48846 3291 410652) 22 219562628356017015 := ⟨r4,122,372,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,241340,4800,15,805,387,683,838,658,1316,5⟩,794,805,686,8,7,0,3724,203127,2417740,162895,2236993,150717,10154,⟨3591,6,667,78,48,70,13,142,30,3005400700070,562,173⟩,⟨53297,6,667,136,638,312,32,855,108,54,1668,378⟩,5186,1598,2157,188⟩
theorem ts5 : SoundFracSemi r5 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1097 1122 g0 g0 g0loss 28976854538787174288 386174401890390288 33219351039442032288 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1097 1122 48846 3291 410652) 18 191611575513196135 := ⟨r5,122,418,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1122 244357837484750478 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1097 1122 48846 3291 410652) := schedule (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1122 244357837484750478 46433101529054637 [⟨22,17540168,219562628356017015⟩,⟨18,100000000,191611575513196135⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1097 1122 48846 3291 410652) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1097 1122 48846 3291 410652 244357837484750478 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨300,98⟩ sched1_0 (WindowCoverSemantic.last ⟨300,98⟩ sched1_1)⟩
def g2 : Grid := ⟨4080,1342,2999,⟨1539901440,7282083798528,2686908554176,79749961819148544⟩,15913466925912⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 78799766143148688
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g2,4550,2177824,2213511⟩
theorem auxSeed2s : SafePlus auxSeed2 g2loss 1097 1122 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 4080 1342 843 241340 31646564822212511760 := approveClipFast 4080 1342 843 241340 39 1395 3139 31646564822212511760 (by decide +kernel)
theorem e9 : Band.Earn 4080 1342 843 4550 386331411531090960 := approveClipFast 4080 1342 843 4550 39 1395 3139 386331411531090960 (by decide +kernel)
theorem e10 : Band.Earn 4080 1342 671 241340 35939566891842883128 := approveClipFast 4080 1342 671 241340 107 879 3311 35939566891842883128 (by decide +kernel)
theorem e11 : Band.Earn 4080 1342 671 4550 462965110971828408 := approveClipFast 4080 1342 671 4550 107 879 3311 462965110971828408 (by decide +kernel)
def r6 : Suite := ⟨⟨4080,1342,241340,4550,15,810,391,693,843,671,1342,5⟩,799,810,696,7,6,0,3854,210260,2329133,156925,2163843,145788,9822,⟨3954,6,680,89,46,77,13,148,31,3005100800075,625,195⟩,⟨58686,6,680,147,601,312,32,855,108,54,1734,400⟩,5961,1860,2183,190⟩
theorem ts6 : SoundFracSemi r6 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1097 1122 g2 g2 g2loss 31646564822212511760 386331411531090960 35939566891842883128 462965110971828408 g2ok g2ok g2lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨80,26⟩) 1097 1122 48846 3291 393822) 16 219955217775938215 := ⟨r6,117,419,t6,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨80,26⟩) 1122 265438209164706841 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨80,26⟩) 1097 1122 48846 3291 393822) := schedule (strip auxSeed2 empty ⟨80,26⟩) 1122 265438209164706841 44007771302237 [⟨16,100000000,219955217775938215⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨80,26⟩) 1097 1122 48846 3291 393822) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
theorem e12 : Band.Earn 4000 1316 830 241340 29174183690899430808 := approveClipFast 4000 1316 830 241340 36 1378 3074 29174183690899430808 (by decide +kernel)
theorem e13 : Band.Earn 4000 1316 830 4550 359503887063558168 := approveClipFast 4000 1316 830 4550 36 1378 3074 359503887063558168 (by decide +kernel)
theorem e14 : Band.Earn 4000 1316 658 4550 431831577068052768 := approveClipFast 4000 1316 658 4550 105 862 3246 431831577068052768 (by decide +kernel)
def r7 : Suite := ⟨⟨4000,1316,241340,4550,15,797,447,680,830,658,1316,5⟩,786,797,684,7,6,0,3679,159338,1903752,128265,1778500,119826,8073,⟨4561,6,667,88,54,78,14,158,34,3006000800078,635,195⟩,⟨67687,6,667,154,706,312,32,855,108,54,1776,414⟩,6104,1876,2367,206⟩
theorem ts7 : SoundFracSemi r7 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 1097 1122 g0 g0 g0loss 29174183690899430808 359503887063558168 33219351039442032288 431831577068052768 g0ok g0ok g0lossok fp e12 e13 e6 e14 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨80,26⟩ (finish auxSeed2)) 1097 1122 48846 3291 393822) 21 259607212494673970 := ⟨r7,117,350,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,241340,4550,15,797,433,680,830,658,1316,5⟩,786,797,683,7,6,0,3100,168871,1982372,133562,1849639,124619,8396,⟨4380,6,667,88,51,75,14,156,33,3005800790075,627,195⟩,⟨65002,6,667,152,673,312,32,855,108,54,1764,410⟩,6008,1870,2320,202⟩
theorem ts8 : SoundFracSemi r8 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 1097 1122 g0 g0 g0loss 29174183690899430808 359503887063558168 33219351039442032288 431831577068052768 g0ok g0ok g0lossok fp e12 e13 e6 e14 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨80,26⟩ (finish auxSeed2)) 1097 1122 48846 3291 393822) 20 247894254582646819 := ⟨r8,117,364,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,241340,4550,15,797,384,680,830,658,1316,5⟩,786,797,683,7,6,0,3707,202236,2257543,152102,2098626,141395,9526,⟨3846,6,667,87,45,75,13,145,31,3005100780075,610,191⟩,⟨57079,6,667,145,593,312,32,855,108,54,1722,396⟩,5785,1812,2174,189⟩
theorem ts9 : SoundFracSemi r9 1122 48846 3291 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 1097 1122 48846 3291 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 1097 1122 g0 g0 g0loss 29174183690899430808 359503887063558168 33219351039442032288 431831577068052768 g0ok g0ok g0lossok fp e12 e13 e6 e14 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨80,26⟩ (finish auxSeed2)) 1097 1122 48846 3291 393822) 16 212499557736720934 := ⟨r9,117,413,t9,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨80,26⟩ (finish auxSeed2)) 1122 265438209164706841 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨80,26⟩ (finish auxSeed2)) 1097 1122 48846 3291 393822) := schedule (strip auxSeed2 ⟨80,26⟩ (finish auxSeed2)) 1122 265438209164706841 45343929775996009 [⟨21,4548449,259607212494673970⟩,⟨20,23043752,247894254582646819⟩,⟨16,100000000,212499557736720934⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨80,26⟩ (finish auxSeed2)) 1097 1122 48846 3291 393822) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
theorem f2 : windowSemantic d0 1097 1122 48846 3291 393822 265438209164706841 := ⟨auxSeed2,g2loss,g2ok,g2lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨80,26⟩ sched2_0 (WindowCoverSemantic.last ⟨80,26⟩ sched2_1)⟩
def stops : List Stop := [⟨514998,87935202359737811,177803901048437900⟩,⟨410652,21381265923425233,244357837484750478⟩,⟨393822,300894243468870,265438209164706841⟩]
theorem gate : doorsSemantic d0 1097 1122 48846 3291 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨455169747825814357729,345916102803569209,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1097 1122 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1122 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[8465],[35830,35660],[57556,57490,52430]],[(0,393822),(393822,16830),(410652,30919),(441571,16830),(458401,30919),(489320,16830),(506150,8848),(514998,22071),(537069,16830),(553899,8848),(562747,22071),(584818,16830),(601648,8848),(610496,22071),(632567,16830),(649397,8848),(658245,22071),(680316,16830),(697146,8848),(705994,22071),(728065,16830),(744895,8848),(753743,22071),(775814,16830),(792644,8848),(801492,22071),(823563,16830),(840393,8848),(849241,22071),(871312,16830),(888142,8848),(896990,22071),(919061,16830),(935891,8848),(944739,22071),(966810,16830),(983640,8848),(992488,22071),(1014559,16830),(1031389,8848),(1040237,22071),(1062308,16830),(1079138,8848),(1087986,22071),(1110057,16830),(1126887,8848),(1135735,22071),(1157806,16830),(1174636,8848),(1183484,22071),(1205555,16830),(1222385,8848),(1231233,22071),(1253304,16830),(1270134,8848),(1278982,22071),(1301053,16830),(1317883,8848),(1326731,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1097 1122 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1097 1122 48846 3291 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1097to1122

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1071to1096
theorem fp : FracPrice 1071 48820 3213 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,235620,589088,589088⟩
def g1 : Grid := ⟨4240,1394,3116,⟨1726650976,8484914660110,3129571471500,96576158241139344⟩,18535792831212⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 95426779376296176
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4700,2220704,2257637⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1071 1096 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4240 1394 881 235620 35847124745197628232 := approveClipFast 4240 1394 881 235620 38 1465 3257 35847124745197628232 (by decide +kernel)
theorem e1 : Band.Earn 4240 1394 881 4700 460754842206697992 := approveClipFast 4240 1394 881 4700 38 1465 3257 460754842206697992 (by decide +kernel)
theorem e2 : Band.Earn 4240 1394 697 235620 40878474419873287584 := approveClipFast 4240 1394 697 235620 112 913 3441 40878474419873287584 (by decide +kernel)
theorem e3 : Band.Earn 4240 1394 697 4700 555791793728680224 := approveClipFast 4240 1394 697 4700 112 913 3441 555791793728680224 (by decide +kernel)
def r0 : Suite := ⟨⟨4240,1394,235620,4700,16,846,408,689,881,697,1394,5⟩,835,846,692,10,9,0,3405,194560,3429996,225738,3027111,199223,13111,⟨3011,6,707,68,46,67,12,130,28,3005200610067,493,153⟩,⟨45750,6,707,124,645,312,32,855,108,54,1596,354⟩,4240,1394,1922,172⟩
theorem ts0 : SoundFracSemi r0 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1071 1096 g1 g1 g1loss 35847124745197628232 460754842206697992 40878474419873287584 555791793728680224 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨240,78⟩) 1071 1096 48820 3213 516216) 16 139718197456848519 := ⟨r0,157,438,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨240,78⟩) 1096 177994801087231579 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨240,78⟩) 1071 1096 48820 3213 516216) := schedule (strip auxSeed0 empty ⟨240,78⟩) 1096 177994801087231579 408958704484083 [⟨16,100000000,139718197456848519⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨240,78⟩) 1071 1096 48820 3213 516216) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 840 235620 28238670317667416328 := approveClipFast 4000 1316 840 235620 32 1408 3064 28238670317667416328 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 840 4700 373187986199361288 := approveClipFast 4000 1316 840 4700 32 1408 3064 373187986199361288 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 235620 32427321767408672928 := approveClipFast 4000 1316 658 235620 105 862 3246 32427321767408672928 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4700 452601575460535968 := approveClipFast 4000 1316 658 4700 105 862 3246 452601575460535968 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,235620,4700,16,806,465,651,840,658,1316,5⟩,795,806,656,9,9,0,3258,121911,2489603,163848,2216984,145906,9602,⟨3488,6,667,71,51,68,13,140,29,3005800640068,521,161⟩,⟨52987,6,667,133,716,312,32,855,108,54,1650,372⟩,4549,1406,2129,189⟩
theorem ts1 : SoundFracSemi r1 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1071 1096 g0 g0 g0loss 28238670317667416328 373187986199361288 32427321767408672928 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1071 1096 48820 3213 516216) 23 172213947621203910 := ⟨r1,155,341,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,235620,4700,16,806,450,651,840,658,1316,5⟩,795,806,656,9,9,0,3513,131690,2602738,171294,2314481,152323,10024,⟨3336,6,667,71,49,74,12,134,29,3005400650071,521,159⟩,⟨50684,6,667,130,703,312,32,855,108,54,1632,366⟩,4537,1386,2082,185⟩
theorem ts2 : SoundFracSemi r2 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1071 1096 g0 g0 g0loss 28238670317667416328 373187986199361288 32427321767408672928 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1071 1096 48820 3213 516216) 22 163718828435667375 := ⟨r2,155,356,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4000,1316,235620,4700,16,806,389,651,840,658,1316,5⟩,795,806,654,10,9,0,3003,171458,3062612,201560,2710790,178405,11741,⟨2835,6,667,64,46,63,12,127,27,3005300570063,466,145⟩,⟨43074,6,667,120,638,312,32,855,108,54,1572,346⟩,4000,1316,1919,171⟩
theorem ts3 : SoundFracSemi r3 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1071 1096 g0 g0 g0loss 28238670317667416328 373187986199361288 32427321767408672928 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1071 1096 48820 3213 516216) 18 131358149574748309 := ⟨r3,155,417,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1096 177994801087231579 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1071 1096 48820 3213 516216) := schedule (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1096 177994801087231579 39151400052158442 [⟨23,4168982,172213947621203910⟩,⟨22,21081349,163718828435667375⟩,⟨18,100000000,131358149574748309⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1071 1096 48820 3213 516216) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,leaf0_1_2,trivial⟩
theorem f0 : windowSemantic d0 1071 1096 48820 3213 516216 177994801087231579 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨240,78⟩ sched0_0 (WindowCoverSemantic.last ⟨240,78⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4700,2220704,2257637⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1071 1096 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r4 : Suite := ⟨⟨4240,1394,235620,4700,16,846,408,721,881,697,1394,5⟩,835,846,724,8,7,0,3964,226685,2679075,176318,2410776,158660,10441,⟨3855,6,707,82,49,75,13,145,31,3005400750075,592,181⟩,⟨58573,6,707,143,661,312,32,855,108,54,1710,392⟩,5377,1644,2175,193⟩
theorem ts4 : SoundFracSemi r4 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1071 1096 g1 g1 g1loss 35847124745197628232 460754842206697992 40878474419873287584 555791793728680224 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨240,78⟩) 1071 1096 48820 3213 411000) 16 202710652832804504 := ⟨r4,125,438,t4,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨240,78⟩) 1096 244465346282329394 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨240,78⟩) 1071 1096 48820 3213 411000) := schedule (strip auxSeed1 empty ⟨240,78⟩) 1096 244465346282329394 408958704484083 [⟨16,100000000,202710652832804504⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨240,78⟩) 1071 1096 48820 3213 411000) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r5 : Suite := ⟨⟨4000,1316,235620,4700,16,806,434,681,840,658,1316,5⟩,795,806,684,8,7,0,2963,169119,2156694,141938,1950889,128394,8450,⟨4026,6,667,78,54,78,13,147,32,3005900720076,576,175⟩,⟨61167,6,667,144,728,312,32,855,108,54,1716,394⟩,5220,1586,2287,202⟩
theorem ts5 : SoundFracSemi r5 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1071 1096 g0 g0 g0loss 28238670317667416328 373187986199361288 32427321767408672928 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1071 1096 48820 3213 411000) 21 214970277305055755 := ⟨r5,125,372,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,235620,4700,16,806,388,681,840,658,1316,5⟩,795,806,684,8,7,0,3508,200487,2431280,160010,2191929,144257,9494,⟨3571,6,667,78,47,70,13,142,30,3005300700070,559,173⟩,⟨54258,6,667,137,649,312,32,855,108,54,1674,380⟩,5022,1556,2154,190⟩
theorem ts6 : SoundFracSemi r6 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1071 1096 g0 g0 g0loss 28238670317667416328 373187986199361288 32427321767408672928 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1071 1096 48820 3213 411000) 17 187234381284842480 := ⟨r6,125,418,t6,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1096 244465346282329394 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1071 1096 48820 3213 411000) := schedule (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1096 244465346282329394 50829165507235002 [⟨21,18350701,214970277305055755⟩,⟨17,100000000,187234381284842480⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1071 1096 48820 3213 411000) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1071 1096 48820 3213 411000 244465346282329394 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨240,78⟩ sched1_0 (WindowCoverSemantic.last ⟨240,78⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4700,2220704,2257637⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 1071 1096 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r7 : Suite := ⟨⟨4240,1394,235620,4700,16,846,408,726,881,697,1394,5⟩,835,846,729,7,6,0,4055,231889,2561744,168596,2314474,152322,10024,⟨4032,6,707,92,45,78,13,147,32,3005000830076,642,201⟩,⟨61255,6,707,151,604,312,32,855,108,54,1758,408⟩,6001,1880,2224,197⟩
theorem ts7 : SoundFracSemi r7 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 1071 1096 g1 g1 g1loss 35847124745197628232 460754842206697992 40878474419873287584 555791793728680224 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨240,78⟩) 1071 1096 48820 3213 394560) 16 232614756691016832 := ⟨r7,120,438,t7,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨240,78⟩) 1096 265052954759934926 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨240,78⟩) 1071 1096 48820 3213 394560) := schedule (strip auxSeed2 empty ⟨240,78⟩) 1096 265052954759934926 408958704484083 [⟨16,100000000,232614756691016832⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨240,78⟩) 1071 1096 48820 3213 394560) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r8 : Suite := ⟨⟨4000,1316,235620,4700,16,806,450,686,840,658,1316,5⟩,795,806,690,7,6,0,3588,162802,1970861,129708,1792419,117964,7763,⟨4406,6,667,88,52,75,14,156,33,3005800790075,627,195⟩,⟨66934,6,667,154,687,312,32,855,108,54,1776,414⟩,5856,1822,2393,211⟩
theorem ts8 : SoundFracSemi r8 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 1071 1096 g0 g0 g0loss 28238670317667416328 373187986199361288 32427321767408672928 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨240,78⟩ (finish auxSeed2)) 1071 1096 48820 3213 394560) 22 258883795497207918 := ⟨r8,120,356,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,235620,4700,16,806,389,686,840,658,1316,5⟩,795,806,689,7,6,0,3582,204705,2319090,152626,2099336,138164,9093,⟨3744,6,667,87,44,73,13,144,31,3005000780073,609,191⟩,⟨56883,6,667,145,588,312,32,855,108,54,1722,396⟩,5623,1764,2206,194⟩
theorem ts9 : SoundFracSemi r9 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 1071 1096 g0 g0 g0loss 28238670317667416328 373187986199361288 32427321767408672928 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨240,78⟩ (finish auxSeed2)) 1071 1096 48820 3213 394560) 18 214695957640745262 := ⟨r9,120,417,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4000,1316,235620,4700,16,806,388,686,840,658,1316,5⟩,795,806,689,7,6,0,3594,205392,2324801,153002,2104369,138495,9114,⟨3735,6,667,87,44,73,13,144,31,3005000780073,609,191⟩,⟨56744,6,667,145,586,312,32,855,108,54,1722,396⟩,5622,1764,2203,194⟩
theorem ts10 : SoundFracSemi r10 1096 48820 3213 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 1071 1096 48820 3213 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 1071 1096 g0 g0 g0loss 28238670317667416328 373187986199361288 32427321767408672928 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨240,78⟩ (finish auxSeed2)) 1071 1096 48820 3213 394560) 17 214167802403648798 := ⟨r10,120,418,t10,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨240,78⟩ (finish auxSeed2)) 1096 265052954759934926 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨240,78⟩ (finish auxSeed2)) 1071 1096 48820 3213 394560) := schedule (strip auxSeed2 ⟨240,78⟩ (finish auxSeed2)) 1096 265052954759934926 44483352866034216 [⟨22,17540168,258883795497207918⟩,⟨18,22018607,214695957640745262⟩,⟨17,100000000,214167802403648798⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨240,78⟩ (finish auxSeed2)) 1071 1096 48820 3213 394560) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
theorem f2 : windowSemantic d0 1071 1096 48820 3213 394560 265052954759934926 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨240,78⟩ sched2_0 (WindowCoverSemantic.last ⟨240,78⟩ sched2_1)⟩
def stops : List Stop := [⟨516216,87744302320944132,177994801087231579⟩,⟨411000,21273757125846317,244465346282329394⟩,⟨394560,686148648240785,265052954759934926⟩]
theorem gate : doorsSemantic d0 1071 1096 48820 3213 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨454990727859171525505,345780069394266145,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1071 1096 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1096 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[11219],[35774,35382],[57522,57371,52415]],[(0,394560),(394560,16440),(411000,31309),(442309,16440),(458749,31309),(490058,16440),(506498,9718),(516216,21591),(537807,16440),(554247,9718),(563965,21591),(585556,16440),(601996,9718),(611714,21591),(633305,16440),(649745,9718),(659463,21591),(681054,16440),(697494,9718),(707212,21591),(728803,16440),(745243,9718),(754961,21591),(776552,16440),(792992,9718),(802710,21591),(824301,16440),(840741,9718),(850459,21591),(872050,16440),(888490,9718),(898208,21591),(919799,16440),(936239,9718),(945957,21591),(967548,16440),(983988,9718),(993706,21591),(1015297,16440),(1031737,9718),(1041455,21591),(1063046,16440),(1079486,9718),(1089204,21591),(1110795,16440),(1127235,9718),(1136953,21591),(1158544,16440),(1174984,9718),(1184702,21591),(1206293,16440),(1222733,9718),(1232451,21591),(1254042,16440),(1270482,9718),(1280200,21591),(1301791,16440),(1318231,9718),(1327949,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1071 1096 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1071 1096 48820 3213 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1071to1096

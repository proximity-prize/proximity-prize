import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan425to431
theorem fp : FracPrice 425 48174 1275 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,93500,589174,589174⟩
def g1 : Grid := ⟨5425,1784,3987,⟨3615633766,22733971148130,8387208953040,330999324480754056⟩,49660626517692⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 327060264841151976
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5805,1621169,1632242⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 425 431 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5425 1784 1546 93500 24953341619955712464 := approveClipFast 5425 1784 1546 93500 0 3131 3749 24953341619955712464 (by decide +kernel)
theorem e1 : Band.Earn 5425 1784 1546 5805 930878413679101608 := approveClipFast 5425 1784 1546 5805 0 2165 3749 930878413679101608 (by decide +kernel)
theorem e2 : Band.Earn 5425 1784 1033 93500 39686185733384307240 := approveClipFast 5425 1784 1033 93500 86 1592 4262 39686185733384307240 (by decide +kernel)
theorem e3 : Band.Earn 5425 1784 1033 5805 1623529015064600760 := approveClipFast 5425 1784 1033 5805 86 1592 4262 1623529015064600760 (by decide +kernel)
def r0 : Suite := ⟨⟨5425,1784,93500,5805,38,1465,693,1077,1546,1033,1784,4⟩,1437,1465,1084,10,9,0,2375,414988,10187914,269639,8915167,235953,6244,⟨2125,6,905,84,25,56,11,109,23,56,610,189⟩,⟨80258,6,905,164,873,312,32,855,108,54,1836,434⟩,5425,1784,2501,224⟩
theorem ts0 : SoundFracSemi r0 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 425 431 g1 g1 g1loss 24953341619955712464 930878413679101608 39686185733384307240 1623529015064600760 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨713,234⟩) 425 431 48174 1275 518493) 13 123450280633163843 := ⟨r0,388,776,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5425,1784,93500,5805,38,1465,693,1064,1546,1033,1784,4⟩,1437,1465,1071,10,9,0,2268,396140,10555759,279374,9213831,243858,6454,⟨2051,6,905,84,24,54,11,106,23,54,607,189⟩,⟨77461,6,905,162,824,312,32,855,108,54,1824,430⟩,5425,1784,2457,220⟩
theorem ts1 : SoundFracSemi r1 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 425 431 g1 g1 g1loss 24953341619955712464 930878413679101608 39686185733384307240 1623529015064600760 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨713,234⟩) 425 431 48174 1275 518493) 12 119493872050692874 := ⟨r1,401,802,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨713,234⟩) 431 220292007025874382 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨713,234⟩) 425 431 48174 1275 518493) := schedule (strip auxSeed0 empty ⟨713,234⟩) 431 220292007025874382 8242932454156700 [⟨13,7154193,123450280633163843⟩,⟨12,100000000,119493872050692874⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨713,234⟩) 425 431 48174 1275 518493) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4712,1550,3463,⟨2371369088,12951266297056,4779168233200,163784804268960576⟩,28289580916092⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 161833784137452648
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4712 1550 1362 93500 13810522168441828728 := approveClipFast 4712 1550 1362 93500 0 2776 3237 13810522168441828728 (by decide +kernel)
theorem e5 : Band.Earn 4712 1550 1362 5805 531540759471951240 := approveClipFast 4712 1550 1362 5805 0 2644 3237 531540759471951240 (by decide +kernel)
theorem e6 : Band.Earn 4712 1550 897 93500 22679449149610572984 := approveClipFast 4712 1550 897 93500 75 1381 3702 22679449149610572984 (by decide +kernel)
theorem e7 : Band.Earn 4712 1550 897 5805 992280816951366024 := approveClipFast 4712 1550 897 5805 75 1381 3702 992280816951366024 (by decide +kernel)
def r2 : Suite := ⟨⟨4712,1550,93500,5805,38,1291,625,958,1362,897,1550,4⟩,1263,1291,965,8,7,0,1838,320273,6507457,172230,5818485,153995,4075,⟨2181,6,786,89,24,57,11,111,23,2002700800057,588,187⟩,⟨82379,6,786,168,823,312,32,855,108,54,1860,442⟩,5308,1690,2719,240⟩
theorem ts2 : SoundFracSemi r2 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 425 431 g2 g2 g2loss 13810522168441828728 531540759471951240 22679449149610572984 992280816951366024 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 518493) 16 133992790711082043 := ⟨r2,333,666,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4712,1550,93500,5805,38,1291,611,940,1362,897,1550,4⟩,1263,1291,947,9,8,0,1783,310498,7042544,186391,6260312,165688,4385,⟨2015,6,786,81,25,53,11,106,23,2002800720053,535,171⟩,⟨76120,6,786,160,838,312,32,855,108,54,1812,426⟩,4712,1550,2613,231⟩
theorem ts3 : SoundFracSemi r3 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 425 431 g2 g2 g2loss 13810522168441828728 531540759471951240 22679449149610572984 992280816951366024 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 518493) 15 115756619665955573 := ⟨r3,351,702,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4712,1550,93500,5805,38,1291,611,903,1362,897,1550,4⟩,1263,1291,911,10,9,0,1723,264845,7847145,207686,6920134,183152,4847,⟨1809,6,786,73,25,59,10,104,22,59,539,166⟩,⟨68315,6,786,151,818,312,32,855,108,54,1758,408⟩,4712,1550,2475,220⟩
theorem ts4 : SoundFracSemi r4 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 425 431 g2 g2 g2loss 13810522168441828728 531540759471951240 22679449149610572984 992280816951366024 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 518493) 13 104912392434649020 := ⟨r4,388,776,t4,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨713,234⟩ ⟨1425,468⟩) 431 220292007025874382 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 518493) := schedule (strip auxSeed0 ⟨713,234⟩ ⟨1425,468⟩) 431 220292007025874382 27358946929351552 [⟨16,5888760,133992790711082043⟩,⟨15,17802226,115756619665955573⟩,⟨13,100000000,104912392434649020⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 518493) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,leaf0_1_2,trivial⟩
theorem e8 : Band.Earn 4000 1316 1169 93500 7014699071165955312 := approveClipFast 4000 1316 1169 93500 0 2395 2735 7014699071165955312 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1169 5805 290393852313223872 := approveClipFast 4000 1316 1169 5805 0 2395 2735 290393852313223872 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 762 93500 11816778856430548080 := approveClipFast 4000 1316 762 93500 64 1174 3142 11816778856430548080 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 762 5805 550232899629858720 := approveClipFast 4000 1316 762 5805 64 1174 3142 550232899629858720 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1316,93500,5805,38,1110,595,853,1169,762,1316,4⟩,1082,1110,860,6,5,0,1277,221163,3195616,84576,2986010,79029,2091,⟨2717,6,667,97,28,61,12,122,26,2003100870061,641,203⟩,⟨102651,6,667,188,909,333,34,930,119,58,2055,493⟩,6186,1960,3294,284⟩
theorem ts5 : SoundFracSemi r5 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 425 431 g0 g0 g0loss 7014699071165955312 290393852313223872 11816778856430548080 550232899629858720 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1425,468⟩ (finish auxSeed0)) 425 431 48174 1275 518493) 20 204819269017924945 := ⟨r5,257,515,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,93500,5805,38,1110,526,730,1169,762,1316,4⟩,1082,1110,740,9,9,0,1220,149840,5605463,148357,5004663,132456,3505,⟨1549,6,667,68,23,59,10,104,22,2002600610059,467,143⟩,⟨58520,6,667,140,743,312,32,855,108,54,1692,386⟩,4000,1316,2487,218⟩
theorem ts6 : SoundFracSemi r6 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 425 431 g0 g0 g0loss 7014699071165955312 290393852313223872 11816778856430548080 550232899629858720 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1425,468⟩ (finish auxSeed0)) 425 431 48174 1275 518493) 13 89799099198312659 := ⟨r6,380,760,t6,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1425,468⟩ (finish auxSeed0)) 431 220292007025874382 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1425,468⟩ (finish auxSeed0)) 425 431 48174 1275 518493) := schedule (strip auxSeed0 ⟨1425,468⟩ (finish auxSeed0)) 431 220292007025874382 121232972316303696 [⟨20,34237382,204819269017924945⟩,⟨13,100000000,89799099198312659⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1425,468⟩ (finish auxSeed0)) 425 431 48174 1275 518493) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
theorem f0 : windowSemantic d0 425 431 48174 1275 518493 220292007025874382 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨713,234⟩ sched0_0 (WindowCoverSemantic.more ⟨713,234⟩ ⟨1425,468⟩ sched0_1 (WindowCoverSemantic.last ⟨1425,468⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,5805,1621169,1632242⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 425 431 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r7 : Suite := ⟨⟨5425,1784,93500,5805,38,1465,693,1180,1546,1033,1784,4⟩,1437,1465,1185,7,6,0,2450,576270,7275788,192565,6550719,173375,4588,⟨2975,6,905,115,26,66,12,128,27,2002901040066,749,239⟩,⟨112381,6,905,202,855,329,36,969,125,60,2178,527⟩,7318,2336,2960,262⟩
theorem ts7 : SoundFracSemi r7 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 425 431 g1 g1 g1loss 24953341619955712464 930878413679101608 39686185733384307240 1623529015064600760 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨713,234⟩) 425 431 48174 1275 368505) 13 207704905398382245 := ⟨r7,285,772,t7,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨713,234⟩) 431 254092687971736725 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨713,234⟩) 425 431 48174 1275 368505) := schedule (strip auxSeed1 empty ⟨713,234⟩) 431 254092687971736725 8242932454156700 [⟨13,100000000,207704905398382245⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨713,234⟩) 425 431 48174 1275 368505) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r8 : Suite := ⟨⟨4712,1550,93500,5805,38,1291,663,1006,1362,897,1550,4⟩,1263,1291,1012,7,6,0,1731,346373,5157189,136493,4695993,124286,3289,⟨2752,6,786,100,27,62,12,124,26,2003100900062,664,209⟩,⟨103947,6,786,189,919,321,35,934,120,58,2065,496⟩,6303,1984,3054,267⟩
theorem ts8 : SoundFracSemi r8 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 425 431 g2 g2 g2loss 13810522168441828728 531540759471951240 22679449149610572984 992280816951366024 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 368505) 17 188247765442114793 := ⟨r8,285,628,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4712,1550,93500,5805,38,1291,611,1006,1362,897,1550,4⟩,1263,1291,1011,7,6,0,1699,398732,5604107,148321,5084802,134577,3561,⟨2532,6,786,100,25,65,11,118,26,2002800900065,655,209⟩,⟨95658,6,786,183,844,312,34,897,115,57,1992,479⟩,6182,1974,2930,257⟩
theorem ts9 : SoundFracSemi r9 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 425 431 g2 g2 g2loss 13810522168441828728 531540759471951240 22679449149610572984 992280816951366024 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 368505) 15 172237212702827959 := ⟨r9,285,680,t9,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨713,234⟩ ⟨1425,468⟩) 431 254092687971736725 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 368505) := schedule (strip auxSeed1 ⟨713,234⟩ ⟨1425,468⟩) 431 254092687971736725 23047754846348452 [⟨17,11152228,188247765442114793⟩,⟨15,100000000,172237212702827959⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 368505) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def r10 : Suite := ⟨⟨4000,1316,93500,5805,38,1110,632,871,1169,762,1316,4⟩,1082,1110,878,6,5,0,1210,209259,2720888,72012,2577491,68217,1805,⟨3191,6,667,98,33,71,12,133,28,3003700880070,658,207⟩,⟨120561,6,667,201,1078,351,36,1000,130,61,2203,530⟩,6480,2040,3570,305⟩
theorem ts10 : SoundFracSemi r10 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 425 431 g0 g0 g0loss 7014699071165955312 290393852313223872 11816778856430548080 550232899629858720 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1425,468⟩ (finish auxSeed1)) 425 431 48174 1275 368505) 21 245754292874451792 := ⟨r10,239,478,t10,by decide +kernel⟩
def r11 : Suite := ⟨⟨4000,1316,93500,5805,38,1110,526,825,1169,762,1316,4⟩,1082,1110,831,7,6,0,1243,247775,4094159,108358,3754752,99375,2630,⟨2121,6,667,85,25,56,11,108,23,2002800760056,561,179⟩,⟨80122,6,667,165,831,312,32,855,108,54,1842,436⟩,5136,1640,2910,253⟩
theorem ts11 : SoundFracSemi r11 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 425 431 g0 g0 g0loss 7014699071165955312 290393852313223872 11816778856430548080 550232899629858720 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1425,468⟩ (finish auxSeed1)) 425 431 48174 1275 368505) 18 141143440508810776 := ⟨r11,285,584,t11,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1425,468⟩ (finish auxSeed1)) 431 254092687971736725 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1425,468⟩ (finish auxSeed1)) 425 431 48174 1275 368505) := schedule (strip auxSeed1 ⟨1425,468⟩ (finish auxSeed1)) 431 254092687971736725 105441261891556023 [⟨21,13710624,245754292874451792⟩,⟨18,100000000,141143440508810776⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1425,468⟩ (finish auxSeed1)) 425 431 48174 1275 368505) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 425 431 48174 1275 368505 254092687971736725 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨713,234⟩ sched1_0 (WindowCoverSemantic.more ⟨713,234⟩ ⟨1425,468⟩ sched1_1 (WindowCoverSemantic.last ⟨1425,468⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5805,1621169,1632242⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 425 431 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r12 : Suite := ⟨⟨5425,1784,93500,5805,38,1465,693,1193,1546,1033,1784,4⟩,1437,1465,1198,7,6,0,2542,598134,6907944,182829,6252055,165470,4379,⟨3133,6,905,115,27,69,12,131,28,2003001040069,752,239⟩,⟨118365,6,905,205,914,345,36,992,129,61,2219,537⟩,7391,2350,3038,268⟩
theorem ts12 : SoundFracSemi r12 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 425 431 g1 g1 g1loss 24953341619955712464 930878413679101608 39686185733384307240 1623529015064600760 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨713,234⟩) 425 431 48174 1275 351696) 13 218944527378587738 := ⟨r12,272,772,t12,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨713,234⟩) 431 261633356500469665 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨713,234⟩) 425 431 48174 1275 351696) := schedule (strip auxSeed2 empty ⟨713,234⟩) 431 261633356500469665 8242932454156700 [⟨13,100000000,218944527378587738⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨713,234⟩) 425 431 48174 1275 351696) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r13 : Suite := ⟨⟨4712,1550,93500,5805,38,1291,663,1019,1362,897,1550,4⟩,1263,1291,1025,7,6,0,1819,364103,4896456,129592,4481891,118620,3139,⟨2898,6,786,101,29,65,12,125,27,2003200910065,671,211⟩,⟨109482,6,786,193,971,337,35,958,124,59,2113,508⟩,6421,2020,3134,274⟩
theorem ts13 : SoundFracSemi r13 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 425 431 g2 g2 g2loss 13810522168441828728 531540759471951240 22679449149610572984 992280816951366024 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 351696) 17 200047829756875051 := ⟨r13,272,628,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4712,1550,93500,5805,38,1291,611,1019,1362,897,1550,4⟩,1263,1291,1024,7,6,0,1777,417138,5320779,140822,4852972,128441,3399,⟨2667,6,786,100,27,60,12,120,26,2003000900060,657,209⟩,⟨100752,6,786,187,883,327,34,921,118,58,2040,490⟩,6236,1984,3007,263⟩
theorem ts14 : SoundFracSemi r14 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 425 431 g2 g2 g2loss 13810522168441828728 531540759471951240 22679449149610572984 992280816951366024 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 351696) 15 181381552661661431 := ⟨r14,272,680,t14,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨713,234⟩ ⟨1425,468⟩) 431 261633356500469665 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 351696) := schedule (strip auxSeed2 ⟨713,234⟩ ⟨1425,468⟩) 431 261633356500469665 23047754846348452 [⟨17,11152228,200047829756875051⟩,⟨15,100000000,181381552661661431⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨713,234⟩ ⟨1425,468⟩) 425 431 48174 1275 351696) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1425,468⟩ (finish auxSeed2)) 425 431 48174 1275 351696) 21 245754292874451792 := ⟨r10,239,478,t10,by decide +kernel⟩
def r15 : Suite := ⟨⟨4000,1316,93500,5805,38,1110,526,838,1169,762,1316,4⟩,1082,1110,844,7,6,0,1316,262580,3887169,102880,3583563,94844,2510,⟨2234,6,667,85,26,58,11,110,24,2003000760058,563,179⟩,⟨84388,6,667,169,864,312,32,855,108,54,1866,444⟩,5184,1650,2986,259⟩
theorem ts15 : SoundFracSemi r15 431 48174 1275 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 425 431 48174 1275 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 425 431 g0 g0 g0loss 7014699071165955312 290393852313223872 11816778856430548080 550232899629858720 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1425,468⟩ (finish auxSeed2)) 425 431 48174 1275 351696) 18 148684109037543716 := ⟨r15,272,584,t15,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1425,468⟩ (finish auxSeed2)) 431 261633356500469665 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1425,468⟩ (finish auxSeed2)) 425 431 48174 1275 351696) := schedule (strip auxSeed2 ⟨1425,468⟩ (finish auxSeed2)) 431 261633356500469665 105441261891556023 [⟨21,13710624,245754292874451792⟩,⟨18,100000000,148684109037543716⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1425,468⟩ (finish auxSeed2)) 425 431 48174 1275 351696) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem f2 : windowSemantic d0 425 431 48174 1275 351696 261633356500469665 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨713,234⟩ sched2_0 (WindowCoverSemantic.more ⟨713,234⟩ ⟨1425,468⟩ sched2_1 (WindowCoverSemantic.last ⟨1425,468⟩ sched2_2))⟩
def stops : List Stop := [⟨518493,45447096382301329,220292007025874382⟩,⟨368505,11646415436438986,254092687971736725⟩,⟨351696,4105746907706046,261633356500469665⟩]
theorem gate : doorsSemantic d0 425 431 48174 1275 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨450423916187000654305,342309847758877945,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 425 431 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 431 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20639],[29319,25330],[46302,44856,41927]],[(0,351696),(351696,16809),(368505,30940),(399445,16809),(416254,30940),(447194,16809),(464003,30940),(494943,16809),(511752,6741),(518493,24199),(542692,16809),(559501,6741),(566242,24199),(590441,16809),(607250,6741),(613991,24199),(638190,16809),(654999,6741),(661740,24199),(685939,16809),(702748,6741),(709489,24199),(733688,16809),(750497,6741),(757238,24199),(781437,16809),(798246,6741),(804987,24199),(829186,16809),(845995,6741),(852736,24199),(876935,16809),(893744,6741),(900485,24199),(924684,16809),(941493,6741),(948234,24199),(972433,16809),(989242,6741),(995983,24199),(1020182,16809),(1036991,6741),(1043732,24199),(1067931,16809),(1084740,6741),(1091481,24199),(1115680,16809),(1132489,6741),(1139230,24199),(1163429,16809),(1180238,6741),(1186979,24199),(1211178,16809),(1227987,6741),(1234728,24199),(1258927,16809),(1275736,6741),(1282477,24199),(1306676,16809),(1323485,6741),(1330226,24199),(1354425,16809),(1371234,6741),(1377975,24199),(1402174,16809),(1418983,6741),(1425724,24199),(1449923,16809),(1466732,6741),(1473473,24199),(1497672,16809),(1514481,6741),(1521222,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 425 431 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 425 431 48174 1275 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan425to431

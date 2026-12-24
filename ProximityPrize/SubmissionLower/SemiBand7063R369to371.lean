import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan369to371
theorem fp : FracPrice 369 48118 1107 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,78597,585866,585866⟩
def g1 : Grid := ⟨6433,2116,4728,⟨6029081856,44954232431316,16588802309544,776001878995445376⟩,98196873387732⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 766764038527075464
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6996,1822402,1826829⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 369 371 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6433 2116 1967 78597 33882493910149506024 := approveClipFast 6433 2116 1967 78597 0 4113 4312 33882493910149506024 (by decide +kernel)
theorem e1 : Band.Earn 6433 2116 1967 6996 1838949662714055696 := approveClipFast 6433 2116 1967 6996 0 2680 4312 1838949662714055696 (by decide +kernel)
theorem e2 : Band.Earn 6433 2116 1393 78597 59841014535074660472 := approveClipFast 6433 2116 1393 78597 35 2391 4886 59841014535074660472 (by decide +kernel)
theorem e3 : Band.Earn 6433 2116 1393 6996 3434496971414073696 := approveClipFast 6433 2116 1393 6996 35 2391 4886 3434496971414073696 (by decide +kernel)
def r0 : Suite := ⟨⟨6433,2116,78597,6996,44,1871,889,1455,1967,1393,2116,4⟩,1839,1871,1460,9,8,0,2647,825469,15443342,355288,13355034,307245,7068,⟨2338,6,1073,109,21,61,11,114,24,2002300990061,705,225⟩,⟨101607,6,1073,190,844,500,48,1800,200,100,2937,578⟩,6483,2116,2837,252⟩
theorem ts0 : SoundFracSemi r0 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 369 371 g1 g1 g1loss 33882493910149506024 1838949662714055696 59841014535074660472 3434496971414073696 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 369 371 48118 1107 463008) 15 165607167211841827 := ⟨r0,416,982,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 371 222403714930967759 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 369 371 48118 1107 463008) := schedule (strip auxSeed0 empty ⟨340,112⟩) 371 222403714930967759 1518446026860409 [⟨15,100000000,165607167211841827⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 369 371 48118 1107 463008) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6093,2004,4478,⟨5122597828,36176156072648,13348524532208,591500701305074160⟩,79020505750380⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 584460732182253168
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6093 2004 1872 78597 26908002472082260464 := approveClipFast 6093 2004 1872 78597 0 3923 4075 26908002472082260464 (by decide +kernel)
theorem e5 : Band.Earn 6093 2004 1872 6996 1511255036348927568 := approveClipFast 6093 2004 1872 6996 0 2908 4075 1511255036348927568 (by decide +kernel)
theorem e6 : Band.Earn 6093 2004 1320 78597 48226693887566108136 := approveClipFast 6093 2004 1320 78597 33 2267 4627 48226693887566108136 (by decide +kernel)
theorem e7 : Band.Earn 6093 2004 1320 6996 2850588070048519344 := approveClipFast 6093 2004 1320 6996 33 2267 4627 2850588070048519344 (by decide +kernel)
def r1 : Suite := ⟨⟨6093,2004,78597,6996,44,1782,876,1366,1872,1320,2004,4⟩,1750,1782,1372,9,8,0,2521,671129,13520280,311046,11735346,269982,6211,⟨2269,6,1016,103,22,59,11,111,24,2002400930059,666,213⟩,⟨98598,6,1016,185,873,500,48,1800,200,100,2907,568⟩,6093,2004,2872,254⟩
theorem ts1 : SoundFracSemi r1 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 369 371 g2 g2 g2loss 26908002472082260464 1511255036348927568 48226693887566108136 2850588070048519344 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 463008) 17 160020344856695059 := ⟨r1,416,906,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6093,2004,78597,6996,44,1782,847,1366,1872,1320,2004,4⟩,1750,1782,1371,9,8,0,2281,710768,13968891,321367,12110978,278624,6410,⟨2196,6,1016,103,21,57,11,112,23,2002300930057,667,213⟩,⟨95431,6,1016,183,838,500,48,1800,200,100,2895,564⟩,6093,2004,2825,250⟩
theorem ts2 : SoundFracSemi r2 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 369 371 g2 g2 g2loss 26908002472082260464 1511255036348927568 48226693887566108136 2850588070048519344 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 463008) 16 155003324249258734 := ⟨r2,416,935,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 371 222403714930967759 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 463008) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 371 222403714930967759 6577534296668630 [⟨17,5560970,160020344856695059⟩,⟨16,100000000,155003324249258734⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 463008) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5583,1836,4103,⟨3940721626,25499750884266,9407813583204,382071849019136952⟩,55697612783220⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 377525205038512512
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5583 1836 1728 78597 18568870715768057712 := approveClipFast 5583 1836 1728 78597 0 3633 3721 18568870715768057712 (by decide +kernel)
theorem e9 : Band.Earn 5583 1836 1728 6996 1060699498107710688 := approveClipFast 5583 1836 1728 6996 0 3250 3721 1060699498107710688 (by decide +kernel)
theorem e10 : Band.Earn 5583 1836 1209 78597 34102331727016640976 := approveClipFast 5583 1836 1209 78597 30 2076 4240 34102331727016640976 (by decide +kernel)
theorem e11 : Band.Earn 5583 1836 1209 6996 2103857542280798784 := approveClipFast 5583 1836 1209 6996 30 2076 4240 2103857542280798784 (by decide +kernel)
def r3 : Suite := ⟨⟨5583,1836,78597,6996,44,1647,828,1238,1728,1209,1836,4⟩,1615,1647,1244,9,8,0,1918,509178,11030613,253769,9639877,221774,5102,⟨2139,6,931,95,22,56,11,109,23,2002500860056,622,197⟩,⟨92951,6,931,178,888,500,48,1800,200,100,2865,554⟩,5583,1836,2913,256⟩
theorem ts3 : SoundFracSemi r3 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 369 371 g3 g3 g3loss 18568870715768057712 1060699498107710688 34102331727016640976 2103857542280798784 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1683,554⟩) 369 371 48118 1107 463008) 19 150264240113617334 := ⟨r3,409,819,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5583,1836,78597,6996,44,1647,784,1231,1728,1209,1836,4⟩,1615,1647,1237,9,8,0,2076,551880,11863423,272929,10331529,237686,5468,⟨1989,6,931,95,21,52,11,105,23,2002300870052,624,197⟩,⟨86425,6,931,173,821,500,48,1800,200,100,2835,544⟩,5583,1836,2809,247⟩
theorem ts4 : SoundFracSemi r4 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 369 371 g3 g3 g3loss 18568870715768057712 1060699498107710688 34102331727016640976 2103857542280798784 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1683,554⟩) 369 371 48118 1107 463008) 18 140115687119580440 := ⟨r4,416,863,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1683,554⟩) 371 222403714930967759 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1683,554⟩) 369 371 48118 1107 463008) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1683,554⟩) 371 222403714930967759 27723455022174842 [⟨19,5003968,150264240113617334⟩,⟨18,100000000,140115687119580440⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1683,554⟩) 369 371 48118 1107 463008) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1484 78597 9475551132630922080 := approveClipFast 4750 1562 1484 78597 0 3132 3152 9475551132630922080 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1484 6996 567374661348669720 := approveClipFast 4750 1562 1484 6996 0 3132 3152 567374661348669720 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1029 78597 17948315614194350928 := approveClipFast 4750 1562 1029 78597 26 1767 3607 17948315614194350928 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1029 6996 1182216798303063480 := approveClipFast 4750 1562 1029 6996 26 1767 3607 1182216798303063480 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,78597,6996,44,1418,685,1052,1484,1029,1562,4⟩,1386,1418,1058,8,7,0,1463,387465,7471009,171877,6648690,152959,3518,⟨1945,6,792,90,21,59,10,104,22,2002400810059,587,187⟩,⟨84512,6,792,170,838,500,48,1800,200,100,2817,538⟩,5272,1680,3012,261⟩
theorem ts5 : SoundFracSemi r5 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 369 371 g4 g4 g4loss 9475551132630922080 567374661348669720 17948315614194350928 1182216798303063480 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1683,554⟩ ⟨2453,806⟩) 369 371 48118 1107 463008) 21 143564294682522706 := ⟨r5,366,733,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,78597,6996,44,1418,677,1002,1484,1029,1562,4⟩,1386,1418,1009,9,8,0,1419,326945,8686537,199841,7637572,175709,4042,⟨1673,6,792,81,20,59,10,104,22,2002300740059,545,169⟩,⟨72686,6,792,157,795,500,48,1800,200,100,2739,512⟩,4750,1562,2793,243⟩
theorem ts6 : SoundFracSemi r6 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 369 371 g4 g4 g4loss 9475551132630922080 567374661348669720 17948315614194350928 1182216798303063480 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1683,554⟩ ⟨2453,806⟩) 369 371 48118 1107 463008) 18 117527281920719307 := ⟨r6,416,832,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1683,554⟩ ⟨2453,806⟩) 371 222403714930967759 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1683,554⟩ ⟨2453,806⟩) 369 371 48118 1107 463008) := schedule (strip auxSeed0 ⟨1683,554⟩ ⟨2453,806⟩) 371 222403714930967759 45608347130451683 [⟨21,13710624,143564294682522706⟩,⟨18,100000000,117527281920719307⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1683,554⟩ ⟨2453,806⟩) 369 371 48118 1107 463008) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1253 78597 4584917652455781360 := approveClipFast 3980 1310 1253 78597 0 2652 2631 4584917652455781360 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1253 6996 296817444931945104 := approveClipFast 3980 1310 1253 6996 0 2652 2631 296817444931945104 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 862 78597 8906029578690757056 := approveClipFast 3980 1310 862 78597 22 1479 3022 8906029578690757056 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 862 6996 620831037707681904 := approveClipFast 3980 1310 862 6996 22 1479 3022 620831037707681904 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,78597,6996,44,1198,595,897,1253,862,1310,4⟩,1166,1198,903,6,6,0,1031,272066,4125538,94911,3802138,87471,2012,⟨2075,6,664,96,21,54,11,107,23,2002400860054,620,199⟩,⟨90180,6,664,174,920,500,48,1800,200,100,2841,546⟩,5855,1880,3397,288⟩
theorem ts7 : SoundFracSemi r7 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 369 371 g0 g0 g0loss 4584917652455781360 296817444931945104 8906029578690757056 620831037707681904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2453,806⟩ ⟨5725,1884⟩) 369 371 48118 1107 463008) 24 185354822375964527 := ⟨r7,301,603,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,78597,6996,44,1198,572,782,1253,862,1310,4⟩,1166,1198,792,9,8,0,1015,165196,6123100,140867,5451784,125423,2885,⟨1398,6,664,68,20,59,10,104,22,2002300610059,467,143⟩,⟨60760,6,664,142,795,500,48,1800,200,100,2649,482⟩,3980,1310,2788,240⟩
theorem ts8 : SoundFracSemi r8 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 369 371 g0 g0 g0loss 4584917652455781360 296817444931945104 8906029578690757056 620831037707681904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2453,806⟩ ⟨5725,1884⟩) 369 371 48118 1107 463008) 18 98354654055612282 := ⟨r8,416,832,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2453,806⟩ ⟨5725,1884⟩) 371 222403714930967759 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2453,806⟩ ⟨5725,1884⟩) 369 371 48118 1107 463008) := schedule (strip auxSeed0 ⟨2453,806⟩ ⟨5725,1884⟩) 371 222403714930967759 103981467689017114 [⟨24,24368365,185354822375964527⟩,⟨18,100000000,98354654055612282⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2453,806⟩ ⟨5725,1884⟩) 369 371 48118 1107 463008) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5725,1884⟩ (finish auxSeed0)) 369 371 48118 1107 463008) 24 185354822375964527 := ⟨r7,301,603,t7,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5725,1884⟩ (finish auxSeed0)) 369 371 48118 1107 463008) 18 98354654055612282 := ⟨r8,416,832,t8,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5725,1884⟩ (finish auxSeed0)) 371 222403714930967759 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5725,1884⟩ (finish auxSeed0)) 369 371 48118 1107 463008) := schedule (strip auxSeed0 ⟨5725,1884⟩ (finish auxSeed0)) 371 222403714930967759 119755815047379105 [⟨24,24368365,185354822375964527⟩,⟨18,100000000,98354654055612282⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5725,1884⟩ (finish auxSeed0)) 369 371 48118 1107 463008) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 369 371 48118 1107 463008 222403714930967759 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1683,554⟩ sched0_2 (WindowCoverSemantic.more ⟨1683,554⟩ ⟨2453,806⟩ sched0_3 (WindowCoverSemantic.more ⟨2453,806⟩ ⟨5725,1884⟩ sched0_4 (WindowCoverSemantic.last ⟨5725,1884⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6330,2082,4652,⟨5743691560,42140270092438,15549614251456,715798151802468816⟩,92038064348160⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 707279082581911464
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,6996,1800830,1805234⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 369 371 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6330 2082 1938 78597 31651173770798851416 := approveClipFast 6330 2082 1938 78597 0 4055 4240 31651173770798851416 (by decide +kernel)
theorem e21 : Band.Earn 6330 2082 1938 6996 1739040028224910200 := approveClipFast 6330 2082 1938 6996 0 2749 4240 1739040028224910200 (by decide +kernel)
theorem e22 : Band.Earn 6330 2082 1371 78597 56110916035977633432 := approveClipFast 6330 2082 1371 78597 35 2354 4807 56110916035977633432 (by decide +kernel)
theorem e23 : Band.Earn 6330 2082 1371 6996 3249440168937791544 := approveClipFast 6330 2082 1371 6996 35 2354 4807 3249440168937791544 (by decide +kernel)
def r9 : Suite := ⟨⟨6330,2082,78597,6996,44,1844,876,1487,1938,1371,2082,4⟩,1812,1844,1492,8,7,0,2918,910564,12690461,291956,11137460,256227,5894,⟨2710,6,1055,119,23,61,12,122,26,2002501080061,767,245⟩,⟨117791,6,1055,206,887,500,48,1800,200,100,3033,610⟩,7364,2354,3080,271⟩
theorem ts9 : SoundFracSemi r9 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 369 371 g5 g5 g5loss 31651173770798851416 1739040028224910200 56110916035977633432 3249440168937791544 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 369 371 48118 1107 397341) 15 208703939263365272 := ⟨r9,357,968,t9,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 371 237123237070527138 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 369 371 48118 1107 397341) := schedule (strip auxSeed1 empty ⟨340,112⟩) 371 237123237070527138 1493920397338192 [⟨15,100000000,208703939263365272⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 369 371 48118 1107 397341) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5990,1970,4402,⟨4866813176,33788494554230,12466820619800,543136838941314576⟩,73794827115384⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 536672770959856944
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5990 1970 1843 78597 25029785987415266832 := approveClipFast 5990 1970 1843 78597 0 3864 4003 25029785987415266832 (by decide +kernel)
theorem e25 : Band.Earn 5990 1970 1843 6996 1415343370320216720 := approveClipFast 5990 1970 1843 6996 0 2977 4003 1415343370320216720 (by decide +kernel)
theorem e26 : Band.Earn 5990 1970 1297 78597 45085508428757082336 := approveClipFast 5990 1970 1297 78597 33 2226 4549 45085508428757082336 (by decide +kernel)
theorem e27 : Band.Earn 5990 1970 1297 6996 2688993837905778792 := approveClipFast 5990 1970 1297 6996 33 2226 4549 2688993837905778792 (by decide +kernel)
def r10 : Suite := ⟨⟨5990,1970,78597,6996,44,1755,869,1398,1843,1297,1970,4⟩,1723,1755,1403,8,7,0,2379,741395,11009987,253295,9701994,223203,5135,⟨2647,6,999,113,23,60,12,120,26,2002601020060,729,233⟩,⟨115028,6,999,201,920,500,48,1800,200,100,3003,600⟩,6907,2208,3129,275⟩
theorem ts10 : SoundFracSemi r10 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 369 371 g6 g6 g6loss 25029785987415266832 1415343370320216720 45085508428757082336 2688993837905778792 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 397341) 17 201948161113690523 := ⟨r10,357,886,t10,by decide +kernel⟩
def r11 : Suite := ⟨⟨5990,1970,78597,6996,44,1755,835,1398,1843,1297,1970,4⟩,1723,1755,1403,8,7,0,2530,788957,11448321,263379,10074303,231768,5332,⟨2545,6,999,113,22,66,11,118,26,2002501020065,730,233⟩,⟨110624,6,999,199,869,500,48,1800,200,100,2991,596⟩,6909,2206,3068,270⟩
theorem ts11 : SoundFracSemi r11 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 369 371 g6 g6 g6loss 25029785987415266832 1415343370320216720 45085508428757082336 2688993837905778792 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 397341) 16 194353189122032020 := ⟨r11,357,920,t11,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 371 237123237070527138 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 397341) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 371 237123237070527138 6469877212346142 [⟨17,5560970,201948161113690523⟩,⟨16,100000000,194353189122032020⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 397341) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def g7 : Grid := ⟨5480,1802,4028,⟨3726306320,23667235518718,8731181041396,348083432308824432⟩,51717573911784⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 343941459543829608
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5480 1802 1698 78597 17180162138607269328 := approveClipFast 5480 1802 1698 78597 0 3571 3650 17180162138607269328 (by decide +kernel)
theorem e29 : Band.Earn 5480 1802 1698 6996 979429699915091424 := approveClipFast 5480 1802 1698 6996 0 3319 3650 979429699915091424 (by decide +kernel)
theorem e30 : Band.Earn 5480 1802 1187 78597 31659231241319809752 := approveClipFast 5480 1802 1187 78597 30 2038 4161 31659231241319809752 (by decide +kernel)
theorem e31 : Band.Earn 5480 1802 1187 6996 1969468734144753648 := approveClipFast 5480 1802 1187 6996 30 2038 4161 1969468734144753648 (by decide +kernel)
def r12 : Suite := ⟨⟨5480,1802,78597,6996,44,1619,862,1262,1698,1187,1802,4⟩,1587,1619,1268,8,7,0,1908,506412,8609129,198061,7647042,175927,4047,⟨2591,6,914,103,25,58,12,119,26,2002800930058,674,215⟩,⟨112609,6,914,196,977,500,48,1800,200,100,2973,590⟩,6278,2004,3237,282⟩
theorem ts12 : SoundFracSemi r12 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 369 371 g7 g7 g7loss 17180162138607269328 979429699915091424 31659231241319809752 1969468734144753648 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1580,520⟩) 369 371 48118 1107 397341) 20 195684065652587454 := ⟨r12,357,757,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨5480,1802,78597,6996,44,1619,819,1262,1698,1187,1802,4⟩,1587,1619,1268,8,7,0,2110,560715,9119735,209808,8081415,185920,4277,⟨2446,6,914,103,24,63,11,117,25,2002600930063,672,213⟩,⟨106304,6,914,192,909,500,48,1800,200,100,2949,582⟩,6234,1976,3145,274⟩
theorem ts13 : SoundFracSemi r13 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 369 371 g7 g7 g7loss 17180162138607269328 979429699915091424 31659231241319809752 1969468734144753648 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1580,520⟩) 369 371 48118 1107 397341) 19 183491926575278973 := ⟨r13,357,800,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨5480,1802,78597,6996,44,1619,776,1262,1698,1187,1802,4⟩,1587,1619,1267,8,7,0,1975,615019,9630342,221555,8515788,195913,4507,⟨2316,6,914,103,22,60,11,113,24,2002500930060,668,213⟩,⟨100668,6,914,188,861,500,48,1800,200,100,2925,574⟩,6177,1970,3060,267⟩
theorem ts14 : SoundFracSemi r14 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 369 371 g7 g7 g7loss 17180162138607269328 979429699915091424 31659231241319809752 1969468734144753648 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1580,520⟩) 369 371 48118 1107 397341) 18 173305660565539210 := ⟨r14,357,843,t14,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1580,520⟩) 371 237123237070527138 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1580,520⟩) 369 371 48118 1107 397341) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1580,520⟩) 371 237123237070527138 20323548550788416 [⟨20,4765341,195684065652587454⟩,⟨19,9550086,183491926575278973⟩,⟨18,100000000,173305660565539210⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1580,520⟩) 369 371 48118 1107 397341) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,leaf1_2_2,trivial⟩
def r15 : Suite := ⟨⟨4750,1562,78597,6996,44,1418,705,1062,1484,1029,1562,4⟩,1386,1418,1068,8,7,0,1437,380515,7040732,161978,6290709,144723,3329,⟨2064,6,792,90,23,54,11,107,23,2002600800054,587,187⟩,⟨89677,6,792,174,899,500,48,1800,200,100,2841,546⟩,5293,1688,3102,268⟩
theorem ts15 : SoundFracSemi r15 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 369 371 g4 g4 g4loss 9475551132630922080 567374661348669720 17948315614194350928 1182216798303063480 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1580,520⟩ ⟨2350,772⟩) 369 371 48118 1107 397341) 21 152282203835307570 := ⟨r15,356,713,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4750,1562,78597,6996,44,1418,677,1061,1484,1029,1562,4⟩,1386,1418,1067,8,7,0,1542,408829,7352821,169158,6556098,150829,3469,⟨1976,6,792,90,22,52,11,105,23,2002500800052,582,187⟩,⟨85871,6,792,171,855,500,48,1800,200,100,2823,540⟩,5231,1682,3036,263⟩
theorem ts16 : SoundFracSemi r16 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 369 371 g4 g4 g4loss 9475551132630922080 567374661348669720 17948315614194350928 1182216798303063480 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1580,520⟩ ⟨2350,772⟩) 369 371 48118 1107 397341) 20 145284167000693997 := ⟨r16,357,741,t16,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1580,520⟩ ⟨2350,772⟩) 371 237123237070527138 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1580,520⟩ ⟨2350,772⟩) 369 371 48118 1107 397341) := schedule (strip auxSeed1 ⟨1580,520⟩ ⟨2350,772⟩) 371 237123237070527138 41432381416957460 [⟨21,4548449,152282203835307570⟩,⟨20,100000000,145284167000693997⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1580,520⟩ ⟨2350,772⟩) 369 371 48118 1107 397341) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r17 : Suite := ⟨⟨3980,1310,78597,6996,44,1198,615,907,1253,862,1310,4⟩,1166,1198,913,6,5,0,1009,266017,3833702,88197,3554053,81764,1881,⟨2233,6,664,97,23,58,11,110,24,2002600870058,629,201⟩,⟨97045,6,664,184,856,500,48,1800,200,100,2901,566⟩,5996,1916,3524,298⟩
theorem ts17 : SoundFracSemi r17 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 369 371 g0 g0 g0loss 4584917652455781360 296817444931945104 8906029578690757056 620831037707681904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2350,772⟩ ⟨5634,1852⟩) 369 371 48118 1107 397341) 24 201701001868273092 := ⟨r17,291,583,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨3980,1310,78597,6996,44,1198,572,841,1253,862,1310,4⟩,1166,1198,848,8,7,0,992,227317,5182970,119239,4679816,107663,2476,⟨1652,6,664,75,22,59,10,104,22,2002500660059,497,157⟩,⟨71781,6,664,155,829,500,48,1800,200,100,2727,508⟩,4355,1376,3031,260⟩
theorem ts18 : SoundFracSemi r18 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 369 371 g0 g0 g0loss 4584917652455781360 296817444931945104 8906029578690757056 620831037707681904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2350,772⟩ ⟨5634,1852⟩) 369 371 48118 1107 397341) 20 119487973696767159 := ⟨r18,357,714,t18,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2350,772⟩ ⟨5634,1852⟩) 371 237123237070527138 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2350,772⟩ ⟨5634,1852⟩) 369 371 48118 1107 397341) := schedule (strip auxSeed1 ⟨2350,772⟩ ⟨5634,1852⟩) 371 237123237070527138 99070581319783281 [⟨24,16117396,201701001868273092⟩,⟨20,100000000,119487973696767159⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2350,772⟩ ⟨5634,1852⟩) 369 371 48118 1107 397341) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5634,1852⟩ (finish auxSeed1)) 369 371 48118 1107 397341) 24 201701001868273092 := ⟨r17,291,583,t17,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5634,1852⟩ (finish auxSeed1)) 369 371 48118 1107 397341) 20 119487973696767159 := ⟨r18,357,714,t18,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5634,1852⟩ (finish auxSeed1)) 371 237123237070527138 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5634,1852⟩ (finish auxSeed1)) 369 371 48118 1107 397341) := schedule (strip auxSeed1 ⟨5634,1852⟩ (finish auxSeed1)) 371 237123237070527138 114083236359247741 [⟨24,16117396,201701001868273092⟩,⟨20,100000000,119487973696767159⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5634,1852⟩ (finish auxSeed1)) 369 371 48118 1107 397341) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 369 371 48118 1107 397341 237123237070527138 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1580,520⟩ sched1_2 (WindowCoverSemantic.more ⟨1580,520⟩ ⟨2350,772⟩ sched1_3 (WindowCoverSemantic.more ⟨2350,772⟩ ⟨5634,1852⟩ sched1_4 (WindowCoverSemantic.last ⟨5634,1852⟩ sched1_5)))))⟩
def g8 : Grid := ⟨6200,2040,4557,⟨5400886821,38813289148280,14326386222100,645684834646881792⟩,84785942429784⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 637993553044937904
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,6250,1711669,1715705⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 369 371 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 6200 2040 1876 78597 30283354237520842200 := approveClipFast 6200 2040 1876 78597 0 3904 4175 30283354237520842200 (by decide +kernel)
theorem e33 : Band.Earn 6200 2040 1876 6250 1346321771192013840 := approveClipFast 6200 2040 1876 6250 0 2091 4175 1346321771192013840 (by decide +kernel)
theorem e34 : Band.Earn 6200 2040 1343 78597 51715162466656311816 := approveClipFast 6200 2040 1343 78597 34 2305 4708 51715162466656311816 (by decide +kernel)
theorem e35 : Band.Earn 6200 2040 1343 6250 2558675398831758144 := approveClipFast 6200 2040 1343 6250 34 2057 4708 2558675398831758144 (by decide +kernel)
def r19 : Suite := ⟨⟨6200,2040,78597,6250,44,1783,847,1470,1876,1343,2040,4⟩,1751,1783,1474,7,6,0,2445,917812,10244225,235678,9130600,210058,4832,⟨3157,6,1034,131,24,70,12,132,28,2002601190070,843,269⟩,⟨137203,6,1034,225,921,500,48,1800,200,100,3147,648⟩,8515,2718,3174,279⟩
theorem ts19 : SoundFracSemi r19 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 369 371 g8 g8 g8loss 30283354237520842200 1346321771192013840 51715162466656311816 2558675398831758144 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 369 371 48118 1107 348369) 14 242946956270710298 := ⟨r19,313,936,t19,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 371 263768153323304054 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 369 371 48118 1107 348369) := schedule (strip auxSeed2 empty ⟨340,112⟩) 371 263768153323304054 1775498544075441 [⟨14,100000000,242946956270710298⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 369 371 48118 1107 348369) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def g9 : Grid := ⟨5860,1928,4307,⟨4560208825,30974335176900,11432198635260,487046305835120544⟩,67660666571100⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 481244773137763992
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5860 1928 1784 78597 23772477613572759600 := approveClipFast 5860 1928 1784 78597 0 3723 3935 23772477613572759600 (by decide +kernel)
theorem e37 : Band.Earn 5860 1928 1784 6250 1128233343533008104 := approveClipFast 5860 1928 1784 6250 0 2319 3935 1128233343533008104 (by decide +kernel)
theorem e38 : Band.Earn 5860 1928 1269 78597 41357749322910234384 := approveClipFast 5860 1928 1269 78597 32 2178 4450 41357749322910234384 (by decide +kernel)
theorem e39 : Band.Earn 5860 1928 1269 6250 2088957524569716960 := approveClipFast 5860 1928 1269 6250 32 2178 4450 2088957524569716960 (by decide +kernel)
def r20 : Suite := ⟨⟨5860,1928,78597,6250,44,1696,806,1383,1784,1269,1928,4⟩,1664,1696,1387,7,6,0,2132,799872,9239859,212571,8258253,189988,4370,⟨2955,6,977,124,24,66,12,128,27,2002601120066,797,255⟩,⟨128423,6,977,216,914,500,48,1800,200,100,3093,630⟩,7904,2530,3158,276⟩
theorem ts20 : SoundFracSemi r20 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 369 371 g9 g9 g9loss 23772477613572759600 1128233343533008104 41357749322910234384 2088957524569716960 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 348369) 15 224106688013087948 := ⟨r20,313,890,t20,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 371 263768153323304054 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 348369) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 371 263768153323304054 9018526402499100 [⟨15,100000000,224106688013087948⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 369 371 48118 1107 348369) (by decide +kernel) ⟨leaf2_1_0,trivial⟩
def g10 : Grid := ⟨5350,1760,3932,⟨3470215831,21519040440170,7941476017200,308948369995587648⟩,47004703384836⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 305268608453036856
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5350 1760 1641 78597 16182292810587149808 := approveClipFast 5350 1760 1641 78597 0 3436 3581 16182292810587149808 (by decide +kernel)
theorem e41 : Band.Earn 5350 1760 1641 6250 813272169400604280 := approveClipFast 5350 1760 1641 6250 0 2661 3581 813272169400604280 (by decide +kernel)
theorem e42 : Band.Earn 5350 1760 1159 78597 28804322547879007968 := approveClipFast 5350 1760 1159 78597 29 1990 4063 28804322547879007968 (by decide +kernel)
theorem e43 : Band.Earn 5350 1760 1159 6250 1529476398774785376 := approveClipFast 5350 1760 1159 6250 29 1990 4063 1529476398774785376 (by decide +kernel)
def r21 : Suite := ⟨⟨5350,1760,78597,6250,44,1563,800,1250,1641,1159,1760,4⟩,1531,1563,1255,7,6,0,1814,564144,7242990,166631,6524637,150105,3453,⟨2868,6,892,113,25,64,12,124,27,2002801020064,733,235⟩,⟨124644,6,892,209,963,500,48,1800,200,100,3051,616⟩,7116,2282,3257,283⟩
theorem ts21 : SoundFracSemi r21 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 369 371 g10 g10 g10loss 16182292810587149808 813272169400604280 28804322547879007968 1529476398774785376 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1450,478⟩) 369 371 48118 1107 348369) 18 214221094876901661 := ⟨r21,313,763,t21,by decide +kernel⟩
def r22 : Suite := ⟨⟨5350,1760,78597,6250,44,1563,743,1250,1641,1159,1760,4⟩,1531,1563,1255,7,6,0,2040,635444,7807761,179624,7012058,161319,3711,⟨2661,6,892,113,23,60,12,120,26,2002601020060,729,233⟩,⟨115628,6,892,203,896,500,48,1800,200,100,3015,604⟩,7040,2250,3137,273⟩
theorem ts22 : SoundFracSemi r22 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 369 371 g10 g10 g10loss 16182292810587149808 813272169400604280 28804322547879007968 1529476398774785376 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1450,478⟩) 369 371 48118 1107 348369) 16 197222673858218102 := ⟨r22,313,820,t22,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,280⟩ ⟨1450,478⟩) 371 263768153323304054 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1450,478⟩) 369 371 48118 1107 348369) := schedule (strip auxSeed2 ⟨850,280⟩ ⟨1450,478⟩) 371 263768153323304054 21837059713371265 [⟨18,10561466,214221094876901661⟩,⟨16,100000000,197222673858218102⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1450,478⟩) 369 371 48118 1107 348369) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1470 78597 9794225789613136296 := approveClipFast 4750 1562 1470 78597 0 3090 3166 9794225789613136296 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1470 6250 492496725918639528 := approveClipFast 4750 1562 1470 6250 0 3063 3166 492496725918639528 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 1029 6250 1007533348118640072 := approveClipFast 4750 1562 1029 6250 26 1767 3607 1007533348118640072 (by decide +kernel)
def r23 : Suite := ⟨⟨4750,1562,78597,6250,44,1401,768,1088,1470,1029,1562,4⟩,1369,1401,1095,7,6,0,1517,349534,5325394,122515,4852446,111635,2568,⟨2728,6,792,101,27,61,12,123,26,2003000910061,666,211⟩,⟨118562,6,792,200,1040,500,48,1800,200,100,2997,598⟩,6335,2008,3372,290⟩
theorem ts23 : SoundFracSemi r23 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 369 371 g4 g4 g4loss 9794225789613136296 492496725918639528 17948315614194350928 1007533348118640072 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1450,478⟩ ⟨2220,730⟩) 369 371 48118 1107 348369) 21 201702011382858001 := ⟨r23,313,633,t23,by decide +kernel⟩
def r24 : Suite := ⟨⟨4750,1562,78597,6250,44,1401,668,1088,1470,1029,1562,4⟩,1369,1401,1093,7,6,0,1475,458423,6210794,142885,5618434,129257,2973,⟨2339,6,792,101,23,61,11,114,24,2002600910061,657,209⟩,⟨101660,6,792,188,884,500,48,1800,200,100,2925,574⟩,6183,1968,3122,269⟩
theorem ts24 : SoundFracSemi r24 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 369 371 g4 g4 g4loss 9794225789613136296 492496725918639528 17948315614194350928 1007533348118640072 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1450,478⟩ ⟨2220,730⟩) 369 371 48118 1107 348369) 18 170954125147263813 := ⟨r24,313,733,t24,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1450,478⟩ ⟨2220,730⟩) 371 263768153323304054 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1450,478⟩ ⟨2220,730⟩) 369 371 48118 1107 348369) := schedule (strip auxSeed2 ⟨1450,478⟩ ⟨2220,730⟩) 371 263768153323304054 36465349471523474 [⟨21,13710624,201702011382858001⟩,⟨18,100000000,170954125147263813⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1450,478⟩ ⟨2220,730⟩) 369 371 48118 1107 348369) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1242 78597 4734238994980512480 := approveClipFast 3980 1310 1242 78597 0 2619 2642 4734238994980512480 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1242 6250 260235159758964864 := approveClipFast 3980 1310 1242 6250 0 2619 2642 260235159758964864 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 862 6250 534508806012965712 := approveClipFast 3980 1310 862 6250 22 1479 3022 534508806012965712 (by decide +kernel)
def r25 : Suite := ⟨⟨3980,1310,78597,6250,44,1187,641,914,1242,862,1310,4⟩,1155,1187,921,6,5,0,1093,250684,3296706,75843,3094572,71193,1637,⟨2597,6,664,97,27,59,12,119,26,2003000870059,638,203⟩,⟨112853,6,664,195,1018,500,48,1800,200,100,2967,588⟩,6179,1966,3592,303⟩
theorem ts25 : SoundFracSemi r25 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 369 371 g0 g0 g0loss 4734238994980512480 260235159758964864 8906029578690757056 534508806012965712 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2220,730⟩ ⟨5518,1816⟩) 369 371 48118 1107 348369) 23 211541917866996991 := ⟨r25,273,546,t25,by decide +kernel⟩
def r26 : Suite := ⟨⟨3980,1310,78597,6250,44,1187,567,874,1242,862,1310,4⟩,1155,1187,880,7,6,0,1021,269473,4395766,101128,4026824,92640,2131,⟨1948,6,664,85,23,51,11,105,23,2002600760051,558,177⟩,⟨84636,6,664,169,874,500,48,1800,200,100,2811,536⟩,5092,1616,3111,265⟩
theorem ts26 : SoundFracSemi r26 371 48118 1107 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t26 : PreparedSemantic r26 369 371 48118 1107 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r26 369 371 g0 g0 g0loss 4734238994980512480 260235159758964864 8906029578690757056 534508806012965712 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts26.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2220,730⟩ ⟨5518,1816⟩) 369 371 48118 1107 348369) 21 139374396617542897 := ⟨r26,313,626,t26,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨2220,730⟩ ⟨5518,1816⟩) 371 263768153323304054 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2220,730⟩ ⟨5518,1816⟩) 369 371 48118 1107 348369) := schedule (strip auxSeed2 ⟨2220,730⟩ ⟨5518,1816⟩) 371 263768153323304054 105281703259079880 [⟨23,8351133,211541917866996991⟩,⟨21,100000000,139374396617542897⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2220,730⟩ ⟨5518,1816⟩) 369 371 48118 1107 348369) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5518,1816⟩ (finish auxSeed2)) 369 371 48118 1107 348369) 23 211541917866996991 := ⟨r25,273,546,t25,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5518,1816⟩ (finish auxSeed2)) 369 371 48118 1107 348369) 21 139374396617542897 := ⟨r26,313,626,t26,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5518,1816⟩ (finish auxSeed2)) 371 263768153323304054 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5518,1816⟩ (finish auxSeed2)) 369 371 48118 1107 348369) := schedule (strip auxSeed2 ⟨5518,1816⟩ (finish auxSeed2)) 371 263768153323304054 121244825006553261 [⟨23,8351133,211541917866996991⟩,⟨21,100000000,139374396617542897⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5518,1816⟩ (finish auxSeed2)) 369 371 48118 1107 348369) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 369 371 48118 1107 348369 263768153323304054 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched2_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1450,478⟩ sched2_2 (WindowCoverSemantic.more ⟨1450,478⟩ ⟨2220,730⟩ sched2_3 (WindowCoverSemantic.more ⟨2220,730⟩ ⟨5518,1816⟩ sched2_4 (WindowCoverSemantic.last ⟨5518,1816⟩ sched2_5)))))⟩
def stops : List Stop := [⟨463008,43401916472083952,222403714930967759⟩,⟨397341,28682394332524573,237123237070527138⟩,⟨348369,2037478079747657,263768153323304054⟩]
theorem gate : doorsSemantic d0 369 371 48118 1107 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443650609508154877501,338706581662055251,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 369 371 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 371 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[16371],[39882,38908],[45824,45091,31880]],[(0,348369),(348369,47749),(396118,1223),(397341,46526),(443867,1223),(445090,17918),(463008,28608),(491616,1223),(492839,17918),(510757,28608),(539365,1223),(540588,17918),(558506,28608),(587114,1223),(588337,17918),(606255,28608),(634863,1223),(636086,17918),(654004,28608),(682612,1223),(683835,17918),(701753,28608),(730361,1223),(731584,17918),(749502,28608),(778110,1223),(779333,17918),(797251,28608),(825859,1223),(827082,17918),(845000,28608),(873608,1223),(874831,17918),(892749,28608),(921357,1223),(922580,17918),(940498,28608),(969106,1223),(970329,17918),(988247,28608),(1016855,1223),(1018078,17918),(1035996,28608),(1064604,1223),(1065827,17918),(1083745,28608),(1112353,1223),(1113576,17918),(1131494,28608),(1160102,1223),(1161325,17918),(1179243,28608),(1207851,1223),(1209074,17918),(1226992,28608),(1255600,1223),(1256823,17918),(1274741,28608),(1303349,1223),(1304572,17918),(1322490,28608),(1351098,1223),(1352321,17918),(1370239,28608),(1398847,1223),(1400070,17918),(1417988,28608),(1446596,1223),(1447819,17918),(1465737,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 369 371 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 369 371 48118 1107 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan369to371

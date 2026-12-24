import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan355to361
theorem fp : FracPrice 355 48104 1065 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,75615,585756,585756⟩
def g1 : Grid := ⟨6531,2148,4800,⟨6307401250,47745208508750,17617140673700,836754757757301720⟩,104295308999280⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 826797486914587488
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,7094,1819017,1832488⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 355 361 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6531 2148 2020 75615 33252137603449977888 := approveClipFast 6531 2148 2020 75615 0 4245 4354 33252137603449977888 (by decide +kernel)
theorem e1 : Band.Earn 6531 2148 2020 7094 1902565278974813040 := approveClipFast 6531 2148 2020 7094 0 2712 4354 1902565278974813040 (by decide +kernel)
theorem e2 : Band.Earn 6531 2148 1439 75615 60184743288562575936 := approveClipFast 6531 2148 1439 75615 26 2502 4935 60184743288562575936 (by decide +kernel)
theorem e3 : Band.Earn 6531 2148 1439 7094 3620925584067534984 := approveClipFast 6531 2148 1439 7094 26 2502 4935 3620925584067534984 (by decide +kernel)
def r0 : Suite := ⟨⟨6531,2148,75615,7094,46,1924,915,1493,2020,1439,2148,4⟩,1891,1924,1498,9,8,0,2568,864939,16261639,360025,13943117,308694,6834,⟨2323,6,1089,110,21,60,11,114,24,2002301000060,711,227⟩,⟨104902,6,1089,193,859,500,48,1800,200,100,2955,584⟩,6531,2148,2881,257⟩
theorem ts0 : SoundFracSemi r0 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 355 361 g1 g1 g1loss 33252137603449977888 1902565278974813040 60184743288562575936 3620925584067534984 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 355 361 48104 1065 466773) 15 167935768634961328 := ⟨r0,431,1009,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 361 220476490307516167 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 355 361 48104 1065 466773) := schedule (strip auxSeed0 empty ⟨340,112⟩) 361 220476490307516167 1541546519031217 [⟨15,100000000,167935768634961328⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 355 361 48104 1065 466773) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6191,2036,4550,⟨5372479814,38550508224466,14223305289916,640475979096367752⟩,84208511376444⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 632854912461179904
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6191 2036 1925 75615 26426295035567598744 := approveClipFast 6191 2036 1925 75615 0 4055 4117 26426295035567598744 (by decide +kernel)
theorem e5 : Band.Earn 6191 2036 1925 7094 1570235192284589496 := approveClipFast 6191 2036 1925 7094 0 2940 4117 1570235192284589496 (by decide +kernel)
theorem e6 : Band.Earn 6191 2036 1364 75615 48697440009039141552 := approveClipFast 6191 2036 1364 75615 24 2372 4678 48697440009039141552 (by decide +kernel)
theorem e7 : Band.Earn 6191 2036 1364 7094 3018081564582629832 := approveClipFast 6191 2036 1364 7094 24 2372 4678 3018081564582629832 (by decide +kernel)
def r1 : Suite := ⟨⟨6191,2036,75615,7094,46,1834,898,1403,1925,1364,2036,4⟩,1801,1834,1409,9,8,0,2470,710352,14329295,317243,12329322,272965,6043,⟨2245,6,1032,105,21,58,11,110,24,2002300960058,683,217⟩,⟨101391,6,1032,188,877,500,48,1800,200,100,2925,574⟩,6191,2036,2909,259⟩
theorem ts1 : SoundFracSemi r1 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 355 361 g2 g2 g2loss 26426295035567598744 1570235192284589496 48697440009039141552 3018081564582629832 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 355 361 48104 1065 466773) 17 162013143734432705 := ⟨r1,431,936,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6191,2036,75615,7094,46,1834,873,1403,1925,1364,2036,4⟩,1801,1834,1409,9,8,0,2591,745449,14726005,326026,12658628,280256,6204,⟨2185,6,1032,105,21,57,11,111,23,2002300960057,684,217⟩,⟨98660,6,1032,186,854,500,48,1800,200,100,2913,570⟩,6191,2036,2870,255⟩
theorem ts2 : SoundFracSemi r2 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 355 361 g2 g2 g2loss 26426295035567598744 1570235192284589496 48697440009039141552 3018081564582629832 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 355 361 48104 1065 466773) 16 157752813524245034 := ⟨r2,431,961,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 361 220476490307516167 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 355 361 48104 1065 466773) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 361 220476490307516167 6584906377141345 [⟨17,5560970,162013143734432705⟩,⟨16,100000000,157752813524245034⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 355 361 48104 1065 466773) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5681,1870,4176,⟨4158827712,27386880255072,10112111192040,417433091507714880⟩,59834789667900⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 412454990515452768
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5681 1870 1780 75615 18365331255223127904 := approveClipFast 5681 1870 1780 75615 0 3760 3764 18365331255223127904 (by decide +kernel)
theorem e9 : Band.Earn 5681 1870 1780 7094 1115375235589095912 := approveClipFast 5681 1870 1780 7094 0 3284 3764 1115375235589095912 (by decide +kernel)
theorem e10 : Band.Earn 5681 1870 1252 75615 34682512990707906408 := approveClipFast 5681 1870 1252 75615 23 2176 4292 34682512990707906408 (by decide +kernel)
theorem e11 : Band.Earn 5681 1870 1252 7094 2243588671518224544 := approveClipFast 5681 1870 1252 7094 23 2176 4292 2243588671518224544 (by decide +kernel)
def r3 : Suite := ⟨⟨5681,1870,75615,7094,46,1697,849,1273,1780,1252,1870,4⟩,1664,1697,1280,9,8,0,2163,541395,11738937,259894,10167894,225112,4983,⟨2121,6,947,96,22,56,11,108,23,2002400880056,633,199⟩,⟨95787,6,947,181,893,500,48,1800,200,100,2883,560⟩,5681,1870,2951,261⟩
theorem ts3 : SoundFracSemi r3 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 355 361 g3 g3 g3loss 18365331255223127904 1115375235589095912 34682512990707906408 2243588671518224544 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1781,586⟩) 355 361 48104 1065 466773) 19 152473281613391006 := ⟨r3,424,848,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5681,1870,75615,7094,46,1697,808,1266,1780,1252,1870,4⟩,1664,1697,1272,9,8,0,2024,581494,12550206,277855,10835476,239892,5311,⟨1984,6,947,96,20,52,11,105,23,2002200890052,636,199⟩,⟨89596,6,947,176,839,500,48,1800,200,100,2853,550⟩,5681,1870,2854,252⟩
theorem ts4 : SoundFracSemi r4 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 355 361 g3 g3 g3loss 18365331255223127904 1115375235589095912 34682512990707906408 2243588671518224544 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1781,586⟩) 355 361 48104 1065 466773) 18 142996114059974580 := ⟨r4,431,889,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,278⟩ ⟨1781,586⟩) 361 220476490307516167 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1781,586⟩) 355 361 48104 1065 466773) := schedule (strip auxSeed0 ⟨850,278⟩ ⟨1781,586⟩) 361 220476490307516167 32018729060427510 [⟨19,5003968,152473281613391006⟩,⟨18,100000000,142996114059974580⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1781,586⟩) 355 361 48104 1065 466773) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1503 75615 8684363573423309088 := approveClipFast 4750 1562 1503 75615 0 3189 3133 8684363573423309088 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1503 7094 553399071377826528 := approveClipFast 4750 1562 1503 7094 0 3189 3133 553399071377826528 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1047 75615 17014372840529465976 := approveClipFast 4750 1562 1047 75615 19 1821 3589 17014372840529465976 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1047 7094 1183854485609892000 := approveClipFast 4750 1562 1047 7094 19 1821 3589 1183854485609892000 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,75615,7094,46,1437,686,1058,1503,1047,1562,4⟩,1404,1437,1064,8,7,0,1379,394967,7721665,170954,6815933,150901,3340,⟨1882,6,792,90,21,59,10,104,22,2002300810059,587,187⟩,⟨84968,6,792,170,853,500,48,1800,200,100,2817,538⟩,5229,1666,3041,265⟩
theorem ts5 : SoundFracSemi r5 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 355 361 g4 g4 g4loss 8684363573423309088 553399071377826528 17014372840529465976 1183854485609892000 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1781,586⟩ ⟨2551,838⟩) 355 361 48104 1065 466773) 21 141239045349186972 := ⟨r5,379,758,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,75615,7094,46,1437,686,1006,1503,1047,1562,4⟩,1404,1437,1014,9,8,0,1467,323214,8882118,196645,7751080,171605,3799,⟨1636,6,792,81,20,59,10,104,22,2002200740059,545,169⟩,⟨73868,6,792,158,810,500,48,1800,200,100,2745,514⟩,4750,1562,2835,248⟩
theorem ts6 : SoundFracSemi r6 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 355 361 g4 g4 g4loss 8684363573423309088 553399071377826528 17014372840529465976 1183854485609892000 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1781,586⟩ ⟨2551,838⟩) 355 361 48104 1065 466773) 18 117552595716055716 := ⟨r6,431,862,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1781,586⟩ ⟨2551,838⟩) 361 220476490307516167 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1781,586⟩ ⟨2551,838⟩) 355 361 48104 1065 466773) := schedule (strip auxSeed0 ⟨1781,586⟩ ⟨2551,838⟩) 361 220476490307516167 49753285858131399 [⟨21,13710624,141239045349186972⟩,⟨18,100000000,117552595716055716⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1781,586⟩ ⟨2551,838⟩) 355 361 48104 1065 466773) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1268 75615 4208600270244706776 := approveClipFast 3980 1310 1268 75615 0 2697 2616 4208600270244706776 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1268 7094 289452773708746128 := approveClipFast 3980 1310 1268 7094 0 2697 2616 289452773708746128 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 877 75615 8445625605276915168 := approveClipFast 3980 1310 877 75615 16 1524 3007 8445625605276915168 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 877 7094 621668605554055872 := approveClipFast 3980 1310 877 7094 16 1524 3007 621668605554055872 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,75615,7094,46,1214,591,903,1268,877,1310,4⟩,1181,1214,909,6,6,0,991,282923,4288389,94942,3919766,86781,1921,⟨1996,6,664,96,21,53,11,105,23,2002300860053,618,199⟩,⟨90151,6,664,174,919,500,48,1800,200,100,2841,546⟩,5786,1864,3420,291⟩
theorem ts7 : SoundFracSemi r7 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 355 361 g0 g0 g0loss 4208600270244706776 289452773708746128 8445625605276915168 621668605554055872 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2551,838⟩ ⟨5813,1912⟩) 355 361 48104 1065 466773) 24 181020863408232564 := ⟨r7,311,623,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,75615,7094,46,1214,581,790,1268,877,1310,4⟩,1181,1214,800,9,8,0,945,166093,6133685,135796,5429727,120211,2661,⟨1396,6,664,68,20,59,10,104,22,2002300610059,467,143⟩,⟨63029,6,664,145,787,500,48,1800,200,100,2667,488⟩,3980,1310,2860,247⟩
theorem ts8 : SoundFracSemi r8 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 355 361 g0 g0 g0loss 4208600270244706776 289452773708746128 8445625605276915168 621668605554055872 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2551,838⟩ ⟨5813,1912⟩) 355 361 48104 1065 466773) 19 100237658235634758 := ⟨r8,424,848,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2551,838⟩ ⟨5813,1912⟩) 361 220476490307516167 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2551,838⟩ ⟨5813,1912⟩) 355 361 48104 1065 466773) := schedule (strip auxSeed0 ⟨2551,838⟩ ⟨5813,1912⟩) 361 220476490307516167 108786748884388206 [⟨24,20221098,181020863408232564⟩,⟨19,100000000,100237658235634758⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2551,838⟩ ⟨5813,1912⟩) 355 361 48104 1065 466773) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
def r9 : Suite := ⟨⟨3980,1310,75615,7094,46,1214,636,925,1268,877,1310,4⟩,1181,1214,931,6,5,0,942,268513,3650112,80811,3379393,74818,1656,⟨2345,6,664,97,24,61,11,114,24,2002600890061,645,201⟩,⟨105915,6,664,190,949,500,48,1800,200,100,2937,578⟩,6163,1922,3708,314⟩
theorem ts9 : SoundFracSemi r9 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 355 361 g0 g0 g0loss 4208600270244706776 289452773708746128 8445625605276915168 621668605554055872 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5813,1912⟩ (finish auxSeed0)) 355 361 48104 1065 466773) 25 217646960858085787 := ⟨r9,289,578,t9,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5813,1912⟩ (finish auxSeed0)) 355 361 48104 1065 466773) 24 181020863408232564 := ⟨r7,311,623,t7,by decide +kernel⟩
theorem leaf0_5_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5813,1912⟩ (finish auxSeed0)) 355 361 48104 1065 466773) 19 100237658235634758 := ⟨r8,424,848,t8,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5813,1912⟩ (finish auxSeed0)) 361 220476490307516167 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5813,1912⟩ (finish auxSeed0)) 355 361 48104 1065 466773) := schedule (strip auxSeed0 ⟨5813,1912⟩ (finish auxSeed0)) 361 220476490307516167 111363590619555666 [⟨25,3847981,217646960858085787⟩,⟨24,23407178,181020863408232564⟩,⟨19,100000000,100237658235634758⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5813,1912⟩ (finish auxSeed0)) 355 361 48104 1065 466773) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,leaf0_5_2,trivial⟩
theorem f0 : windowSemantic d0 355 361 48104 1065 466773 220476490307516167 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,278⟩ sched0_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1781,586⟩ sched0_2 (WindowCoverSemantic.more ⟨1781,586⟩ ⟨2551,838⟩ sched0_3 (WindowCoverSemantic.more ⟨2551,838⟩ ⟨5813,1912⟩ sched0_4 (WindowCoverSemantic.last ⟨5813,1912⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6428,2114,4724,⟨6013223408,44800148101358,16529611651028,772778336840169168⟩,97849478150724⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 763582771950712128
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,7094,1797632,1811034⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 355 361 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6428 2114 1992 75615 31016090865379778424 := approveClipFast 6428 2114 1992 75615 0 4190 4282 31016090865379778424 (by decide +kernel)
theorem e21 : Band.Earn 6428 2114 1992 7094 1798423445951226720 := approveClipFast 6428 2114 1992 7094 0 2781 4282 1798423445951226720 (by decide +kernel)
theorem e22 : Band.Earn 6428 2114 1416 75615 56512788643702875672 := approveClipFast 6428 2114 1416 75615 26 2462 4858 56512788643702875672 (by decide +kernel)
theorem e23 : Band.Earn 6428 2114 1416 7094 3431285969230339488 := approveClipFast 6428 2114 1416 7094 26 2462 4858 3431285969230339488 (by decide +kernel)
def r10 : Suite := ⟨⟨6428,2114,75615,7094,46,1897,903,1526,1992,1416,2114,4⟩,1864,1897,1531,8,7,0,2827,952752,13403790,296753,11657769,258097,5714,⟨2687,6,1072,121,22,60,12,121,26,2002401100060,778,249⟩,⟨121329,6,1072,209,902,500,48,1800,200,100,3051,616⟩,7442,2382,3123,277⟩
theorem ts10 : SoundFracSemi r10 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 355 361 g5 g5 g5loss 31016090865379778424 1798423445951226720 56512788643702875672 3431285969230339488 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 355 361 48104 1065 401793) 15 211096017385374909 := ⟨r10,371,994,t10,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 361 237626463739163377 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 355 361 48104 1065 401793) := schedule (strip auxSeed1 empty ⟨340,112⟩) 361 237626463739163377 1517024620937476 [⟨15,100000000,211096017385374909⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 355 361 48104 1065 401793) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨6088,2002,4474,⟨5108372352,36045247765326,13298239830876,588906712257700368⟩,78725368745280⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 581899613127493704
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 6088 2002 1896 75615 24587206054805700432 := approveClipFast 6088 2002 1896 75615 0 3996 4046 24587206054805700432 (by decide +kernel)
theorem e25 : Band.Earn 6088 2002 1896 7094 1472562012822712272 := approveClipFast 6088 2002 1896 7094 0 3009 4046 1472562012822712272 (by decide +kernel)
theorem e26 : Band.Earn 6088 2002 1341 75615 45565943109679194120 := approveClipFast 6088 2002 1341 75615 24 2331 4601 45565943109679194120 (by decide +kernel)
theorem e27 : Band.Earn 6088 2002 1341 7094 2849290483613399640 := approveClipFast 6088 2002 1341 7094 24 2331 4601 2849290483613399640 (by decide +kernel)
def r11 : Suite := ⟨⟨6088,2002,75615,7094,46,1807,861,1436,1896,1341,2002,4⟩,1774,1807,1441,8,7,0,2457,827629,12119453,268319,10568450,233980,5180,⟨2524,6,1015,114,22,65,11,118,25,2002401030065,733,235⟩,⟨113981,6,1015,202,883,500,48,1800,200,100,3009,602⟩,6888,2210,3111,275⟩
theorem ts11 : SoundFracSemi r11 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 355 361 g6 g6 g6loss 24587206054805700432 1472562012822712272 45565943109679194120 2849290483613399640 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 355 361 48104 1065 401793) 16 194837845242929836 := ⟨r11,371,946,t11,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 361 237626463739163377 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 355 361 48104 1065 401793) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 361 237626463739163377 7690687844521207 [⟨16,100000000,194837845242929836⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,278⟩) 355 361 48104 1065 401793) (by decide +kernel) ⟨leaf1_1_0,trivial⟩
def g7 : Grid := ⟨5578,1836,4100,⟨3936498821,25452615934856,9397477562634,380926989457530912⟩,55600744390596⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 376385100698785152
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5578 1836 1750 75615 16999041974344498728 := approveClipFast 5578 1836 1750 75615 0 3699 3694 16999041974344498728 (by decide +kernel)
theorem e29 : Band.Earn 5578 1836 1750 7094 1031523412337873424 := approveClipFast 5578 1836 1750 7094 0 3353 3694 1031523412337873424 (by decide +kernel)
theorem e30 : Band.Earn 5578 1836 1229 75615 32262638789564110656 := approveClipFast 5578 1836 1229 75615 22 2136 4215 32262638789564110656 (by decide +kernel)
theorem e31 : Band.Earn 5578 1836 1229 7094 2104730239593814848 := approveClipFast 5578 1836 1229 7094 22 2136 4215 2104730239593814848 (by decide +kernel)
def r12 : Suite := ⟨⟨5578,1836,75615,7094,46,1669,886,1298,1750,1229,1836,4⟩,1636,1669,1304,8,7,0,1870,536433,9181301,203269,8079437,178874,3960,⟨2567,6,930,105,24,66,11,119,26,2002700950065,686,219⟩,⟨115919,6,930,199,987,500,48,1800,200,100,2991,596⟩,6365,2032,3276,287⟩
theorem ts12 : SoundFracSemi r12 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 355 361 g7 g7 g7loss 16999041974344498728 1031523412337873424 32262638789564110656 2104730239593814848 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1678,552⟩) 355 361 48104 1065 401793) 20 197779586662529892 := ⟨r12,371,783,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨5578,1836,75615,7094,46,1669,795,1298,1750,1229,1836,4⟩,1636,1669,1303,8,7,0,1946,654630,10295286,227932,9018416,199663,4420,⟨2289,6,930,105,22,60,11,112,24,2002400950060,679,217⟩,⟨103376,6,930,190,882,500,48,1800,200,100,2937,578⟩,6253,2000,3094,272⟩
theorem ts13 : SoundFracSemi r13 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 355 361 g7 g7 g7loss 16999041974344498728 1031523412337873424 32262638789564110656 2104730239593814848 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1678,552⟩) 355 361 48104 1065 401793) 17 174762769160144651 := ⟨r13,371,874,t13,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,278⟩ ⟨1678,552⟩) 361 237626463739163377 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1678,552⟩) 355 361 48104 1065 401793) := schedule (strip auxSeed1 ⟨850,278⟩ ⟨1678,552⟩) 361 237626463739163377 23759987239374212 [⟨20,14370591,197779586662529892⟩,⟨17,100000000,174762769160144651⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1678,552⟩) 355 361 48104 1065 401793) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
def r14 : Suite := ⟨⟨4750,1562,75615,7094,46,1437,743,1090,1503,1047,1562,4⟩,1404,1437,1096,7,6,0,1327,379630,6451237,142827,5766820,127674,2826,⟨2252,6,792,101,22,59,11,110,24,2002500910059,653,209⟩,⟨101701,6,792,188,885,500,48,1800,200,100,2925,574⟩,6067,1942,3327,288⟩
theorem ts14 : SoundFracSemi r14 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 355 361 g4 g4 g4loss 8684363573423309088 553399071377826528 17014372840529465976 1183854485609892000 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1678,552⟩ ⟨2448,804⟩) 355 361 48104 1065 401793) 22 187280465100666191 := ⟨r14,347,694,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨4750,1562,75615,7094,46,1437,698,1068,1503,1047,1562,4⟩,1404,1437,1074,8,7,0,1385,396559,7373179,163238,6530062,144572,3200,⟨1971,6,792,90,22,52,11,105,23,2002500800052,582,187⟩,⟨88985,6,792,174,873,500,48,1800,200,100,2841,546⟩,5196,1670,3112,270⟩
theorem ts15 : SoundFracSemi r15 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 355 361 g4 g4 g4loss 8684363573423309088 553399071377826528 17014372840529465976 1183854485609892000 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1678,552⟩ ⟨2448,804⟩) 355 361 48104 1065 401793) 21 147319721528089158 := ⟨r15,369,739,t15,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1678,552⟩ ⟨2448,804⟩) 361 237626463739163377 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1678,552⟩ ⟨2448,804⟩) 355 361 48104 1065 401793) := schedule (strip auxSeed1 ⟨1678,552⟩ ⟨2448,804⟩) 361 237626463739163377 39718638141246782 [⟨22,4350452,187280465100666191⟩,⟨21,100000000,147319721528089158⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1678,552⟩ ⟨2448,804⟩) 355 361 48104 1065 401793) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r16 : Suite := ⟨⟨3980,1310,75615,7094,46,1214,611,913,1268,877,1310,4⟩,1181,1214,919,6,5,0,971,276914,3996376,88477,3671944,81295,1799,⟨2142,6,664,97,22,56,11,109,23,2002500870056,628,201⟩,⟨96738,6,664,183,870,500,48,1800,200,100,2895,564⟩,5931,1900,3543,301⟩
theorem ts16 : SoundFracSemi r16 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 355 361 g0 g0 g0loss 4208600270244706776 289452773708746128 8445625605276915168 621668605554055872 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2448,804⟩ ⟨5721,1882⟩) 355 361 48104 1065 401793) 24 196624796176835070 := ⟨r16,301,603,t16,by decide +kernel⟩
def r17 : Suite := ⟨⟨3980,1310,75615,7094,46,1214,581,843,1268,877,1310,4⟩,1181,1214,851,8,7,0,1014,221949,5302283,117390,4751025,105185,2328,⟨1615,6,664,75,21,59,10,104,22,2002500660059,497,157⟩,⟨72912,6,664,156,846,500,48,1800,200,100,2733,510⟩,4321,1366,3076,264⟩
theorem ts17 : SoundFracSemi r17 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 355 361 g0 g0 g0loss 4208600270244706776 289452773708746128 8445625605276915168 621668605554055872 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2448,804⟩ ⟨5721,1882⟩) 355 361 48104 1065 401793) 20 118867322798776917 := ⟨r17,371,742,t17,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2448,804⟩ ⟨5721,1882⟩) 361 237626463739163377 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2448,804⟩ ⟨5721,1882⟩) 355 361 48104 1065 401793) := schedule (strip auxSeed1 ⟨2448,804⟩ ⟨5721,1882⟩) 361 237626463739163377 103702503980180340 [⟨24,16117396,196624796176835070⟩,⟨20,100000000,118867322798776917⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2448,804⟩ ⟨5721,1882⟩) 355 361 48104 1065 401793) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
def r18 : Suite := ⟨⟨3980,1310,75615,7094,46,1214,656,935,1268,877,1310,4⟩,1181,1214,942,6,5,0,1056,262053,3378905,74807,3149576,69730,1543,⟨2534,6,664,97,26,65,11,118,26,2002900870065,637,203⟩,⟨114416,6,664,197,1002,500,48,1800,200,100,2979,592⟩,6124,1952,3854,325⟩
theorem ts18 : SoundFracSemi r18 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 355 361 g0 g0 g0loss 4208600270244706776 289452773708746128 8445625605276915168 621668605554055872 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5721,1882⟩ (finish auxSeed1)) 355 361 48104 1065 401793) 25 234910660267995554 := ⟨r18,279,558,t18,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5721,1882⟩ (finish auxSeed1)) 355 361 48104 1065 401793) 24 196624796176835070 := ⟨r16,301,603,t16,by decide +kernel⟩
theorem leaf1_5_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5721,1882⟩ (finish auxSeed1)) 355 361 48104 1065 401793) 20 118867322798776917 := ⟨r17,371,742,t17,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5721,1882⟩ (finish auxSeed1)) 361 237626463739163377 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5721,1882⟩ (finish auxSeed1)) 355 361 48104 1065 401793) := schedule (strip auxSeed1 ⟨5721,1882⟩ (finish auxSeed1)) 361 237626463739163377 106166093091807905 [⟨25,3847981,234910660267995554⟩,⟨24,19428704,196624796176835070⟩,⟨20,100000000,118867322798776917⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5721,1882⟩ (finish auxSeed1)) 355 361 48104 1065 401793) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,leaf1_5_2,trivial⟩
theorem f1 : windowSemantic d0 355 361 48104 1065 401793 237626463739163377 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,278⟩ sched1_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1678,552⟩ sched1_2 (WindowCoverSemantic.more ⟨1678,552⟩ ⟨2448,804⟩ sched1_3 (WindowCoverSemantic.more ⟨2448,804⟩ ⟨5721,1882⟩ sched1_4 (WindowCoverSemantic.last ⟨5721,1882⟩ sched1_5)))))⟩
def g8 : Grid := ⟨6241,2054,4587,⟨5511128560,39868750479768,14719045038516,667579450741716576⟩,87078536462940⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 659622648144291624
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,6250,1691519,1703648⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 355 361 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 6241 2054 1910 75615 28840458991468676328 := approveClipFast 6241 2054 1910 75615 0 3994 4181 28840458991468676328 (by decide +kernel)
theorem e33 : Band.Earn 6241 2054 1910 6250 1311469724746926144 := approveClipFast 6241 2054 1910 6250 0 2064 4181 1311469724746926144 (by decide +kernel)
theorem e34 : Band.Earn 6241 2054 1375 75615 50343345200390883696 := approveClipFast 6241 2054 1375 75615 25 2389 4716 50343345200390883696 (by decide +kernel)
theorem e35 : Band.Earn 6241 2054 1375 6250 2577382129093097160 := approveClipFast 6241 2054 1375 6250 25 2039 4716 2577382129093097160 (by decide +kernel)
def r19 : Suite := ⟨⟨6241,2054,75615,6250,46,1817,866,1492,1910,1375,2054,4⟩,1784,1817,1496,7,6,0,2309,936017,10586782,234386,9358544,207193,4587,⟨3117,6,1041,132,23,69,12,131,28,2002601200069,851,271⟩,⟨140777,6,1041,227,945,500,48,1800,200,100,3159,652⟩,8554,2724,3204,282⟩
theorem ts19 : SoundFracSemi r19 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 355 361 g8 g8 g8loss 28840458991468676328 1311469724746926144 50343345200390883696 2577382129093097160 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 355 361 48104 1065 351975) 14 241285329132747362 := ⟨r19,325,951,t19,by decide +kernel⟩
def r20 : Suite := ⟨⟨6241,2054,75615,6250,46,1817,864,1492,1910,1375,2054,4⟩,1784,1817,1496,7,6,0,2316,939003,10609847,234897,9378225,207629,4596,⟨3110,6,1041,132,23,69,12,131,28,2002601200069,851,271⟩,⟨140471,6,1041,227,941,500,48,1800,200,100,3159,652⟩,8553,2724,3200,282⟩
theorem ts20 : SoundFracSemi r20 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 355 361 g8 g8 g8loss 28840458991468676328 1311469724746926144 50343345200390883696 2577382129093097160 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 355 361 48104 1065 351975) 13 240765584029090967 := ⟨r20,325,953,t20,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 361 264020052195273354 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 355 361 48104 1065 351975) := schedule (strip auxSeed2 empty ⟨340,112⟩) 361 264020052195273354 1787074826003232 [⟨14,6675925,241285329132747362⟩,⟨13,100000000,240765584029090967⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 355 361 48104 1065 351975) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def g9 : Grid := ⟨5901,1942,4337,⟨4658729904,31866022589976,11763914698476,504533266203312288⟩,69597486109872⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 498519678021388704
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5901 1942 1816 75615 22694392083073416408 := approveClipFast 5901 1942 1816 75615 0 3807 3943 22694392083073416408 (by decide +kernel)
theorem e37 : Band.Earn 5901 1942 1816 6250 1110381720783124248 := approveClipFast 5901 1942 1816 6250 0 2292 3943 1110381720783124248 (by decide +kernel)
theorem e38 : Band.Earn 5901 1942 1300 75615 40316451337486889424 := approveClipFast 5901 1942 1300 75615 24 2259 4459 40316451337486889424 (by decide +kernel)
theorem e39 : Band.Earn 5901 1942 1300 6250 2096234847013855824 := approveClipFast 5901 1942 1300 6250 24 2259 4459 2096234847013855824 (by decide +kernel)
def r21 : Suite := ⟨⟨5901,1942,75615,6250,46,1729,823,1404,1816,1300,1942,4⟩,1696,1729,1409,7,6,0,2428,817628,9571210,211902,8483915,187829,4158,⟨2914,6,984,125,23,65,12,126,27,2002601130065,801,257⟩,⟨131614,6,984,218,935,500,48,1800,200,100,3105,634⟩,7896,2534,3186,280⟩
theorem ts21 : SoundFracSemi r21 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 355 361 g9 g9 g9loss 22694392083073416408 1110381720783124248 40316451337486889424 2096234847013855824 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 355 361 48104 1065 351975) 15 221802299150506239 := ⟨r21,325,906,t21,by decide +kernel⟩
def r22 : Suite := ⟨⟨5901,1942,75615,6250,46,1729,822,1404,1816,1300,1942,4⟩,1696,1729,1409,7,6,0,2432,819033,9582174,212144,8493279,188037,4163,⟨2911,6,984,125,23,65,12,126,27,2002601130065,801,257⟩,⟨131464,6,984,218,932,500,48,1800,200,100,3105,634⟩,7896,2534,3184,280⟩
theorem ts22 : SoundFracSemi r22 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 355 361 g9 g9 g9loss 22694392083073416408 1110381720783124248 40316451337486889424 2096234847013855824 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 355 361 48104 1065 351975) 14 221555508721975209 := ⟨r22,325,907,t22,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 361 264020052195273354 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 355 361 48104 1065 351975) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 361 264020052195273354 9078161436797865 [⟨15,6257659,221802299150506239⟩,⟨14,100000000,221555508721975209⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 355 361 48104 1065 351975) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def g10 : Grid := ⟨5391,1774,3962,⟨3552390720,22198275464928,8194138435816,321114517935340992⟩,48480009544572⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 317287232588689968
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5391 1774 1673 75615 15425253445909323816 := approveClipFast 5391 1774 1673 75615 0 3520 3588 15425253445909323816 (by decide +kernel)
theorem e41 : Band.Earn 5391 1774 1673 6250 807151996706425272 := approveClipFast 5391 1774 1673 6250 0 2634 3588 807151996706425272 (by decide +kernel)
theorem e42 : Band.Earn 5391 1774 1188 75615 28159121960072108568 := approveClipFast 5391 1774 1188 75615 22 2065 4073 28159121960072108568 (by decide +kernel)
theorem e43 : Band.Earn 5391 1774 1188 6250 1540825714927505448 := approveClipFast 5391 1774 1188 6250 22 2065 4073 1540825714927505448 (by decide +kernel)
def r23 : Suite := ⟨⟨5391,1774,75615,6250,46,1594,821,1269,1673,1188,1774,4⟩,1561,1594,1275,7,6,0,1985,570172,7467278,165322,6673318,147744,3270,⟨2848,6,899,114,25,64,12,127,26,2002701040064,748,235⟩,⟨128608,6,899,212,984,500,48,1800,200,100,3069,622⟩,7230,2272,3295,287⟩
theorem ts23 : SoundFracSemi r23 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 355 361 g10 g10 g10loss 15425253445909323816 807151996706425272 28159121960072108568 1540825714927505448 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 355 361 48104 1065 351975) 18 213864064976466466 := ⟨r23,325,773,t23,by decide +kernel⟩
def r24 : Suite := ⟨⟨5391,1774,75615,6250,46,1594,759,1269,1673,1188,1774,4⟩,1561,1594,1274,7,6,0,1929,648905,8092908,179173,7208559,159594,3533,⟨2628,6,899,114,23,59,12,119,26,2002501030059,734,235⟩,⟨118666,6,899,205,919,500,48,1800,200,100,3027,608⟩,7047,2258,3165,276⟩
theorem ts24 : SoundFracSemi r24 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 355 361 g10 g10 g10loss 15425253445909323816 807151996706425272 28159121960072108568 1540825714927505448 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 355 361 48104 1065 351975) 16 195670977257719827 := ⟨r24,325,835,t24,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 361 264020052195273354 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 355 361 48104 1065 351975) := schedule (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 361 264020052195273354 23535396875870499 [⟨18,10561466,213864064976466466⟩,⟨16,100000000,195670977257719827⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 355 361 48104 1065 351975) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1486 75615 9060567792568274016 := approveClipFast 4750 1562 1486 75615 0 3138 3150 9060567792568274016 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1486 6250 477671303537699904 := approveClipFast 4750 1562 1486 6250 0 3063 3150 477671303537699904 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 1047 6250 988863789450289536 := approveClipFast 4750 1562 1047 6250 19 1821 3589 988863789450289536 (by decide +kernel)
def r25 : Suite := ⟨⟨4750,1562,75615,6250,46,1419,735,1094,1486,1047,1562,4⟩,1386,1419,1100,7,6,0,1377,394160,5832743,129134,5256702,116380,2576,⟨2491,6,792,101,25,64,11,117,25,2002700910064,660,211⟩,⟨112485,6,792,196,973,500,48,1800,200,100,2973,590⟩,6200,1984,3284,284⟩
theorem ts25 : SoundFracSemi r25 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 355 361 g4 g4 g4loss 9060567792568274016 477671303537699904 17014372840529465976 988863789450289536 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 355 361 48104 1065 351975) 20 183887688539818000 := ⟨r25,325,684,t25,by decide +kernel⟩
def r26 : Suite := ⟨⟨4750,1562,75615,6250,46,1419,677,1094,1486,1047,1562,4⟩,1386,1419,1099,7,6,0,1363,457664,6352397,140639,5702441,126249,2795,⟨2287,6,792,101,22,59,11,112,24,2002500910059,658,209⟩,⟨103283,6,792,189,902,500,48,1800,200,100,2931,576⟩,6146,1954,3147,273⟩
theorem ts26 : SoundFracSemi r26 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t26 : PreparedSemantic r26 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r26 355 361 g4 g4 g4loss 9060567792568274016 477671303537699904 17014372840529465976 988863789450289536 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts26.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 355 361 48104 1065 351975) 18 167690909958435289 := ⟨r26,325,742,t26,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 361 264020052195273354 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 355 361 48104 1065 351975) := schedule (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 361 264020052195273354 43701758755437809 [⟨20,9550086,183887688539818000⟩,⟨18,100000000,167690909958435289⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 355 361 48104 1065 351975) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1258 75615 4340679841715927544 := approveClipFast 3980 1310 1258 75615 0 2667 2626 4340679841715927544 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1258 6250 248476317875112024 := approveClipFast 3980 1310 1258 6250 0 2667 2626 248476317875112024 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 877 6250 525297862164932928 := approveClipFast 3980 1310 877 6250 16 1524 3007 525297862164932928 (by decide +kernel)
def r27 : Suite := ⟨⟨3980,1310,75615,6250,46,1201,652,927,1258,877,1310,4⟩,1168,1201,934,5,5,0,1032,256102,3217715,71238,3010657,66654,1475,⟨2660,6,664,113,23,60,12,120,26,2002601020060,729,233⟩,⟨120148,6,664,201,1060,500,48,1800,200,100,3003,600⟩,7334,2344,3707,313⟩
theorem ts27 : SoundFracSemi r27 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t27 : PreparedSemantic r27 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r27 355 361 g0 g0 g0loss 4340679841715927544 248476317875112024 8445625605276915168 525297862164932928 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts27.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 355 361 48104 1065 351975) 23 250524943028512460 := ⟨r27,274,549,t27,by decide +kernel⟩
def r28 : Suite := ⟨⟨3980,1310,75615,6250,46,1201,607,904,1258,877,1310,4⟩,1168,1201,910,6,5,0,946,269663,3831957,84837,3530854,78171,1730,⟨2234,6,664,97,23,58,11,110,24,2002600870058,629,201⟩,⟨100889,6,664,186,910,500,48,1800,200,100,2913,570⟩,5959,1906,3396,289⟩
theorem ts28 : SoundFracSemi r28 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t28 : PreparedSemantic r28 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r28 355 361 g0 g0 g0loss 4340679841715927544 248476317875112024 8445625605276915168 525297862164932928 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts28.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 355 361 48104 1065 351975) 22 180535429769259427 := ⟨r28,297,594,t28,by decide +kernel⟩
def r29 : Suite := ⟨⟨3980,1310,75615,6250,46,1201,574,876,1258,877,1310,4⟩,1168,1201,882,7,6,0,932,265704,4484964,99295,4078368,90293,1999,⟨1909,6,664,85,22,59,10,104,22,2002500760059,557,177⟩,⟨86199,6,664,170,904,500,48,1800,200,100,2817,538⟩,5044,1604,3139,269⟩
theorem ts29 : SoundFracSemi r29 361 48104 1065 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t29 : PreparedSemantic r29 355 361 48104 1065 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r29 355 361 g0 g0 g0loss 4340679841715927544 248476317875112024 8445625605276915168 525297862164932928 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts29.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 355 361 48104 1065 351975) 20 136887137338283527 := ⟨r29,325,650,t29,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 361 264020052195273354 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 355 361 48104 1065 351975) := schedule (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 361 264020052195273354 107403493815417798 [⟨23,4168982,250524943028512460⟩,⟨22,12557799,180535429769259427⟩,⟨20,100000000,136887137338283527⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 355 361 48104 1065 351975) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,leaf2_4_2,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 355 361 48104 1065 351975) 23 250524943028512460 := ⟨r27,274,549,t27,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 355 361 48104 1065 351975) 20 136887137338283527 := ⟨r29,325,650,t29,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 361 264020052195273354 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 355 361 48104 1065 351975) := schedule (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 361 264020052195273354 123702632372655806 [⟨23,12557799,250524943028512460⟩,⟨20,100000000,136887137338283527⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 355 361 48104 1065 351975) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 355 361 48104 1065 351975 264020052195273354 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched2_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1491,492⟩ sched2_2 (WindowCoverSemantic.more ⟨1491,492⟩ ⟨2261,744⟩ sched2_3 (WindowCoverSemantic.more ⟨2261,744⟩ ⟨5554,1828⟩ sched2_4 (WindowCoverSemantic.last ⟨5554,1828⟩ sched2_5)))))⟩
def stops : List Stop := [⟨466773,45329141095535544,220476490307516167⟩,⟨401793,28179167663888334,237626463739163377⟩,⟨351975,1785579207778357,264020052195273354⟩]
theorem gate : doorsSemantic d0 355 361 48104 1065 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443583110709950190001,338655055861899001,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 355 361 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 361 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[15657],[39648,38786],[46498,45876,33561]],[(0,351975),(351975,47749),(399724,2069),(401793,45680),(447473,2069),(449542,17231),(466773,28449),(495222,2069),(497291,17231),(514522,28449),(542971,2069),(545040,17231),(562271,28449),(590720,2069),(592789,17231),(610020,28449),(638469,2069),(640538,17231),(657769,28449),(686218,2069),(688287,17231),(705518,28449),(733967,2069),(736036,17231),(753267,28449),(781716,2069),(783785,17231),(801016,28449),(829465,2069),(831534,17231),(848765,28449),(877214,2069),(879283,17231),(896514,28449),(924963,2069),(927032,17231),(944263,28449),(972712,2069),(974781,17231),(992012,28449),(1020461,2069),(1022530,17231),(1039761,28449),(1068210,2069),(1070279,17231),(1087510,28449),(1115959,2069),(1118028,17231),(1135259,28449),(1163708,2069),(1165777,17231),(1183008,28449),(1211457,2069),(1213526,17231),(1230757,28449),(1259206,2069),(1261275,17231),(1278506,28449),(1306955,2069),(1309024,17231),(1326255,28449),(1354704,2069),(1356773,17231),(1374004,28449),(1402453,2069),(1404522,17231),(1421753,28449),(1450202,2069),(1452271,17231),(1469502,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 355 361 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 355 361 48104 1065 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan355to361

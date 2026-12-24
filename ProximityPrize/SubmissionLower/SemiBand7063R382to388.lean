import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan382to388
theorem fp : FracPrice 382 48131 1146 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,81366,585768,585768⟩
def g1 : Grid := ⟨6342,2086,4661,⟨5776660800,42462646775640,15668909064480,722635432657300512⟩,92749942470312⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 714033498185082360
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6905,1824611,1837714⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 382 388 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6342 2086 1902 81366 35211344141478644208 := approveClipFast 6342 2086 1902 81366 0 3943 4288 35211344141478644208 (by decide +kernel)
theorem e1 : Band.Earn 6342 2086 1902 6905 1823308596223353648 := approveClipFast 6342 2086 1902 6905 0 2650 4288 1823308596223353648 (by decide +kernel)
theorem e2 : Band.Earn 6342 2086 1351 81366 59347437818014254816 := approveClipFast 6342 2086 1351 81366 44 2290 4839 59347437818014254816 (by decide +kernel)
theorem e3 : Band.Earn 6342 2086 1351 6905 3263776089022570680 := approveClipFast 6342 2086 1351 6905 44 2290 4839 3263776089022570680 (by decide +kernel)
def r0 : Suite := ⟨⟨6342,2086,81366,6905,42,1806,857,1404,1902,1351,2086,4⟩,1775,1806,1409,9,8,0,2651,769863,14454129,344153,12548348,298776,7113,⟨2393,6,1057,107,22,62,11,116,25,2002500960062,689,221⟩,⟨100500,6,1057,189,839,500,48,1800,200,100,2931,576⟩,6342,2086,2823,250⟩
theorem ts0 : SoundFracSemi r0 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 382 388 g1 g1 g1loss 35211344141478644208 1823308596223353648 59347437818014254816 3263776089022570680 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 382 388 48131 1146 467928) 15 166275538381499337 := ⟨r0,402,949,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 388 218971993070719162 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 382 388 48131 1146 467928) := schedule (strip auxSeed0 empty ⟨340,112⟩) 388 218971993070719162 1497164925893010 [⟨15,100000000,166275538381499337⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 382 388 48131 1146 467928) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6002,1974,4411,⟨4896338304,34061699051224,12567913244432,548620520995119456⟩,74398109666592⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 542091413841350280
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6002 1974 1809 81366 27897860922954964200 := approveClipFast 6002 1974 1809 81366 0 3759 4049 27897860922954964200 (by decide +kernel)
theorem e5 : Band.Earn 6002 1974 1809 6905 1487164908271749408 := approveClipFast 6002 1974 1809 6905 0 2878 4049 1487164908271749408 (by decide +kernel)
theorem e6 : Band.Earn 6002 1974 1279 81366 47681558033794076520 := approveClipFast 6002 1974 1279 81366 41 2169 4579 47681558033794076520 (by decide +kernel)
theorem e7 : Band.Earn 6002 1974 1279 6905 2700549585634453848 := approveClipFast 6002 1974 1279 6905 41 2169 4579 2700549585634453848 (by decide +kernel)
def r1 : Suite := ⟨⟨6002,1974,81366,6905,42,1719,844,1317,1809,1279,1974,4⟩,1688,1719,1323,9,8,0,2521,624669,12639197,300939,11013812,262239,6243,⟨2320,6,1001,102,23,60,11,113,24,2002500920060,662,211⟩,⟨97405,6,1001,184,865,500,48,1800,200,100,2901,566⟩,6017,1974,2857,252⟩
theorem ts1 : SoundFracSemi r1 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 382 388 g2 g2 g2loss 27897860922954964200 1487164908271749408 47681558033794076520 2700549585634453848 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 382 388 48131 1146 467928) 17 160950115223726577 := ⟨r1,402,875,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6002,1974,81366,6905,42,1719,816,1317,1809,1279,1974,4⟩,1688,1719,1322,9,8,0,2281,661569,13058020,310911,11365848,270621,6443,⟨2245,6,1001,102,22,58,11,110,24,2002400920058,659,211⟩,⟨94281,6,1001,182,831,500,48,1800,200,100,2889,562⟩,6002,1974,2811,248⟩
theorem ts2 : SoundFracSemi r2 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 382 388 g2 g2 g2loss 27897860922954964200 1487164908271749408 47681558033794076520 2700549585634453848 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 382 388 48131 1146 467928) 16 155797867031416899 := ⟨r2,402,903,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 388 218971993070719162 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 382 388 48131 1146 467928) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 388 218971993070719162 6484096602148268 [⟨17,5560970,160950115223726577⟩,⟨16,100000000,155797867031416899⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 382 388 48131 1146 467928) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5492,1806,4036,⟨3751021440,23876475246560,8808596945680,351926289373962048⟩,52149093618720⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 347738743524545544
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5492 1806 1668 81366 19171273844352344760 := approveClipFast 5492 1806 1668 81366 0 3478 3692 19171273844352344760 (by decide +kernel)
theorem e9 : Band.Earn 5492 1806 1668 6905 1032236191067556960 := approveClipFast 5492 1806 1668 6905 0 3220 3692 1032236191067556960 (by decide +kernel)
theorem e10 : Band.Earn 5492 1806 1170 81366 33517392155294520888 := approveClipFast 5492 1806 1170 81366 38 1984 4190 33517392155294520888 (by decide +kernel)
theorem e11 : Band.Earn 5492 1806 1170 6905 1981093966431482448 := approveClipFast 5492 1806 1170 6905 38 1984 4190 1981093966431482448 (by decide +kernel)
def r3 : Suite := ⟨⟨5492,1806,81366,6905,42,1587,794,1191,1668,1170,1806,4⟩,1556,1587,1197,9,8,0,1920,474368,10351047,246458,9079491,216182,5147,⟨2170,6,916,93,23,57,11,111,23,2002600840057,612,193⟩,⟨91097,6,916,176,885,500,48,1800,200,100,2853,550⟩,5492,1806,2889,253⟩
theorem ts3 : SoundFracSemi r3 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 382 388 g3 g3 g3loss 19171273844352344760 1032236191067556960 33517392155294520888 1981093966431482448 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1592,524⟩) 382 388 48131 1146 467928) 19 149868472825151315 := ⟨r3,396,793,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5492,1806,81366,6905,42,1587,755,1185,1668,1170,1806,4⟩,1556,1587,1191,9,8,0,2066,511114,11058496,263303,9669424,230229,5481,⟨2031,6,916,93,22,53,11,106,23,2002400850053,613,193⟩,⟨85269,6,916,171,835,500,48,1800,200,100,2823,540⟩,5492,1806,2795,245⟩
theorem ts4 : SoundFracSemi r4 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 382 388 g3 g3 g3loss 19171273844352344760 1032236191067556960 33517392155294520888 1981093966431482448 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1592,524⟩) 382 388 48131 1146 467928) 18 140643603003006666 := ⟨r4,402,832,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1592,524⟩) 388 218971993070719162 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1592,524⟩) 382 388 48131 1146 467928) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1592,524⟩) 388 218971993070719162 24004933230913292 [⟨19,5003968,149868472825151315⟩,⟨18,100000000,140643603003006666⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1592,524⟩) 382 388 48131 1146 467928) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1456 81366 10477366725736529496 := approveClipFast 4750 1562 1456 81366 0 3048 3180 10477366725736529496 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1456 6905 593493697530590328 := approveClipFast 4750 1562 1456 6905 0 3048 3180 593493697530590328 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1012 81366 18833320376736341688 := approveClipFast 4750 1562 1012 81366 33 1716 3624 18833320376736341688 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1012 6905 1180296493278318432 := approveClipFast 4750 1562 1012 6905 33 1716 3624 1180296493278318432 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,81366,6905,42,1388,678,1033,1456,1012,1562,4⟩,1357,1388,1039,8,7,0,1493,368067,7144672,170114,6377079,151838,3615,⟨2034,6,792,90,22,53,11,106,23,2002500800053,586,187⟩,⟨85388,6,792,171,839,500,48,1800,200,100,2823,540⟩,5278,1686,3007,260⟩
theorem ts5 : SoundFracSemi r5 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 382 388 g4 g4 g4loss 10477366725736529496 593493697530590328 18833320376736341688 1180296493278318432 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1592,524⟩ ⟨2362,776⟩) 382 388 48131 1146 467928) 21 147941497572131527 := ⟨r5,355,710,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,81366,6905,42,1388,661,986,1456,1012,1562,4⟩,1357,1388,993,9,8,0,1500,321729,8382354,199584,7391598,175994,4190,⟨1733,6,792,81,21,59,10,104,22,2002300740059,545,169⟩,⟨72780,6,792,157,799,500,48,1800,200,100,2739,512⟩,4750,1562,2776,242⟩
theorem ts6 : SoundFracSemi r6 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 382 388 g4 g4 g4loss 10477366725736529496 593493697530590328 18833320376736341688 1180296493278318432 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1592,524⟩ ⟨2362,776⟩) 382 388 48131 1146 467928) 18 119763977437941013 := ⟨r6,402,804,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1592,524⟩ ⟨2362,776⟩) 388 218971993070719162 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1592,524⟩ ⟨2362,776⟩) 382 388 48131 1146 467928) := schedule (strip auxSeed0 ⟨1592,524⟩ ⟨2362,776⟩) 388 218971993070719162 41920314086376025 [⟨21,13710624,147941497572131527⟩,⟨18,100000000,119763977437941013⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1592,524⟩ ⟨2362,776⟩) 382 388 48131 1146 467928) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1229 81366 5086523638992932208 := approveClipFast 3980 1310 1229 81366 0 2580 2655 5086523638992932208 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1229 6905 311857561670601168 := approveClipFast 3980 1310 1229 6905 0 2580 2655 311857561670601168 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 848 81366 9340759587111714288 := approveClipFast 3980 1310 848 81366 28 1437 3036 9340759587111714288 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 848 6905 619732305608001624 := approveClipFast 3980 1310 848 6905 28 1437 3036 619732305608001624 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,81366,6905,42,1174,590,882,1229,848,1310,4⟩,1143,1174,888,6,6,0,1054,258693,3953000,94121,3653107,86980,2071,⟨2166,6,664,97,22,57,11,110,23,2002500870057,629,201⟩,⟨90937,6,664,175,913,500,48,1800,200,100,2847,548⟩,5977,1910,3389,287⟩
theorem ts7 : SoundFracSemi r7 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 382 388 g0 g0 g0loss 5086523638992932208 311857561670601168 9340759587111714288 619732305608001624 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2362,776⟩ ⟨5644,1856⟩) 382 388 48131 1146 467928) 24 192985676735030617 := ⟨r7,292,584,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,81366,6905,42,1174,560,772,1229,848,1310,4⟩,1143,1174,782,9,8,0,1088,164632,5916605,140874,5282241,125770,2994,⟨1447,6,664,68,21,59,10,104,22,2002400600059,461,143⟩,⟨60757,6,664,142,795,500,48,1800,200,100,2649,482⟩,3980,1310,2770,238⟩
theorem ts8 : SoundFracSemi r8 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 382 388 g0 g0 g0loss 5086523638992932208 311857561670601168 9340759587111714288 619732305608001624 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2362,776⟩ ⟨5644,1856⟩) 382 388 48131 1146 467928) 18 100059587368788366 := ⟨r8,402,804,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2362,776⟩ ⟨5644,1856⟩) 388 218971993070719162 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2362,776⟩ ⟨5644,1856⟩) 382 388 48131 1146 467928) := schedule (strip auxSeed0 ⟨2362,776⟩ ⟨5644,1856⟩) 388 218971993070719162 99650614709868445 [⟨24,24368365,192985676735030617⟩,⟨18,100000000,100059587368788366⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2362,776⟩ ⟨5644,1856⟩) 382 388 48131 1146 467928) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5644,1856⟩ (finish auxSeed0)) 382 388 48131 1146 467928) 24 192985676735030617 := ⟨r7,292,584,t7,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5644,1856⟩ (finish auxSeed0)) 382 388 48131 1146 467928) 18 100059587368788366 := ⟨r8,402,804,t8,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5644,1856⟩ (finish auxSeed0)) 388 218971993070719162 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5644,1856⟩ (finish auxSeed0)) 382 388 48131 1146 467928) := schedule (strip auxSeed0 ⟨5644,1856⟩ (finish auxSeed0)) 388 218971993070719162 114768225895517660 [⟨24,24368365,192985676735030617⟩,⟨18,100000000,100059587368788366⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5644,1856⟩ (finish auxSeed0)) 382 388 48131 1146 467928) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 382 388 48131 1146 467928 218971993070719162 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1592,524⟩ sched0_2 (WindowCoverSemantic.more ⟨1592,524⟩ ⟨2362,776⟩ sched0_3 (WindowCoverSemantic.more ⟨2362,776⟩ ⟨5644,1856⟩ sched0_4 (WindowCoverSemantic.last ⟨5644,1856⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6239,2052,4585,⟨5499357006,39767419947138,14673592031436,665793495379926888⟩,86851219766832⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 657869769529204104
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,6905,1802863,1815896⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 382 388 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6239 2052 1874 81366 32849259952488064488 := approveClipFast 6239 2052 1874 81366 0 3888 4215 32849259952488064488 (by decide +kernel)
theorem e21 : Band.Earn 6239 2052 1874 6905 1719177232245595488 := approveClipFast 6239 2052 1874 6905 0 2719 4215 1719177232245595488 (by decide +kernel)
theorem e22 : Band.Earn 6239 2052 1329 81366 55614572831111751216 := approveClipFast 6239 2052 1329 81366 43 2253 4760 55614572831111751216 (by decide +kernel)
theorem e23 : Band.Earn 6239 2052 1329 6905 3086304919407550368 := approveClipFast 6239 2052 1329 6905 43 2253 4760 3086304919407550368 (by decide +kernel)
def r9 : Suite := ⟨⟨6239,2052,81366,6905,42,1780,845,1435,1874,1329,2052,4⟩,1749,1780,1440,8,7,0,2920,848591,11876470,282778,10462013,249100,5931,⟨2773,6,1040,117,23,62,12,124,26,2002601060062,760,241⟩,⟨116437,6,1040,204,895,500,48,1800,200,100,3021,606⟩,7293,2314,3064,270⟩
theorem ts9 : SoundFracSemi r9 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 382 388 g5 g5 g5loss 32849259952488064488 1719177232245595488 55614572831111751216 3086304919407550368 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 382 388 48131 1146 401580) 15 209981179986655972 := ⟨r9,345,935,t9,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 388 235646355592059870 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 382 388 48131 1146 401580) := schedule (strip auxSeed1 empty ⟨340,112⟩) 388 235646355592059870 1472632952290847 [⟨15,100000000,209981179986655972⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 382 388 48131 1146 401580) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5899,1940,4336,⟨4648206130,31780369872230,11725495980420,503105826693205272⟩,69443392613940⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 497118661198379400
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5899 1940 1781 81366 25913009435634934344 := approveClipFast 5899 1940 1781 81366 0 3704 3976 25913009435634934344 (by decide +kernel)
theorem e25 : Band.Earn 5899 1940 1781 6905 1388802546501941952 := approveClipFast 5899 1940 1781 6905 0 2947 3976 1388802546501941952 (by decide +kernel)
theorem e26 : Band.Earn 5899 1940 1257 81366 44515358708777280216 := approveClipFast 5899 1940 1257 81366 40 2132 4500 44515358708777280216 (by decide +kernel)
theorem e27 : Band.Earn 5899 1940 1257 6905 2543411732254649784 := approveClipFast 5899 1940 1257 6905 40 2132 4500 2543411732254649784 (by decide +kernel)
def r10 : Suite := ⟨⟨5899,1940,81366,6905,42,1693,804,1348,1781,1257,1940,4⟩,1662,1693,1353,8,7,0,2532,735131,10712384,255062,9461911,225288,5364,⟨2598,6,984,111,23,59,12,119,26,2002601000059,719,229⟩,⟨109096,6,984,197,873,500,48,1800,200,100,2979,592⟩,6795,2164,3050,267⟩
theorem ts10 : SoundFracSemi r10 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 382 388 g6 g6 g6loss 25913009435634934344 1388802546501941952 44515358708777280216 2543411732254649784 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 382 388 48131 1146 401580) 16 194612054247695670 := ⟨r10,345,889,t10,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 388 235646355592059870 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 382 388 48131 1146 401580) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 388 235646355592059870 7569149778040570 [⟨16,100000000,194612054247695670⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 382 388 48131 1146 401580) (by decide +kernel) ⟨leaf1_1_0,trivial⟩
def g7 : Grid := ⟨5389,1772,3961,⟨3543607576,22132970093968,8164848737856,320120177759727264⟩,48362524930572⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 316311294601227480
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5389 1772 1639 81366 17705577930419826072 := approveClipFast 5389 1772 1639 81366 0 3420 3621 17705577930419826072 (by decide +kernel)
theorem e29 : Band.Earn 5389 1772 1639 6905 950337656026985376 := approveClipFast 5389 1772 1639 6905 0 3289 3621 950337656026985376 (by decide +kernel)
theorem e30 : Band.Earn 5389 1772 1148 81366 31089300369275729376 := approveClipFast 5389 1772 1148 81366 37 1947 4112 31089300369275729376 (by decide +kernel)
theorem e31 : Band.Earn 5389 1772 1148 6905 1852992542710309032 := approveClipFast 5389 1772 1148 6905 37 1947 4112 1852992542710309032 (by decide +kernel)
def r11 : Suite := ⟨⟨5389,1772,81366,6905,42,1559,785,1214,1639,1148,1772,4⟩,1528,1559,1220,8,7,0,2112,522397,8530633,203114,7587555,180659,4301,⟨2487,6,899,102,24,64,11,117,25,2002700920064,666,213⟩,⟨104420,6,899,190,908,500,48,1800,200,100,2937,578⟩,6193,1982,3122,272⟩
theorem ts11 : SoundFracSemi r11 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 382 388 g7 g7 g7loss 17705577930419826072 950337656026985376 31089300369275729376 1852992542710309032 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1489,490⟩) 382 388 48131 1146 401580) 19 185601879496487044 := ⟨r11,345,774,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨5389,1772,81366,6905,42,1559,741,1214,1639,1148,1772,4⟩,1528,1559,1219,8,7,0,1987,575852,9035133,215126,8018332,190916,4545,⟨2348,6,899,102,23,61,11,115,25,2002600910061,658,211⟩,⟨98589,6,899,185,873,500,48,1800,200,100,2907,568⟩,6085,1952,3034,265⟩
theorem ts12 : SoundFracSemi r12 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 382 388 g7 g7 g7loss 17705577930419826072 950337656026985376 31089300369275729376 1852992542710309032 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1489,490⟩) 382 388 48131 1146 401580) 17 173398742264537917 := ⟨r12,345,818,t12,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1489,490⟩) 388 235646355592059870 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1489,490⟩) 382 388 48131 1146 401580) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1489,490⟩) 388 235646355592059870 20108975749119438 [⟨19,10030284,185601879496487044⟩,⟨17,100000000,173398742264537917⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1489,490⟩) 382 388 48131 1146 401580) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
def r13 : Suite := ⟨⟨4750,1562,81366,6905,42,1388,697,1043,1456,1012,1562,4⟩,1357,1388,1049,8,7,0,1470,362231,6731349,160273,6032313,143629,3419,⟨2158,6,792,90,24,56,11,110,23,2002600820056,599,187⟩,⟨90631,6,792,175,901,500,48,1800,200,100,2847,548⟩,5433,1696,3098,268⟩
theorem ts13 : SoundFracSemi r13 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 382 388 g4 g4 g4loss 10477366725736529496 593493697530590328 18833320376736341688 1180296493278318432 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1489,490⟩ ⟨2259,742⟩) 382 388 48131 1146 401580) 21 158234182554818140 := ⟨r13,345,691,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4750,1562,81366,6905,42,1388,661,1043,1456,1012,1562,4⟩,1357,1388,1049,8,7,0,1620,399812,7097956,169002,6346132,151101,3597,⟨2047,6,792,90,23,54,11,106,23,2002600800054,586,187⟩,⟨85950,6,792,171,858,500,48,1800,200,100,2823,540⟩,5287,1688,3017,261⟩
theorem ts14 : SoundFracSemi r14 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 382 388 g4 g4 g4loss 10477366725736529496 593493697530590328 18833320376736341688 1180296493278318432 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1489,490⟩ ⟨2259,742⟩) 382 388 48131 1146 401580) 20 148740632814691461 := ⟨r14,345,727,t14,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1489,490⟩ ⟨2259,742⟩) 388 235646355592059870 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1489,490⟩ ⟨2259,742⟩) 382 388 48131 1146 401580) := schedule (strip auxSeed1 ⟨1489,490⟩ ⟨2259,742⟩) 388 235646355592059870 37920051079623474 [⟨21,4548449,158234182554818140⟩,⟨20,100000000,148740632814691461⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1489,490⟩ ⟨2259,742⟩) 382 388 48131 1146 401580) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r15 : Suite := ⟨⟨3980,1310,81366,6905,42,1174,609,892,1229,848,1310,4⟩,1143,1174,898,6,5,0,1034,253586,3671725,87423,3413825,81283,1935,⟨2332,6,664,97,24,61,11,114,24,2002600880061,639,201⟩,⟨97904,6,664,184,878,500,48,1800,200,100,2901,566⟩,6124,1928,3517,297⟩
theorem ts15 : SoundFracSemi r15 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 382 388 g0 g0 g0loss 5086523638992932208 311857561670601168 9340759587111714288 619732305608001624 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2259,742⟩ ⟨5553,1826⟩) 382 388 48131 1146 401580) 24 209159085623532446 := ⟨r15,282,565,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨3980,1310,81366,6905,42,1174,560,829,1229,848,1310,4⟩,1143,1174,836,8,7,0,1051,224077,5010025,119288,4535122,107981,2571,⟨1709,6,664,76,22,59,10,104,22,2002600670059,503,159⟩,⟨71752,6,664,155,827,500,48,1800,200,100,2727,508⟩,4430,1402,3010,258⟩
theorem ts16 : SoundFracSemi r16 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 382 388 g0 g0 g0loss 5086523638992932208 311857561670601168 9340759587111714288 619732305608001624 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2259,742⟩ ⟨5553,1826⟩) 382 388 48131 1146 401580) 21 123193378970612839 := ⟨r16,345,690,t16,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2259,742⟩ ⟨5553,1826⟩) 388 235646355592059870 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2259,742⟩ ⟨5553,1826⟩) 382 388 48131 1146 401580) := schedule (strip auxSeed1 ⟨2259,742⟩ ⟨5553,1826⟩) 388 235646355592059870 94877743668613923 [⟨24,12051372,209159085623532446⟩,⟨21,100000000,123193378970612839⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2259,742⟩ ⟨5553,1826⟩) 382 388 48131 1146 401580) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5553,1826⟩ (finish auxSeed1)) 382 388 48131 1146 401580) 24 209159085623532446 := ⟨r15,282,565,t15,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5553,1826⟩ (finish auxSeed1)) 382 388 48131 1146 401580) 21 123193378970612839 := ⟨r16,345,690,t16,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5553,1826⟩ (finish auxSeed1)) 388 235646355592059870 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5553,1826⟩ (finish auxSeed1)) 382 388 48131 1146 401580) := schedule (strip auxSeed1 ⟨5553,1826⟩ (finish auxSeed1)) 388 235646355592059870 109255064665829041 [⟨24,12051372,209159085623532446⟩,⟨21,100000000,123193378970612839⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5553,1826⟩ (finish auxSeed1)) 382 388 48131 1146 401580) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 382 388 48131 1146 401580 235646355592059870 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1489,490⟩ sched1_2 (WindowCoverSemantic.more ⟨1489,490⟩ ⟨2259,742⟩ sched1_3 (WindowCoverSemantic.more ⟨2259,742⟩ ⟨5553,1826⟩ sched1_4 (WindowCoverSemantic.last ⟨5553,1826⟩ sched1_5)))))⟩
def g8 : Grid := ⟨5905,1942,4340,⟨4662509040,31910642848728,11773698882876,505679671931089824⟩,69712075572840⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 499661323166523744
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,6005,1656398,1668009⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 382 388 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 5905 1942 1751 81366 27393929102292420384 := approveClipFast 5905 1942 1751 81366 0 3612 4012 27393929102292420384 (by decide +kernel)
theorem e33 : Band.Earn 5905 1942 1751 6005 1152810856921161096 := approveClipFast 5905 1942 1751 6005 0 2043 4012 1152810856921161096 (by decide +kernel)
theorem e34 : Band.Earn 5905 1942 1258 81366 44698075856195641992 := approveClipFast 5905 1942 1258 81366 41 2133 4505 44698075856195641992 (by decide +kernel)
theorem e35 : Band.Earn 5905 1942 1258 6005 2059918067989607760 := approveClipFast 5905 1942 1258 6005 41 2002 4505 2059918067989607760 (by decide +kernel)
def r17 : Suite := ⟨⟨5905,1942,81366,6005,42,1662,788,1360,1751,1258,1942,4⟩,1631,1662,1364,7,6,0,2232,779775,8919112,212364,7997286,190415,4533,⟨3130,6,985,125,25,69,12,131,28,2002701140069,815,257⟩,⟨131435,6,985,218,932,500,48,1800,200,100,3105,634⟩,8157,2574,3121,273⟩
theorem ts17 : SoundFracSemi r17 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 382 388 g8 g8 g8loss 27393929102292420384 1152810856921161096 44698075856195641992 2059918067989607760 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 382 388 48131 1146 351528) 13 229989262318293584 := ⟨r17,302,874,t17,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 388 262418337604624921 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 382 388 48131 1146 351528) := schedule (strip auxSeed2 empty ⟨340,112⟩) 388 262418337604624921 2079470339671414 [⟨13,100000000,229989262318293584⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 382 388 48131 1146 351528) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def g9 : Grid := ⟨5565,1830,4090,⟨3902449456,25170536786200,9286005898900,375928656967156704⟩,54986630213628⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 371455641894162840
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5565 1830 1660 81366 21300994146131576208 := approveClipFast 5565 1830 1660 81366 0 3434 3771 21300994146131576208 (by decide +kernel)
theorem e37 : Band.Earn 5565 1830 1660 6005 948431945391203664 := approveClipFast 5565 1830 1660 6005 0 2271 3771 948431945391203664 (by decide +kernel)
theorem e38 : Band.Earn 5565 1830 1186 81366 35312390231073130008 := approveClipFast 5565 1830 1186 81366 38 2012 4245 35312390231073130008 (by decide +kernel)
theorem e39 : Band.Earn 5565 1830 1186 6005 1672755036430798296 := approveClipFast 5565 1830 1186 6005 38 2012 4245 1672755036430798296 (by decide +kernel)
def r18 : Suite := ⟨⟨5565,1830,81366,6005,42,1577,765,1275,1660,1186,1830,4⟩,1546,1577,1280,7,6,0,2248,651970,7833509,186516,7050821,167880,3997,⟨2982,6,928,118,25,66,12,129,28,2002801070066,768,245⟩,⟨125237,6,928,211,938,500,48,1800,200,100,3063,620⟩,7565,2414,3138,273⟩
theorem ts18 : SoundFracSemi r18 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 382 388 g9 g9 g9loss 21300994146131576208 948431945391203664 35312390231073130008 1672755036430798296 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 382 388 48131 1146 351528) 15 216991497610903752 := ⟨r18,302,812,t18,by decide +kernel⟩
def r19 : Suite := ⟨⟨5565,1830,81366,6005,42,1577,748,1275,1660,1186,1830,4⟩,1546,1577,1280,7,6,0,2322,673660,8003797,190570,7198258,171390,4080,⟨2919,6,928,118,25,65,12,126,27,2002701070065,765,245⟩,⟨122573,6,928,209,923,500,48,1800,200,100,3051,616⟩,7524,2410,3104,270⟩
theorem ts19 : SoundFracSemi r19 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 382 388 g9 g9 g9loss 21300994146131576208 948431945391203664 35312390231073130008 1672755036430798296 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 382 388 48131 1146 351528) 14 211978887987549909 := ⟨r19,302,829,t19,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 388 262418337604624921 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 382 388 48131 1146 351528) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 388 262418337604624921 8461034174363033 [⟨15,6257659,216991497610903752⟩,⟨14,100000000,211978887987549909⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,278⟩) 382 388 48131 1146 351528) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def g10 : Grid := ⟨5055,1664,3715,⟨2930987136,17174474394560,6341413886080,232944344099550720⟩,37503357011172⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 230165722569614952
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5055 1664 1522 81366 14216110735319315784 := approveClipFast 5055 1664 1522 81366 0 3160 3412 14216110735319315784 (by decide +kernel)
theorem e41 : Band.Earn 5055 1664 1522 6005 660549854651341248 := approveClipFast 5055 1664 1522 6005 0 2615 3412 660549854651341248 (by decide +kernel)
theorem e42 : Band.Earn 5055 1664 1077 81366 24162212540139391656 := approveClipFast 5055 1664 1077 81366 35 1825 3857 24162212540139391656 (by decide +kernel)
theorem e43 : Band.Earn 5055 1664 1077 6005 1204967569512287376 := approveClipFast 5055 1664 1077 6005 35 1825 3857 1204967569512287376 (by decide +kernel)
def r20 : Suite := ⟨⟨5055,1664,81366,6005,42,1447,718,1145,1522,1077,1664,4⟩,1416,1447,1150,7,6,0,1695,490438,6413666,152709,5809430,138322,3293,⟨2735,6,843,107,25,61,12,123,26,2002800970061,702,223⟩,⟨114857,6,843,200,936,500,48,1800,200,100,2997,598⟩,6749,2144,3152,273⟩
theorem ts20 : SoundFracSemi r20 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 382 388 g10 g10 g10loss 14216110735319315784 660549854651341248 24162212540139391656 1204967569512287376 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1155,380⟩) 382 388 48131 1146 351528) 17 194960084826999845 := ⟨r20,302,729,t20,by decide +kernel⟩
def r21 : Suite := ⟨⟨5055,1664,81366,6005,42,1447,687,1145,1522,1077,1664,4⟩,1416,1447,1150,7,6,0,1816,525961,6698104,159481,6056130,144196,3433,⟨2619,6,843,107,24,59,12,119,26,2002700970059,698,223⟩,⟨109980,6,843,196,910,500,48,1800,200,100,2973,590⟩,6692,2138,3084,267⟩
theorem ts21 : SoundFracSemi r21 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 382 388 g10 g10 g10loss 14216110735319315784 660549854651341248 24162212540139391656 1204967569512287376 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1155,380⟩) 382 388 48131 1146 351528) 16 186195193591195616 := ⟨r21,302,760,t21,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,278⟩ ⟨1155,380⟩) 388 262418337604624921 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1155,380⟩) 382 388 48131 1146 351528) := schedule (strip auxSeed2 ⟨850,278⟩ ⟨1155,380⟩) 388 262418337604624921 13587211459436116 [⟨17,5560970,194960084826999845⟩,⟨16,100000000,186195193591195616⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,278⟩ ⟨1155,380⟩) 382 388 48131 1146 351528) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1436 81366 10938905304276562632 := approveClipFast 4750 1562 1436 81366 0 2988 3200 10938905304276562632 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1436 6005 508293800762263848 := approveClipFast 4750 1562 1436 6005 0 2818 3200 508293800762263848 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 1012 6005 966926789740732032 := approveClipFast 4750 1562 1012 6005 33 1716 3624 966926789740732032 (by decide +kernel)
def r22 : Suite := ⟨⟨4750,1562,81366,6005,42,1367,720,1065,1436,1012,1562,4⟩,1336,1367,1071,7,6,0,1497,368799,5341657,127184,4871955,116001,2761,⟨2720,6,792,101,27,61,12,122,26,2003000910061,665,211⟩,⟨114210,6,792,197,996,500,48,1800,200,100,2979,592⟩,6331,2010,3244,279⟩
theorem ts22 : SoundFracSemi r22 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 382 388 g4 g4 g4loss 10938905304276562632 508293800762263848 18833320376736341688 966926789740732032 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1155,380⟩ ⟨1925,632⟩) 382 388 48131 1146 351528) 19 192792064835346416 := ⟨r22,302,647,t22,by decide +kernel⟩
def r23 : Suite := ⟨⟨4750,1562,81366,6005,42,1367,650,1065,1436,1012,1562,4⟩,1336,1367,1070,7,6,0,1533,443411,5947677,141614,5398245,128532,3060,⟨2443,6,792,101,24,63,11,117,25,2002700910063,660,211⟩,⟨102572,6,792,189,884,500,48,1800,200,100,2931,576⟩,6245,1998,3074,265⟩
theorem ts23 : SoundFracSemi r23 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 382 388 g4 g4 g4loss 10938905304276562632 508293800762263848 18833320376736341688 966926789740732032 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1155,380⟩ ⟨1925,632⟩) 382 388 48131 1146 351528) 17 172551893736017336 := ⟨r23,302,717,t23,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1155,380⟩ ⟨1925,632⟩) 388 262418337604624921 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1155,380⟩ ⟨1925,632⟩) 382 388 48131 1146 351528) := schedule (strip auxSeed2 ⟨1155,380⟩ ⟨1925,632⟩) 388 262418337604624921 34976504205530030 [⟨19,10030284,192792064835346416⟩,⟨17,100000000,172551893736017336⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1155,380⟩ ⟨1925,632⟩) 382 388 48131 1146 351528) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1218 81366 5238159929415967392 := approveClipFast 3980 1310 1218 81366 0 2547 2666 5238159929415967392 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1218 6005 261862322032497024 := approveClipFast 3980 1310 1218 6005 0 2547 2666 261862322032497024 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 848 6005 514322432609340024 := approveClipFast 3980 1310 848 6005 28 1437 3036 514322432609340024 (by decide +kernel)
def r24 : Suite := ⟨⟨3980,1310,81366,6005,42,1159,638,899,1218,848,1310,4⟩,1128,1159,906,6,5,0,1106,235776,3035247,72269,2866611,68254,1625,⟨2820,6,664,97,29,63,12,126,26,2003200880063,651,203⟩,⟨118434,6,664,200,1035,500,48,1800,200,100,2997,598⟩,6364,1986,3607,304⟩
theorem ts24 : SoundFracSemi r24 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 382 388 g0 g0 g0loss 5238159929415967392 261862322032497024 9340759587111714288 514322432609340024 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1925,632⟩ ⟨5255,1728⟩) 382 388 48131 1146 351528) 22 222466381228145640 := ⟨r24,260,521,t24,by decide +kernel⟩
def r25 : Suite := ⟨⟨3980,1310,81366,6005,42,1159,552,857,1218,848,1310,4⟩,1128,1159,863,7,6,0,1069,262521,4218221,100435,3876179,92291,2197,⟨2030,6,664,85,24,53,11,106,23,2002700760053,559,179⟩,⟨85220,6,664,170,862,500,48,1800,200,100,2817,538⟩,5125,1642,3059,261⟩
theorem ts25 : SoundFracSemi r25 388 48131 1146 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 382 388 48131 1146 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 382 388 g0 g0 g0loss 5238159929415967392 261862322032497024 9340759587111714288 514322432609340024 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1925,632⟩ ⟨5255,1728⟩) 382 388 48131 1146 351528) 19 140265565281380225 := ⟨r25,302,607,t25,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨1925,632⟩ ⟨5255,1728⟩) 388 262418337604624921 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1925,632⟩ ⟨5255,1728⟩) 382 388 48131 1146 351528) := schedule (strip auxSeed2 ⟨1925,632⟩ ⟨5255,1728⟩) 388 262418337604624921 103272234008716026 [⟨22,13108822,222466381228145640⟩,⟨19,100000000,140265565281380225⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1925,632⟩ ⟨5255,1728⟩) 382 388 48131 1146 351528) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5255,1728⟩ (finish auxSeed2)) 382 388 48131 1146 351528) 22 222466381228145640 := ⟨r24,260,521,t24,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5255,1728⟩ (finish auxSeed2)) 382 388 48131 1146 351528) 19 140265565281380225 := ⟨r25,302,607,t25,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5255,1728⟩ (finish auxSeed2)) 388 262418337604624921 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5255,1728⟩ (finish auxSeed2)) 382 388 48131 1146 351528) := schedule (strip auxSeed2 ⟨5255,1728⟩ (finish auxSeed2)) 388 262418337604624921 118941457188663635 [⟨22,13108822,222466381228145640⟩,⟨19,100000000,140265565281380225⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5255,1728⟩ (finish auxSeed2)) 382 388 48131 1146 351528) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 382 388 48131 1146 351528 262418337604624921 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,278⟩ sched2_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1155,380⟩ sched2_2 (WindowCoverSemantic.more ⟨1155,380⟩ ⟨1925,632⟩ sched2_3 (WindowCoverSemantic.more ⟨1925,632⟩ ⟨5255,1728⟩ sched2_4 (WindowCoverSemantic.last ⟨5255,1728⟩ sched2_5)))))⟩
def stops : List Stop := [⟨467928,46833638332332549,218971993070719162⟩,⟨401580,30159275810991841,235646355592059870⟩,⟨351528,3387293798426790,262418337604624921⟩]
theorem gate : doorsSemantic d0 382 388 48131 1146 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443765369250912975001,338794184519122501,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 382 388 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 388 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[19438],[40556,38967],[47004,45836,33241]],[(0,351528),(351528,47749),(399277,2303),(401580,45446),(447026,2303),(449329,18599),(467928,26847),(494775,2303),(497078,18599),(515677,26847),(542524,2303),(544827,18599),(563426,26847),(590273,2303),(592576,18599),(611175,26847),(638022,2303),(640325,18599),(658924,26847),(685771,2303),(688074,18599),(706673,26847),(733520,2303),(735823,18599),(754422,26847),(781269,2303),(783572,18599),(802171,26847),(829018,2303),(831321,18599),(849920,26847),(876767,2303),(879070,18599),(897669,26847),(924516,2303),(926819,18599),(945418,26847),(972265,2303),(974568,18599),(993167,26847),(1020014,2303),(1022317,18599),(1040916,26847),(1067763,2303),(1070066,18599),(1088665,26847),(1115512,2303),(1117815,18599),(1136414,26847),(1163261,2303),(1165564,18599),(1184163,26847),(1211010,2303),(1213313,18599),(1231912,26847),(1258759,2303),(1261062,18599),(1279661,26847),(1306508,2303),(1308811,18599),(1327410,26847),(1354257,2303),(1356560,18599),(1375159,26847),(1402006,2303),(1404309,18599),(1422908,26847),(1449755,2303),(1452058,18599),(1470657,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 382 388 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 382 388 48131 1146 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan382to388

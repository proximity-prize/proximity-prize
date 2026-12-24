import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan365to367
theorem fp : FracPrice 365 48114 1095 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,77745,585865,585865⟩
def g1 : Grid := ⟨6461,2126,4749,⟨6112186304,45774483047776,16896761888776,793514404456436544⟩,99997897417524⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 784061054201903112
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,7024,1821917,1826363⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 365 367 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6461 2126 1985 77745 33600420484084962432 := approveClipFast 6461 2126 1985 77745 0 4159 4321 33600420484084962432 (by decide +kernel)
theorem e1 : Band.Earn 6461 2126 1985 7024 1850864538621643056 := approveClipFast 6461 2126 1985 7024 0 2690 4321 1850864538621643056 (by decide +kernel)
theorem e2 : Band.Earn 6461 2126 1406 77745 60001341237872948808 := approveClipFast 6461 2126 1406 77745 33 2422 4900 60001341237872948808 (by decide +kernel)
theorem e3 : Band.Earn 6461 2126 1406 7024 3490209024598773000 := approveClipFast 6461 2126 1406 7024 33 2422 4900 3490209024598773000 (by decide +kernel)
def r0 : Suite := ⟨⟨6461,2126,77745,7024,44,1889,898,1469,1985,1406,2126,4⟩,1856,1889,1474,9,8,0,2639,840755,15680253,356858,13860110,315434,7178,⟨2334,6,1077,109,21,61,11,114,24,2002300990061,705,225⟩,⟨102555,6,1077,191,846,500,48,1800,200,100,2943,580⟩,6627,2126,2849,250⟩
theorem ts0 : SoundFracSemi r0 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 365 367 g1 g1 g1loss 33600420484084962432 1850864538621643056 60001341237872948808 3490209024598773000 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 365 367 48114 1095 462420) 15 163341455718187845 := ⟨r0,420,991,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 367 221868264335607604 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 365 367 48114 1095 462420) := schedule (strip auxSeed0 empty ⟨340,112⟩) 367 221868264335607604 1525020371409778 [⟨15,100000000,163341455718187845⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 365 367 48114 1095 462420) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6121,2014,4499,⟨5197167360,36873344769408,13610267734896,605601376507499904⟩,80551299601044⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 598386739917226176
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6121 2014 1890 77745 26683049735367988032 := approveClipFast 6121 2014 1890 77745 0 3968 4084 26683049735367988032 (by decide +kernel)
theorem e5 : Band.Earn 6121 2014 1890 7024 1523032625343366648 := approveClipFast 6121 2014 1890 7024 0 2918 4084 1523032625343366648 (by decide +kernel)
theorem e6 : Band.Earn 6121 2014 1332 77745 48427180700501072736 := approveClipFast 6121 2014 1332 77745 31 2294 4642 48427180700501072736 (by decide +kernel)
theorem e7 : Band.Earn 6121 2014 1332 7024 2901781045440998280 := approveClipFast 6121 2014 1332 7024 31 2294 4642 2901781045440998280 (by decide +kernel)
def r1 : Suite := ⟨⟨6121,2014,77745,7024,44,1800,885,1380,1890,1332,2014,4⟩,1767,1800,1386,9,8,0,2519,684907,13744098,312794,12194277,277522,6315,⟨2264,6,1021,104,22,59,11,111,24,2002400940059,672,215⟩,⟨99475,6,1021,186,873,500,48,1800,200,100,2913,570⟩,6249,2014,2883,252⟩
theorem ts1 : SoundFracSemi r1 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 365 367 g2 g2 g2loss 26683049735367988032 1523032625343366648 48427180700501072736 2901781045440998280 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 462420) 17 157896656948177239 := ⟨r1,420,915,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6121,2014,77745,7024,44,1800,856,1380,1890,1332,2014,4⟩,1767,1800,1385,9,8,0,2277,724952,14195983,323078,12580748,286318,6516,⟨2192,6,1021,104,21,57,11,112,23,2002300940057,673,215⟩,⟨96309,6,1021,184,839,500,48,1800,200,100,2901,566⟩,6253,2014,2837,248⟩
theorem ts2 : SoundFracSemi r2 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 365 367 g2 g2 g2loss 26683049735367988032 1523032625343366648 48427180700501072736 2901781045440998280 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 462420) 16 153022057732807234 := ⟨r2,420,944,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 367 221868264335607604 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 462420) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 367 221868264335607604 6606398216868298 [⟨17,5560970,157896656948177239⟩,⟨16,100000000,153022057732807234⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 462420) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5611,1846,4124,⟨4003355664,26036437141176,9609282198516,392020564738941600⟩,56875966005672⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 387350699413931520
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5611 1846 1745 77745 18448419845259059904 := approveClipFast 5611 1846 1745 77745 0 3675 3731 18448419845259059904 (by decide +kernel)
theorem e9 : Band.Earn 5611 1846 1745 7024 1072895805187824960 := approveClipFast 5611 1846 1745 7024 0 3260 3731 1072895805187824960 (by decide +kernel)
theorem e10 : Band.Earn 5611 1846 1221 77745 34294104479308469760 := approveClipFast 5611 1846 1221 77745 28 2103 4255 34294104479308469760 (by decide +kernel)
theorem e11 : Band.Earn 5611 1846 1221 7024 2144494325859986232 := approveClipFast 5611 1846 1221 7024 28 2103 4255 2144494325859986232 (by decide +kernel)
def r3 : Suite := ⟨⟨5611,1846,77745,7024,44,1663,835,1249,1745,1221,1846,4⟩,1630,1663,1255,9,8,0,1913,518698,11251000,256055,10049511,228711,5205,⟨2130,6,936,95,22,56,11,109,23,2002500850056,616,197⟩,⟨93586,6,936,179,880,500,48,1800,200,100,2871,556⟩,5626,1846,2921,254⟩
theorem ts3 : SoundFracSemi r3 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 365 367 g3 g3 g3loss 18448419845259059904 1072895805187824960 34294104479308469760 2144494325859986232 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1711,564⟩) 365 367 48114 1095 462420) 19 147210484986660182 := ⟨r3,414,828,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5611,1846,77745,7024,44,1663,792,1243,1745,1221,1846,4⟩,1630,1663,1249,9,8,0,2071,562231,12046028,274148,10724423,244071,5554,⟨1990,6,936,95,21,52,11,105,23,2002300850052,612,197⟩,⟨87410,6,936,174,825,500,48,1800,200,100,2841,546⟩,5611,1846,2823,246⟩
theorem ts4 : SoundFracSemi r4 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 365 367 g3 g3 g3loss 18448419845259059904 1072895805187824960 34294104479308469760 2144494325859986232 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1711,564⟩) 365 367 48114 1095 462420) 18 137750476504369086 := ⟨r4,420,871,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1711,564⟩) 367 221868264335607604 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1711,564⟩) 365 367 48114 1095 462420) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1711,564⟩) 367 221868264335607604 28926805655985226 [⟨19,5003968,147210484986660182⟩,⟨18,100000000,137750476504369086⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1711,564⟩) 365 367 48114 1095 462420) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1491 77745 9210868303302915840 := approveClipFast 4750 1562 1491 77745 0 3153 3145 9210868303302915840 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1491 7024 561334064468614776 := approveClipFast 4750 1562 1491 7024 0 3153 3145 561334064468614776 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1034 77745 17681865056862710904 := approveClipFast 4750 1562 1034 77745 24 1782 3602 17681865056862710904 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1034 7024 1182938373039455064 := approveClipFast 4750 1562 1034 7024 24 1782 3602 1182938373039455064 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,77745,7024,44,1425,684,1055,1491,1034,1562,4⟩,1392,1425,1061,8,7,0,1452,392792,7571447,172314,6889610,156796,3568,⟨1919,6,792,90,21,59,10,104,22,2002400810059,587,187⟩,⟨84298,6,792,170,831,500,48,1800,200,100,2817,538⟩,5390,1718,3014,258⟩
theorem ts5 : SoundFracSemi r5 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 365 367 g4 g4 g4loss 9210868303302915840 561334064468614776 17681865056862710904 1182938373039455064 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1711,564⟩ ⟨2481,816⟩) 365 367 48114 1095 462420) 21 141525523110520596 := ⟨r5,370,741,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,77745,7024,44,1425,680,1005,1491,1034,1562,4⟩,1392,1425,1012,9,8,0,1394,327923,8740634,198923,7860418,178890,4071,⟨1662,6,792,81,20,59,10,104,22,2002300720059,533,169⟩,⟨73022,6,792,157,809,500,48,1800,200,100,2739,512⟩,4750,1562,2805,242⟩
theorem ts6 : SoundFracSemi r6 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 365 367 g4 g4 g4loss 9210868303302915840 561334064468614776 17681865056862710904 1182938373039455064 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1711,564⟩ ⟨2481,816⟩) 365 367 48114 1095 462420) 18 114757334263986482 := ⟨r6,420,840,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1711,564⟩ ⟨2481,816⟩) 367 221868264335607604 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1711,564⟩ ⟨2481,816⟩) 365 367 48114 1095 462420) := schedule (strip auxSeed0 ⟨1711,564⟩ ⟨2481,816⟩) 367 221868264335607604 46796688164195746 [⟨21,13710624,141525523110520596⟩,⟨18,100000000,114757334263986482⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1711,564⟩ ⟨2481,816⟩) 365 367 48114 1095 462420) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1259 77745 4452796740077043984 := approveClipFast 3980 1310 1259 77745 0 2670 2625 4452796740077043984 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1259 7024 293268320486455464 := approveClipFast 3980 1310 1259 7024 0 2670 2625 293268320486455464 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 866 77745 8776769961820122504 := approveClipFast 3980 1310 866 77745 20 1491 3018 8776769961820122504 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 866 7024 621366246155042280 := approveClipFast 3980 1310 866 7024 20 1491 3018 621366246155042280 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,77745,7024,44,1204,595,900,1259,866,1310,4⟩,1171,1204,906,6,6,0,1023,275678,4171056,94926,3934742,89548,2037,⟨2053,6,664,96,21,54,11,106,23,2002400860054,619,199⟩,⟨90166,6,664,174,920,500,48,1800,200,100,2841,546⟩,5982,1924,3404,285⟩
theorem ts7 : SoundFracSemi r7 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 365 367 g0 g0 g0loss 4452796740077043984 293268320486455464 8776769961820122504 621366246155042280 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2481,816⟩ ⟨5750,1892⟩) 365 367 48114 1095 462420) 24 183192508901563376 := ⟨r7,304,609,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,77745,7024,44,1204,575,784,1259,866,1310,4⟩,1171,1204,794,9,8,0,993,164833,6156940,140122,5608422,127638,2904,⟨1391,6,664,68,20,59,10,104,22,2002400590059,455,143⟩,⟨61083,6,664,143,761,500,48,1800,200,100,2655,484⟩,3980,1310,2801,239⟩
theorem ts8 : SoundFracSemi r8 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 365 367 g0 g0 g0loss 4452796740077043984 293268320486455464 8776769961820122504 621366246155042280 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2481,816⟩ ⟨5750,1892⟩) 365 367 48114 1095 462420) 18 96125828056455170 := ⟨r8,420,840,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2481,816⟩ ⟨5750,1892⟩) 367 221868264335607604 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2481,816⟩ ⟨5750,1892⟩) 365 367 48114 1095 462420) := schedule (strip auxSeed0 ⟨2481,816⟩ ⟨5750,1892⟩) 367 221868264335607604 105410010821244508 [⟨24,24368365,183192508901563376⟩,⟨18,100000000,96125828056455170⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2481,816⟩ ⟨5750,1892⟩) 365 367 48114 1095 462420) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5750,1892⟩ (finish auxSeed0)) 365 367 48114 1095 462420) 24 183192508901563376 := ⟨r7,304,609,t7,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5750,1892⟩ (finish auxSeed0)) 365 367 48114 1095 462420) 18 96125828056455170 := ⟨r8,420,840,t8,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5750,1892⟩ (finish auxSeed0)) 367 221868264335607604 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5750,1892⟩ (finish auxSeed0)) 365 367 48114 1095 462420) := schedule (strip auxSeed0 ⟨5750,1892⟩ (finish auxSeed0)) 367 221868264335607604 121400306893688785 [⟨24,24368365,183192508901563376⟩,⟨18,100000000,96125828056455170⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5750,1892⟩ (finish auxSeed0)) 365 367 48114 1095 462420) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 365 367 48114 1095 462420 221868264335607604 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1711,564⟩ sched0_2 (WindowCoverSemantic.more ⟨1711,564⟩ ⟨2481,816⟩ sched0_3 (WindowCoverSemantic.more ⟨2481,816⟩ ⟨5750,1892⟩ sched0_4 (WindowCoverSemantic.last ⟨5750,1892⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6358,2092,4673,⟨5824158417,42921790073556,15843021987426,732217453715421120⟩,93753878111664⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 723494584895548224
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,7024,1800404,1804826⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 365 367 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6358 2092 1956 77745 31387787661837164112 := approveClipFast 6358 2092 1956 77745 0 4100 4249 31387787661837164112 (by decide +kernel)
theorem e21 : Band.Earn 6358 2092 1956 7024 1751009205678895656 := approveClipFast 6358 2092 1956 7024 0 2759 4249 1751009205678895656 (by decide +kernel)
theorem e22 : Band.Earn 6358 2092 1384 77745 56283628473613330128 := approveClipFast 6358 2092 1384 77745 32 2384 4821 56283628473613330128 (by decide +kernel)
theorem e23 : Band.Earn 6358 2092 1384 7024 3303571234342899096 := approveClipFast 6358 2092 1384 7024 32 2384 4821 3303571234342899096 (by decide +kernel)
def r9 : Suite := ⟨⟨6358,2092,77745,7024,44,1862,885,1501,1956,1384,2092,4⟩,1829,1862,1506,8,7,0,2906,926641,12910483,293822,11580921,263563,5998,⟨2702,6,1060,119,22,61,12,122,26,2002501080061,767,245⟩,⟨118683,6,1060,207,887,500,48,1800,200,100,3039,612⟩,7527,2406,3090,269⟩
theorem ts9 : SoundFracSemi r9 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 365 367 g5 g5 g5loss 31387787661837164112 1751009205678895656 56283628473613330128 3303571234342899096 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 365 367 48114 1095 397461) 15 207117175065217429 := ⟨r9,361,977,t9,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 367 237799219643447687 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 365 367 48114 1095 397461) := schedule (strip auxSeed1 empty ⟨340,112⟩) 367 237799219643447687 1500496234493019 [⟨15,100000000,207117175065217429⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 365 367 48114 1095 397461) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨6018,1980,4423,⟨4938885349,34450961507712,12715518651330,556309518453771744⟩,75249231476700⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 549683386927275216
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 6018 1980 1861 77745 24819915142783060128 := approveClipFast 6018 1980 1861 77745 0 3910 4012 24819915142783060128 (by decide +kernel)
theorem e25 : Band.Earn 6018 1980 1861 7024 1426940820182713104 := approveClipFast 6018 1980 1861 7024 0 2987 4012 1426940820182713104 (by decide +kernel)
theorem e26 : Band.Earn 6018 1980 1310 77745 45262545989599935576 := approveClipFast 6018 1980 1310 77745 30 2257 4563 45262545989599935576 (by decide +kernel)
theorem e27 : Band.Earn 6018 1980 1310 7024 2735731369296360504 := approveClipFast 6018 1980 1310 7024 30 2257 4563 2735731369296360504 (by decide +kernel)
def r10 : Suite := ⟨⟨6018,1980,77745,7024,44,1773,877,1412,1861,1310,1980,4⟩,1740,1773,1417,8,7,0,2378,757292,11228416,255541,10113167,230159,5238,⟨2634,6,1003,113,23,59,12,120,26,2002601020059,729,233⟩,⟨115707,6,1003,202,915,500,48,1800,200,100,3009,602⟩,7060,2258,3136,272⟩
theorem ts10 : SoundFracSemi r10 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 365 367 g6 g6 g6loss 24819915142783060128 1426940820182713104 45262545989599935576 2735731369296360504 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 397461) 17 200081505574332823 := ⟨r10,361,896,t10,by decide +kernel⟩
def r11 : Suite := ⟨⟨6018,1980,77745,7024,44,1773,844,1412,1861,1310,1980,4⟩,1740,1773,1417,8,7,0,2524,803916,11657759,265312,10485623,238636,5430,⟨2537,6,1003,113,22,65,11,118,26,2002501020065,730,233⟩,⟨111445,6,1003,199,885,500,48,1800,200,100,2991,596⟩,7062,2254,3078,267⟩
theorem ts11 : SoundFracSemi r11 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 365 367 g6 g6 g6loss 24819915142783060128 1426940820182713104 45262545989599935576 2735731369296360504 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 397461) 16 192770507804448409 := ⟨r11,361,929,t11,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 367 237799219643447687 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 397461) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 367 237799219643447687 6498747684449054 [⟨17,5560970,200081505574332823⟩,⟨16,100000000,192770507804448409⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 397461) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def g7 : Grid := ⟨5508,1812,4048,⟨3786653347,24174802808566,8921710142026,357319399025137536⟩,52801364502264⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 353063806693164768
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5508 1812 1715 77745 17069269235292059256 := approveClipFast 5508 1812 1715 77745 0 3614 3661 17069269235292059256 (by decide +kernel)
theorem e29 : Band.Earn 5508 1812 1715 7024 991120349734636968 := approveClipFast 5508 1812 1715 7024 0 3329 3661 991120349734636968 (by decide +kernel)
theorem e30 : Band.Earn 5508 1812 1199 77745 31847487825078111456 := approveClipFast 5508 1812 1199 77745 28 2066 4177 31847487825078111456 (by decide +kernel)
theorem e31 : Band.Earn 5508 1812 1199 7024 2007999296519697576 := approveClipFast 5508 1812 1199 7024 28 2066 4177 2007999296519697576 (by decide +kernel)
def r12 : Suite := ⟨⟨5508,1812,77745,7024,44,1635,870,1274,1715,1199,1812,4⟩,1602,1635,1280,8,7,0,1904,516323,8768706,199562,7962561,181215,4124,⟨2585,6,918,104,25,67,11,119,26,2002800940065,680,217⟩,⟨113574,6,918,197,976,500,48,1800,200,100,2979,592⟩,6493,2072,3248,280⟩
theorem ts12 : SoundFracSemi r12 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 365 367 g7 g7 g7loss 17069269235292059256 991120349734636968 31847487825078111456 2007999296519697576 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1608,530⟩) 365 367 48114 1095 397461) 20 195948327613486284 := ⟨r12,361,765,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨5508,1812,77745,7024,44,1635,827,1274,1715,1199,1812,4⟩,1602,1635,1280,8,7,0,2103,571142,9283782,211284,8410109,191401,4355,⟨2442,6,918,104,23,63,11,117,25,2002600930063,672,215⟩,⟨107273,6,918,192,934,500,48,1800,200,100,2949,582⟩,6381,2042,3157,273⟩
theorem ts13 : SoundFracSemi r13 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 365 367 g7 g7 g7loss 17069269235292059256 991120349734636968 31847487825078111456 2007999296519697576 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1608,530⟩) 365 367 48114 1095 397461) 19 183209787212128094 := ⟨r13,361,808,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨5508,1812,77745,7024,44,1635,783,1274,1715,1199,1812,4⟩,1602,1635,1279,8,7,0,1972,627237,9810837,223279,8868065,201823,4593,⟨2311,6,918,104,22,60,11,113,24,2002400940060,674,215⟩,⟨101510,6,918,188,880,500,48,1800,200,100,2925,574⟩,6389,2038,3071,265⟩
theorem ts14 : SoundFracSemi r14 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 365 367 g7 g7 g7loss 17069269235292059256 991120349734636968 31847487825078111456 2007999296519697576 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1608,530⟩) 365 367 48114 1095 397461) 18 173554851826330705 := ⟨r14,361,852,t14,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨1608,530⟩) 367 237799219643447687 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1608,530⟩) 365 367 48114 1095 397461) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨1608,530⟩) 367 237799219643447687 21282752373967630 [⟨20,4765341,195948327613486284⟩,⟨19,9550086,183209787212128094⟩,⟨18,100000000,173554851826330705⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨1608,530⟩) 365 367 48114 1095 397461) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,leaf1_2_2,trivial⟩
def r15 : Suite := ⟨⟨4750,1562,77745,7024,44,1425,704,1065,1491,1034,1562,4⟩,1392,1425,1071,8,7,0,1426,385853,7140249,162500,6522738,148447,3378,⟨2035,6,792,90,22,53,11,106,23,2002500800053,586,187⟩,⟨89389,6,792,174,887,500,48,1800,200,100,2841,546⟩,5401,1724,3103,266⟩
theorem ts15 : SoundFracSemi r15 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 365 367 g4 g4 g4loss 9210868303302915840 561334064468614776 17681865056862710904 1182938373039455064 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1608,530⟩ ⟨2378,782⟩) 365 367 48114 1095 397461) 21 149856904631939448 := ⟨r15,360,721,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4750,1562,77745,7024,44,1425,680,1064,1491,1034,1562,4⟩,1392,1425,1070,8,7,0,1514,409984,7411223,168667,6758545,153814,3500,⟨1960,6,792,90,22,52,11,105,23,2002400800052,582,187⟩,⟨86121,6,792,171,864,500,48,1800,200,100,2823,540⟩,5350,1720,3046,261⟩
theorem ts16 : SoundFracSemi r16 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 365 367 g4 g4 g4loss 9210868303302915840 561334064468614776 17681865056862710904 1182938373039455064 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1608,530⟩ ⟨2378,782⟩) 365 367 48114 1095 397461) 20 143990517477629129 := ⟨r16,361,745,t16,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1608,530⟩ ⟨2378,782⟩) 367 237799219643447687 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1608,530⟩ ⟨2378,782⟩) 365 367 48114 1095 397461) := schedule (strip auxSeed1 ⟨1608,530⟩ ⟨2378,782⟩) 367 237799219643447687 42563756777324967 [⟨21,4548449,149856904631939448⟩,⟨20,100000000,143990517477629129⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1608,530⟩ ⟨2378,782⟩) 365 367 48114 1095 397461) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r17 : Suite := ⟨⟨3980,1310,77745,7024,44,1204,615,910,1259,866,1310,4⟩,1171,1204,916,6,5,0,1001,269629,3879374,88288,3680647,83765,1906,⟨2207,6,664,97,23,58,11,112,23,2002500870058,634,201⟩,⟨96945,6,664,184,854,500,48,1800,200,100,2901,566⟩,6192,1964,3530,295⟩
theorem ts17 : SoundFracSemi r17 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 365 367 g0 g0 g0loss 4452796740077043984 293268320486455464 8776769961820122504 621366246155042280 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2378,782⟩ ⟨5659,1862⟩) 365 367 48114 1095 397461) 24 200060019945511836 := ⟨r17,294,589,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨3980,1310,77745,7024,44,1204,575,843,1259,866,1310,4⟩,1171,1204,850,8,7,0,970,227013,5220497,118810,4822234,109746,2497,⟨1640,6,664,75,22,59,10,104,22,2002500660059,497,157⟩,⟨72040,6,664,155,845,500,48,1800,200,100,2727,508⟩,4455,1408,3042,258⟩
theorem ts18 : SoundFracSemi r18 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 365 367 g0 g0 g0loss 4452796740077043984 293268320486455464 8776769961820122504 621366246155042280 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2378,782⟩ ⟨5659,1862⟩) 365 367 48114 1095 397461) 20 118530472744270677 := ⟨r18,361,722,t18,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2378,782⟩ ⟨5659,1862⟩) 367 237799219643447687 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2378,782⟩ ⟨5659,1862⟩) 365 367 48114 1095 397461) := schedule (strip auxSeed1 ⟨2378,782⟩ ⟨5659,1862⟩) 367 237799219643447687 100453991748078598 [⟨24,16117396,200060019945511836⟩,⟨20,100000000,118530472744270677⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2378,782⟩ ⟨5659,1862⟩) 365 367 48114 1095 397461) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5659,1862⟩ (finish auxSeed1)) 365 367 48114 1095 397461) 24 200060019945511836 := ⟨r17,294,589,t17,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5659,1862⟩ (finish auxSeed1)) 365 367 48114 1095 397461) 20 118530472744270677 := ⟨r18,361,722,t18,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5659,1862⟩ (finish auxSeed1)) 367 237799219643447687 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5659,1862⟩ (finish auxSeed1)) 365 367 48114 1095 397461) := schedule (strip auxSeed1 ⟨5659,1862⟩ (finish auxSeed1)) 367 237799219643447687 115675613302292392 [⟨24,16117396,200060019945511836⟩,⟨20,100000000,118530472744270677⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5659,1862⟩ (finish auxSeed1)) 365 367 48114 1095 397461) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 365 367 48114 1095 397461 237799219643447687 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1608,530⟩ sched1_2 (WindowCoverSemantic.more ⟨1608,530⟩ ⟨2378,782⟩ sched1_3 (WindowCoverSemantic.more ⟨2378,782⟩ ⟨5659,1862⟩ sched1_4 (WindowCoverSemantic.last ⟨5659,1862⟩ sched1_5)))))⟩
def g8 : Grid := ⟨6241,2054,4587,⟨5511128560,39868750479768,14719045038516,667579450741716576⟩,87078536462940⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 659622648144291624
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,6250,1711734,1715777⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 365 367 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 6241 2054 1896 77745 30382387372885496616 := approveClipFast 6241 2054 1896 77745 0 3952 4195 30382387372885496616 (by decide +kernel)
theorem e33 : Band.Earn 6241 2054 1896 6250 1349227237261862160 := approveClipFast 6241 2054 1896 6250 0 2064 4195 1349227237261862160 (by decide +kernel)
theorem e34 : Band.Earn 6241 2054 1358 77745 52327291931058572136 := approveClipFast 6241 2054 1358 77745 32 2338 4733 52327291931058572136 (by decide +kernel)
theorem e35 : Band.Earn 6241 2054 1358 6250 2609729327371105008 := approveClipFast 6241 2054 1358 6250 32 2032 4733 2609729327371105008 (by decide +kernel)
def r19 : Suite := ⟨⟨6241,2054,77745,6250,44,1802,856,1486,1896,1358,2054,4⟩,1769,1802,1490,7,6,0,2446,938203,10425152,237260,9503127,216276,4922,⟨3166,6,1041,132,24,70,12,132,28,2002601200070,849,271⟩,⟨139072,6,1041,226,934,500,48,1800,200,100,3153,650⟩,8796,2808,3184,276⟩
theorem ts19 : SoundFracSemi r19 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 365 367 g8 g8 g8loss 30382387372885496616 1349227237261862160 52327291931058572136 2609729327371105008 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 365 367 48114 1095 347916) 14 243167865011479077 := ⟨r19,316,946,t19,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 367 264932330680595442 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 365 367 48114 1095 347916) := schedule (strip auxSeed2 empty ⟨340,112⟩) 367 264932330680595442 1787237984019845 [⟨14,100000000,243167865011479077⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 365 367 48114 1095 347916) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def g9 : Grid := ⟨5901,1942,4337,⟨4658729904,31866022589976,11763914698476,504533266203312288⟩,69597486109872⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 498519678021388704
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5901 1942 1804 77745 23867056247298666192 := approveClipFast 5901 1942 1804 77745 0 3771 3955 23867056247298666192 (by decide +kernel)
theorem e37 : Band.Earn 5901 1942 1804 6250 1136498653436863248 := approveClipFast 5901 1942 1804 6250 0 2292 3955 1136498653436863248 (by decide +kernel)
theorem e38 : Band.Earn 5901 1942 1284 77745 41904731301746607504 := approveClipFast 5901 1942 1284 77745 30 2211 4475 41904731301746607504 (by decide +kernel)
theorem e39 : Band.Earn 5901 1942 1284 6250 2127791160111568464 := approveClipFast 5901 1942 1284 6250 30 2211 4475 2127791160111568464 (by decide +kernel)
def r20 : Suite := ⟨⟨5901,1942,77745,6250,44,1715,815,1399,1804,1284,1942,4⟩,1682,1715,1403,7,6,0,2137,818918,9413040,214226,8604551,195826,4456,⟨2963,6,984,125,23,66,12,128,27,2002601130066,803,257⟩,⟨130187,6,984,218,913,500,48,1800,200,100,3105,634⟩,8168,2614,3169,274⟩
theorem ts20 : SoundFracSemi r20 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 365 367 g9 g9 g9loss 23867056247298666192 1136498653436863248 41904731301746607504 2127791160111568464 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 347916) 15 224281128762741978 := ⟨r20,316,900,t20,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 367 264932330680595442 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 347916) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 367 264932330680595442 9078990263209033 [⟨15,100000000,224281128762741978⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 365 367 48114 1095 347916) (by decide +kernel) ⟨leaf2_1_0,trivial⟩
def g10 : Grid := ⟨5391,1774,3962,⟨3552390720,22198275464928,8194138435816,321114517935340992⟩,48480009544572⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 317287232588689968
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5391 1774 1661 77745 16267164206611760208 := approveClipFast 5391 1774 1661 77745 0 3484 3600 16267164206611760208 (by decide +kernel)
theorem e41 : Band.Earn 5391 1774 1661 6250 825513867134303256 := approveClipFast 5391 1774 1661 6250 0 2634 3600 825513867134303256 (by decide +kernel)
theorem e42 : Band.Earn 5391 1774 1173 77745 29271062561195434824 := approveClipFast 5391 1774 1173 77745 28 2020 4088 29271062561195434824 (by decide +kernel)
theorem e43 : Band.Earn 5391 1774 1173 6250 1563398824657817664 := approveClipFast 5391 1774 1173 6250 28 2020 4088 1563398824657817664 (by decide +kernel)
def r21 : Suite := ⟨⟨5391,1774,77745,6250,44,1582,811,1266,1661,1173,1774,4⟩,1549,1582,1271,7,6,0,1818,577694,7378974,167934,6799634,154749,3521,⟨2882,6,899,114,25,64,12,125,27,2002801030064,740,237⟩,⟨126608,6,899,210,984,500,48,1800,200,100,3057,618⟩,7371,2362,3269,281⟩
theorem ts21 : SoundFracSemi r21 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 365 367 g10 g10 g10loss 16267164206611760208 825513867134303256 29271062561195434824 1563398824657817664 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 365 367 48114 1095 347916) 18 214992862562275484 := ⟨r21,316,771,t21,by decide +kernel⟩
def r22 : Suite := ⟨⟨5391,1774,77745,6250,44,1582,753,1266,1661,1173,1774,4⟩,1549,1582,1271,7,6,0,2047,651172,7958865,181131,7311126,166389,3786,⟨2672,6,899,114,23,60,12,120,26,2002601030060,735,235⟩,⟨117383,6,899,204,912,500,48,1800,200,100,3021,606⟩,7280,2328,3148,271⟩
theorem ts22 : SoundFracSemi r22 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 365 367 g10 g10 g10loss 16267164206611760208 825513867134303256 29271062561195434824 1563398824657817664 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 365 367 48114 1095 347916) 16 197685671088617558 := ⟨r22,316,829,t22,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 367 264932330680595442 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 365 367 48114 1095 347916) := schedule (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 367 264932330680595442 23537545632385114 [⟨18,10561466,214992862562275484⟩,⟨16,100000000,197685671088617558⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 365 367 48114 1095 347916) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1476 77745 9549983080066251384 := approveClipFast 4750 1562 1476 77745 0 3108 3160 9549983080066251384 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1476 6250 486949147291033704 := approveClipFast 4750 1562 1476 6250 0 3063 3160 486949147291033704 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 1034 6250 1002367266108286104 := approveClipFast 4750 1562 1034 6250 24 1782 3602 1002367266108286104 (by decide +kernel)
def r23 : Suite := ⟨⟨4750,1562,77745,6250,44,1408,768,1092,1476,1034,1562,4⟩,1375,1408,1099,7,6,0,1509,355189,5389167,122649,5024596,114352,2602,⟨2696,6,792,101,27,61,12,121,26,2003000910061,664,211⟩,⟨118433,6,792,200,1035,500,48,1800,200,100,2997,598⟩,6460,2054,3370,287⟩
theorem ts23 : SoundFracSemi r23 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 365 367 g4 g4 g4loss 9549983080066251384 486949147291033704 17681865056862710904 1002367266108286104 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 365 367 48114 1095 347916) 21 198180399549681339 := ⟨r23,316,640,t23,by decide +kernel⟩
def r24 : Suite := ⟨⟨4750,1562,77745,6250,44,1408,671,1092,1476,1034,1562,4⟩,1375,1408,1097,7,6,0,1453,461199,6248456,142205,5785005,131657,2996,⟨2325,6,792,101,23,60,11,114,24,2002500910060,657,209⟩,⟨102146,6,792,188,896,500,48,1800,200,100,2925,574⟩,6328,2014,3129,267⟩
theorem ts24 : SoundFracSemi r24 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 365 367 g4 g4 g4loss 9549983080066251384 486949147291033704 17681865056862710904 1002367266108286104 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 365 367 48114 1095 347916) 18 169145668901129104 := ⟨r24,316,737,t24,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 367 264932330680595442 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 365 367 48114 1095 347916) := schedule (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 367 264932330680595442 38012672663214241 [⟨21,13710624,198180399549681339⟩,⟨18,100000000,169145668901129104⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 365 367 48114 1095 347916) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1247 77745 4614597321324154776 := approveClipFast 3980 1310 1247 77745 0 2634 2637 4614597321324154776 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1247 6250 256550116064693976 := approveClipFast 3980 1310 1247 6250 0 2634 2637 256550116064693976 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 866 6250 532110120309469224 := approveClipFast 3980 1310 866 6250 20 1491 3018 532110120309469224 (by decide +kernel)
def r25 : Suite := ⟨⟨3980,1310,77745,6250,44,1192,640,916,1247,866,1310,4⟩,1159,1192,923,6,5,0,1084,253983,3338092,75969,3206853,72983,1660,⟨2565,6,664,97,26,66,11,119,26,2003000870065,638,203⟩,⟨112666,6,664,195,1011,500,48,1800,200,100,2967,588⟩,6324,2012,3589,299⟩
theorem ts25 : SoundFracSemi r25 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 365 367 g0 g0 g0loss 4614597321324154776 256550116064693976 8776769961820122504 532110120309469224 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 365 367 48114 1095 347916) 23 208098385917257672 := ⟨r25,276,552,t25,by decide +kernel⟩
def r26 : Suite := ⟨⟨3980,1310,77745,6250,44,1192,569,876,1247,866,1310,4⟩,1159,1192,882,7,6,0,1002,270088,4415422,100488,4140833,94238,2144,⟨1939,6,664,85,23,59,10,104,22,2002600760059,557,177⟩,⟨85175,6,664,170,861,500,48,1800,200,100,2817,538⟩,5202,1654,3120,263⟩
theorem ts26 : SoundFracSemi r26 367 48114 1095 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t26 : PreparedSemantic r26 365 367 48114 1095 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r26 365 367 g0 g0 g0loss 4614597321324154776 256550116064693976 8776769961820122504 532110120309469224 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts26.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 365 367 48114 1095 347916) 21 138015629984720827 := ⟨r26,316,632,t26,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 367 264932330680595442 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 365 367 48114 1095 347916) := schedule (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 367 264932330680595442 107413299639311292 [⟨23,8351133,208098385917257672⟩,⟨21,100000000,138015629984720827⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 365 367 48114 1095 347916) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 365 367 48114 1095 347916) 23 208098385917257672 := ⟨r25,276,552,t25,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 365 367 48114 1095 347916) 21 138015629984720827 := ⟨r26,316,632,t26,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 367 264932330680595442 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 365 367 48114 1095 347916) := schedule (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 367 264932330680595442 123713926290433681 [⟨23,8351133,208098385917257672⟩,⟨21,100000000,138015629984720827⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 365 367 48114 1095 347916) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 365 367 48114 1095 347916 264932330680595442 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched2_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1491,492⟩ sched2_2 (WindowCoverSemantic.more ⟨1491,492⟩ ⟨2261,744⟩ sched2_3 (WindowCoverSemantic.more ⟨2261,744⟩ ⟨5554,1828⟩ sched2_4 (WindowCoverSemantic.last ⟨5554,1828⟩ sched2_5)))))⟩
def stops : List Stop := [⟨462420,43937367067444107,221868264335607604⟩,⟨397461,28006411759604024,237799219643447687⟩,⟨347916,873300722456269,264932330680595442⟩]
theorem gate : doorsSemantic d0 365 367 48114 1095 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443623609372621492501,338685970871571751,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 365 367 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 367 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[12283],[39565,39147],[46014,45705,32739]],[(0,347916),(347916,47749),(395665,1796),(397461,45953),(443414,1796),(445210,17210),(462420,28743),(491163,1796),(492959,17210),(510169,28743),(538912,1796),(540708,17210),(557918,28743),(586661,1796),(588457,17210),(605667,28743),(634410,1796),(636206,17210),(653416,28743),(682159,1796),(683955,17210),(701165,28743),(729908,1796),(731704,17210),(748914,28743),(777657,1796),(779453,17210),(796663,28743),(825406,1796),(827202,17210),(844412,28743),(873155,1796),(874951,17210),(892161,28743),(920904,1796),(922700,17210),(939910,28743),(968653,1796),(970449,17210),(987659,28743),(1016402,1796),(1018198,17210),(1035408,28743),(1064151,1796),(1065947,17210),(1083157,28743),(1111900,1796),(1113696,17210),(1130906,28743),(1159649,1796),(1161445,17210),(1178655,28743),(1207398,1796),(1209194,17210),(1226404,28743),(1255147,1796),(1256943,17210),(1274153,28743),(1302896,1796),(1304692,17210),(1321902,28743),(1350645,1796),(1352441,17210),(1369651,28743),(1398394,1796),(1400190,17210),(1417400,28743),(1446143,1796),(1447939,17210),(1465149,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 365 367 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 365 367 48114 1095 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan365to367

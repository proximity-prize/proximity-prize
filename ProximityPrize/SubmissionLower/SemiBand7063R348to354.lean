import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan348to354
theorem fp : FracPrice 348 48097 1044 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,74124,585753,585753⟩
def g1 : Grid := ⟨6580,2164,4836,⟨6449716611,49188450767910,18148878596730,868525706436395520⟩,107448904291392⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 858190477627002816
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,7143,1816991,1830557⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 348 354 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6580 2164 2054 74124 32477506932488416128 := approveClipFast 6580 2164 2054 74124 0 4333 4368 32477506932488416128 (by decide +kernel)
theorem e1 : Band.Earn 6580 2164 2054 7143 1908282613031058312 := approveClipFast 6580 2164 2054 7143 0 2728 4368 1908282613031058312 (by decide +kernel)
theorem e2 : Band.Earn 6580 2164 1462 74124 60305757920988638688 := approveClipFast 6580 2164 1462 74124 21 2557 4960 60305757920988638688 (by decide +kernel)
theorem e3 : Band.Earn 6580 2164 1462 7143 3716971926458297040 := approveClipFast 6580 2164 1462 7143 21 2557 4960 3716971926458297040 (by decide +kernel)
def r0 : Suite := ⟨⟨6580,2164,74124,7143,47,1957,932,1518,2054,1462,2164,4⟩,1923,1957,1523,9,8,0,2544,891563,16755203,363690,14523285,315244,6842,⟨2305,6,1097,111,20,60,11,113,24,2002301010060,716,229⟩,⟨106189,6,1097,194,868,500,48,1800,200,100,2961,586⟩,6634,2164,2898,257⟩
theorem ts0 : SoundFracSemi r0 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 348 354 g1 g1 g1loss 32477506932488416128 1908282613031058312 60305757920988638688 3716971926458297040 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 348 354 48097 1044 466218) 15 166464500488658725 := ⟨r0,439,1025,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 354 218098669458096903 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 348 354 48097 1044 466218) := schedule (strip auxSeed0 empty ⟨340,112⟩) 354 218098669458096903 1553046843505981 [⟨15,100000000,166464500488658725⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 348 354 48097 1044 466218) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6240,2052,4586,⟨5500411735,39780582965058,14676477418746,666150994567866912⟩,86896277789712⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 658225785446127576
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6240 2052 1958 74124 25839058506577320672 := approveClipFast 6240 2052 1958 74124 0 4140 4132 25839058506577320672 (by decide +kernel)
theorem e5 : Band.Earn 6240 2052 1958 7143 1581400801876572504 := approveClipFast 6240 2052 1958 7143 0 2956 4132 1581400801876572504 (by decide +kernel)
theorem e6 : Band.Earn 6240 2052 1387 74124 48850690988759485176 := approveClipFast 6240 2052 1387 74124 20 2427 4703 48850690988759485176 (by decide +kernel)
theorem e7 : Band.Earn 6240 2052 1387 7143 3101233742917483032 := approveClipFast 6240 2052 1387 7143 20 2427 4703 3101233742917483032 (by decide +kernel)
def r1 : Suite := ⟨⟨6240,2052,74124,7143,47,1866,913,1427,1958,1387,2052,4⟩,1832,1866,1433,9,8,0,2457,735346,14802658,321308,12875277,279472,6066,⟨2225,6,1040,106,21,58,11,109,24,2002300960058,682,219⟩,⟨102494,6,1040,189,882,500,48,1800,200,100,2931,576⟩,6248,2052,2924,258⟩
theorem ts1 : SoundFracSemi r1 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 348 354 g2 g2 g2loss 25839058506577320672 1581400801876572504 48850690988759485176 3101233742917483032 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 348 354 48097 1044 466218) 17 160054796841871361 := ⟨r1,439,953,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6240,2052,74124,7143,47,1866,889,1427,1958,1387,2052,4⟩,1832,1866,1433,9,8,0,2571,769615,15189214,329699,13199506,286510,6219,⟨2169,6,1040,106,20,57,11,111,23,2002200960057,684,219⟩,⟨99885,6,1040,187,862,500,48,1800,200,100,2919,572⟩,6264,2052,2886,255⟩
theorem ts2 : SoundFracSemi r2 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 348 354 g2 g2 g2loss 25839058506577320672 1581400801876572504 48850690988759485176 3101233742917483032 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 348 354 48097 1044 466218) 16 156195630292707547 := ⟨r2,439,977,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 354 218098669458096903 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 348 354 48097 1044 466218) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 354 218098669458096903 6634678429146320 [⟨17,5560970,160054796841871361⟩,⟨16,100000000,156195630292707547⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 348 354 48097 1044 466218) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5730,1886,4212,⟨4266759168,28339730181504,10463348814912,435688500119822208⟩,61917112990620⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 430493753628474648
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5730 1886 1810 74124 18052448434809192936 := approveClipFast 5730 1886 1810 74124 0 3836 3782 18052448434809192936 (by decide +kernel)
theorem e9 : Band.Earn 5730 1886 1810 7143 1133105328857959992 := approveClipFast 5730 1886 1810 7143 0 3300 3782 1133105328857959992 (by decide +kernel)
theorem e10 : Band.Earn 5730 1886 1273 74124 34919402226908263344 := approveClipFast 5730 1886 1273 74124 19 2225 4319 34919402226908263344 (by decide +kernel)
theorem e11 : Band.Earn 5730 1886 1273 7143 2314585926368038512 := approveClipFast 5730 1886 1273 7143 19 2225 4319 2314585926368038512 (by decide +kernel)
def r3 : Suite := ⟨⟨5730,1886,74124,7143,47,1728,865,1297,1810,1273,1886,4⟩,1694,1728,1304,9,8,0,2157,561977,12103381,262717,10600429,230094,4994,⟨2111,6,955,97,22,55,11,108,23,2002400880055,633,201⟩,⟨97219,6,955,182,910,500,48,1800,200,100,2889,562⟩,5730,1886,2970,261⟩
theorem ts3 : SoundFracSemi r3 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 348 354 g3 g3 g3loss 18052448434809192936 1133105328857959992 34919402226908263344 2314585926368038512 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1830,602⟩) 348 354 48097 1044 466218) 19 151143297779481899 := ⟨r3,431,863,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5730,1886,74124,7143,47,1728,824,1289,1810,1273,1886,4⟩,1694,1728,1295,9,8,0,2011,601079,12957858,281265,11310086,245498,5328,⟨1972,6,955,97,20,52,11,105,23,2002200890052,636,201⟩,⟨90808,6,955,177,850,500,48,1800,200,100,2859,552⟩,5730,1886,2871,252⟩
theorem ts4 : SoundFracSemi r4 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 348 354 g3 g3 g3loss 18052448434809192936 1133105328857959992 34919402226908263344 2314585926368038512 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1830,602⟩) 348 354 48097 1044 466218) 18 141578192929181919 := ⟨r4,439,904,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,278⟩ ⟨1830,602⟩) 354 218098669458096903 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1830,602⟩) 348 354 48097 1044 466218) := schedule (strip auxSeed0 ⟨850,278⟩ ⟨1830,602⟩) 354 218098669458096903 34275951014637024 [⟨19,5003968,151143297779481899⟩,⟨18,100000000,141578192929181919⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1830,602⟩) 348 354 48097 1044 466218) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1517 74124 8200874687842731960 := approveClipFast 4750 1562 1517 74124 0 3231 3119 8200874687842731960 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1517 7143 539900537947877016 := approveClipFast 4750 1562 1517 7143 0 3231 3119 539900537947877016 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1056 74124 16555779754948418760 := approveClipFast 4750 1562 1056 74124 15 1848 3580 16555779754948418760 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1056 7143 1184546104158211056 := approveClipFast 4750 1562 1056 7143 15 1848 3580 1184546104158211056 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,74124,7143,47,1451,694,1065,1517,1056,1562,4⟩,1417,1451,1071,8,7,0,1331,396512,7829139,169940,6992866,151788,3294,⟨1856,6,792,90,20,59,10,104,22,2002300810059,587,187⟩,⟨85475,6,792,171,842,500,48,1800,200,100,2823,540⟩,5291,1686,3060,265⟩
theorem ts5 : SoundFracSemi r5 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 348 354 g4 g4 g4loss 8200874687842731960 539900537947877016 16555779754948418760 1184546104158211056 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1830,602⟩ ⟨2600,854⟩) 348 354 48097 1044 466218) 21 139958489752559458 := ⟨r5,386,772,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,74124,7143,47,1451,694,1012,1517,1056,1562,4⟩,1417,1451,1020,9,8,0,1410,323114,9007724,195522,7952853,172625,3747,⟨1613,6,792,81,20,59,10,104,22,2002200730059,539,169⟩,⟨74292,6,792,158,830,500,48,1800,200,100,2745,514⟩,4750,1562,2853,248⟩
theorem ts6 : SoundFracSemi r6 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 348 354 g4 g4 g4loss 8200874687842731960 539900537947877016 16555779754948418760 1184546104158211056 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1830,602⟩ ⟨2600,854⟩) 348 354 48097 1044 466218) 18 115471659746816456 := ⟨r6,439,878,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1830,602⟩ ⟨2600,854⟩) 354 218098669458096903 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1830,602⟩ ⟨2600,854⟩) 348 354 48097 1044 466218) := schedule (strip auxSeed0 ⟨1830,602⟩ ⟨2600,854⟩) 354 218098669458096903 51893473825772113 [⟨21,13710624,139958489752559458⟩,⟨18,100000000,115471659746816456⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1830,602⟩ ⟨2600,854⟩) 348 354 48097 1044 466218) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1279 74124 3979823397204116448 := approveClipFast 3980 1310 1279 74124 0 2730 2605 3979823397204116448 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1279 7143 282496161569843808 := approveClipFast 3980 1310 1279 7143 0 2730 2605 282496161569843808 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 884 74124 8222833555947666432 := approveClipFast 3980 1310 884 74124 13 1545 3000 8222833555947666432 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 884 7143 622345506991430904 := approveClipFast 3980 1310 884 7143 13 1545 3000 622345506991430904 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,74124,7143,47,1225,591,908,1279,884,1310,4⟩,1191,1225,914,6,6,0,973,289033,4391008,95311,4061021,88149,1913,⟨1950,6,664,96,20,51,11,105,23,2002300860051,618,199⟩,⟨89802,6,664,174,904,500,48,1800,200,100,2841,546⟩,5854,1886,3426,290⟩
theorem ts7 : SoundFracSemi r7 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 348 354 g0 g0 g0loss 3979823397204116448 282496161569843808 8222833555947666432 622345506991430904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2600,854⟩ ⟨5856,1926⟩) 348 354 48097 1044 466218) 24 177694526504569971 := ⟨r7,317,634,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,74124,7143,47,1225,586,794,1279,884,1310,4⟩,1191,1225,805,9,8,0,997,166138,6210709,134810,5564666,120787,2621,⟨1379,6,664,68,20,59,10,104,22,2002300600059,461,143⟩,⟨63490,6,664,145,829,500,48,1800,200,100,2667,488⟩,3980,1310,2880,247⟩
theorem ts8 : SoundFracSemi r8 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 348 354 g0 g0 g0loss 3979823397204116448 282496161569843808 8222833555947666432 622345506991430904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2600,854⟩ ⟨5856,1926⟩) 348 354 48097 1044 466218) 19 98613745694812217 := ⟨r8,431,862,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2600,854⟩ ⟨5856,1926⟩) 354 218098669458096903 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2600,854⟩ ⟨5856,1926⟩) 348 354 48097 1044 466218) := schedule (strip auxSeed0 ⟨2600,854⟩ ⟨5856,1926⟩) 354 218098669458096903 111217058235121896 [⟨24,20221098,177694526504569971⟩,⟨19,100000000,98613745694812217⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2600,854⟩ ⟨5856,1926⟩) 348 354 48097 1044 466218) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
def r9 : Suite := ⟨⟨3980,1310,74124,7143,47,1225,637,931,1279,884,1310,4⟩,1191,1225,937,6,5,0,927,274912,3724975,80854,3493193,75823,1645,⟨2298,6,664,97,24,60,11,112,24,2002600870060,634,201⟩,⟨105859,6,664,190,947,500,48,1800,200,100,2937,578⟩,6120,1942,3719,313⟩
theorem ts9 : SoundFracSemi r9 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 348 354 g0 g0 g0loss 3979823397204116448 282496161569843808 8222833555947666432 622345506991430904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5856,1926⟩ (finish auxSeed0)) 348 354 48097 1044 466218) 25 212730118473069443 := ⟨r9,294,588,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨3980,1310,74124,7143,47,1225,586,817,1279,884,1310,4⟩,1191,1225,826,8,7,0,934,189757,5850958,127001,5267760,114342,2481,⟨1463,6,664,75,19,59,10,104,22,2002200660059,497,157⟩,⟨67394,6,664,150,811,500,48,1800,200,100,2697,498⟩,4342,1372,2967,254⟩
theorem ts10 : SoundFracSemi r10 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 348 354 g0 g0 g0loss 3979823397204116448 282496161569843808 8222833555947666432 622345506991430904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5856,1926⟩ (finish auxSeed0)) 348 354 48097 1044 466218) 20 108687914124058102 := ⟨r10,408,816,t10,by decide +kernel⟩
theorem leaf0_5_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5856,1926⟩ (finish auxSeed0)) 348 354 48097 1044 466218) 19 98613745694812217 := ⟨r8,431,862,t8,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5856,1926⟩ (finish auxSeed0)) 354 218098669458096903 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5856,1926⟩ (finish auxSeed0)) 348 354 48097 1044 466218) := schedule (strip auxSeed0 ⟨5856,1926⟩ (finish auxSeed0)) 354 218098669458096903 113865906103981700 [⟨25,19428704,212730118473069443⟩,⟨20,23407178,108687914124058102⟩,⟨19,100000000,98613745694812217⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5856,1926⟩ (finish auxSeed0)) 348 354 48097 1044 466218) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,leaf0_5_2,trivial⟩
theorem f0 : windowSemantic d0 348 354 48097 1044 466218 218098669458096903 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,278⟩ sched0_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1830,602⟩ sched0_2 (WindowCoverSemantic.more ⟨1830,602⟩ ⟨2600,854⟩ sched0_3 (WindowCoverSemantic.more ⟨2600,854⟩ ⟨5856,1926⟩ sched0_4 (WindowCoverSemantic.last ⟨5856,1926⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6477,2130,4760,⟨6151095028,46176341397446,17036626830470,802597793918400480⟩,100856277600660⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 793049431253917896
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,7143,1795696,1809194⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 348 354 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6477 2130 2025 74124 30339419444660587032 := approveClipFast 6477 2130 2025 74124 0 4275 4297 30339419444660587032 (by decide +kernel)
theorem e21 : Band.Earn 6477 2130 2025 7143 1808256312327482064 := approveClipFast 6477 2130 2025 7143 0 2797 4297 1808256312327482064 (by decide +kernel)
theorem e22 : Band.Earn 6477 2130 1439 74124 56648024140972440168 := approveClipFast 6477 2130 1439 74124 21 2517 4883 56648024140972440168 (by decide +kernel)
theorem e23 : Band.Earn 6477 2130 1439 7143 3523499942711060736 := approveClipFast 6477 2130 1439 7143 21 2517 4883 3523499942711060736 (by decide +kernel)
def r11 : Suite := ⟨⟨6477,2130,74124,7143,47,1930,919,1552,2025,1439,2130,4⟩,1896,1930,1557,8,7,0,2808,984503,13833968,300281,12164589,264046,5731,⟨2663,6,1080,122,22,60,12,120,26,2002401110060,783,251⟩,⟨122654,6,1080,211,894,500,48,1800,200,100,3063,620⟩,7592,2434,3139,277⟩
theorem ts11 : SoundFracSemi r11 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 348 354 g5 g5 g5loss 30339419444660587032 1808256312327482064 56648024140972440168 3523499942711060736 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,110⟩) 348 354 48097 1044 401436) 15 210566969654992219 := ⟨r11,378,1011,t11,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,110⟩) 354 233756739253934767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,110⟩) 348 354 48097 1044 401436) := schedule (strip auxSeed1 empty ⟨340,110⟩) 354 233756739253934767 1474654326312840 [⟨15,100000000,210566969654992219⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,110⟩) 348 354 48097 1044 401436) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨6137,2020,4511,⟨5241436488,37286424860316,13766946751480,613921852778482272⟩,81454603574592⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 606602134271991240
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 6137 2020 1929 74124 24122643352465115088 := approveClipFast 6137 2020 1929 74124 0 4080 4061 24122643352465115088 (by decide +kernel)
theorem e25 : Band.Earn 6137 2020 1929 7143 1489011915541466088 := approveClipFast 6137 2020 1929 7143 0 3027 4061 1489011915541466088 (by decide +kernel)
theorem e26 : Band.Earn 6137 2020 1364 74124 45818197277423188176 := approveClipFast 6137 2020 1364 74124 20 2385 4626 45818197277423188176 (by decide +kernel)
theorem e27 : Band.Earn 6137 2020 1364 7143 2935110198555532656 := approveClipFast 6137 2020 1364 7143 20 2385 4626 2935110198555532656 (by decide +kernel)
def r12 : Suite := ⟨⟨6137,2020,74124,7143,47,1839,906,1461,1929,1364,2020,4⟩,1805,1839,1466,8,7,0,2320,812790,12118614,263048,10696813,232186,5039,⟨2590,6,1023,115,22,67,11,119,26,2002501040065,740,237⟩,⟨119296,6,1023,205,932,500,48,1800,200,100,3027,608⟩,7060,2262,3179,279⟩
theorem ts12 : SoundFracSemi r12 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 348 354 g6 g6 g6loss 24122643352465115088 1489011915541466088 45818197277423188176 2935110198555532656 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 348 354 48097 1044 401436) 17 201311922558837077 := ⟨r12,378,933,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨6137,2020,74124,7143,47,1839,876,1461,1929,1364,2020,4⟩,1805,1839,1466,8,7,0,2445,856646,12522995,271825,11040744,239651,5201,⟨2506,6,1023,115,22,65,11,118,25,2002401040065,739,237⟩,⟨115444,6,1023,203,893,500,48,1800,200,100,3015,604⟩,7041,2258,3128,275⟩
theorem ts13 : SoundFracSemi r13 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 348 354 g6 g6 g6loss 24122643352465115088 1489011915541466088 45818197277423188176 2935110198555532656 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 348 354 48097 1044 401436) 16 194665873078647220 := ⟨r13,378,963,t13,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 354 233756739253934767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 348 354 48097 1044 401436) := schedule (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 354 233756739253934767 6528581258320850 [⟨17,5560970,201311922558837077⟩,⟨16,100000000,194665873078647220⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 348 354 48097 1044 401436) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def g7 : Grid := ⟨5627,1852,4136,⟨4040564958,26354747924622,9730007843916,397899002314227816⟩,57572017404012⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 393154898138777664
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5627 1852 1780 74124 16708249399684372488 := approveClipFast 5627 1852 1780 74124 0 3775 3712 16708249399684372488 (by decide +kernel)
theorem e29 : Band.Earn 5627 1852 1780 7143 1048663891389177576 := approveClipFast 5627 1852 1780 7143 0 3369 3712 1048663891389177576 (by decide +kernel)
theorem e30 : Band.Earn 5627 1852 1250 74124 32493758667899817672 := approveClipFast 5627 1852 1250 74124 19 2185 4242 32493758667899817672 (by decide +kernel)
theorem e31 : Band.Earn 5627 1852 1250 7143 2171964777237179280 := approveClipFast 5627 1852 1250 7143 19 2185 4242 2171964777237179280 (by decide +kernel)
def r14 : Suite := ⟨⟨5627,1852,74124,7143,47,1699,902,1321,1780,1250,1852,4⟩,1665,1699,1327,8,7,0,1860,555184,9487671,205940,8442035,183243,3977,⟨2550,6,938,106,24,66,11,118,26,2002700960065,691,221⟩,⟨117442,6,938,201,975,500,48,1800,200,100,3003,600⟩,6499,2080,3295,287⟩
theorem ts14 : SoundFracSemi r14 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 348 354 g7 g7 g7loss 16708249399684372488 1048663891389177576 32493758667899817672 2171964777237179280 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1727,568⟩) 348 354 48097 1044 401436) 20 197727648917942373 := ⟨r14,378,797,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨5627,1852,74124,7143,47,1699,810,1321,1780,1250,1852,4⟩,1665,1699,1326,8,7,0,1934,676796,10631589,230770,9416464,204395,4436,⟨2275,6,938,106,21,59,11,111,24,2002400960059,684,219⟩,⟨104806,6,938,192,875,500,48,1800,200,100,2949,582⟩,6384,2044,3112,272⟩
theorem ts15 : SoundFracSemi r15 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 348 354 g7 g7 g7loss 16708249399684372488 1048663891389177576 32493758667899817672 2171964777237179280 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1727,568⟩) 348 354 48097 1044 401436) 17 174704244198618322 := ⟨r15,378,889,t15,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,278⟩ ⟨1727,568⟩) 354 233756739253934767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1727,568⟩) 348 354 48097 1044 401436) := schedule (strip auxSeed1 ⟨850,278⟩ ⟨1727,568⟩) 354 233756739253934767 25575130830250337 [⟨20,14370591,197727648917942373⟩,⟨17,100000000,174704244198618322⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1727,568⟩) 348 354 48097 1044 401436) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
def r16 : Suite := ⟨⟨4750,1562,74124,7143,47,1451,745,1098,1517,1056,1562,4⟩,1417,1451,1104,7,6,0,1307,389007,6595045,143152,5964318,129462,2810,⟨2203,6,792,101,22,57,11,112,23,2002400910057,655,209⟩,⟨101470,6,792,188,879,500,48,1800,200,100,2925,574⟩,6159,1966,3335,287⟩
theorem ts16 : SoundFracSemi r16 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 348 354 g4 g4 g4loss 8200874687842731960 539900537947877016 16555779754948418760 1184546104158211056 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1727,568⟩ ⟨2497,820⟩) 348 354 48097 1044 401436) 22 184337638722347929 := ⟨r16,353,706,t16,by decide +kernel⟩
def r17 : Suite := ⟨⟨4750,1562,74124,7143,47,1451,694,1073,1517,1056,1562,4⟩,1417,1451,1079,8,7,0,1370,408079,7651239,166078,6847962,148642,3226,⟨1899,6,792,90,21,59,10,104,22,2002300810059,587,187⟩,⟨87463,6,792,172,881,500,48,1800,200,100,2829,542⟩,5302,1690,3096,267⟩
theorem ts17 : SoundFracSemi r17 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 348 354 g4 g4 g4loss 8200874687842731960 539900537947877016 16555779754948418760 1184546104158211056 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1727,568⟩ ⟨2497,820⟩) 348 354 48097 1044 401436) 20 143144673240133937 := ⟨r17,378,757,t17,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1727,568⟩ ⟨2497,820⟩) 354 233756739253934767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1727,568⟩ ⟨2497,820⟩) 348 354 48097 1044 401436) := schedule (strip auxSeed1 ⟨1727,568⟩ ⟨2497,820⟩) 354 233756739253934767 41506223358215261 [⟨22,8715808,184337638722347929⟩,⟨20,100000000,143144673240133937⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1727,568⟩ ⟨2497,820⟩) 348 354 48097 1044 401436) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r18 : Suite := ⟨⟨3980,1310,74124,7143,47,1225,611,918,1279,884,1310,4⟩,1191,1225,924,6,5,0,954,283023,4094707,88880,3808887,82676,1794,⟨2091,6,664,97,21,55,11,107,23,2002400870055,626,201⟩,⟨96299,6,664,183,859,500,48,1800,200,100,2895,564⟩,5983,1922,3547,300⟩
theorem ts18 : SoundFracSemi r18 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 348 354 g0 g0 g0loss 3979823397204116448 282496161569843808 8222833555947666432 622345506991430904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2497,820⟩ ⟨5765,1896⟩) 348 354 48097 1044 401436) 24 192585267068911157 := ⟨r18,307,614,t18,by decide +kernel⟩
def r19 : Suite := ⟨⟨3980,1310,74124,7143,47,1225,586,847,1279,884,1310,4⟩,1191,1225,855,8,7,0,975,222153,5381717,116816,4880491,105936,2299,⟨1591,6,664,75,21,59,10,104,22,2002400660059,497,157⟩,⟨73270,6,664,156,874,500,48,1800,200,100,2733,510⟩,4374,1382,3094,264⟩
theorem ts19 : SoundFracSemi r19 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 348 354 g0 g0 g0loss 3979823397204116448 282496161569843808 8222833555947666432 622345506991430904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2497,820⟩ ⟨5765,1896⟩) 348 354 48097 1044 401436) 20 117664815057192264 := ⟨r19,378,756,t19,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2497,820⟩ ⟨5765,1896⟩) 354 233756739253934767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2497,820⟩ ⟨5765,1896⟩) 348 354 48097 1044 401436) := schedule (strip auxSeed1 ⟨2497,820⟩ ⟨5765,1896⟩) 354 233756739253934767 106079518746272797 [⟨24,16117396,192585267068911157⟩,⟨20,100000000,117664815057192264⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2497,820⟩ ⟨5765,1896⟩) 348 354 48097 1044 401436) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
def r20 : Suite := ⟨⟨3980,1310,74124,7143,47,1225,657,941,1279,884,1310,4⟩,1191,1225,948,6,5,0,1040,268443,3452456,74939,3259643,70754,1535,⟨2480,6,664,97,25,64,11,117,25,2002900870064,636,203⟩,⟨114214,6,664,197,996,500,48,1800,200,100,2979,592⟩,6192,1978,3864,324⟩
theorem ts20 : SoundFracSemi r20 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 348 354 g0 g0 g0loss 3979823397204116448 282496161569843808 8222833555947666432 622345506991430904 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5765,1896⟩ (finish auxSeed1)) 348 354 48097 1044 401436) 25 230987636293403892 := ⟨r20,284,568,t20,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5765,1896⟩ (finish auxSeed1)) 348 354 48097 1044 401436) 24 192585267068911157 := ⟨r18,307,614,t18,by decide +kernel⟩
theorem leaf1_5_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5765,1896⟩ (finish auxSeed1)) 348 354 48097 1044 401436) 20 117664815057192264 := ⟨r19,378,756,t19,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5765,1896⟩ (finish auxSeed1)) 354 233756739253934767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5765,1896⟩ (finish auxSeed1)) 348 354 48097 1044 401436) := schedule (strip auxSeed1 ⟨5765,1896⟩ (finish auxSeed1)) 354 233756739253934767 108590405000348602 [⟨25,3847981,230987636293403892⟩,⟨24,19428704,192585267068911157⟩,⟨20,100000000,117664815057192264⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5765,1896⟩ (finish auxSeed1)) 348 354 48097 1044 401436) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,leaf1_5_2,trivial⟩
theorem f1 : windowSemantic d0 348 354 48097 1044 401436 233756739253934767 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,110⟩ sched1_0 (WindowCoverSemantic.more ⟨340,110⟩ ⟨850,278⟩ sched1_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1727,568⟩ sched1_2 (WindowCoverSemantic.more ⟨1727,568⟩ ⟨2497,820⟩ sched1_3 (WindowCoverSemantic.more ⟨2497,820⟩ ⟨5765,1896⟩ sched1_4 (WindowCoverSemantic.last ⟨5765,1896⟩ sched1_5)))))⟩
def g8 : Grid := ⟨6223,2048,4574,⟨5463250000,39408204110000,14548558080000,657972703822376640⟩,86083970861232⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 650131191026786088
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,6293,1677661,1689848⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 348 354 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 6223 2048 1923 74124 27050104540475718984 := approveClipFast 6223 2048 1923 74124 0 4038 4150 27050104540475718984 (by decide +kernel)
theorem e33 : Band.Earn 6223 2048 1923 6293 1276223257427464728 := approveClipFast 6223 2048 1923 6293 0 2119 4150 1276223257427464728 (by decide +kernel)
theorem e34 : Band.Earn 6223 2048 1383 74124 48406792702357114920 := approveClipFast 6223 2048 1383 74124 20 2418 4690 48406792702357114920 (by decide +kernel)
theorem e35 : Band.Earn 6223 2048 1383 6293 2552616296328292056 := approveClipFast 6223 2048 1383 6293 20 2099 4690 2552616296328292056 (by decide +kernel)
def r21 : Suite := ⟨⟨6223,2048,74124,6293,47,1831,874,1500,1923,1383,2048,4⟩,1797,1831,1504,7,6,0,2232,941032,10694912,232145,9566176,207644,4507,⟨3059,6,1038,132,23,68,12,130,28,2002501200068,847,271⟩,⟨140901,6,1038,227,947,500,48,1800,200,100,3159,652⟩,8605,2754,3221,282⟩
theorem ts21 : SoundFracSemi r21 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 348 354 g8 g8 g8loss 27050104540475718984 1276223257427464728 48406792702357114920 2552616296328292056 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 348 354 48097 1044 351522) 14 237934753695881269 := ⟨r21,331,957,t21,by decide +kernel⟩
def r22 : Suite := ⟨⟨6223,2048,74124,6293,47,1831,871,1500,1923,1383,2048,4⟩,1797,1831,1504,7,6,0,2242,945535,10729672,232899,9596163,208295,4521,⟨3049,6,1038,132,23,68,12,130,28,2002501200068,847,271⟩,⟨140445,6,1038,227,941,500,48,1800,200,100,3159,652⟩,8604,2754,3216,282⟩
theorem ts22 : SoundFracSemi r22 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 348 354 g8 g8 g8loss 27050104540475718984 1276223257427464728 48406792702357114920 2552616296328292056 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 348 354 48097 1044 351522) 13 237176712662150642 := ⟨r22,331,960,t22,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 354 264012227135096931 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 348 354 48097 1044 351522) := schedule (strip auxSeed2 empty ⟨340,112⟩) 354 264012227135096931 1781684173897408 [⟨14,6675925,237934753695881269⟩,⟨13,100000000,237176712662150642⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 348 354 48097 1044 351522) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def g9 : Grid := ⟨5883,1936,4324,⟨4615932276,31476810886116,11619840518704,496857159313584432⟩,68756986462320⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 490935385462994352
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5883 1936 1828 74124 21254286397257791784 := approveClipFast 5883 1936 1828 74124 0 3848 3914 21254286397257791784 (by decide +kernel)
theorem e37 : Band.Earn 5883 1936 1828 6293 1078429109968157832 := approveClipFast 5883 1936 1828 6293 0 2347 3914 1078429109968157832 (by decide +kernel)
theorem e38 : Band.Earn 5883 1936 1307 74124 38753007869398667688 := approveClipFast 5883 1936 1307 74124 19 2285 4435 38753007869398667688 (by decide +kernel)
theorem e39 : Band.Earn 5883 1936 1307 6293 2076766195860159120 := approveClipFast 5883 1936 1307 6293 19 2285 4435 2076766195860159120 (by decide +kernel)
def r23 : Suite := ⟨⟨5883,1936,74124,6293,47,1742,831,1411,1828,1307,1936,4⟩,1708,1742,1416,7,6,0,2341,820289,9658651,209651,8663753,188056,4081,⟨2861,6,981,124,23,64,12,124,27,2002501120064,796,255⟩,⟨131804,6,981,218,938,500,48,1800,200,100,3105,634⟩,7920,2538,3204,280⟩
theorem ts23 : SoundFracSemi r23 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 348 354 g9 g9 g9loss 21254286397257791784 1078429109968157832 38753007869398667688 2076766195860159120 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 348 354 48097 1044 351522) 15 217702498170049933 := ⟨r23,331,911,t23,by decide +kernel⟩
def r24 : Suite := ⟨⟨5883,1936,74124,6293,47,1742,829,1411,1828,1307,1936,4⟩,1708,1742,1416,7,6,0,2349,823113,9680676,210130,8682773,188469,4090,⟨2855,6,981,124,23,64,12,128,27,2002501120064,797,255⟩,⟨131504,6,981,218,933,500,48,1800,200,100,3105,634⟩,7931,2538,3200,279⟩
theorem ts24 : SoundFracSemi r24 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 348 354 g9 g9 g9loss 21254286397257791784 1078429109968157832 38753007869398667688 2076766195860159120 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 348 354 48097 1044 351522) 14 217316541632817961 := ⟨r24,331,913,t24,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 354 264012227135096931 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 348 354 48097 1044 351522) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 354 264012227135096931 9050413746641020 [⟨15,6257659,217702498170049933⟩,⟨14,100000000,217316541632817961⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 348 354 48097 1044 351522) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def g10 : Grid := ⟨5373,1768,3949,⟨3516680250,21901628221350,8084336468000,315770035407607416⟩,47839423719120⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 312006673765564512
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5373 1768 1683 74124 14426264948578901568 := approveClipFast 5373 1768 1683 74124 0 3555 3561 14426264948578901568 (by decide +kernel)
theorem e41 : Band.Earn 5373 1768 1683 6293 781534221889540968 := approveClipFast 5373 1768 1683 6293 0 2689 3561 781534221889540968 (by decide +kernel)
theorem e42 : Band.Earn 5373 1768 1194 74124 27041002551289753704 := approveClipFast 5373 1768 1194 74124 17 2088 4050 27041002551289753704 (by decide +kernel)
theorem e43 : Band.Earn 5373 1768 1194 6293 1524638004864023592 := approveClipFast 5373 1768 1194 6293 17 2088 4050 1524638004864023592 (by decide +kernel)
def r25 : Suite := ⟨⟨5373,1768,74124,6293,47,1605,830,1274,1683,1194,1768,4⟩,1571,1605,1280,7,6,0,1899,567318,7506344,162933,6790800,147402,3199,⟨2804,6,896,114,24,63,12,126,26,2002701040063,750,235⟩,⟨129181,6,896,212,996,500,48,1800,200,100,3069,622⟩,7342,2302,3319,288⟩
theorem ts25 : SoundFracSemi r25 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t25 : PreparedSemantic r25 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r25 348 354 g10 g10 g10loss 14426264948578901568 781534221889540968 27041002551289753704 1524638004864023592 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts25.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1473,486⟩) 348 354 48097 1044 351522) 18 212497668873650120 := ⟨r25,331,775,t25,by decide +kernel⟩
def r26 : Suite := ⟨⟨5373,1768,74124,6293,47,1605,765,1274,1683,1194,1768,4⟩,1571,1605,1279,7,6,0,1858,650184,8164751,177225,7360316,159764,3467,⟨2578,6,896,114,22,66,11,119,26,2002501030065,734,235⟩,⟨118763,6,896,205,921,500,48,1800,200,100,3027,608⟩,7132,2284,3183,276⟩
theorem ts26 : SoundFracSemi r26 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t26 : PreparedSemantic r26 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r26 348 354 g10 g10 g10loss 14426264948578901568 781534221889540968 27041002551289753704 1524638004864023592 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts26.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1473,486⟩) 348 354 48097 1044 351522) 16 193388929973431058 := ⟨r26,331,840,t26,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,280⟩ ⟨1473,486⟩) 354 264012227135096931 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1473,486⟩) 348 354 48097 1044 351522) := schedule (strip auxSeed2 ⟨850,280⟩ ⟨1473,486⟩) 354 264012227135096931 22778540013403921 [⟨18,10561466,212497668873650120⟩,⟨16,100000000,193388929973431058⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1473,486⟩) 348 354 48097 1044 351522) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1500 74124 8572769189814736872 := approveClipFast 4750 1562 1500 74124 0 3180 3136 8572769189814736872 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1500 6293 466904944867173624 := approveClipFast 4750 1562 1500 6293 0 3106 3136 466904944867173624 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 1056 6293 989482599534934656 := approveClipFast 4750 1562 1056 6293 15 1848 3580 989482599534934656 (by decide +kernel)
def r27 : Suite := ⟨⟨4750,1562,74124,6293,47,1433,748,1102,1500,1056,1562,4⟩,1399,1433,1108,7,6,0,1315,391525,5872888,127477,5359186,116327,2525,⟨2474,6,792,101,24,64,11,117,25,2002700910064,660,211⟩,⟨113947,6,792,197,987,500,48,1800,200,100,2979,592⟩,6278,2008,3317,285⟩
theorem ts27 : SoundFracSemi r27 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t27 : PreparedSemantic r27 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r27 348 354 g4 g4 g4loss 8572769189814736872 466904944867173624 16555779754948418760 989482599534934656 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts27.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1473,486⟩ ⟨2243,738⟩) 348 354 48097 1044 351522) 20 183493297667066250 := ⟨r27,331,685,t27,by decide +kernel⟩
def r28 : Suite := ⟨⟨4750,1562,74124,6293,47,1433,684,1102,1500,1056,1562,4⟩,1399,1433,1107,7,6,0,1323,462110,6450001,140004,5859682,127191,2760,⟨2253,6,792,101,22,59,11,110,24,2002500910059,653,209⟩,⟨103752,6,792,189,914,500,48,1800,200,100,2931,576⟩,6166,1974,3165,272⟩
theorem ts28 : SoundFracSemi r28 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t28 : PreparedSemantic r28 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r28 348 354 g4 g4 g4loss 8572769189814736872 466904944867173624 16555779754948418760 989482599534934656 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts28.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1473,486⟩ ⟨2243,738⟩) 348 354 48097 1044 351522) 18 165367867798945303 := ⟨r28,331,749,t28,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1473,486⟩ ⟨2243,738⟩) 354 264012227135096931 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1473,486⟩ ⟨2243,738⟩) 348 354 48097 1044 351522) := schedule (strip auxSeed2 ⟨1473,486⟩ ⟨2243,738⟩) 354 264012227135096931 42914121658239799 [⟨20,9550086,183493297667066250⟩,⟨18,100000000,165367867798945303⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1473,486⟩ ⟨2243,738⟩) 348 354 48097 1044 351522) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1268 74124 4123320590769288768 := approveClipFast 3980 1310 1268 74124 0 2697 2616 4123320590769288768 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1268 6293 243638539463400840 := approveClipFast 3980 1310 1268 6293 0 2697 2616 243638539463400840 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 884 6293 525894052972936104 := approveClipFast 3980 1310 884 6293 13 1545 3000 525894052972936104 (by decide +kernel)
def r29 : Suite := ⟨⟨3980,1310,74124,6293,47,1213,620,917,1268,884,1310,4⟩,1179,1213,923,6,5,0,922,273536,3749334,81383,3512110,76234,1654,⟨2283,6,664,97,23,59,11,112,24,2002600870059,634,201⟩,⟨105170,6,664,190,927,500,48,1800,200,100,2937,578⟩,6113,1938,3480,294⟩
theorem ts29 : SoundFracSemi r29 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t29 : PreparedSemantic r29 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r29 348 354 g0 g0 g0loss 4123320590769288768 243638539463400840 8222833555947666432 525894052972936104 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts29.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2243,738⟩ ⟨5538,1822⟩) 348 354 48097 1044 351522) 22 185903284242070316 := ⟨r29,296,593,t29,by decide +kernel⟩
def r30 : Suite := ⟨⟨3980,1310,74124,6293,47,1213,580,882,1268,884,1310,4⟩,1179,1213,889,7,6,0,1035,267522,4554147,98852,4192174,90995,1975,⟨1880,6,664,85,22,59,10,104,22,2002500760059,557,177⟩,⟨86585,6,664,171,882,500,48,1800,200,100,2823,540⟩,5106,1624,3157,269⟩
theorem ts30 : SoundFracSemi r30 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t30 : PreparedSemantic r30 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r30 348 354 g0 g0 g0loss 4123320590769288768 243638539463400840 8222833555947666432 525894052972936104 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts30.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2243,738⟩ ⟨5538,1822⟩) 348 354 48097 1044 351522) 20 135479832798690921 := ⟨r30,331,662,t30,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨2243,738⟩ ⟨5538,1822⟩) 354 264012227135096931 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2243,738⟩ ⟨5538,1822⟩) 348 354 48097 1044 351522) := schedule (strip auxSeed2 ⟨2243,738⟩ ⟨5538,1822⟩) 354 264012227135096931 120957402859766978 [⟨22,8715808,185903284242070316⟩,⟨20,100000000,135479832798690921⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2243,738⟩ ⟨5538,1822⟩) 348 354 48097 1044 351522) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,trivial⟩
def r31 : Suite := ⟨⟨3980,1310,74124,6293,47,1213,666,940,1268,884,1310,4⟩,1179,1213,947,5,5,0,1003,258749,3138863,68132,2988027,64858,1407,⟨2727,6,664,113,24,61,12,123,26,2002601030061,738,233⟩,⟨125625,6,664,205,1110,500,48,1800,200,100,3027,608⟩,7570,2390,3803,319⟩
theorem ts31 : SoundFracSemi r31 354 48097 1044 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t31 : PreparedSemantic r31 348 354 48097 1044 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r31 348 354 g0 g0 g0loss 4123320590769288768 243638539463400840 8222833555947666432 525894052972936104 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts31.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5538,1822⟩ (finish auxSeed2)) 348 354 48097 1044 351522) 23 259598168044208974 := ⟨r31,273,547,t31,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5538,1822⟩ (finish auxSeed2)) 348 354 48097 1044 351522) 22 185903284242070316 := ⟨r29,296,593,t29,by decide +kernel⟩
theorem leaf2_5_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5538,1822⟩ (finish auxSeed2)) 348 354 48097 1044 351522) 20 135479832798690921 := ⟨r30,331,662,t30,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5538,1822⟩ (finish auxSeed2)) 354 264012227135096931 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5538,1822⟩ (finish auxSeed2)) 348 354 48097 1044 351522) := schedule (strip auxSeed2 ⟨5538,1822⟩ (finish auxSeed2)) 354 264012227135096931 122614123766709671 [⟨23,4168982,259598168044208974⟩,⟨22,12557799,185903284242070316⟩,⟨20,100000000,135479832798690921⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5538,1822⟩ (finish auxSeed2)) 348 354 48097 1044 351522) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,leaf2_5_2,trivial⟩
theorem f2 : windowSemantic d0 348 354 48097 1044 351522 264012227135096931 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched2_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1473,486⟩ sched2_2 (WindowCoverSemantic.more ⟨1473,486⟩ ⟨2243,738⟩ sched2_3 (WindowCoverSemantic.more ⟨2243,738⟩ ⟨5538,1822⟩ sched2_4 (WindowCoverSemantic.last ⟨5538,1822⟩ sched2_5)))))⟩
def stops : List Stop := [⟨466218,47706961944954808,218098669458096903⟩,⟨401436,32048892149116944,233756739253934767⟩,⟨351522,1793404267954780,264012227135096931⟩]
theorem gate : doorsSemantic d0 348 354 48097 1044 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443535864606787312501,338618990134293751,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 348 354 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 354 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[15680],[41398,40606],[47304,46700,32552]],[(0,351522),(351522,47749),(399271,2165),(401436,45584),(447020,2165),(449185,17033),(466218,28551),(494769,2165),(496934,17033),(513967,28551),(542518,2165),(544683,17033),(561716,28551),(590267,2165),(592432,17033),(609465,28551),(638016,2165),(640181,17033),(657214,28551),(685765,2165),(687930,17033),(704963,28551),(733514,2165),(735679,17033),(752712,28551),(781263,2165),(783428,17033),(800461,28551),(829012,2165),(831177,17033),(848210,28551),(876761,2165),(878926,17033),(895959,28551),(924510,2165),(926675,17033),(943708,28551),(972259,2165),(974424,17033),(991457,28551),(1020008,2165),(1022173,17033),(1039206,28551),(1067757,2165),(1069922,17033),(1086955,28551),(1115506,2165),(1117671,17033),(1134704,28551),(1163255,2165),(1165420,17033),(1182453,28551),(1211004,2165),(1213169,17033),(1230202,28551),(1258753,2165),(1260918,17033),(1277951,28551),(1306502,2165),(1308667,17033),(1325700,28551),(1354251,2165),(1356416,17033),(1373449,28551),(1402000,2165),(1404165,17033),(1421198,28551),(1449749,2165),(1451914,17033),(1468947,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 348 354 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 348 354 48097 1044 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan348to354

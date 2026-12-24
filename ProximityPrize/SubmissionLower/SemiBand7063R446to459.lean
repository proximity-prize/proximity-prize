import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan446to459
theorem fp : FracPrice 446 48195 1338 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,98120,589034,589034⟩
def g1 : Grid := ⟨5362,1764,3941,⟨3493786409,21713883311624,8013584305062,312441878106999648⟩,47434998002832⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 308720444525787384
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5742,1640615,1664344⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 446 459 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5362 1764 1490 98120 26460085783605878160 := approveClipFast 5362 1764 1490 98120 0 2979 3743 26460085783605878160 (by decide +kernel)
theorem e1 : Band.Earn 5362 1764 1490 5742 933242474467791648 := approveClipFast 5362 1764 1490 5742 0 2145 3743 933242474467791648 (by decide +kernel)
theorem e2 : Band.Earn 5362 1764 998 98120 40358071003010940072 := approveClipFast 5362 1764 998 98120 95 1503 4235 40358071003010940072 (by decide +kernel)
theorem e3 : Band.Earn 5362 1764 998 5742 1564077947179335624 := approveClipFast 5362 1764 998 5742 95 1503 4235 1564077947179335624 (by decide +kernel)
def r0 : Suite := ⟨⟨5362,1764,98120,5742,37,1409,666,1033,1490,998,1764,4⟩,1382,1409,1040,10,9,0,2398,380473,9587400,266167,8494774,235833,6547,⟨2182,6,894,83,26,57,11,111,23,2002700810057,594,183⟩,⟨78562,6,894,162,876,312,32,855,108,54,1824,430⟩,5362,1764,2475,220⟩
theorem ts0 : SoundFracSemi r0 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 446 459 g1 g1 g1loss 26460085783605878160 933242474467791648 40358071003010940072 1564077947179335624 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨681,224⟩) 446 459 48195 1338 526014) 13 123840270095501670 := ⟨r0,376,752,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5362,1764,98120,5742,37,1409,666,1027,1490,998,1764,4⟩,1382,1409,1034,10,9,0,2346,372098,9752217,270743,8630321,239596,6651,⟨2145,6,894,83,26,56,11,110,23,2002600820056,599,185⟩,⟨77235,6,894,161,851,312,32,855,108,54,1818,428⟩,5362,1764,2454,219⟩
theorem ts1 : SoundFracSemi r1 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 446 459 g1 g1 g1loss 26460085783605878160 933242474467791648 40358071003010940072 1564077947179335624 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨681,224⟩) 446 459 48195 1338 526014) 12 121919178078538706 := ⟨r1,382,764,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨681,224⟩) 459 216604793572997215 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨681,224⟩) 446 459 48195 1338 526014) := schedule (strip auxSeed0 empty ⟨681,224⟩) 459 216604793572997215 7474107948675280 [⟨13,7154193,123840270095501670⟩,⟨12,100000000,121919178078538706⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨681,224⟩) 446 459 48195 1338 526014) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4681,1540,3440,⟨2325453192,12617152098252,4656369905880,158504755758601056⟩,27554583737760⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 156615928185259464
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4681 1540 1319 98120 14987838470678137656 := approveClipFast 4681 1540 1319 98120 0 2656 3250 14987838470678137656 (by decide +kernel)
theorem e5 : Band.Earn 4681 1540 1319 5742 540442075633470648 := approveClipFast 4681 1540 1319 5742 0 2602 3250 540442075633470648 (by decide +kernel)
theorem e6 : Band.Earn 4681 1540 871 98120 23518061902557161640 := approveClipFast 4681 1540 871 98120 83 1312 3698 23518061902557161640 (by decide +kernel)
theorem e7 : Band.Earn 4681 1540 871 5742 971609231095123464 := approveClipFast 4681 1540 871 5742 83 1312 3698 971609231095123464 (by decide +kernel)
def r2 : Suite := ⟨⟨4681,1540,98120,5742,37,1249,591,908,1319,871,1540,4⟩,1222,1249,915,9,8,0,1827,289033,6721866,186613,6047997,167905,4661,⟨2070,6,781,80,26,54,11,107,23,2002900710054,530,169⟩,⟨74556,6,781,158,844,312,32,855,108,54,1800,422⟩,4698,1540,2580,227⟩
theorem ts2 : SoundFracSemi r2 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 446 459 g2 g2 g2loss 14987838470678137656 540442075633470648 23518061902557161640 971609231095123464 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 526014) 15 116332642871481883 := ⟨r2,341,682,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4681,1540,98120,5742,37,1249,591,867,1319,871,1540,4⟩,1222,1249,875,10,9,0,1723,240411,7599506,210979,6775133,188092,5221,⟨1831,6,781,73,25,59,10,104,22,2002500720059,533,164⟩,⟨65945,6,781,148,826,312,32,855,108,54,1740,402⟩,4681,1540,2427,214⟩
theorem ts3 : SoundFracSemi r3 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 446 459 g2 g2 g2loss 14987838470678137656 540442075633470648 23518061902557161640 971609231095123464 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 526014) 12 103986850911921406 := ⟨r3,382,764,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨681,224⟩ ⟨1362,448⟩) 459 216604793572997215 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 526014) := schedule (strip auxSeed0 ⟨681,224⟩ ⟨1362,448⟩) 459 216604793572997215 29213296259724977 [⟨15,18934261,116332642871481883⟩,⟨12,100000000,103986850911921406⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 526014) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1142 98120 7795617475187760552 := approveClipFast 4000 1316 1142 98120 0 2314 2762 7795617475187760552 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1142 5742 304026454103235912 := approveClipFast 4000 1316 1142 5742 0 2314 2762 304026454103235912 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 744 98120 12583422470721597840 := approveClipFast 4000 1316 744 98120 71 1120 3160 12583422470721597840 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 744 5742 551899779233844672 := approveClipFast 4000 1316 744 5742 71 1120 3160 551899779233844672 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1316,98120,5742,37,1081,576,829,1142,744,1316,4⟩,1054,1081,836,6,6,0,1340,210798,3147221,87373,2968935,82424,2288,⟨2759,6,667,97,28,62,12,124,26,2003200870062,646,203⟩,⟨99365,6,667,182,1002,323,34,916,117,57,2005,479⟩,6302,1982,3223,276⟩
theorem ts4 : SoundFracSemi r4 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 446 459 g0 g0 g0loss 7795617475187760552 304026454103235912 12583422470721597840 551899779233844672 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1362,448⟩ (finish auxSeed0)) 446 459 48195 1338 526014) 20 205947630411129464 := ⟨r4,252,505,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,98120,5742,37,1081,512,722,1142,744,1316,4⟩,1054,1081,731,9,8,0,1233,152537,5265499,146181,4765442,132299,3672,⟨1649,6,667,69,24,59,10,104,22,2002700610059,467,147⟩,⟨59391,6,667,141,750,312,32,855,108,54,1698,388⟩,4050,1316,2491,217⟩
theorem ts5 : SoundFracSemi r5 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 446 459 g0 g0 g0loss 7795617475187760552 304026454103235912 12583422470721597840 551899779233844672 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1362,448⟩ (finish auxSeed0)) 446 459 48195 1338 526014) 14 93447036698221042 := ⟨r5,359,718,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,98120,5742,37,1081,512,710,1142,744,1316,4⟩,1054,1081,720,10,9,0,1269,141474,5455807,151465,4924723,136721,3795,⟨1592,6,667,63,25,59,10,104,22,2002700600059,461,140⟩,⟨57319,6,667,138,765,312,32,855,108,54,1680,382⟩,4000,1316,2447,214⟩
theorem ts6 : SoundFracSemi r6 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 446 459 g0 g0 g0loss 7795617475187760552 304026454103235912 12583422470721597840 551899779233844672 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1362,448⟩ (finish auxSeed0)) 446 459 48195 1338 526014) 13 90271997371848914 := ⟨r6,371,742,t6,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1362,448⟩ (finish auxSeed0)) 459 216604793572997215 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1362,448⟩ (finish auxSeed0)) 446 459 48195 1338 526014) := schedule (strip auxSeed0 ⟨1362,448⟩ (finish auxSeed0)) 459 216604793572997215 117194012344241328 [⟨20,29167175,205947630411129464⟩,⟨14,34237382,93447036698221042⟩,⟨13,100000000,90271997371848914⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1362,448⟩ (finish auxSeed0)) 446 459 48195 1338 526014) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,leaf0_2_2,trivial⟩
theorem f0 : windowSemantic d0 446 459 48195 1338 526014 216604793572997215 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨681,224⟩ sched0_0 (WindowCoverSemantic.more ⟨681,224⟩ ⟨1362,448⟩ sched0_1 (WindowCoverSemantic.last ⟨1362,448⟩ sched0_2))⟩
def g3 : Grid := ⟨5602,1844,4118,⟨3987879649,25895963135224,9561611520942,389222646748976352⟩,56579926689120⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 384581136229063968
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g3,6162,1733520,1758777⟩
theorem auxSeed1s : SafePlus auxSeed1 g3loss 446 459 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 5602 1844 1564 98120 31226325939968967072 := approveClipFast 5602 1844 1564 98120 0 3134 3903 31226325939968967072 (by decide +kernel)
theorem e13 : Band.Earn 5602 1844 1564 6162 1197921380910199488 := approveClipFast 5602 1844 1564 6162 0 2405 3903 1197921380910199488 (by decide +kernel)
theorem e14 : Band.Earn 5602 1844 1042 98120 48098277645380282376 := approveClipFast 5602 1844 1042 98120 100 1568 4425 48098277645380282376 (by decide +kernel)
theorem e15 : Band.Earn 5602 1844 1042 6162 2031394811683740408 := approveClipFast 5602 1844 1042 6162 100 1568 4425 2031394811683740408 (by decide +kernel)
def r7 : Suite := ⟨⟨5602,1844,98120,6162,37,1480,728,1184,1564,1042,1844,4⟩,1453,1480,1189,8,7,0,2534,541490,7867147,218409,7109536,197376,5479,⟨3035,6,934,106,29,67,12,130,28,2003200950067,700,221⟩,⟨109293,6,934,195,915,337,35,957,124,59,2124,512⟩,6704,2118,2958,261⟩
theorem ts7 : SoundFracSemi r7 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 446 459 g3 g3 g3loss 31226325939968967072 1197921380910199488 48098277645380282376 2031394811683740408 g3ok g3ok g3lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨801,264⟩) 446 459 48195 1338 407592) 15 203134249144839701 := ⟨r7,296,752,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨5602,1844,98120,6162,37,1480,699,1184,1564,1042,1844,4⟩,1453,1480,1189,8,7,0,2694,575852,8181824,227145,7383700,204987,5690,⟨2918,6,934,106,27,65,12,126,27,2003100950065,693,221⟩,⟨105089,6,934,192,881,324,35,940,121,58,2089,503⟩,6617,2110,2901,256⟩
theorem ts8 : SoundFracSemi r8 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 446 459 g3 g3 g3loss 31226325939968967072 1197921380910199488 48098277645380282376 2031394811683740408 g3ok g3ok g3lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨801,264⟩) 446 459 48195 1338 407592) 14 194408386892991947 := ⟨r8,296,781,t8,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨801,264⟩) 459 238017528848742818 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨801,264⟩) 446 459 48195 1338 407592) := schedule (strip auxSeed1 empty ⟨801,264⟩) 459 238017528848742818 7246417711114511 [⟨15,6257659,203134249144839701⟩,⟨14,100000000,194408386892991947⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨801,264⟩) 446 459 48195 1338 407592) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def g4 : Grid := ⟨4801,1580,3529,⟨2510232172,13969462058972,5156894726760,179971995870439248⟩,30521217194880⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 177826165781562840
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e16 : Band.Earn 4801 1580 1362 98120 16343713089062772840 := approveClipFast 4801 1580 1362 98120 0 2751 3324 16343713089062772840 (by decide +kernel)
theorem e17 : Band.Earn 4801 1580 1362 6162 645103698005328264 := approveClipFast 4801 1580 1362 6162 0 2751 3324 645103698005328264 (by decide +kernel)
theorem e18 : Band.Earn 4801 1580 893 98120 26031316218274412136 := approveClipFast 4801 1580 893 98120 85 1344 3793 26031316218274412136 (by decide +kernel)
theorem e19 : Band.Earn 4801 1580 893 6162 1177390836638328600 := approveClipFast 4801 1580 893 6162 85 1344 3793 1177390836638328600 (by decide +kernel)
def r9 : Suite := ⟨⟨4801,1580,98120,6162,37,1290,679,994,1362,893,1580,4⟩,1263,1290,1001,8,7,0,1987,314388,5508504,152928,5034962,139781,3880,⟨2727,6,801,91,30,61,12,123,26,3003400820061,612,193⟩,⟨98214,6,801,182,945,320,34,910,117,57,1999,479⟩,5702,1798,3029,264⟩
theorem ts9 : SoundFracSemi r9 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 446 459 g4 g4 g4loss 16343713089062772840 645103698005328264 26031316218274412136 1177390836638328600 g4ok g4ok g4lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨801,264⟩ ⟨1602,528⟩) 446 459 48195 1338 407592) 19 180184075441708123 := ⟨r9,296,611,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4801,1580,98120,6162,37,1290,611,994,1362,893,1580,4⟩,1263,1290,999,8,7,0,1792,382041,6149883,170734,5595299,155337,4312,⟨2443,6,801,91,27,63,11,117,25,2003000810063,600,191⟩,⟨87971,6,801,173,868,303,33,867,110,55,1902,454⟩,5542,1764,2867,251⟩
theorem ts10 : SoundFracSemi r10 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 446 459 g4 g4 g4loss 16343713089062772840 645103698005328264 26031316218274412136 1177390836638328600 g4ok g4ok g4lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨801,264⟩ ⟨1602,528⟩) 446 459 48195 1338 407592) 17 159152698448633401 := ⟨r10,296,679,t10,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨801,264⟩ ⟨1602,528⟩) 459 238017528848742818 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨801,264⟩ ⟨1602,528⟩) 446 459 48195 1338 407592) := schedule (strip auxSeed1 ⟨801,264⟩ ⟨1602,528⟩) 459 238017528848742818 22594352898521445 [⟨19,10030284,180184075441708123⟩,⟨17,100000000,159152698448633401⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨801,264⟩ ⟨1602,528⟩) 446 459 48195 1338 407592) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem e20 : Band.Earn 4000 1316 1148 98120 7701813544616333352 := approveClipFast 4000 1316 1148 98120 0 2332 2756 7701813544616333352 (by decide +kernel)
theorem e21 : Band.Earn 4000 1316 1148 6162 333567133294316472 := approveClipFast 4000 1316 1148 6162 0 2332 2756 333567133294316472 (by decide +kernel)
theorem e22 : Band.Earn 4000 1316 744 6162 606601542970068192 := approveClipFast 4000 1316 744 6162 71 1120 3160 606601542970068192 (by decide +kernel)
def r11 : Suite := ⟨⟨4000,1316,98120,6162,37,1089,586,838,1148,744,1316,4⟩,1062,1089,845,6,6,0,1349,212245,3143807,87279,2967241,82377,2286,⟨2762,6,667,98,28,62,12,124,26,2003200880062,652,205⟩,⟨99472,6,667,182,1009,324,34,917,117,57,2006,479⟩,6381,2008,3341,286⟩
theorem ts11 : SoundFracSemi r11 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 446 459 g0 g0 g0loss 7701813544616333352 333567133294316472 12583422470721597840 606601542970068192 g0ok g0ok g0lossok fp e20 e21 e10 e22 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1602,528⟩ (finish auxSeed1)) 446 459 48195 1338 407592) 22 223524509574885790 := ⟨r11,251,503,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨4000,1316,98120,6162,37,1089,516,793,1148,744,1316,4⟩,1062,1089,799,8,7,0,1219,220709,4330489,120223,3986116,110663,3072,⟨2005,6,667,76,26,53,11,106,23,2003000670053,508,161⟩,⟨72215,6,667,155,858,312,32,855,108,54,1782,416⟩,4561,1446,2846,246⟩
theorem ts12 : SoundFracSemi r12 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 446 459 g0 g0 g0loss 7701813544616333352 333567133294316472 12583422470721597840 606601542970068192 g0ok g0ok g0lossok fp e20 e21 e10 e22 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1602,528⟩ (finish auxSeed1)) 446 459 48195 1338 407592) 19 128676884979057390 := ⟨r12,296,592,t12,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1602,528⟩ (finish auxSeed1)) 459 238017528848742818 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1602,528⟩ (finish auxSeed1)) 446 459 48195 1338 407592) := schedule (strip auxSeed1 ⟨1602,528⟩ (finish auxSeed1)) 459 238017528848742818 101829194978015370 [⟨22,13108822,223524509574885790⟩,⟨19,100000000,128676884979057390⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1602,528⟩ (finish auxSeed1)) 446 459 48195 1338 407592) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 446 459 48195 1338 407592 238017528848742818 := ⟨auxSeed1,g3loss,g3ok,g3lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨801,264⟩ sched1_0 (WindowCoverSemantic.more ⟨801,264⟩ ⟨1602,528⟩ sched1_1 (WindowCoverSemantic.last ⟨1602,528⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5742,1640615,1664344⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 446 459 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r13 : Suite := ⟨⟨5362,1764,98120,5742,37,1409,666,1137,1490,998,1764,4⟩,1382,1409,1142,7,6,0,2513,537082,6730575,186855,6145281,170606,4736,⟨3107,6,894,114,27,69,12,131,28,2003001030069,746,237⟩,⟨111909,6,894,201,861,344,35,965,125,60,2168,525⟩,7377,2344,2954,260⟩
theorem ts13 : SoundFracSemi r13 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 446 459 g1 g1 g1loss 26460085783605878160 933242474467791648 40358071003010940072 1564077947179335624 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨681,224⟩) 446 459 48195 1338 374544) 13 214373376402904095 := ⟨r13,272,743,t13,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨681,224⟩) 459 256121973853233515 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨681,224⟩) 446 459 48195 1338 374544) := schedule (strip auxSeed2 empty ⟨681,224⟩) 459 256121973853233515 7474107948675280 [⟨13,100000000,214373376402904095⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨681,224⟩) 446 459 48195 1338 374544) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r14 : Suite := ⟨⟨4681,1540,98120,5742,37,1249,636,977,1319,871,1540,4⟩,1222,1249,983,7,6,0,1840,334442,4870835,135225,4494363,124773,3463,⟨2857,6,781,100,29,64,12,124,27,2003200900064,664,209⟩,⟨102888,6,781,188,915,318,35,932,119,58,2057,493⟩,6387,2012,3032,264⟩
theorem ts14 : SoundFracSemi r14 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 446 459 g2 g2 g2loss 14987838470678137656 540442075633470648 23518061902557161640 971609231095123464 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 374544) 17 193725348632028651 := ⟨r14,272,613,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨4681,1540,98120,5742,37,1249,591,977,1319,871,1540,4⟩,1222,1249,982,7,6,0,1775,378448,5244863,145609,4824281,133932,3718,⟨2653,6,781,100,26,60,12,120,26,2003000900060,657,209⟩,⟨95551,6,781,183,841,311,34,896,115,57,1991,479⟩,6290,2002,2922,255⟩
theorem ts15 : SoundFracSemi r15 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 446 459 g2 g2 g2loss 14987838470678137656 540442075633470648 23518061902557161640 971609231095123464 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 374544) 15 179052790419255447 := ⟨r15,272,658,t15,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨681,224⟩ ⟨1362,448⟩) 459 256121973853233515 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 374544) := schedule (strip auxSeed2 ⟨681,224⟩ ⟨1362,448⟩) 459 256121973853233515 20517431666638118 [⟨17,11152228,193725348632028651⟩,⟨15,100000000,179052790419255447⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 374544) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def r16 : Suite := ⟨⟨4000,1316,98120,5742,37,1081,612,847,1142,744,1316,4⟩,1054,1081,854,6,5,0,1274,200107,2677407,74330,2560362,71081,1973,⟨3243,6,667,98,33,72,12,133,29,3003700880070,658,207⟩,⟨116801,6,667,199,1014,341,36,988,128,60,2179,524⟩,6542,2058,3495,298⟩
theorem ts16 : SoundFracSemi r16 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 446 459 g0 g0 g0loss 7795617475187760552 304026454103235912 12583422470721597840 551899779233844672 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1362,448⟩ (finish auxSeed2)) 446 459 48195 1338 374544) 21 246319730533123168 := ⟨r16,234,469,t16,by decide +kernel⟩
def r17 : Suite := ⟨⟨4000,1316,98120,5742,37,1081,512,809,1142,744,1316,4⟩,1054,1081,815,7,6,0,1332,241355,3885768,107877,3610650,100239,2782,⟨2235,6,667,85,26,58,11,110,24,2003000760058,563,179⟩,⟨80479,6,667,165,844,312,32,855,108,54,1842,436⟩,5226,1662,2901,250⟩
theorem ts17 : SoundFracSemi r17 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 446 459 g0 g0 g0loss 7795617475187760552 304026454103235912 12583422470721597840 551899779233844672 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1362,448⟩ (finish auxSeed2)) 446 459 48195 1338 374544) 18 146762472221401368 := ⟨r17,272,569,t17,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1362,448⟩ (finish auxSeed2)) 459 256121973853233515 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1362,448⟩ (finish auxSeed2)) 446 459 48195 1338 374544) := schedule (strip auxSeed2 ⟨1362,448⟩ (finish auxSeed2)) 459 256121973853233515 101928413628852267 [⟨21,13710624,246319730533123168⟩,⟨18,100000000,146762472221401368⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1362,448⟩ (finish auxSeed2)) 446 459 48195 1338 374544) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem f2 : windowSemantic d0 446 459 48195 1338 374544 256121973853233515 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨681,224⟩ sched2_0 (WindowCoverSemantic.more ⟨681,224⟩ ⟨1362,448⟩ sched2_1 (WindowCoverSemantic.last ⟨1362,448⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g1,5742,1640615,1664344⟩
theorem auxSeed3s : SafePlus auxSeed3 g1loss 446 459 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r18 : Suite := ⟨⟨5362,1764,98120,5742,37,1409,666,1150,1490,998,1764,4⟩,1382,1409,1155,7,6,0,2611,558179,6373472,176941,5851595,162453,4510,⟨3281,6,894,114,29,72,12,133,29,2003201030071,748,237⟩,⟨118179,6,894,205,910,345,36,991,129,61,2218,537⟩,7442,2358,3036,266⟩
theorem ts18 : SoundFracSemi r18 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 446 459 g1 g1 g1loss 26460085783605878160 933242474467791648 40358071003010940072 1564077947179335624 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨681,224⟩) 446 459 48195 1338 356643) 13 226413476772150939 := ⟨r18,259,743,t18,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨681,224⟩) 459 265611562752392110 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨681,224⟩) 446 459 48195 1338 356643) := schedule (strip auxSeed3 empty ⟨681,224⟩) 459 265611562752392110 7474107948675280 [⟨13,100000000,226413476772150939⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨681,224⟩) 446 459 48195 1338 356643) (by decide +kernel) ⟨leaf3_0_0,trivial⟩
def r19 : Suite := ⟨⟨4681,1540,98120,5742,37,1249,636,990,1319,871,1540,4⟩,1222,1249,996,7,6,0,1934,351769,4612404,128050,4279575,118810,3298,⟨3017,6,781,100,30,67,12,130,28,3003400900067,667,211⟩,⟨108653,6,781,193,946,335,35,955,123,59,2110,507⟩,6465,2046,3116,270⟩
theorem ts19 : SoundFracSemi r19 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 446 459 g2 g2 g2loss 14987838470678137656 540442075633470648 23518061902557161640 971609231095123464 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_1_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 356643) 17 205817699374394578 := ⟨r19,259,613,t19,by decide +kernel⟩
def r20 : Suite := ⟨⟨4681,1540,98120,5742,37,1249,591,990,1319,871,1540,4⟩,1222,1249,995,7,6,0,1858,396360,4966587,137883,4593726,127532,3540,⟨2802,6,781,100,28,63,12,126,26,2003100900063,663,209⟩,⟨100905,6,781,187,887,328,34,922,118,58,2041,490⟩,6392,2016,3002,261⟩
theorem ts20 : SoundFracSemi r20 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 446 459 g2 g2 g2loss 14987838470678137656 540442075633470648 23518061902557161640 971609231095123464 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_1_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 356643) 15 189610200338781162 := ⟨r20,259,658,t20,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨681,224⟩ ⟨1362,448⟩) 459 265611562752392110 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 356643) := schedule (strip auxSeed3 ⟨681,224⟩ ⟨1362,448⟩) 459 265611562752392110 20517431666638118 [⟨17,11152228,205817699374394578⟩,⟨15,100000000,189610200338781162⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨681,224⟩ ⟨1362,448⟩) 446 459 48195 1338 356643) (by decide +kernel) ⟨leaf3_1_0,leaf3_1_1,trivial⟩
theorem leaf3_2_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1362,448⟩ (finish auxSeed3)) 446 459 48195 1338 356643) 21 246319730533123168 := ⟨r16,234,469,t16,by decide +kernel⟩
def r21 : Suite := ⟨⟨4000,1316,98120,5742,37,1081,512,822,1142,744,1316,4⟩,1054,1081,828,7,6,0,1411,255927,3679601,102153,3438095,95449,2649,⟨2360,6,667,86,27,61,11,115,25,2003100760061,568,181⟩,⟨84989,6,667,169,889,312,32,855,108,54,1866,444⟩,5314,1694,2981,256⟩
theorem ts21 : SoundFracSemi r21 459 48195 1338 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 446 459 48195 1338 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 446 459 g0 g0 g0loss 7795617475187760552 304026454103235912 12583422470721597840 551899779233844672 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_2_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1362,448⟩ (finish auxSeed3)) 446 459 48195 1338 356643) 18 156252061120559963 := ⟨r21,259,569,t21,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨1362,448⟩ (finish auxSeed3)) 459 265611562752392110 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1362,448⟩ (finish auxSeed3)) 446 459 48195 1338 356643) := schedule (strip auxSeed3 ⟨1362,448⟩ (finish auxSeed3)) 459 265611562752392110 101928413628852267 [⟨21,13710624,246319730533123168⟩,⟨18,100000000,156252061120559963⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1362,448⟩ (finish auxSeed3)) 446 459 48195 1338 356643) (by decide +kernel) ⟨leaf3_2_0,leaf3_2_1,trivial⟩
theorem f3 : windowSemantic d0 446 459 48195 1338 356643 265611562752392110 := ⟨auxSeed3,g1loss,g1ok,g1lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨681,224⟩ sched3_0 (WindowCoverSemantic.more ⟨681,224⟩ ⟨1362,448⟩ sched3_1 (WindowCoverSemantic.last ⟨1362,448⟩ sched3_2))⟩
def stops : List Stop := [⟨526014,49134309835178496,216604793572997215⟩,⟨407592,27721574559432893,238017528848742818⟩,⟨374544,9617129554942196,256121973853233515⟩,⟨356643,127540655783601,265611562752392110⟩]
theorem gate : doorsSemantic d0 446 459 48195 1338 stops := ⟨f0,f1,f2,f3,trivial⟩
def ticket : Ticket := ⟨450615738448809753121,342455609355997321,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 446 459 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 459 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[6321],[27487,27364],[39224,39164,33998],[47522,47480,44176,35969]],[(0,356643),(356643,17901),(374544,29848),(404392,3200),(407592,14701),(422293,29848),(452141,3200),(455341,14701),(470042,29848),(499890,3200),(503090,14701),(517791,8223),(526014,21625),(547639,3200),(550839,14701),(565540,8223),(573763,21625),(595388,3200),(598588,14701),(613289,8223),(621512,21625),(643137,3200),(646337,14701),(661038,8223),(669261,21625),(690886,3200),(694086,14701),(708787,8223),(717010,21625),(738635,3200),(741835,14701),(756536,8223),(764759,21625),(786384,3200),(789584,14701),(804285,8223),(812508,21625),(834133,3200),(837333,14701),(852034,8223),(860257,21625),(881882,3200),(885082,14701),(899783,8223),(908006,21625),(929631,3200),(932831,14701),(947532,8223),(955755,21625),(977380,3200),(980580,14701),(995281,8223),(1003504,21625),(1025129,3200),(1028329,14701),(1043030,8223),(1051253,21625),(1072878,3200),(1076078,14701),(1090779,8223),(1099002,21625),(1120627,3200),(1123827,14701),(1138528,8223),(1146751,21625),(1168376,3200),(1171576,14701),(1186277,8223),(1194500,21625),(1216125,3200),(1219325,14701),(1234026,8223),(1242249,21625),(1263874,3200),(1267074,14701),(1281775,8223),(1289998,21625),(1311623,3200),(1314823,14701),(1329524,8223),(1337747,21625),(1359372,3200),(1362572,14701),(1377273,8223),(1385496,21625),(1407121,3200),(1410321,14701),(1425022,8223),(1433245,21625),(1454870,3200),(1458070,14701),(1472771,8223),(1480994,21625),(1502619,3200),(1505819,14701),(1520520,8223),(1528743,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 446 459 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 446 459 48195 1338 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan446to459

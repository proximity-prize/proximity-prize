import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan417to423
theorem fp : FracPrice 417 48166 1251 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,88821,585780,585780⟩
def g1 : Grid := ⟨6097,2006,4481,⟨5135841520,36295125583960,13396255460700,593777539562851488⟩,79274388030732⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 586704769286333808
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6660,1827091,1839717⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 417 423 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6097 2006 1762 88821 36432307299158150904 := approveClipFast 6097 2006 1762 88821 0 3591 4189 36432307299158150904 (by decide +kernel)
theorem e1 : Band.Earn 6097 2006 1762 6660 1668103337817458136 := approveClipFast 6097 2006 1762 6660 0 2570 4189 1668103337817458136 (by decide +kernel)
theorem e2 : Band.Earn 6097 2006 1241 88821 57436039744753411152 := approveClipFast 6097 2006 1241 88821 65 2028 4710 57436039744753411152 (by decide +kernel)
theorem e3 : Band.Earn 6097 2006 1241 6660 2828149923257510544 := approveClipFast 6097 2006 1241 6660 65 2028 4710 2828149923257510544 (by decide +kernel)
def r0 : Suite := ⟨⟨6097,2006,88821,6660,39,1670,791,1299,1762,1241,2006,4⟩,1642,1670,1304,9,8,0,2707,661633,12447389,323292,10653074,276688,7186,⟨2471,6,1017,104,24,64,11,117,25,2002600940064,678,215⟩,⟨95109,6,1017,183,831,500,48,1800,200,100,2895,564⟩,6097,2006,2750,245⟩
theorem ts0 : SoundFracSemi r0 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 417 423 g1 g1 g1loss 36432307299158150904 1668103337817458136 57436039744753411152 2828149923257510544 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 417 423 48166 1251 470799) 15 167810340599259744 := ⟨r0,371,879,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 423 216331283067611686 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 417 423 48166 1251 470799) := schedule (strip auxSeed0 empty ⟨340,112⟩) 423 216331283067611686 1439578378670323 [⟨15,100000000,167810340599259744⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 417 423 48166 1251 470799) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨5757,1894,4231,⟨4323664944,28851238454424,10648032843572,445700568387970272⟩,63013890260412⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 440391706475789016
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 5757 1894 1674 88821 28583015394878999856 := approveClipFast 5757 1894 1674 88821 0 3422 3945 28583015394878999856 (by decide +kernel)
theorem e5 : Band.Earn 5757 1894 1674 6660 1335985212238194672 := approveClipFast 5757 1894 1674 6660 0 2798 3945 1335985212238194672 (by decide +kernel)
theorem e6 : Band.Earn 5757 1894 1172 88821 45718745172472269864 := approveClipFast 5757 1894 1172 88821 62 1916 4447 45718745172472269864 (by decide +kernel)
theorem e7 : Band.Earn 5757 1894 1172 6660 2318363177954072616 := approveClipFast 5757 1894 1172 6660 62 1916 4447 2318363177954072616 (by decide +kernel)
def r1 : Suite := ⟨⟨5757,1894,88821,6660,39,1587,783,1216,1674,1172,1894,4⟩,1559,1587,1222,9,8,0,2532,528125,10776647,279898,9259826,240502,6246,⟨2402,6,960,98,24,62,11,116,25,2002700890062,647,205⟩,⟨92470,6,960,179,849,500,48,1800,200,100,2871,556⟩,5757,1894,2791,248⟩
theorem ts1 : SoundFracSemi r1 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 417 423 g2 g2 g2loss 28583015394878999856 1335985212238194672 45718745172472269864 2318363177954072616 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 417 423 48166 1251 470799) 17 162807936928078347 := ⟨r1,371,804,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨5757,1894,88821,6660,39,1587,752,1216,1674,1172,1894,4⟩,1559,1587,1221,9,8,0,2317,565848,11207155,291079,9616857,249775,6487,⟨2310,6,960,98,23,60,11,113,24,2002600890060,644,205⟩,⟨88918,6,960,176,822,500,48,1800,200,100,2853,550⟩,5757,1894,2737,243⟩
theorem ts2 : SoundFracSemi r2 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 417 423 g2 g2 g2loss 28583015394878999856 1335985212238194672 45718745172472269864 2318363177954072616 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 417 423 48166 1251 470799) 16 156700370008258880 := ⟨r2,371,835,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 423 216331283067611686 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 417 423 48166 1251 470799) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 423 216331283067611686 6231269381066463 [⟨17,5560970,162807936928078347⟩,⟨16,100000000,156700370008258880⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,280⟩) 417 423 48166 1251 470799) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5247,1726,3856,⟨3273384960,19907506183680,7346308212000,280317951986298624⟩,43477688441040⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 276979323964436352
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5247 1726 1538 88821 19382604280281083376 := approveClipFast 5247 1726 1538 88821 0 3156 3583 19382604280281083376 (by decide +kernel)
theorem e9 : Band.Earn 5247 1726 1538 6660 903794856294860928 := approveClipFast 5247 1726 1538 6660 0 3140 3583 903794856294860928 (by decide +kernel)
theorem e10 : Band.Earn 5247 1726 1068 88821 31626770209789271688 := approveClipFast 5247 1726 1068 88821 56 1746 4053 31626770209789271688 (by decide +kernel)
theorem e11 : Band.Earn 5247 1726 1068 6660 1673444459638799208 := approveClipFast 5247 1726 1068 6660 56 1746 4053 1673444459638799208 (by decide +kernel)
def r3 : Suite := ⟨⟨5247,1726,88821,6660,39,1460,732,1096,1538,1068,1726,4⟩,1432,1460,1102,9,8,0,1925,400364,8747067,227184,7568015,196561,5105,⟨2240,6,875,89,25,58,11,110,24,2002700820058,599,186⟩,⟨86232,6,875,171,868,500,48,1800,200,100,2823,540⟩,5247,1726,2823,249⟩
theorem ts3 : SoundFracSemi r3 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 417 423 g3 g3 g3loss 19382604280281083376 903794856294860928 31626770209789271688 1673444459638799208 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1347,444⟩) 417 423 48166 1251 470799) 19 151231985815022004 := ⟨r3,364,728,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5247,1726,88821,6660,39,1460,692,1089,1538,1068,1726,4⟩,1432,1460,1095,9,8,0,2083,433776,9439538,245170,8137371,211349,5489,⟨2076,6,875,89,23,54,11,107,23,2002500820054,596,185⟩,⟨79906,6,875,166,797,500,48,1800,200,100,2793,530⟩,5247,1726,2718,240⟩
theorem ts4 : SoundFracSemi r4 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 417 423 g3 g3 g3loss 19382604280281083376 903794856294860928 31626770209789271688 1673444459638799208 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1347,444⟩) 417 423 48166 1251 470799) 17 140568295801155931 := ⟨r4,371,768,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,280⟩ ⟨1347,444⟩) 423 216331283067611686 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1347,444⟩) 417 423 48166 1251 470799) := schedule (strip auxSeed0 ⟨850,280⟩ ⟨1347,444⟩) 423 216331283067611686 15319979499710130 [⟨19,10030284,151231985815022004⟩,⟨17,100000000,140568295801155931⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,280⟩ ⟨1347,444⟩) 417 423 48166 1251 470799) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1401 88821 12837620978850273120 := approveClipFast 4750 1562 1401 88821 0 2883 3235 12837620978850273120 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1401 6660 631958789677604976 := approveClipFast 4750 1562 1401 6660 0 2883 3235 631958789677604976 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 967 88821 21279265634694052512 := approveClipFast 4750 1562 967 88821 51 1581 3669 21279265634694052512 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 967 6660 1171316460584592360 := approveClipFast 4750 1562 967 6660 51 1581 3669 1171316460584592360 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,88821,6660,39,1332,642,987,1401,967,1562,4⟩,1304,1332,993,8,8,0,1645,341813,7106856,184584,6202535,161096,4184,⟨2044,6,792,90,23,54,11,106,23,2002600800054,586,187⟩,⟨78694,6,792,162,885,500,48,1800,200,100,2769,522⟩,5161,1648,2835,248⟩
theorem ts5 : SoundFracSemi r5 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 417 423 g4 g4 g4loss 12837620978850273120 631958789677604976 21279265634694052512 1171316460584592360 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1347,444⟩ ⟨2117,696⟩) 417 423 48166 1251 470799) 20 143942151903065158 := ⟨r5,345,690,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,88821,6660,39,1332,632,961,1401,967,1562,4⟩,1304,1332,968,9,8,0,1755,317428,7805904,202740,6766633,175747,4564,⟨1861,6,792,81,23,59,10,104,22,2002500750059,551,170⟩,⟨71647,6,792,156,785,500,48,1800,200,100,2733,510⟩,4750,1562,2705,238⟩
theorem ts6 : SoundFracSemi r6 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 417 423 g4 g4 g4loss 12837620978850273120 631958789677604976 21279265634694052512 1171316460584592360 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1347,444⟩ ⟨2117,696⟩) 417 423 48166 1251 470799) 18 125842280410401202 := ⟨r6,371,742,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1347,444⟩ ⟨2117,696⟩) 423 216331283067611686 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1347,444⟩ ⟨2117,696⟩) 417 423 48166 1251 470799) := schedule (strip auxSeed0 ⟨1347,444⟩ ⟨2117,696⟩) 423 216331283067611686 37665136217614804 [⟨20,9550086,143942151903065158⟩,⟨18,100000000,125842280410401202⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1347,444⟩ ⟨2117,696⟩) 417 423 48166 1251 470799) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1186 88821 6203817109443177432 := approveClipFast 3980 1310 1186 88821 0 2451 2698 6203817109443177432 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1186 6660 331328720513767608 := approveClipFast 3980 1310 1186 6660 0 2451 2698 331328720513767608 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 810 88821 10551986759101652496 := approveClipFast 3980 1310 810 88821 43 1323 3074 10551986759101652496 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 810 6660 615643839192456432 := approveClipFast 3980 1310 810 6660 43 1323 3074 615643839192456432 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,88821,6660,39,1128,554,841,1186,810,1310,4⟩,1100,1128,847,7,6,0,1171,242471,4039892,104926,3634975,94410,2452,⟨2119,6,664,85,25,55,11,108,23,2002800760055,561,179⟩,⟨81573,6,664,166,854,500,48,1800,200,100,2793,530⟩,5039,1608,3152,271⟩
theorem ts7 : SoundFracSemi r7 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 417 423 g0 g0 g0loss 6203817109443177432 331328720513767608 10551986759101652496 615643839192456432 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2117,696⟩ ⟨5426,1786⟩) 417 423 48166 1251 470799) 23 163247453071496300 := ⟨r7,287,574,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,88821,6660,39,1128,536,757,1186,810,1310,4⟩,1100,1128,766,9,8,0,1188,168259,5526484,143537,4846206,125868,3269,⟨1549,6,664,68,23,59,10,104,22,2002500620059,473,144⟩,⟨59630,6,664,141,766,500,48,1800,200,100,2643,480⟩,3980,1310,2695,234⟩
theorem ts8 : SoundFracSemi r8 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 417 423 g0 g0 g0loss 6203817109443177432 331328720513767608 10551986759101652496 615643839192456432 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2117,696⟩ ⟨5426,1786⟩) 417 423 48166 1251 470799) 18 104728709290702390 := ⟨r8,371,742,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2117,696⟩ ⟨5426,1786⟩) 423 216331283067611686 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2117,696⟩ ⟨5426,1786⟩) 417 423 48166 1251 470799) := schedule (strip auxSeed0 ⟨2117,696⟩ ⟨5426,1786⟩) 423 216331283067611686 100183326962395226 [⟨23,21081349,163247453071496300⟩,⟨18,100000000,104728709290702390⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2117,696⟩ ⟨5426,1786⟩) 417 423 48166 1251 470799) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
def r9 : Suite := ⟨⟨3980,1310,88821,6660,39,1128,592,860,1186,810,1310,4⟩,1100,1128,866,6,6,0,1120,231585,3482997,90462,3169625,82323,2138,⟨2458,6,664,97,25,64,11,117,25,2002800870064,636,203⟩,⟨94615,6,664,178,954,500,48,1800,200,100,2865,554⟩,5970,1906,3395,290⟩
theorem ts9 : SoundFracSemi r9 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 417 423 g0 g0 g0loss 6203817109443177432 331328720513767608 10551986759101652496 615643839192456432 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5426,1786⟩ (finish auxSeed0)) 417 423 48166 1251 470799) 24 213818934174458024 := ⟨r9,268,536,t9,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5426,1786⟩ (finish auxSeed0)) 417 423 48166 1251 470799) 23 163247453071496300 := ⟨r7,287,574,t7,by decide +kernel⟩
def r10 : Suite := ⟨⟨3980,1310,88821,6660,39,1128,536,764,1186,810,1310,4⟩,1100,1128,772,9,8,0,1106,175167,5413700,140608,4754769,123494,3207,⟨1581,6,664,68,23,59,10,104,22,2002600620059,473,144⟩,⟨60872,6,664,142,808,500,48,1800,200,100,2649,482⟩,3980,1310,2723,237⟩
theorem ts10 : SoundFracSemi r10 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 417 423 g0 g0 g0loss 6203817109443177432 331328720513767608 10551986759101652496 615643839192456432 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_5_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5426,1786⟩ (finish auxSeed0)) 417 423 48166 1251 470799) 19 106654661017750285 := ⟨r10,364,728,t10,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5426,1786⟩ (finish auxSeed0)) 423 216331283067611686 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5426,1786⟩ (finish auxSeed0)) 417 423 48166 1251 470799) := schedule (strip auxSeed0 ⟨5426,1786⟩ (finish auxSeed0)) 423 216331283067611686 102082465438693319 [⟨24,4002052,213818934174458024⟩,⟨23,20221098,163247453071496300⟩,⟨19,100000000,106654661017750285⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5426,1786⟩ (finish auxSeed0)) 417 423 48166 1251 470799) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,leaf0_5_2,trivial⟩
theorem f0 : windowSemantic d0 417 423 48166 1251 470799 216331283067611686 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched0_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1347,444⟩ sched0_2 (WindowCoverSemantic.more ⟨1347,444⟩ ⟨2117,696⟩ sched0_3 (WindowCoverSemantic.more ⟨2117,696⟩ ⟨5426,1786⟩ sched0_4 (WindowCoverSemantic.last ⟨5426,1786⟩ sched0_5)))))⟩
def g5 : Grid := ⟨5740,1888,4219,⟨4283840925,28500277283100,10516598200080,439006480955092512⟩,62268938971848⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 433779643547884992
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,5810,1671272,1682518⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 417 423 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 5740 1888 1638 88821 29527979795135952048 := approveClipFast 5740 1888 1638 88821 0 3319 3964 29527979795135952048 (by decide +kernel)
theorem e21 : Band.Earn 5740 1888 1638 5810 1110306898327888944 := approveClipFast 5740 1888 1638 5810 0 1959 3964 1110306898327888944 (by decide +kernel)
theorem e22 : Band.Earn 5740 1888 1169 88821 45157918845199945248 := approveClipFast 5740 1888 1169 88821 61 1912 4433 45157918845199945248 (by decide +kernel)
theorem e23 : Band.Earn 5740 1888 1169 5810 1850945301026259768 := approveClipFast 5740 1888 1169 5810 61 1898 4433 1850945301026259768 (by decide +kernel)
def r11 : Suite := ⟨⟨5740,1888,88821,5810,39,1552,734,1274,1638,1169,1888,4⟩,1524,1552,1278,7,6,0,2344,689706,7816919,203026,6903786,179309,4657,⟨3281,6,957,122,27,72,12,133,29,2003001100071,790,253⟩,⟨126306,6,957,214,909,500,48,1800,200,100,3081,626⟩,7720,2474,3052,269⟩
theorem ts11 : SoundFracSemi r11 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 417 423 g5 g5 g5loss 29527979795135952048 1110306898327888944 45157918845199945248 1850945301026259768 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 417 423 48166 1251 352782) 13 233321204134466585 := ⟨r11,278,818,t11,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 423 258828090367327228 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 417 423 48166 1251 352782) := schedule (strip auxSeed1 empty ⟨340,112⟩) 423 258828090367327228 2021884719020768 [⟨13,100000000,233321204134466585⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 417 423 48166 1251 352782) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5400,1776,3969,⟨3566718673,22323425933704,8236600084552,323513581507260480⟩,48772868282232⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 319662694657571400
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5400 1776 1552 88821 22792887986313149064 := approveClipFast 5400 1776 1552 88821 0 3155 3718 22792887986313149064 (by decide +kernel)
theorem e25 : Band.Earn 5400 1776 1552 5810 899058053404050192 := approveClipFast 5400 1776 1552 5810 0 2187 3718 899058053404050192 (by decide +kernel)
theorem e26 : Band.Earn 5400 1776 1099 88821 35441840280722949936 := approveClipFast 5400 1776 1099 88821 58 1796 4171 35441840280722949936 (by decide +kernel)
theorem e27 : Band.Earn 5400 1776 1099 5810 1504498087499237136 := approveClipFast 5400 1776 1099 5810 58 1796 4171 1504498087499237136 (by decide +kernel)
def r12 : Suite := ⟨⟨5400,1776,88821,5810,39,1471,715,1193,1552,1099,1776,4⟩,1443,1471,1198,7,6,0,2341,571868,6820583,177148,6047515,157070,4079,⟨3130,6,900,115,27,69,12,131,28,2003001040069,752,239⟩,⟨120507,6,900,206,937,500,48,1800,200,100,3033,610⟩,7241,2302,3073,270⟩
theorem ts12 : SoundFracSemi r12 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 417 423 g6 g6 g6loss 22792887986313149064 899058053404050192 35441840280722949936 1504498087499237136 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 417 423 48166 1251 352782) 15 220694343670209417 := ⟨r12,278,756,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨5400,1776,88821,5810,39,1471,696,1193,1552,1099,1776,4⟩,1443,1471,1197,7,6,0,2022,594552,6998592,181772,6199502,161017,4182,⟨3051,6,900,115,26,68,12,130,28,2002901040068,751,239⟩,⟨117441,6,900,204,913,500,48,1800,200,100,3021,606⟩,7222,2300,3034,266⟩
theorem ts13 : SoundFracSemi r13 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 417 423 g6 g6 g6loss 22792887986313149064 899058053404050192 35441840280722949936 1504498087499237136 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 417 423 48166 1251 352782) 14 214974683042541933 := ⟨r13,278,775,t13,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 423 258828090367327228 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 417 423 48166 1251 352782) := schedule (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 423 258828090367327228 8340546745025762 [⟨15,6257659,220694343670209417⟩,⟨14,100000000,214974683042541933⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ ⟨850,280⟩) 417 423 48166 1251 352782) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def g7 : Grid := ⟨4890,1608,3594,⟨2648478175,15010445436350,5537476893620,197010592137024288⟩,32794601075460⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 194665910488157424
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 4890 1608 1419 88821 15018606781861142592 := approveClipFast 4890 1608 1419 88821 0 2898 3354 15018606781861142592 (by decide +kernel)
theorem e29 : Band.Earn 4890 1608 1419 5810 611605856286379800 := approveClipFast 4890 1608 1419 5810 0 2529 3354 611605856286379800 (by decide +kernel)
theorem e30 : Band.Earn 4890 1608 996 88821 23875546490195436936 := approveClipFast 4890 1608 996 88821 52 1629 3777 23875546490195436936 (by decide +kernel)
theorem e31 : Band.Earn 4890 1608 996 5810 1066184522190573408 := approveClipFast 4890 1608 996 5810 52 1629 3777 1066184522190573408 (by decide +kernel)
def r14 : Suite := ⟨⟨4890,1608,88821,5810,39,1346,666,1068,1419,996,1608,4⟩,1318,1346,1073,7,6,0,1767,430763,5579396,144911,4977335,129274,3357,⟨2841,6,815,104,27,63,12,127,27,2003100930063,682,217⟩,⟨109361,6,815,195,917,500,48,1800,200,100,2967,588⟩,6402,2038,3077,268⟩
theorem ts14 : SoundFracSemi r14 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 417 423 g7 g7 g7loss 15018606781861142592 611605856286379800 23875546490195436936 1066184522190573408 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨990,326⟩) 417 423 48166 1251 352782) 17 195984283271021840 := ⟨r14,278,680,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨4890,1608,88821,5810,39,1346,638,1068,1419,996,1608,4⟩,1318,1346,1073,7,6,0,1889,460692,5819001,151135,5182283,134597,3495,⟨2724,6,815,104,26,61,12,122,26,2002900940061,683,217⟩,⟨104857,6,815,191,896,500,48,1800,200,100,2943,580⟩,6402,2034,3013,263⟩
theorem ts15 : SoundFracSemi r15 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 417 423 g7 g7 g7loss 15018606781861142592 611605856286379800 23875546490195436936 1066184522190573408 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨990,326⟩) 417 423 48166 1251 352782) 16 187988033219979778 := ⟨r15,278,708,t15,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,280⟩ ⟨990,326⟩) 423 258828090367327228 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨990,326⟩) 417 423 48166 1251 352782) := schedule (strip auxSeed1 ⟨850,280⟩ ⟨990,326⟩) 423 258828090367327228 8628991606954053 [⟨17,5560970,195984283271021840⟩,⟨16,100000000,187988033219979778⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,280⟩ ⟨990,326⟩) 417 423 48166 1251 352782) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem e32 : Band.Earn 4750 1562 1382 88821 13297616882476314192 := approveClipFast 4750 1562 1382 88821 0 2826 3254 13297616882476314192 (by decide +kernel)
theorem e33 : Band.Earn 4750 1562 1382 5810 541362280189992192 := approveClipFast 4750 1562 1382 5810 0 2623 3254 541362280189992192 (by decide +kernel)
theorem e34 : Band.Earn 4750 1562 967 5810 963288846534215160 := approveClipFast 4750 1562 967 5810 51 1581 3669 963288846534215160 (by decide +kernel)
def r16 : Suite := ⟨⟨4750,1562,88821,5810,39,1311,707,1033,1382,967,1562,4⟩,1283,1311,1039,7,6,0,1628,338084,4798149,124620,4306087,111840,2904,⟨3028,6,792,101,30,67,12,130,28,3003400910067,673,213⟩,⟨116560,6,792,199,1007,500,48,1800,200,100,2991,596⟩,6326,2002,3223,280⟩
theorem ts16 : SoundFracSemi r16 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 417 423 g4 g4 g4loss 13297616882476314192 541362280189992192 21279265634694052512 963288846534215160 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨990,326⟩ ⟨1760,578⟩) 417 423 48166 1251 352782) 19 210216558683206829 := ⟨r16,278,604,t16,by decide +kernel⟩
def r17 : Suite := ⟨⟨4750,1562,88821,5810,39,1311,669,1033,1382,967,1562,4⟩,1283,1311,1039,7,6,0,1815,377372,5114691,132842,4576998,118876,3087,⟨2840,6,792,101,28,63,12,127,27,2003100910063,670,211⟩,⟨109346,6,792,193,966,500,48,1800,200,100,2955,584⟩,6267,1974,3122,271⟩
theorem ts17 : SoundFracSemi r17 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 417 423 g4 g4 g4loss 13297616882476314192 541362280189992192 21279265634694052512 963288846534215160 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨990,326⟩ ⟨1760,578⟩) 417 423 48166 1251 352782) 18 195780793532335988 := ⟨r17,278,642,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨4750,1562,88821,5810,39,1311,621,1033,1382,967,1562,4⟩,1283,1311,1038,7,6,0,1751,426999,5514534,143227,4919202,127764,3318,⟨2635,6,792,101,26,59,12,120,26,2002900910059,663,211⟩,⟨101417,6,792,188,878,500,48,1800,200,100,2925,574⟩,6171,1964,3006,262⟩
theorem ts18 : SoundFracSemi r18 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 417 423 g4 g4 g4loss 13297616882476314192 541362280189992192 21279265634694052512 963288846534215160 g4ok g4ok g4lossok fp e32 e33 e14 e34 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨990,326⟩ ⟨1760,578⟩) 417 423 48166 1251 352782) 16 180713566300637024 := ⟨r18,278,690,t18,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨990,326⟩ ⟨1760,578⟩) 423 258828090367327228 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨990,326⟩ ⟨1760,578⟩) 417 423 48166 1251 352782) := schedule (strip auxSeed1 ⟨990,326⟩ ⟨1760,578⟩) 423 258828090367327228 28305004684895562 [⟨19,5003968,210216558683206829⟩,⟨18,15097617,195780793532335988⟩,⟨16,100000000,180713566300637024⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨990,326⟩ ⟨1760,578⟩) 417 423 48166 1251 352782) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,leaf1_3_2,trivial⟩
theorem e35 : Band.Earn 3980 1310 1173 88821 6392148214179139272 := approveClipFast 3980 1310 1173 88821 0 2412 2711 6392148214179139272 (by decide +kernel)
theorem e36 : Band.Earn 3980 1310 1173 5810 279424453770127656 := approveClipFast 3980 1310 1173 5810 0 2412 2711 279424453770127656 (by decide +kernel)
theorem e37 : Band.Earn 3980 1310 810 5810 512846995411066032 := approveClipFast 3980 1310 810 5810 43 1323 3074 512846995411066032 (by decide +kernel)
def r19 : Suite := ⟨⟨3980,1310,88821,5810,39,1114,626,870,1173,810,1310,4⟩,1086,1114,877,6,5,0,1187,213373,2802387,72785,2594747,67392,1750,⟨3055,6,664,97,32,68,12,130,28,3003600870068,649,205⟩,⟨117594,6,664,199,1042,500,48,1800,200,100,2991,596⟩,6225,1968,3535,301⟩
theorem ts19 : SoundFracSemi r19 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 417 423 g0 g0 g0loss 6392148214179139272 279424453770127656 10551986759101652496 512846995411066032 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1760,578⟩ ⟨5109,1680⟩) 417 423 48166 1251 352782) 22 234532690555216723 := ⟨r19,244,488,t19,by decide +kernel⟩
def r20 : Suite := ⟨⟨3980,1310,88821,5810,39,1114,529,836,1173,810,1310,4⟩,1086,1114,842,7,6,0,1244,257770,3927443,102006,3543926,92045,2390,⟨2180,6,664,85,26,57,11,111,23,2002900760057,564,179⟩,⟨83908,6,664,168,880,500,48,1800,200,100,2805,534⟩,5084,1614,2986,257⟩
theorem ts20 : SoundFracSemi r20 423 48166 1251 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 417 423 48166 1251 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 417 423 g0 g0 g0loss 6392148214179139272 279424453770127656 10551986759101652496 512846995411066032 g0ok g0ok g0lossok fp e35 e36 e18 e37 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1760,578⟩ ⟨5109,1680⟩) 417 423 48166 1251 352782) 19 146500777572174732 := ⟨r20,278,585,t20,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨1760,578⟩ ⟨5109,1680⟩) 423 258828090367327228 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1760,578⟩ ⟨5109,1680⟩) 417 423 48166 1251 352782) := schedule (strip auxSeed1 ⟨1760,578⟩ ⟨5109,1680⟩) 423 258828090367327228 94948007621394775 [⟨22,13108822,234532690555216723⟩,⟨19,100000000,146500777572174732⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1760,578⟩ ⟨5109,1680⟩) 417 423 48166 1251 352782) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5109,1680⟩ (finish auxSeed1)) 417 423 48166 1251 352782) 22 234532690555216723 := ⟨r19,244,488,t19,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5109,1680⟩ (finish auxSeed1)) 417 423 48166 1251 352782) 19 146500777572174732 := ⟨r20,278,585,t20,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5109,1680⟩ (finish auxSeed1)) 423 258828090367327228 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5109,1680⟩ (finish auxSeed1)) 417 423 48166 1251 352782) := schedule (strip auxSeed1 ⟨5109,1680⟩ (finish auxSeed1)) 423 258828090367327228 109332687766991360 [⟨22,13108822,234532690555216723⟩,⟨19,100000000,146500777572174732⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5109,1680⟩ (finish auxSeed1)) 417 423 48166 1251 352782) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 417 423 48166 1251 352782 258828090367327228 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched1_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨990,326⟩ sched1_2 (WindowCoverSemantic.more ⟨990,326⟩ ⟨1760,578⟩ sched1_3 (WindowCoverSemantic.more ⟨1760,578⟩ ⟨5109,1680⟩ sched1_4 (WindowCoverSemantic.last ⟨5109,1680⟩ sched1_5)))))⟩
def stops : List Stop := [⟨470799,49474348335440025,216331283067611686⟩,⟨352782,6977541035724483,258828090367327228⟩]
theorem gate : doorsSemantic d0 417 423 48166 1251 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨444001686041938762501,338974579016088751,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 417 423 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 423 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24796],[47867,45489]],[(0,352782),(352782,47749),(400531,47749),(448280,22519),(470799,25230),(496029,22519),(518548,25230),(543778,22519),(566297,25230),(591527,22519),(614046,25230),(639276,22519),(661795,25230),(687025,22519),(709544,25230),(734774,22519),(757293,25230),(782523,22519),(805042,25230),(830272,22519),(852791,25230),(878021,22519),(900540,25230),(925770,22519),(948289,25230),(973519,22519),(996038,25230),(1021268,22519),(1043787,25230),(1069017,22519),(1091536,25230),(1116766,22519),(1139285,25230),(1164515,22519),(1187034,25230),(1212264,22519),(1234783,25230),(1260013,22519),(1282532,25230),(1307762,22519),(1330281,25230),(1355511,22519),(1378030,25230),(1403260,22519),(1425779,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 417 423 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 417 423 48166 1251 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan417to423

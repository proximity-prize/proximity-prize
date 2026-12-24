import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan368to368
theorem fp : FracPrice 368 48117 1104 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1310,2925,⟨1431297536,6603199305600,2437793776800,70530502451161728⟩,14421141912660⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69688895484338232
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,78384,585917,585917⟩
def g1 : Grid := ⟨6440,2118,4733,⟨6047215200,45137654145400,16654496609240,780047257884417696⟩,98594775797832⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 770765492913641256
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,7003,1822055,1822055⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 368 368 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 6440 2118 1976 78384 33538303297877516208 := approveClipFast 6440 2118 1976 78384 0 4138 4309 33538303297877516208 (by decide +kernel)
theorem e1 : Band.Earn 6440 2118 1976 7003 1826583512904902160 := approveClipFast 6440 2118 1976 7003 0 2682 4309 1826583512904902160 (by decide +kernel)
theorem e2 : Band.Earn 6440 2118 1396 78384 59859374492026723536 := approveClipFast 6440 2118 1396 78384 35 2398 4889 59859374492026723536 (by decide +kernel)
theorem e3 : Band.Earn 6440 2118 1396 7003 3447195320471255856 := approveClipFast 6440 2118 1396 7003 35 2398 4889 3447195320471255856 (by decide +kernel)
def r0 : Suite := ⟨⟨6440,2118,78384,7003,44,1880,894,1463,1976,1396,2118,4⟩,1848,1880,1468,9,8,0,2661,834396,15575673,357369,13430218,308143,7070,⟨2325,6,1074,109,21,60,11,114,24,2002300990060,705,225⟩,⟨101319,6,1074,190,839,500,48,1800,200,100,2937,578⟩,6464,2118,2833,252⟩
theorem ts0 : SoundFracSemi r0 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 368 368 g1 g1 g1loss 33538303297877516208 1826583512904902160 59859374492026723536 3447195320471255856 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 368 368 48117 1104 460368) 15 165136383137157603 := ⟨r0,417,986,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 368 222459461708210631 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 368 368 48117 1104 460368) := schedule (strip auxSeed0 empty ⟨340,112⟩) 368 222459461708210631 1520043432534953 [⟨15,100000000,165136383137157603⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 368 368 48117 1104 460368) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨6100,2006,4483,⟨5138865568,36332012921464,13404342774072,594756689811040224⟩,79358605281060⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 587679855161601744
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 6100 2006 1880 78384 26664807565099362240 := approveClipFast 6100 2006 1880 78384 0 3945 4074 26664807565099362240 (by decide +kernel)
theorem e5 : Band.Earn 6100 2006 1880 7003 1504265871999651912 := approveClipFast 6100 2006 1880 7003 0 2910 4074 1504265871999651912 (by decide +kernel)
theorem e6 : Band.Earn 6100 2006 1323 78384 48258141331968184320 := approveClipFast 6100 2006 1323 78384 32 2274 4631 48258141331968184320 (by decide +kernel)
theorem e7 : Band.Earn 6100 2006 1323 7003 2862054426625184088 := approveClipFast 6100 2006 1323 7003 32 2274 4631 2862054426625184088 (by decide +kernel)
def r1 : Suite := ⟨⟨6100,2006,78384,7003,44,1791,882,1374,1880,1323,2006,4⟩,1759,1791,1380,9,8,0,2532,677807,13628952,312703,11795281,270631,6209,⟨2258,6,1017,103,22,59,11,111,24,2002400940059,672,213⟩,⟨98387,6,1017,185,868,500,48,1800,200,100,2907,568⟩,6100,2006,2869,254⟩
theorem ts1 : SoundFracSemi r1 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 368 368 g2 g2 g2loss 26664807565099362240 1504265871999651912 48258141331968184320 2862054426625184088 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 368 368 48117 1104 460368) 17 159863066301756263 := ⟨r1,417,909,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨6100,2006,78384,7003,44,1791,852,1374,1880,1323,2006,4⟩,1759,1791,1379,9,8,0,2295,719053,14095159,323400,12184560,279563,6414,⟨2183,6,1017,103,21,57,11,111,23,2002300940057,672,213⟩,⟨95133,6,1017,183,832,500,48,1800,200,100,2895,564⟩,6100,2006,2821,250⟩
theorem ts2 : SoundFracSemi r2 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 368 368 g2 g2 g2loss 26664807565099362240 1504265871999651912 48258141331968184320 2862054426625184088 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 368 368 48117 1104 460368) 16 154700832110655845 := ⟨r2,417,939,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 368 222459461708210631 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 368 368 48117 1104 460368) := schedule (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 368 222459461708210631 6491851468064462 [⟨17,5560970,159863066301756263⟩,⟨16,100000000,154700832110655845⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ ⟨850,278⟩) 368 368 48117 1104 460368) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
def g3 : Grid := ⟨5590,1840,4109,⟨3962133711,25673571800970,9479278111800,385056946409621952⟩,56088732979260⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 380464932648809352
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
theorem e8 : Band.Earn 5590 1840 1737 78384 18417739414473539424 := approveClipFast 5590 1840 1737 78384 0 3656 3719 18417739414473539424 (by decide +kernel)
theorem e9 : Band.Earn 5590 1840 1737 7003 1057935966367407624 := approveClipFast 5590 1840 1737 7003 0 3254 3719 1057935966367407624 (by decide +kernel)
theorem e10 : Band.Earn 5590 1840 1212 78384 34202296570187273760 := approveClipFast 5590 1840 1212 78384 30 2081 4244 34202296570187273760 (by decide +kernel)
theorem e11 : Band.Earn 5590 1840 1212 7003 2117494982329187832 := approveClipFast 5590 1840 1212 7003 30 2081 4244 2117494982329187832 (by decide +kernel)
def r3 : Suite := ⟨⟨5590,1840,78384,7003,44,1656,834,1245,1737,1212,1840,4⟩,1624,1656,1251,9,8,0,1922,513300,11158120,256012,9720506,223028,5117,⟨2126,6,932,95,22,56,11,109,23,2002500860056,622,197⟩,⟨92637,6,932,178,878,500,48,1800,200,100,2865,554⟩,5590,1840,2906,256⟩
theorem ts3 : SoundFracSemi r3 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 368 368 g3 g3 g3loss 18417739414473539424 1057935966367407624 34202296570187273760 2117494982329187832 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1690,556⟩) 368 368 48117 1104 460368) 19 149963442692330483 := ⟨r3,411,822,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨5590,1840,78384,7003,44,1656,789,1239,1737,1212,1840,4⟩,1624,1656,1245,9,8,0,2092,559184,11980364,274878,10402284,238670,5476,⟨1980,6,932,95,21,52,11,105,23,2002300870052,624,197⟩,⟨86279,6,932,173,817,500,48,1800,200,100,2835,544⟩,5590,1840,2805,247⟩
theorem ts4 : SoundFracSemi r4 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 368 368 g3 g3 g3loss 18417739414473539424 1057935966367407624 34202296570187273760 2117494982329187832 g3ok g3ok g3lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1690,556⟩) 368 368 48117 1104 460368) 17 140042953499019278 := ⟨r4,417,867,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨850,278⟩ ⟨1690,556⟩) 368 222459461708210631 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1690,556⟩) 368 368 48117 1104 460368) := schedule (strip auxSeed0 ⟨850,278⟩ ⟨1690,556⟩) 368 222459461708210631 28017190453876763 [⟨19,10030284,149963442692330483⟩,⟨17,100000000,140042953499019278⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨850,278⟩ ⟨1690,556⟩) 368 368 48117 1104 460368) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
def g4 : Grid := ⟨4750,1562,3491,⟨2427750280,13365559966838,4930732704216,170401708697782320⟩,29198837036604⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168373317990291384
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e12 : Band.Earn 4750 1562 1489 78384 9334820800319866920 := approveClipFast 4750 1562 1489 78384 0 3147 3147 9334820800319866920 (by decide +kernel)
theorem e13 : Band.Earn 4750 1562 1489 7003 561470521089724056 := approveClipFast 4750 1562 1489 7003 0 3147 3147 561470521089724056 (by decide +kernel)
theorem e14 : Band.Earn 4750 1562 1030 78384 17887192457055420096 := approveClipFast 4750 1562 1030 78384 25 1770 3606 17887192457055420096 (by decide +kernel)
theorem e15 : Band.Earn 4750 1562 1030 7003 1182841496001041112 := approveClipFast 4750 1562 1030 7003 25 1770 3606 1182841496001041112 (by decide +kernel)
def r5 : Suite := ⟨⟨4750,1562,78384,7003,44,1423,688,1056,1489,1030,1562,4⟩,1391,1423,1062,8,7,0,1463,389994,7517625,172484,6669383,153022,3510,⟨1933,6,792,90,21,59,10,104,22,2002400810059,587,187⟩,⟨84215,6,792,170,829,500,48,1800,200,100,2817,538⟩,5256,1676,3008,261⟩
theorem ts5 : SoundFracSemi r5 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 368 368 g4 g4 g4loss 9334820800319866920 561470521089724056 17887192457055420096 1182841496001041112 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1690,556⟩ ⟨2460,808⟩) 368 368 48117 1104 460368) 21 142973296308023229 := ⟨r5,367,735,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4750,1562,78384,7003,44,1423,679,1006,1489,1030,1562,4⟩,1391,1423,1013,9,8,0,1425,330262,8749961,200759,7670585,175994,4038,⟨1661,6,792,81,20,59,10,104,22,2002200740059,545,169⟩,⟨72354,6,792,156,816,500,48,1800,200,100,2733,510⟩,4750,1562,2788,243⟩
theorem ts6 : SoundFracSemi r6 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 368 368 g4 g4 g4loss 9334820800319866920 561470521089724056 17887192457055420096 1182841496001041112 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_3_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1690,556⟩ ⟨2460,808⟩) 368 368 48117 1104 460368) 18 117127667379371321 := ⟨r6,417,834,t6,by decide +kernel⟩
theorem sched0_3 : Schedule (strip auxSeed0 ⟨1690,556⟩ ⟨2460,808⟩) 368 222459461708210631 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1690,556⟩ ⟨2460,808⟩) 368 368 48117 1104 460368) := schedule (strip auxSeed0 ⟨1690,556⟩ ⟨2460,808⟩) 368 222459461708210631 45889045288893078 [⟨21,13710624,142973296308023229⟩,⟨18,100000000,117127667379371321⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1690,556⟩ ⟨2460,808⟩) 368 368 48117 1104 460368) (by decide +kernel) ⟨leaf0_3_0,leaf0_3_1,trivial⟩
theorem e16 : Band.Earn 3980 1310 1257 78384 4517684161247785248 := approveClipFast 3980 1310 1257 78384 0 2664 2627 4517684161247785248 (by decide +kernel)
theorem e17 : Band.Earn 3980 1310 1257 7003 293766543996346368 := approveClipFast 3980 1310 1257 7003 0 2664 2627 293766543996346368 (by decide +kernel)
theorem e18 : Band.Earn 3980 1310 863 78384 8872551145975377744 := approveClipFast 3980 1310 863 78384 22 1482 3021 8872551145975377744 (by decide +kernel)
theorem e19 : Band.Earn 3980 1310 863 7003 620889914642813784 := approveClipFast 3980 1310 863 7003 22 1482 3021 620889914642813784 (by decide +kernel)
def r7 : Suite := ⟨⟨3980,1310,78384,7003,44,1203,599,901,1257,863,1310,4⟩,1171,1203,907,6,6,0,1029,273278,4151709,95257,3813950,87507,2007,⟨2062,6,664,96,21,54,11,107,23,2002400860054,620,199⟩,⟨89853,6,664,174,906,500,48,1800,200,100,2841,546⟩,5836,1874,3393,288⟩
theorem ts7 : SoundFracSemi r7 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 368 368 g0 g0 g0loss 4517684161247785248 293766543996346368 8872551145975377744 620889914642813784 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2460,808⟩ ⟨5732,1886⟩) 368 368 48117 1104 460368) 24 184490152437842005 := ⟨r7,302,604,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨3980,1310,78384,7003,44,1203,575,786,1257,863,1310,4⟩,1171,1203,796,9,8,0,1019,166827,6166007,141473,5473658,125588,2881,⟨1389,6,664,68,20,59,10,104,22,2002300610059,467,143⟩,⟨60500,6,664,142,773,500,48,1800,200,100,2649,482⟩,3980,1310,2784,240⟩
theorem ts8 : SoundFracSemi r8 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 368 368 g0 g0 g0loss 4517684161247785248 293766543996346368 8872551145975377744 620889914642813784 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_4_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2460,808⟩ ⟨5732,1886⟩) 368 368 48117 1104 460368) 18 98044779911007532 := ⟨r8,417,834,t8,by decide +kernel⟩
theorem sched0_4 : Schedule (strip auxSeed0 ⟨2460,808⟩ ⟨5732,1886⟩) 368 222459461708210631 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2460,808⟩ ⟨5732,1886⟩) 368 368 48117 1104 460368) := schedule (strip auxSeed0 ⟨2460,808⟩ ⟨5732,1886⟩) 368 222459461708210631 104307295373058484 [⟨24,24368365,184490152437842005⟩,⟨18,100000000,98044779911007532⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2460,808⟩ ⟨5732,1886⟩) 368 368 48117 1104 460368) (by decide +kernel) ⟨leaf0_4_0,leaf0_4_1,trivial⟩
theorem leaf0_5_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5732,1886⟩ (finish auxSeed0)) 368 368 48117 1104 460368) 24 184490152437842005 := ⟨r7,302,604,t7,by decide +kernel⟩
theorem leaf0_5_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5732,1886⟩ (finish auxSeed0)) 368 368 48117 1104 460368) 18 98044779911007532 := ⟨r8,417,834,t8,by decide +kernel⟩
theorem sched0_5 : Schedule (strip auxSeed0 ⟨5732,1886⟩ (finish auxSeed0)) 368 222459461708210631 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5732,1886⟩ (finish auxSeed0)) 368 368 48117 1104 460368) := schedule (strip auxSeed0 ⟨5732,1886⟩ (finish auxSeed0)) 368 222459461708210631 120110754633015001 [⟨24,24368365,184490152437842005⟩,⟨18,100000000,98044779911007532⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨5732,1886⟩ (finish auxSeed0)) 368 368 48117 1104 460368) (by decide +kernel) ⟨leaf0_5_0,leaf0_5_1,trivial⟩
theorem f0 : windowSemantic d0 368 368 48117 1104 460368 222459461708210631 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,278⟩ sched0_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1690,556⟩ sched0_2 (WindowCoverSemantic.more ⟨1690,556⟩ ⟨2460,808⟩ sched0_3 (WindowCoverSemantic.more ⟨2460,808⟩ ⟨5732,1886⟩ sched0_4 (WindowCoverSemantic.last ⟨5732,1886⟩ sched0_5)))))⟩
def g5 : Grid := ⟨6337,2084,4657,⟨5761248304,42315015508724,15612198592872,719590563042477504⟩,92417108546952⟩
theorem g5ok : Ready g5 := Ready.ok _ (by decide +kernel)
def g5loss : ℤ := 711028556398817184
theorem g5lossok : GoodLoss g5 g5loss := checkLossFull_ok _ _ g5ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g5,7003,1800497,1800497⟩
theorem auxSeed1s : SafePlus auxSeed1 g5loss 368 368 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 6337 2084 1947 78384 31324032659930862960 := approveClipFast 6337 2084 1947 78384 0 4080 4238 31324032659930862960 (by decide +kernel)
theorem e21 : Band.Earn 6337 2084 1947 7003 1727614929244806576 := approveClipFast 6337 2084 1947 7003 0 2751 4238 1727614929244806576 (by decide +kernel)
theorem e22 : Band.Earn 6337 2084 1374 78384 56139896014438920696 := approveClipFast 6337 2084 1374 78384 34 2361 4811 56139896014438920696 (by decide +kernel)
theorem e23 : Band.Earn 6337 2084 1374 7003 3262117134618200592 := approveClipFast 6337 2084 1374 7003 34 2361 4811 3262117134618200592 (by decide +kernel)
def r9 : Suite := ⟨⟨6337,2084,78384,7003,44,1853,881,1495,1947,1374,2084,4⟩,1821,1853,1499,8,7,0,2438,919948,12805884,293819,11203467,257053,5897,⟨2694,6,1057,119,22,60,12,121,26,2002501080060,766,245⟩,⟨117402,6,1057,206,881,500,48,1800,200,100,3033,610⟩,7329,2346,3075,271⟩
theorem ts9 : SoundFracSemi r9 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 368 368 g5 g5 g5loss 31324032659930862960 1727614929244806576 56139896014438920696 3262117134618200592 g5ok g5ok g5lossok fp e20 e21 e22 e23 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,110⟩) 368 368 48117 1104 395232) 15 207523333952407034 := ⟨r9,358,972,t9,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,110⟩) 368 236821466811967767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,110⟩) 368 368 48117 1104 395232) := schedule (strip auxSeed1 empty ⟨340,110⟩) 368 236821466811967767 1442814094562823 [⟨15,100000000,207523333952407034⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,110⟩) 368 368 48117 1104 395232) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def g6 : Grid := ⟨5997,1974,4408,⟨4891457584,34003130411224,12555068814652,547091216084134176⟩,74277745009248⟩
theorem g6ok : Ready g6 := Ready.ok _ (by decide +kernel)
def g6loss : ℤ := 540568461311083320
theorem g6lossok : GoodLoss g6 g6loss := checkLossFull_ok _ _ g6ok (by decide +kernel)
theorem e24 : Band.Earn 5997 1974 1852 78384 24840748129033063584 := approveClipFast 5997 1974 1852 78384 0 3888 4001 24840748129033063584 (by decide +kernel)
theorem e25 : Band.Earn 5997 1974 1852 7003 1411142110528309128 := approveClipFast 5997 1974 1852 7003 0 2981 4001 1411142110528309128 (by decide +kernel)
theorem e26 : Band.Earn 5997 1974 1300 78384 45199509653500107696 := approveClipFast 5997 1974 1300 78384 33 2232 4553 45199509653500107696 (by decide +kernel)
theorem e27 : Band.Earn 5997 1974 1300 7003 2705274255450943152 := approveClipFast 5997 1974 1300 7003 33 2232 4553 2705274255450943152 (by decide +kernel)
def r10 : Suite := ⟨⟨5997,1974,78384,7003,44,1765,840,1407,1852,1300,1974,4⟩,1733,1765,1412,8,7,0,2550,799664,11577697,265639,10155413,233006,5346,⟨2530,6,1000,113,22,65,11,118,26,2002501020065,730,233⟩,⟨110239,6,1000,198,878,500,48,1800,200,100,2985,594⟩,6887,2198,3061,269⟩
theorem ts10 : SoundFracSemi r10 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 368 368 g6 g6 g6loss 24840748129033063584 1411142110528309128 45199509653500107696 2705274255450943152 g6ok g6ok g6lossok fp e24 e25 e26 e27 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 368 368 48117 1104 395232) 16 193205152371657251 := ⟨r10,358,925,t10,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 368 236821466811967767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 368 368 48117 1104 395232) := schedule (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 368 236821466811967767 7580213156072533 [⟨16,100000000,193205152371657251⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,110⟩ ⟨850,278⟩) 368 368 48117 1104 395232) (by decide +kernel) ⟨leaf1_1_0,trivial⟩
def g7 : Grid := ⟨5487,1806,4033,⟨3746935360,23831610088160,8798759025560,350854312513147968⟩,52056892480908⟩
theorem g7ok : Ready g7 := Ready.ok _ (by decide +kernel)
def g7loss : ℤ := 346671218943663144
theorem g7lossok : GoodLoss g7 g7loss := checkLossFull_ok _ _ g7ok (by decide +kernel)
theorem e28 : Band.Earn 5487 1806 1708 78384 17002780589439449496 := approveClipFast 5487 1806 1708 78384 0 3598 3647 17002780589439449496 (by decide +kernel)
theorem e29 : Band.Earn 5487 1806 1708 7003 975305496967243272 := approveClipFast 5487 1806 1708 7003 0 3323 3647 975305496967243272 (by decide +kernel)
theorem e30 : Band.Earn 5487 1806 1190 78384 31755419418123731304 := approveClipFast 5487 1806 1190 78384 30 2044 4165 31755419418123731304 (by decide +kernel)
theorem e31 : Band.Earn 5487 1806 1190 7003 1982327277347083224 := approveClipFast 5487 1806 1190 7003 30 2044 4165 1982327277347083224 (by decide +kernel)
def r11 : Suite := ⟨⟨5487,1806,78384,7003,44,1628,826,1270,1708,1190,1806,4⟩,1596,1628,1276,8,7,0,2116,565538,9193838,210944,8121587,186342,4275,⟨2440,6,915,104,23,63,11,117,25,2002600930063,672,215⟩,⟨106318,6,915,192,910,500,48,1800,200,100,2949,582⟩,6222,1992,3143,275⟩
theorem ts11 : SoundFracSemi r11 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 368 368 g7 g7 g7loss 17002780589439449496 975305496967243272 31755419418123731304 1982327277347083224 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1587,522⟩) 368 368 48117 1104 395232) 19 184062757893053663 := ⟨r11,358,802,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨5487,1806,78384,7003,44,1628,776,1270,1708,1190,1806,4⟩,1596,1628,1275,8,7,0,2009,629082,9790832,224641,8627914,197959,4541,⟨2291,6,915,103,22,60,11,112,24,2002500930060,670,213⟩,⟨99835,6,915,187,861,500,48,1800,200,100,2919,572⟩,6178,1964,3046,267⟩
theorem ts12 : SoundFracSemi r12 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 368 368 g7 g7 g7loss 17002780589439449496 975305496967243272 31755419418123731304 1982327277347083224 g7ok g7ok g7lossok fp e28 e29 e30 e31 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1587,522⟩) 368 368 48117 1104 395232) 17 171684478942117073 := ⟨r12,358,852,t12,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨850,278⟩ ⟨1587,522⟩) 368 236821466811967767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1587,522⟩) 368 368 48117 1104 395232) := schedule (strip auxSeed1 ⟨850,278⟩ ⟨1587,522⟩) 368 236821466811967767 23798617958570824 [⟨19,10030284,184062757893053663⟩,⟨17,100000000,171684478942117073⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨850,278⟩ ⟨1587,522⟩) 368 368 48117 1104 395232) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
def r13 : Suite := ⟨⟨4750,1562,78384,7003,44,1423,708,1066,1489,1030,1562,4⟩,1391,1423,1072,8,7,0,1438,383014,7085792,162576,6311167,144803,3322,⟨2050,6,792,90,23,54,11,106,23,2002600800054,586,187⟩,⟨89347,6,792,174,886,500,48,1800,200,100,2841,546⟩,5266,1682,3098,268⟩
theorem ts13 : SoundFracSemi r13 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 368 368 g4 g4 g4loss 9334820800319866920 561470521089724056 17887192457055420096 1182841496001041112 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1587,522⟩ ⟨2357,774⟩) 368 368 48117 1104 395232) 21 151460951496834614 := ⟨r13,357,715,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4750,1562,78384,7003,44,1423,679,1065,1489,1030,1562,4⟩,1391,1423,1071,8,7,0,1547,412500,7409370,170001,6585532,151098,3466,⟨1961,6,792,90,22,52,11,105,23,2002400800052,582,187⟩,⟨85445,6,792,171,841,500,48,1800,200,100,2823,540⟩,5214,1676,3030,263⟩
theorem ts14 : SoundFracSemi r14 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 368 368 g4 g4 g4loss 9334820800319866920 561470521089724056 17887192457055420096 1182841496001041112 g4ok g4ok g4lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_3_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1587,522⟩ ⟨2357,774⟩) 368 368 48117 1104 395232) 20 144400203474563281 := ⟨r14,358,744,t14,by decide +kernel⟩
theorem sched1_3 : Schedule (strip auxSeed1 ⟨1587,522⟩ ⟨2357,774⟩) 368 236821466811967767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1587,522⟩ ⟨2357,774⟩) 368 368 48117 1104 395232) := schedule (strip auxSeed1 ⟨1587,522⟩ ⟨2357,774⟩) 368 236821466811967767 41700393931590507 [⟨21,4548449,151460951496834614⟩,⟨20,100000000,144400203474563281⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1587,522⟩ ⟨2357,774⟩) 368 368 48117 1104 395232) (by decide +kernel) ⟨leaf1_3_0,leaf1_3_1,trivial⟩
def r15 : Suite := ⟨⟨3980,1310,78384,7003,44,1203,619,911,1257,863,1310,4⟩,1171,1203,917,6,5,0,1007,267189,3858249,88523,3565622,81809,1877,⟨2219,6,664,97,23,58,11,113,24,2002500870058,632,201⟩,⟨96688,6,664,183,869,500,48,1800,200,100,2895,564⟩,6010,1912,3520,298⟩
theorem ts15 : SoundFracSemi r15 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 368 368 g0 g0 g0loss 4517684161247785248 293766543996346368 8872551145975377744 620889914642813784 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2357,774⟩ ⟨5640,1854⟩) 368 368 48117 1104 395232) 24 201193777567973870 := ⟨r15,292,584,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨3980,1310,78384,7003,44,1203,575,845,1257,863,1310,4⟩,1171,1203,852,8,7,0,994,229243,5221307,119798,4699374,107822,2473,⟨1640,6,664,75,22,59,10,104,22,2002500660059,497,157⟩,⟨71446,6,664,155,811,500,48,1800,200,100,2727,508⟩,4341,1372,3025,260⟩
theorem ts16 : SoundFracSemi r16 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 368 368 g0 g0 g0loss 4517684161247785248 293766543996346368 8872551145975377744 620889914642813784 g0ok g0ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_4_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2357,774⟩ ⟨5640,1854⟩) 368 368 48117 1104 395232) 20 118833381797800988 := ⟨r16,358,716,t16,by decide +kernel⟩
theorem sched1_4 : Schedule (strip auxSeed1 ⟨2357,774⟩ ⟨5640,1854⟩) 368 236821466811967767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2357,774⟩ ⟨5640,1854⟩) 368 368 48117 1104 395232) := schedule (strip auxSeed1 ⟨2357,774⟩ ⟨5640,1854⟩) 368 236821466811967767 99364531264492414 [⟨24,16117396,201193777567973870⟩,⟨20,100000000,118833381797800988⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2357,774⟩ ⟨5640,1854⟩) 368 368 48117 1104 395232) (by decide +kernel) ⟨leaf1_4_0,leaf1_4_1,trivial⟩
theorem leaf1_5_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5640,1854⟩ (finish auxSeed1)) 368 368 48117 1104 395232) 24 201193777567973870 := ⟨r15,292,584,t15,by decide +kernel⟩
theorem leaf1_5_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5640,1854⟩ (finish auxSeed1)) 368 368 48117 1104 395232) 20 118833381797800988 := ⟨r16,358,716,t16,by decide +kernel⟩
theorem sched1_5 : Schedule (strip auxSeed1 ⟨5640,1854⟩ (finish auxSeed1)) 368 236821466811967767 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5640,1854⟩ (finish auxSeed1)) 368 368 48117 1104 395232) := schedule (strip auxSeed1 ⟨5640,1854⟩ (finish auxSeed1)) 368 236821466811967767 114426966734052897 [⟨24,16117396,201193777567973870⟩,⟨20,100000000,118833381797800988⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨5640,1854⟩ (finish auxSeed1)) 368 368 48117 1104 395232) (by decide +kernel) ⟨leaf1_5_0,leaf1_5_1,trivial⟩
theorem f1 : windowSemantic d0 368 368 48117 1104 395232 236821466811967767 := ⟨auxSeed1,g5loss,g5ok,g5lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,110⟩ sched1_0 (WindowCoverSemantic.more ⟨340,110⟩ ⟨850,278⟩ sched1_1 (WindowCoverSemantic.more ⟨850,278⟩ ⟨1587,522⟩ sched1_2 (WindowCoverSemantic.more ⟨1587,522⟩ ⟨2357,774⟩ sched1_3 (WindowCoverSemantic.more ⟨2357,774⟩ ⟨5640,1854⟩ sched1_4 (WindowCoverSemantic.last ⟨5640,1854⟩ sched1_5)))))⟩
def g8 : Grid := ⟨6241,2054,4587,⟨5511128560,39868750479768,14719045038516,667579450741716576⟩,87078536462940⟩
theorem g8ok : Ready g8 := Ready.ok _ (by decide +kernel)
def g8loss : ℤ := 659622648144291624
theorem g8lossok : GoodLoss g8 g8loss := checkLossFull_ok _ _ g8ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g8,6250,1717798,1717798⟩
theorem auxSeed2s : SafePlus auxSeed2 g8loss 368 368 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e32 : Band.Earn 6241 2054 1894 78384 30742312627762336152 := approveClipFast 6241 2054 1894 78384 0 3946 4197 30742312627762336152 (by decide +kernel)
theorem e33 : Band.Earn 6241 2054 1894 6250 1354606455563351856 := approveClipFast 6241 2054 1894 6250 0 2064 4197 1354606455563351856 (by decide +kernel)
theorem e34 : Band.Earn 6241 2054 1353 78384 52925040555050715408 := approveClipFast 6241 2054 1353 78384 34 2323 4738 52925040555050715408 (by decide +kernel)
theorem e35 : Band.Earn 6241 2054 1353 6250 2619262151850672216 := approveClipFast 6241 2054 1353 6250 34 2030 4738 2619262151850672216 (by decide +kernel)
def r17 : Suite := ⟨⟨6241,2054,78384,6250,44,1800,855,1486,1894,1353,2054,4⟩,1768,1800,1490,7,6,0,2490,939690,10449523,239754,9280623,212935,4885,⟨3158,6,1041,132,24,70,12,132,28,2002601200070,849,271⟩,⟨137625,6,1041,226,914,500,48,1800,200,100,3153,650⟩,8570,2736,3168,279⟩
theorem ts17 : SoundFracSemi r17 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 368 368 g8 g8 g8loss 30742312627762336152 1354606455563351856 52925040555050715408 2619262151850672216 g8ok g8ok g8lossok fp e32 e33 e34 e35 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 368 368 48117 1104 346656) 14 243825025215862714 := ⟨r17,314,945,t17,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 368 265302523050939741 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 368 368 48117 1104 346656) := schedule (strip auxSeed2 empty ⟨340,112⟩) 368 265302523050939741 1787265177746737 [⟨14,100000000,243825025215862714⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 368 368 48117 1104 346656) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def g9 : Grid := ⟨5901,1942,4337,⟨4658729904,31866022589976,11763914698476,504533266203312288⟩,69597486109872⟩
theorem g9ok : Ready g9 := Ready.ok _ (by decide +kernel)
def g9loss : ℤ := 498519678021388704
theorem g9lossok : GoodLoss g9 g9loss := checkLossFull_ok _ _ g9ok (by decide +kernel)
theorem e36 : Band.Earn 5901 1942 1802 78384 24156003015529900056 := approveClipFast 5901 1942 1802 78384 0 3765 3957 24156003015529900056 (by decide +kernel)
theorem e37 : Band.Earn 5901 1942 1802 6250 1140840527305858632 := approveClipFast 5901 1942 1802 6250 0 2292 3957 1140840527305858632 (by decide +kernel)
theorem e38 : Band.Earn 5901 1942 1280 78384 42360867813476134008 := approveClipFast 5901 1942 1280 78384 32 2199 4479 42360867813476134008 (by decide +kernel)
theorem e39 : Band.Earn 5901 1942 1280 6250 2135486756763143064 := approveClipFast 5901 1942 1280 6250 32 2199 4479 2135486756763143064 (by decide +kernel)
def r18 : Suite := ⟨⟨5901,1942,78384,6250,44,1713,814,1399,1802,1280,1942,4⟩,1681,1713,1403,7,6,0,2174,820317,9434755,216471,8402147,192779,4423,⟨2957,6,984,125,23,66,12,128,27,2002601130066,803,257⟩,⟨128836,6,984,217,906,500,48,1800,200,100,3099,632⟩,7957,2548,3152,276⟩
theorem ts18 : SoundFracSemi r18 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 368 368 g9 g9 g9loss 24156003015529900056 1140840527305858632 42360867813476134008 2135486756763143064 g9ok g9ok g9lossok fp e36 e37 e38 e39 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 368 368 48117 1104 346656) 15 224954650810570187 := ⟨r18,314,899,t18,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 368 265302523050939741 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 368 368 48117 1104 346656) := schedule (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 368 265302523050939741 9079128404622702 [⟨15,100000000,224954650810570187⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ ⟨850,280⟩) 368 368 48117 1104 346656) (by decide +kernel) ⟨leaf2_1_0,trivial⟩
def g10 : Grid := ⟨5391,1774,3962,⟨3552390720,22198275464928,8194138435816,321114517935340992⟩,48480009544572⟩
theorem g10ok : Ready g10 := Ready.ok _ (by decide +kernel)
def g10loss : ℤ := 317287232588689968
theorem g10lossok : GoodLoss g10 g10loss := checkLossFull_ok _ _ g10ok (by decide +kernel)
theorem e40 : Band.Earn 5391 1774 1659 78384 16471222428563360568 := approveClipFast 5391 1774 1659 78384 0 3478 3602 16471222428563360568 (by decide +kernel)
theorem e41 : Band.Earn 5391 1774 1659 6250 828565857064495296 := approveClipFast 5391 1774 1659 6250 0 2634 3602 828565857064495296 (by decide +kernel)
theorem e42 : Band.Earn 5391 1774 1169 78384 29600946311309148096 := approveClipFast 5391 1774 1169 78384 29 2008 4092 29600946311309148096 (by decide +kernel)
theorem e43 : Band.Earn 5391 1774 1169 6250 1569581280998578656 := approveClipFast 5391 1774 1169 6250 29 2008 4092 1569581280998578656 (by decide +kernel)
def r19 : Suite := ⟨⟨5391,1774,78384,6250,44,1580,809,1266,1659,1169,1774,4⟩,1548,1580,1271,7,6,0,1854,580227,7405603,169914,6646389,152495,3498,⟨2872,6,899,114,25,64,12,124,27,2002801030064,739,237⟩,⟨125132,6,899,209,973,500,48,1800,200,100,3051,616⟩,7168,2300,3250,283⟩
theorem ts19 : SoundFracSemi r19 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 368 368 g10 g10 g10loss 16471222428563360568 828565857064495296 29600946311309148096 1569581280998578656 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 368 368 48117 1104 346656) 18 215198030150035894 := ⟨r19,314,771,t19,by decide +kernel⟩
def r20 : Suite := ⟨⟨5391,1774,78384,6250,44,1580,752,1266,1659,1169,1774,4⟩,1548,1580,1271,7,6,0,2083,652439,7976798,183020,7137750,163769,3757,⟨2666,6,899,114,23,60,12,120,26,2002601030060,735,235⟩,⟨116172,6,899,204,890,500,48,1800,200,100,3021,606⟩,7091,2268,3132,273⟩
theorem ts20 : SoundFracSemi r20 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t20 : PreparedSemantic r20 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r20 368 368 g10 g10 g10loss 16471222428563360568 828565857064495296 29600946311309148096 1569581280998578656 g10ok g10ok g10lossok fp e40 e41 e42 e43 (by decide +kernel) P hm
  exact ts20.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 368 368 48117 1104 346656) 16 198275308270904140 := ⟨r20,314,828,t20,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 368 265302523050939741 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 368 368 48117 1104 346656) := schedule (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 368 265302523050939741 23537903768007434 [⟨18,10561466,215198030150035894⟩,⟨16,100000000,198275308270904140⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨850,280⟩ ⟨1491,492⟩) 368 368 48117 1104 346656) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem e44 : Band.Earn 4750 1562 1474 78384 9676350824967773496 := approveClipFast 4750 1562 1474 78384 0 3102 3162 9676350824967773496 (by decide +kernel)
theorem e45 : Band.Earn 4750 1562 1474 6250 488799950666984856 := approveClipFast 4750 1562 1474 6250 0 3063 3162 488799950666984856 (by decide +kernel)
theorem e46 : Band.Earn 4750 1562 1030 6250 1006626869228175120 := approveClipFast 4750 1562 1030 6250 25 1770 3606 1006626869228175120 (by decide +kernel)
def r21 : Suite := ⟨⟨4750,1562,78384,6250,44,1406,766,1092,1474,1030,1562,4⟩,1374,1406,1099,7,6,0,1541,357375,5408005,124081,4909545,112644,2584,⟨2686,6,792,101,27,60,12,121,26,2003000910060,664,211⟩,⟨117066,6,792,199,1023,500,48,1800,200,100,2991,596⟩,6290,2000,3350,289⟩
theorem ts21 : SoundFracSemi r21 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t21 : PreparedSemantic r21 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r21 368 368 g4 g4 g4loss 9676350824967773496 488799950666984856 17887192457055420096 1006626869228175120 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts21.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 368 368 48117 1104 346656) 21 198509720833929260 := ⟨r21,314,640,t21,by decide +kernel⟩
def r22 : Suite := ⟨⟨4750,1562,78384,6250,44,1406,670,1092,1474,1030,1562,4⟩,1374,1406,1097,7,6,0,1479,462292,6261885,143673,5645964,129541,2972,⟨2320,6,792,101,23,60,11,113,24,2002500910060,656,209⟩,⟨101102,6,792,187,892,500,48,1800,200,100,2919,572⟩,6152,1960,3113,269⟩
theorem ts22 : SoundFracSemi r22 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t22 : PreparedSemantic r22 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r22 368 368 g4 g4 g4loss 9676350824967773496 488799950666984856 17887192457055420096 1006626869228175120 g4ok g4ok g4lossok fp e44 e45 e14 e46 (by decide +kernel) P hm
  exact ts22.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_3_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 368 368 48117 1104 346656) 18 169524375886570078 := ⟨r22,314,736,t22,by decide +kernel⟩
theorem sched2_3 : Schedule (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 368 265302523050939741 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 368 368 48117 1104 346656) := schedule (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 368 265302523050939741 38013251045191398 [⟨21,13710624,198509720833929260⟩,⟨18,100000000,169524375886570078⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1491,492⟩ ⟨2261,744⟩) 368 368 48117 1104 346656) (by decide +kernel) ⟨leaf2_3_0,leaf2_3_1,trivial⟩
theorem e47 : Band.Earn 3980 1310 1246 78384 4667074087838820480 := approveClipFast 3980 1310 1246 78384 0 2631 2638 4667074087838820480 (by decide +kernel)
theorem e48 : Band.Earn 3980 1310 1246 6250 257286393344237184 := approveClipFast 3980 1310 1246 6250 0 2631 2638 257286393344237184 (by decide +kernel)
theorem e49 : Band.Earn 3980 1310 863 6250 533842928649434304 := approveClipFast 3980 1310 863 6250 22 1482 3021 533842928649434304 (by decide +kernel)
def r23 : Suite := ⟨⟨3980,1310,78384,6250,44,1191,638,915,1246,863,1310,4⟩,1159,1191,922,6,5,0,1103,254622,3383114,77622,3159621,72494,1663,⟨2530,6,664,97,26,65,11,118,26,2002900870065,637,203⟩,⟨110266,6,664,194,965,500,48,1800,200,100,2961,586⟩,6136,1956,3551,300⟩
theorem ts23 : SoundFracSemi r23 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t23 : PreparedSemantic r23 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r23 368 368 g0 g0 g0loss 4667074087838820480 257286393344237184 8872551145975377744 533842928649434304 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts23.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 368 368 48117 1104 346656) 23 206173605119144567 := ⟨r23,276,553,t23,by decide +kernel⟩
def r24 : Suite := ⟨⟨3980,1310,78384,6250,44,1191,569,877,1246,863,1310,4⟩,1159,1191,883,7,6,0,1021,271274,4426730,101567,4041838,92736,2127,⟨1934,6,664,85,23,59,10,104,22,2002500760059,557,177⟩,⟨84270,6,664,169,859,500,48,1800,200,100,2811,536⟩,5065,1610,3104,265⟩
theorem ts24 : SoundFracSemi r24 368 48117 1104 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t24 : PreparedSemantic r24 368 368 48117 1104 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r24 368 368 g0 g0 g0loss 4667074087838820480 257286393344237184 8872551145975377744 533842928649434304 g0ok g0ok g0lossok fp e47 e48 e18 e49 (by decide +kernel) P hm
  exact ts24.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_4_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 368 368 48117 1104 346656) 21 138383916718313924 := ⟨r24,314,628,t24,by decide +kernel⟩
theorem sched2_4 : Schedule (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 368 265302523050939741 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 368 368 48117 1104 346656) := schedule (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 368 265302523050939741 107414933986813472 [⟨23,8351133,206173605119144567⟩,⟨21,100000000,138383916718313924⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2261,744⟩ ⟨5554,1828⟩) 368 368 48117 1104 346656) (by decide +kernel) ⟨leaf2_4_0,leaf2_4_1,trivial⟩
theorem leaf2_5_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 368 368 48117 1104 346656) 23 206173605119144567 := ⟨r23,276,553,t23,by decide +kernel⟩
theorem leaf2_5_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 368 368 48117 1104 346656) 21 138383916718313924 := ⟨r24,314,628,t24,by decide +kernel⟩
theorem sched2_5 : Schedule (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 368 265302523050939741 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 368 368 48117 1104 346656) := schedule (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 368 265302523050939741 123715808660187675 [⟨23,8351133,206173605119144567⟩,⟨21,100000000,138383916718313924⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨5554,1828⟩ (finish auxSeed2)) 368 368 48117 1104 346656) (by decide +kernel) ⟨leaf2_5_0,leaf2_5_1,trivial⟩
theorem f2 : windowSemantic d0 368 368 48117 1104 346656 265302523050939741 := ⟨auxSeed2,g8loss,g8ok,g8lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.more ⟨340,112⟩ ⟨850,280⟩ sched2_1 (WindowCoverSemantic.more ⟨850,280⟩ ⟨1491,492⟩ sched2_2 (WindowCoverSemantic.more ⟨1491,492⟩ ⟨2261,744⟩ sched2_3 (WindowCoverSemantic.more ⟨2261,744⟩ ⟨5554,1828⟩ sched2_4 (WindowCoverSemantic.last ⟨5554,1828⟩ sched2_5)))))⟩
def stops : List Stop := [⟨460368,43346169694841080,222459461708210631⟩,⟨395232,28984164591083944,236821466811967767⟩,⟨346656,503108352111970,265302523050939741⟩]
theorem gate : doorsSemantic d0 368 368 48117 1104 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨443630359329473400001,338691123510390001,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 368 368 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 368 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[10179],[40023,39788],[45805,45626,31618]],[(0,346656),(346656,47749),(394405,827),(395232,46922),(442154,827),(442981,17387),(460368,29535),(489903,827),(490730,17387),(508117,29535),(537652,827),(538479,17387),(555866,29535),(585401,827),(586228,17387),(603615,29535),(633150,827),(633977,17387),(651364,29535),(680899,827),(681726,17387),(699113,29535),(728648,827),(729475,17387),(746862,29535),(776397,827),(777224,17387),(794611,29535),(824146,827),(824973,17387),(842360,29535),(871895,827),(872722,17387),(890109,29535),(919644,827),(920471,17387),(937858,29535),(967393,827),(968220,17387),(985607,29535),(1015142,827),(1015969,17387),(1033356,29535),(1062891,827),(1063718,17387),(1081105,29535),(1110640,827),(1111467,17387),(1128854,29535),(1158389,827),(1159216,17387),(1176603,29535),(1206138,827),(1206965,17387),(1224352,29535),(1253887,827),(1254714,17387),(1272101,29535),(1301636,827),(1302463,17387),(1319850,29535),(1349385,827),(1350212,17387),(1367599,29535),(1397134,827),(1397961,17387),(1415348,29535),(1444883,827),(1445710,17387),(1463097,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 368 368 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 368 368 48117 1104 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan368to368

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan967to992
theorem fp : FracPrice 967 48716 2901 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,212740,589065,589065⟩
def g1 : Grid := ⟨4340,1428,3190,⟨1854213075,9327634466150,3442687658410,108645674519526144⟩,20379302944320⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 107350621612393512
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4700,2095385,2132608⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 967 992 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4340 1428 923 212740 34953231870135801864 := approveClipFast 4340 1428 923 212740 31 1562 3313 34953231870135801864 (by decide +kernel)
theorem e1 : Band.Earn 4340 1428 923 4700 487440356942616264 := approveClipFast 4340 1428 923 4700 31 1562 3313 487440356942616264 (by decide +kernel)
theorem e2 : Band.Earn 4340 1428 714 212740 40519338879613567752 := approveClipFast 4340 1428 714 212740 114 935 3522 40519338879613567752 (by decide +kernel)
theorem e3 : Band.Earn 4340 1428 714 4700 603790739660586312 := approveClipFast 4340 1428 714 4700 114 935 3522 603790739660586312 (by decide +kernel)
def r0 : Suite := ⟨⟨4340,1428,212740,4700,17,883,424,705,923,714,1428,5⟩,871,883,709,10,9,0,3583,199072,3851782,229370,3328251,198194,11802,⟨2880,6,724,69,43,64,12,125,27,3004600650064,512,155⟩,⟨48355,6,724,128,646,312,32,855,108,54,1620,362⟩,4340,1428,1952,176⟩
theorem ts0 : SoundFracSemi r0 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 967 992 g1 g1 g1loss 34953231870135801864 487440356942616264 40519338879613567752 603790739660586312 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 967 992 48716 2901 565440) 15 136545587436947607 := ⟨r0,178,459,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨340,112⟩) 992 179387084094500893 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 967 992 48716 2901 565440) := schedule (strip auxSeed0 empty ⟨340,112⟩) 992 179387084094500893 1029736668303656 [⟨15,100000000,136545587436947607⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨340,112⟩) 967 992 48716 2901 565440) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 863 212740 24975723116903313816 := approveClipFast 4000 1316 863 212740 23 1477 3041 24975723116903313816 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 863 4700 362603281685002776 := approveClipFast 4000 1316 863 4700 23 1477 3041 362603281685002776 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 212740 29259204679275235488 := approveClipFast 4000 1316 658 212740 105 862 3246 29259204679275235488 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4700 452601575460535968 := approveClipFast 4000 1316 658 4700 105 862 3246 452601575460535968 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,212740,4700,17,825,473,651,863,658,1316,5⟩,813,825,657,10,9,0,3002,116696,2669171,158947,2331467,138837,8267,⟨3253,6,667,65,53,72,12,133,29,3005900590071,484,149⟩,⟨54621,6,667,135,729,312,32,855,108,54,1662,376⟩,4079,1316,2161,194⟩
theorem ts1 : SoundFracSemi r1 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 967 992 g0 g0 g0loss 24975723116903313816 362603281685002776 29259204679275235488 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ (finish auxSeed0)) 967 992 48716 2901 565440) 22 154165890752262737 := ⟨r1,174,352,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,212740,4700,17,825,395,651,863,658,1316,5⟩,813,825,655,10,9,0,3020,167547,3281115,195387,2847768,169582,10098,⟨2646,6,667,64,43,60,12,120,26,3004600600060,477,144⟩,⟨44434,6,667,122,643,312,32,855,108,54,1584,350⟩,4000,1316,1949,175⟩
theorem ts2 : SoundFracSemi r2 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 967 992 g0 g0 g0loss 24975723116903313816 362603281685002776 29259204679275235488 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ (finish auxSeed0)) 967 992 48716 2901 565440) 17 125190697926411727 := ⟨r2,174,430,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨340,112⟩ (finish auxSeed0)) 992 179387084094500893 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ (finish auxSeed0)) 967 992 48716 2901 565440) := schedule (strip auxSeed0 ⟨340,112⟩ (finish auxSeed0)) 992 179387084094500893 47698126351769341 [⟨22,22018607,154165890752262737⟩,⟨17,100000000,125190697926411727⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨340,112⟩ (finish auxSeed0)) 967 992 48716 2901 565440) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 967 992 48716 2901 565440 179387084094500893 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨340,112⟩ sched0_0 (WindowCoverSemantic.last ⟨340,112⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4700,2095385,2132608⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 967 992 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4340,1428,212740,4700,17,883,424,738,923,714,1428,5⟩,871,883,741,8,7,0,3332,232761,3087522,183859,2712354,161518,9618,⟨3593,6,724,84,44,70,13,142,30,3004900760070,598,183⟩,⟨60325,6,724,146,655,312,32,855,108,54,1728,398⟩,5315,1628,2180,195⟩
theorem ts3 : SoundFracSemi r3 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 967 992 g1 g1 g1loss 34953231870135801864 487440356942616264 40519338879613567752 603790739660586312 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 967 992 48716 2901 431520) 15 188555393151868594 := ⟨r3,145,459,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨340,112⟩) 992 221922596653662757 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 967 992 48716 2901 431520) := schedule (strip auxSeed1 empty ⟨340,112⟩) 992 221922596653662757 1029736668303656 [⟨15,100000000,188555393151868594⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨340,112⟩) 967 992 48716 2901 431520) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,212740,4700,17,825,473,680,863,658,1316,5⟩,813,825,685,8,7,0,3091,141633,2192346,130552,1943671,115744,6892,⟨3961,6,667,78,53,77,13,148,31,3005900710075,571,175⟩,⟨66501,6,667,150,765,312,32,855,108,54,1752,406⟩,5064,1552,2385,212⟩
theorem ts4 : SoundFracSemi r4 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 967 992 g0 g0 g0loss 24975723116903313816 362603281685002776 29259204679275235488 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ (finish auxSeed1)) 967 992 48716 2901 431520) 22 211981361278658847 := ⟨r4,145,352,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,212740,4700,17,825,395,680,863,658,1316,5⟩,813,825,683,8,7,0,2790,194746,2694971,160483,2374095,141375,8418,⟨3222,6,667,78,42,71,12,133,29,3004800700070,550,171⟩,⟨54098,6,667,137,644,312,32,855,108,54,1674,380⟩,4811,1496,2151,192⟩
theorem ts5 : SoundFracSemi r5 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 967 992 g0 g0 g0loss 24975723116903313816 362603281685002776 29259204679275235488 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ (finish auxSeed1)) 967 992 48716 2901 431520) 17 167726210485573591 := ⟨r5,145,430,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨340,112⟩ (finish auxSeed1)) 992 221922596653662757 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ (finish auxSeed1)) 967 992 48716 2901 431520) := schedule (strip auxSeed1 ⟨340,112⟩ (finish auxSeed1)) 992 221922596653662757 47698126351769341 [⟨22,22018607,211981361278658847⟩,⟨17,100000000,167726210485573591⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨340,112⟩ (finish auxSeed1)) 967 992 48716 2901 431520) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 967 992 48716 2901 431520 221922596653662757 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨340,112⟩ sched1_0 (WindowCoverSemantic.last ⟨340,112⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4700,2095385,2132608⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 967 992 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4340,1428,212740,4700,17,883,424,750,923,714,1428,5⟩,871,883,753,7,7,0,3514,245552,2809307,167292,2488148,148167,8823,⟨3948,6,724,94,43,77,13,148,31,3004800840075,652,203⟩,⟨66298,6,724,151,729,312,32,855,108,54,1758,408⟩,5994,1868,2286,204⟩
theorem ts6 : SoundFracSemi r6 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 967 992 g1 g1 g1loss 34953231870135801864 487440356942616264 40519338879613567752 603790739660586312 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 967 992 48716 2901 395808) 15 227340244362397827 := ⟨r6,133,459,t6,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨340,112⟩) 992 262779390822671246 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 967 992 48716 2901 395808) := schedule (strip auxSeed2 empty ⟨340,112⟩) 992 262779390822671246 1029736668303656 [⟨15,100000000,227340244362397827⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨340,112⟩) 967 992 48716 2901 395808) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,212740,4700,17,825,473,692,863,658,1316,5⟩,813,825,696,7,6,0,2753,152444,1994795,118788,1783006,106176,6322,⟨4353,6,667,88,51,75,14,156,33,3005800790075,627,195⟩,⟨73087,6,667,159,756,312,32,855,108,54,1806,424⟩,5753,1790,2500,222⟩
theorem ts7 : SoundFracSemi r7 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 967 992 g0 g0 g0loss 24975723116903313816 362603281685002776 29259204679275235488 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ (finish auxSeed2)) 967 992 48716 2901 395808) 22 256856613719989495 := ⟨r7,133,352,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,212740,4700,17,825,456,692,863,658,1316,5⟩,813,825,696,7,6,0,2962,164224,2094516,124726,1869101,111303,6628,⟨4146,6,667,87,49,80,13,150,32,3005400800076,627,191⟩,⟨69607,6,667,156,720,312,32,855,108,54,1788,418⟩,5729,1746,2440,217⟩
theorem ts8 : SoundFracSemi r8 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 967 992 g0 g0 g0loss 24975723116903313816 362603281685002776 29259204679275235488 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ (finish auxSeed2)) 967 992 48716 2901 395808) 21 241816773979382504 := ⟨r8,133,369,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,212740,4700,17,825,405,692,863,658,1316,5⟩,813,825,695,7,7,0,2859,199564,2393469,142529,2127206,126673,7543,⟨3628,6,667,87,43,71,13,141,30,3004800780071,606,189⟩,⟨60913,6,667,144,718,312,32,855,108,54,1716,394⟩,5480,1710,2282,203⟩
theorem ts9 : SoundFracSemi r9 992 48716 2901 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 967 992 48716 2901 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 967 992 g0 g0 g0loss 24975723116903313816 362603281685002776 29259204679275235488 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ (finish auxSeed2)) 967 992 48716 2901 395808) 18 207264853981587346 := ⟨r9,133,420,t9,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨340,112⟩ (finish auxSeed2)) 992 262779390822671246 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ (finish auxSeed2)) 967 992 48716 2901 395808) := schedule (strip auxSeed2 ⟨340,112⟩ (finish auxSeed2)) 992 262779390822671246 47698126351769341 [⟨22,4350452,256856613719989495⟩,⟨21,17540168,241816773979382504⟩,⟨18,100000000,207264853981587346⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨340,112⟩ (finish auxSeed2)) 967 992 48716 2901 395808) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
theorem f2 : windowSemantic d0 967 992 48716 2901 395808 262779390822671246 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨340,112⟩ sched2_0 (WindowCoverSemantic.last ⟨340,112⟩ sched2_1)⟩
def stops : List Stop := [⟨565440,86352019313674818,179387084094500893⟩,⟨431520,43816506754512954,221922596653662757⟩,⟨395808,2959712585504465,262779390822671246⟩]
theorem gate : doorsSemantic d0 967 992 48716 2901 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨454275000126170028289,345236203335754369,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 967 992 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 992 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[18427],[45608,44551],[57245,56581,45157]],[(0,395808),(395808,35712),(431520,12037),(443557,35712),(479269,12037),(491306,35712),(527018,12037),(539055,26385),(565440,9327),(574767,12037),(586804,26385),(613189,9327),(622516,12037),(634553,26385),(660938,9327),(670265,12037),(682302,26385),(708687,9327),(718014,12037),(730051,26385),(756436,9327),(765763,12037),(777800,26385),(804185,9327),(813512,12037),(825549,26385),(851934,9327),(861261,12037),(873298,26385),(899683,9327),(909010,12037),(921047,26385),(947432,9327),(956759,12037),(968796,26385),(995181,9327),(1004508,12037),(1016545,26385),(1042930,9327),(1052257,12037),(1064294,26385),(1090679,9327),(1100006,12037),(1112043,26385),(1138428,9327),(1147755,12037),(1159792,26385),(1186177,9327),(1195504,12037),(1207541,26385),(1233926,9327),(1243253,12037),(1255290,26385),(1281675,9327),(1291002,12037),(1303039,26385),(1329424,9327),(1338751,12037),(1350788,26385),(1377173,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 967 992 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 967 992 48716 2901 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan967to992

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan707to732
theorem fp : FracPrice 707 48456 2121 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,155540,588976,588976⟩
def g1 : Grid := ⟨4890,1608,3594,⟨2648478175,15010445436350,5537476893620,197010592137024288⟩,32794601075460⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 194665910488157424
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5170,1913341,1954573⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 707 732 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4890 1608 1140 155540 37924566925039277328 := approveClipFast 4890 1608 1140 155540 0 2061 3633 37924566925039277328 (by decide +kernel)
theorem e1 : Band.Earn 4890 1608 1140 5170 769145884474797864 := approveClipFast 4890 1608 1140 5170 0 1889 3633 769145884474797864 (by decide +kernel)
theorem e2 : Band.Earn 4890 1608 804 155540 47499996008977497936 := approveClipFast 4890 1608 804 155540 129 1053 3969 47499996008977497936 (by decide +kernel)
theorem e3 : Band.Earn 4890 1608 804 5170 1056380723795444976 := approveClipFast 4890 1608 804 5170 129 1053 3969 1056380723795444976 (by decide +kernel)
def r0 : Suite := ⟨⟨4890,1608,155540,5170,23,1080,544,822,1140,804,1608,5⟩,1063,1080,828,11,10,0,3154,229594,5822198,254847,5152666,225540,9872,⟨2722,6,815,71,39,61,12,122,26,61,545,166⟩,⟨62185,6,815,144,783,312,32,855,108,54,1716,394⟩,4890,1608,2188,195⟩
theorem ts0 : SoundFracSemi r0 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 707 732 g1 g1 g1loss 37924566925039277328 769145884474797864 47499996008977497936 1056380723795444976 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨890,292⟩) 707 732 48456 2121 566568) 16 138952605398520872 := ⟨r0,258,536,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨4890,1608,155540,5170,23,1080,522,822,1140,804,1608,5⟩,1063,1080,827,11,10,0,2900,247698,6068963,265648,5364128,234796,10277,⟨2612,6,815,71,38,59,12,119,26,59,542,166⟩,⟨59657,6,815,141,768,312,32,855,108,54,1698,388⟩,4890,1608,2143,191⟩
theorem ts1 : SoundFracSemi r1 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 707 732 g1 g1 g1loss 37924566925039277328 769145884474797864 47499996008977497936 1056380723795444976 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨890,292⟩) 707 732 48456 2121 566568) 15 133412767097093082 := ⟨r1,258,558,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4890,1608,155540,5170,23,1080,511,822,1140,804,1608,5⟩,1063,1080,827,11,10,0,3004,256750,6192345,271049,5469859,239424,10480,⟨2560,6,815,71,37,66,11,118,26,65,541,166⟩,⟨58468,6,815,140,740,312,32,855,108,54,1692,386⟩,4890,1608,2122,189⟩
theorem ts2 : SoundFracSemi r2 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 707 732 g1 g1 g1loss 37924566925039277328 769145884474797864 47499996008977497936 1056380723795444976 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨890,292⟩) 707 732 48456 2121 566568) 14 130806412175661229 := ⟨r2,258,569,t2,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨890,292⟩) 732 187596058505355042 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨890,292⟩) 707 732 48456 2121 566568) := schedule (strip auxSeed0 empty ⟨890,292⟩) 732 187596058505355042 7465116502008698 [⟨16,5888760,138952605398520872⟩,⟨15,11813220,133412767097093082⟩,⟨14,100000000,130806412175661229⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨890,292⟩) 707 732 48456 2121 566568) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,leaf0_0_2,trivial⟩
theorem e4 : Band.Earn 4000 1316 960 155540 16519643506819207224 := approveClipFast 4000 1316 960 155540 0 1768 2944 16519643506819207224 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 960 5170 366068472855404184 := approveClipFast 4000 1316 960 5170 0 1768 2944 366068472855404184 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 155540 21338911958941641888 := approveClipFast 4000 1316 658 155540 105 862 3246 21338911958941641888 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 5170 517680903756983328 := approveClipFast 4000 1316 658 5170 105 862 3246 517680903756983328 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1316,155540,5170,23,908,486,697,960,658,1316,5⟩,891,908,703,8,8,0,2046,147961,3065947,134201,2789711,122110,5344,⟨2832,6,667,77,38,63,12,127,27,3004200690063,538,167⟩,⟨64693,6,667,147,792,312,32,855,108,54,1734,400⟩,4831,1500,2467,216⟩
theorem ts3 : SoundFracSemi r3 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 707 732 g0 g0 g0loss 16519643506819207224 366068472855404184 21338911958941641888 517680903756983328 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨890,292⟩ (finish auxSeed0)) 707 732 48456 2121 566568) 21 158496586917990497 := ⟨r3,211,422,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4000,1316,155540,5170,23,908,429,652,960,658,1316,5⟩,891,908,658,10,10,0,2021,146257,4308264,188579,3841489,168148,7360,⟨2016,6,667,63,33,53,11,106,23,3003400600053,463,141⟩,⟨46038,6,667,124,664,312,32,855,108,54,1596,354⟩,4000,1316,2081,184⟩
theorem ts4 : SoundFracSemi r4 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 707 732 g0 g0 g0loss 16519643506819207224 366068472855404184 21338911958941641888 517680903756983328 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨890,292⟩ (finish auxSeed0)) 707 732 48456 2121 566568) 17 102943312987781813 := ⟨r4,256,512,t4,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨890,292⟩ (finish auxSeed0)) 732 187596058505355042 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨890,292⟩ (finish auxSeed0)) 707 732 48456 2121 566568) := schedule (strip auxSeed0 ⟨890,292⟩ (finish auxSeed0)) 732 187596058505355042 77569571187175940 [⟨21,18350701,158496586917990497⟩,⟨17,100000000,102943312987781813⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨890,292⟩ (finish auxSeed0)) 707 732 48456 2121 566568) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 707 732 48456 2121 566568 187596058505355042 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨890,292⟩ sched0_0 (WindowCoverSemantic.last ⟨890,292⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,5170,1913341,1954573⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 707 732 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r5 : Suite := ⟨⟨4890,1608,155540,5170,23,1080,522,892,1140,804,1608,5⟩,1063,1080,896,8,7,0,3210,331269,4306742,188513,3909167,171110,7489,⟨3680,6,815,94,40,72,13,142,30,3004400850072,649,203⟩,⟨84067,6,815,170,824,312,32,855,108,54,1872,446⟩,6103,1910,2544,224⟩
theorem ts5 : SoundFracSemi r5 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 707 732 g1 g1 g1loss 37924566925039277328 769145884474797864 47499996008977497936 1056380723795444976 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨890,292⟩) 707 732 48456 2121 412848) 15 210950006715230845 := ⟨r5,188,558,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4890,1608,155540,5170,23,1080,511,892,1140,804,1608,5⟩,1063,1080,896,8,7,0,3305,341091,4394298,192345,3986220,174483,7637,⟨3607,6,815,94,39,70,13,140,30,3004300850070,647,201⟩,⟨82392,6,815,169,799,312,32,855,108,54,1866,444⟩,6070,1886,2519,222⟩
theorem ts6 : SoundFracSemi r6 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 707 732 g1 g1 g1loss 37924566925039277328 769145884474797864 47499996008977497936 1056380723795444976 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨890,292⟩) 707 732 48456 2121 412848) 14 205317015179854675 := ⟨r6,188,569,t6,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨890,292⟩) 732 231566159378957116 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨890,292⟩) 707 732 48456 2121 412848) := schedule (strip auxSeed1 empty ⟨890,292⟩) 732 231566159378957116 8954130218351742 [⟨15,6257659,210950006715230845⟩,⟨14,100000000,205317015179854675⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨890,292⟩) 707 732 48456 2121 412848) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,155540,5170,23,908,509,720,960,658,1316,5⟩,891,908,726,7,7,0,2113,152836,2549146,111580,2350273,102875,4503,⟨3406,6,667,87,40,67,13,137,29,3004500780067,602,189⟩,⟨77808,6,667,161,885,312,32,855,108,54,1818,428⟩,5636,1770,2706,235⟩
theorem ts7 : SoundFracSemi r7 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 707 732 g0 g0 g0loss 16519643506819207224 366068472855404184 21338911958941641888 517680903756983328 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨890,292⟩ (finish auxSeed1)) 707 732 48456 2121 412848) 22 212799391698094568 := ⟨r7,188,399,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,155540,5170,23,908,429,720,960,658,1316,5⟩,891,908,724,8,7,0,2046,210510,3082866,134942,2821392,123497,5405,⟨2817,6,667,77,37,63,12,126,26,3004200690063,537,167⟩,⟨64338,6,667,148,738,312,32,855,108,54,1740,402⟩,4848,1508,2460,215⟩
theorem ts8 : SoundFracSemi r8 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 707 732 g0 g0 g0loss 16519643506819207224 366068472855404184 21338911958941641888 517680903756983328 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨890,292⟩ (finish auxSeed1)) 707 732 48456 2121 412848) 18 156793059316145322 := ⟨r8,188,479,t8,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨890,292⟩ (finish auxSeed1)) 732 231566159378957116 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨890,292⟩ (finish auxSeed1)) 707 732 48456 2121 412848) := schedule (strip auxSeed1 ⟨890,292⟩ (finish auxSeed1)) 732 231566159378957116 67885328676012937 [⟨22,17540168,212799391698094568⟩,⟨18,100000000,156793059316145322⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨890,292⟩ (finish auxSeed1)) 707 732 48456 2121 412848) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 707 732 48456 2121 412848 231566159378957116 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨890,292⟩ sched1_0 (WindowCoverSemantic.last ⟨890,292⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,5170,1913341,1954573⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 707 732 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r9 : Suite := ⟨⟨4890,1608,155540,5170,23,1080,522,906,1140,804,1608,5⟩,1063,1080,910,7,6,0,3382,349160,3954297,173086,3618175,158373,6932,⟨4008,6,815,105,39,78,13,150,31,3004300950076,717,223⟩,⟨91559,6,815,182,775,315,33,881,112,56,1970,474⟩,7000,2178,2656,233⟩
theorem ts9 : SoundFracSemi r9 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 707 732 g1 g1 g1loss 37924566925039277328 769145884474797864 47499996008977497936 1056380723795444976 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨890,292⟩) 707 732 48456 2121 382104) 15 252970962055836346 := ⟨r9,174,558,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4890,1608,155540,5170,23,1080,511,906,1140,804,1608,5⟩,1063,1080,910,7,6,0,3478,359136,4034688,176605,3689492,161495,7068,⟨3928,6,815,105,38,76,13,147,31,3004300940075,708,223⟩,⟨89735,6,815,180,770,309,33,873,111,55,1950,469⟩,6893,2172,2629,231⟩
theorem ts10 : SoundFracSemi r10 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 707 732 g1 g1 g1loss 37924566925039277328 769145884474797864 47499996008977497936 1056380723795444976 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨890,292⟩) 707 732 48456 2121 382104) 14 246499311723012841 := ⟨r10,174,569,t10,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨890,292⟩) 732 264515181497139878 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨890,292⟩) 707 732 48456 2121 382104) := schedule (strip auxSeed2 empty ⟨890,292⟩) 732 264515181497139878 8954130218351742 [⟨15,6257659,252970962055836346⟩,⟨14,100000000,246499311723012841⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨890,292⟩) 707 732 48456 2121 382104) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def r11 : Suite := ⟨⟨4000,1316,155540,5170,23,908,532,734,960,658,1316,5⟩,891,908,740,7,6,0,2065,149190,2199641,96281,2049951,89729,3927,⟨3947,6,667,87,47,76,13,148,31,3005300780075,613,191⟩,⟨90172,6,667,174,920,311,33,876,111,55,1917,457⟩,5824,1816,2913,252⟩
theorem ts11 : SoundFracSemi r11 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 707 732 g0 g0 g0loss 16519643506819207224 366068472855404184 21338911958941641888 517680903756983328 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨890,292⟩ (finish auxSeed2)) 707 732 48456 2121 382104) 23 249521270147672850 := ⟨r11,174,376,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨4000,1316,155540,5170,23,908,509,734,960,658,1316,5⟩,891,908,739,7,6,0,1954,166093,2340536,102449,2175322,95217,4167,⟨3710,6,667,87,44,72,13,143,31,3004900780072,608,191⟩,⟨84743,6,667,169,878,312,32,855,108,54,1866,444⟩,5754,1808,2824,245⟩
theorem ts12 : SoundFracSemi r12 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 707 732 g0 g0 g0loss 16519643506819207224 366068472855404184 21338911958941641888 517680903756983328 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨890,292⟩ (finish auxSeed2)) 707 732 48456 2121 382104) 22 233597259976615033 := ⟨r12,174,399,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨4000,1316,155540,5170,23,908,429,734,960,658,1316,5⟩,891,908,738,7,6,0,2185,224887,2830578,123899,2611372,114304,5003,⟨3068,6,667,86,36,68,12,131,28,3004100770068,590,185⟩,⟨70072,6,667,156,733,312,32,855,108,54,1788,418⟩,5498,1724,2568,223⟩
theorem ts13 : SoundFracSemi r13 732 48456 2121 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 707 732 48456 2121 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 707 732 g0 g0 g0loss 16519643506819207224 366068472855404184 21338911958941641888 517680903756983328 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨890,292⟩ (finish auxSeed2)) 707 732 48456 2121 382104) 18 187271562405747462 := ⟨r13,174,479,t13,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨890,292⟩ (finish auxSeed2)) 732 264515181497139878 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨890,292⟩ (finish auxSeed2)) 707 732 48456 2121 382104) := schedule (strip auxSeed2 ⟨890,292⟩ (finish auxSeed2)) 732 264515181497139878 59748321325307394 [⟨23,4168982,249521270147672850⟩,⟨22,21081349,233597259976615033⟩,⟨18,100000000,187271562405747462⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨890,292⟩ (finish auxSeed2)) 707 732 48456 2121 382104) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
theorem f2 : windowSemantic d0 707 732 48456 2121 382104 264515181497139878 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨890,292⟩ sched2_0 (WindowCoverSemantic.last ⟨890,292⟩ sched2_1)⟩
def stops : List Stop := [⟨566568,78143044902820669,187596058505355042⟩,⟨412848,34172944029218595,231566159378957116⟩,⟨382104,1223921911035833,264515181497139878⟩]
theorem gate : doorsSemantic d0 707 732 48456 2121 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨452488145728655107009,343878411240378289,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 707 732 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 732 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[13684],[42017,41506],[55435,55143,45722]],[(0,382104),(382104,30744),(412848,17005),(429853,30744),(460597,17005),(477602,30744),(508346,17005),(525351,30744),(556095,10473),(566568,6532),(573100,30744),(603844,10473),(614317,6532),(620849,30744),(651593,10473),(662066,6532),(668598,30744),(699342,10473),(709815,6532),(716347,30744),(747091,10473),(757564,6532),(764096,30744),(794840,10473),(805313,6532),(811845,30744),(842589,10473),(853062,6532),(859594,30744),(890338,10473),(900811,6532),(907343,30744),(938087,10473),(948560,6532),(955092,30744),(985836,10473),(996309,6532),(1002841,30744),(1033585,10473),(1044058,6532),(1050590,30744),(1081334,10473),(1091807,6532),(1098339,30744),(1129083,10473),(1139556,6532),(1146088,30744),(1176832,10473),(1187305,6532),(1193837,30744),(1224581,10473),(1235054,6532),(1241586,30744),(1272330,10473),(1282803,6532),(1289335,30744),(1320079,10473),(1330552,6532),(1337084,30744),(1367828,10473),(1378301,6532),(1384833,30744),(1415577,10473),(1426050,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 707 732 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 707 732 48456 2121 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan707to732

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3326to3350
theorem fp : FracPrice 3326 51075 9978 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3880,1278,2852,⟨1327923200,5972922982400,2206415266560,62184075296769024⟩,13047176486268⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 61440956673148536
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1120000,573205,573205⟩
def g1 : Grid := ⟨3880,1136,2828,⟨1072620193,4753544474904,1589364853512,51164008615382208⟩,10555156570212⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3880 1136 568 1120000 117013123956901094712 := approveClipFast 3880 1136 568 1120000 97 737 3229 117013123956901094712 (by decide +kernel)
def g2 : Grid := ⟨3880,1156,2831,⟨1107301023,4917616928394,1668889449642,52672190496327264⟩,10888943859000⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5049,5519630,5555281⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3326 3350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3880 1278 675 1120000 133911146128948193520 := approveClipFast 3880 1278 675 1120000 73 912 3112 133911146128948193520 (by decide +kernel)
theorem e5 : Band.Earn 3880 1278 675 5049 435048851385842688 := approveClipFast 3880 1278 675 5049 73 912 3112 435048851385842688 (by decide +kernel)
theorem e6 : Band.Earn 3880 1156 578 1120000 119910319889870838816 := approveClipFast 3880 1156 578 1120000 97 737 3218 119910319889870838816 (by decide +kernel)
theorem e7 : Band.Earn 3880 1156 578 5049 394179922998886464 := approveClipFast 3880 1156 578 5049 97 737 3218 394179922998886464 (by decide +kernel)
def r1 : Suite := ⟨⟨3880,1278,1120000,5049,6,679,342,609,675,578,1156,6⟩,672,673,611,12,11,1,18818,163463,2732142,533750,4355813,850950,166241,⟨2907,6,647,54,58,65,12,114,32,4006700480016,402,131⟩,⟨14877,6,647,77,269,191,16,288,67,34,747,219⟩,6039,1968,1185,98⟩
theorem ts1 : SoundFracSemi r1 3350 51075 9978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3326 3350 51075 9978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3326 3350 g0 g2 g0loss 133911146128948193520 435048851385842688 119910319889870838816 394179922998886464 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1719,706⟩) 3326 3350 51075 9978 703500) 42 113418877205944665 := ⟨r1,70,337,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1719,706⟩) 3350 119691332297207083 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1719,706⟩) 3326 3350 51075 9978 703500) := schedule (strip auxSeed1 empty ⟨1719,706⟩) 3350 119691332297207083 1804063401683595 [⟨42,100000000,113418877205944665⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1719,706⟩) 3326 3350 51075 9978 703500) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 703500) 42 113418877205944665 := ⟨r1,70,337,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 119691332297207083 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 703500) := schedule (strip auxSeed1 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 119691332297207083 3608126802685362 [⟨42,100000000,113418877205944665⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 703500) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2799,1022⟩ (finish auxSeed1)) 3326 3350 51075 9978 703500) 42 113418877205944665 := ⟨r1,70,337,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2799,1022⟩ (finish auxSeed1)) 3350 119691332297207083 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2799,1022⟩ (finish auxSeed1)) 3326 3350 51075 9978 703500) := schedule (strip auxSeed1 ⟨2799,1022⟩ (finish auxSeed1)) 3350 119691332297207083 5413860632762130 [⟨42,100000000,113418877205944665⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2799,1022⟩ (finish auxSeed1)) 3326 3350 51075 9978 703500) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3326 3350 51075 9978 703500 119691332297207083 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1719,706⟩ sched1_0 (WindowCoverSemantic.more ⟨1719,706⟩ ⟨2799,1022⟩ sched1_1 (WindowCoverSemantic.last ⟨2799,1022⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4775,5373943,5408543⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3326 3350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3880 1278 663 1120000 135047461852750598064 := approveClipFast 3880 1278 663 1120000 73 912 3124 135047461852750598064 (by decide +kernel)
theorem e9 : Band.Earn 3880 1278 663 4775 406574557675917264 := approveClipFast 3880 1278 663 4775 73 912 3124 406574557675917264 (by decide +kernel)
theorem e10 : Band.Earn 3880 1156 578 4775 364808746731119616 := approveClipFast 3880 1156 578 4775 97 737 3218 364808746731119616 (by decide +kernel)
def r2 : Suite := ⟨⟨3880,1278,1120000,4775,6,672,341,609,663,578,1156,6⟩,668,672,611,11,11,0,18888,164073,2520508,492405,2520508,522947,102162,⟨3151,6,647,59,57,94,10,136,28,3006300540014,457,139⟩,⟨16126,6,647,79,291,187,17,287,69,35,758,225⟩,4385,1334,1200,123⟩
theorem ts2 : SoundFracSemi r2 3350 51075 9978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3326 3350 51075 9978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3326 3350 g0 g2 g0loss 135047461852750598064 406574557675917264 119910319889870838816 364808746731119616 g0ok g2ok g0lossok fp e8 e9 e6 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1719,706⟩) 3326 3350 51075 9978 633150) 40 139053652578233785 := ⟨r2,63,331,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1719,706⟩) 3350 145740963358005582 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1719,706⟩) 3326 3350 51075 9978 633150) := schedule (strip auxSeed2 empty ⟨1719,706⟩) 3350 145740963358005582 2081160587885515 [⟨40,100000000,139053652578233785⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1719,706⟩) 3326 3350 51075 9978 633150) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 633150) 40 139053652578233785 := ⟨r2,63,331,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 145740963358005582 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 633150) := schedule (strip auxSeed2 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 145740963358005582 4162321174984476 [⟨40,100000000,139053652578233785⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 633150) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2799,1022⟩ (finish auxSeed2)) 3326 3350 51075 9978 633150) 40 139053652578233785 := ⟨r2,63,331,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2799,1022⟩ (finish auxSeed2)) 3350 145740963358005582 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2799,1022⟩ (finish auxSeed2)) 3326 3350 51075 9978 633150) := schedule (strip auxSeed2 ⟨2799,1022⟩ (finish auxSeed2)) 3350 145740963358005582 6245408762627046 [⟨40,100000000,139053652578233785⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2799,1022⟩ (finish auxSeed2)) 3326 3350 51075 9978 633150) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3326 3350 51075 9978 633150 145740963358005582 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1719,706⟩ sched2_0 (WindowCoverSemantic.more ⟨1719,706⟩ ⟨2799,1022⟩ sched2_1 (WindowCoverSemantic.last ⟨2799,1022⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4581,5260256,5294036⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3326 3350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3880 1278 671 1120000 134293198379265853704 := approveClipFast 3880 1278 671 1120000 73 912 3116 134293198379265853704 (by decide +kernel)
theorem e12 : Band.Earn 3880 1278 671 4581 380409571859453640 := approveClipFast 3880 1278 671 4581 73 912 3116 380409571859453640 (by decide +kernel)
theorem e13 : Band.Earn 3880 1136 568 4581 335942031316181544 := approveClipFast 3880 1136 568 4581 97 737 3229 335942031316181544 (by decide +kernel)
def r3 : Suite := ⟨⟨3880,1278,1120000,4581,6,666,331,608,671,568,1136,6⟩,662,666,610,10,10,0,19485,169285,2314400,452140,2314400,482956,94350,⟨3431,6,647,63,58,91,11,136,31,4006500570015,475,149⟩,⟨17562,6,647,83,298,229,16,311,70,35,806,234⟩,4605,1446,1227,125⟩
theorem ts3 : SoundFracSemi r3 3350 51075 9978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3326 3350 51075 9978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3326 3350 g0 g1 g0loss 134293198379265853704 380409571859453640 117013123956901094712 335942031316181544 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1719,706⟩) 3326 3350 51075 9978 582900) 37 152679740404717065 := ⟨r3,58,335,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1719,706⟩) 3350 161012125559510048 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1719,706⟩) 3326 3350 51075 9978 582900) := schedule (strip auxSeed3 empty ⟨1719,706⟩) 3350 161012125559510048 2614004754294678 [⟨37,100000000,152679740404717065⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1719,706⟩) 3326 3350 51075 9978 582900) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 582900) 37 152679740404717065 := ⟨r3,58,335,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 161012125559510048 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 582900) := schedule (strip auxSeed3 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 161012125559510048 5228009507601418 [⟨37,100000000,152679740404717065⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 582900) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2799,1022⟩ (finish auxSeed3)) 3326 3350 51075 9978 582900) 37 152679740404717065 := ⟨r3,58,335,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2799,1022⟩ (finish auxSeed3)) 3350 161012125559510048 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2799,1022⟩ (finish auxSeed3)) 3326 3350 51075 9978 582900) := schedule (strip auxSeed3 ⟨2799,1022⟩ (finish auxSeed3)) 3350 161012125559510048 7844434635679739 [⟨37,100000000,152679740404717065⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2799,1022⟩ (finish auxSeed3)) 3326 3350 51075 9978 582900) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3326 3350 51075 9978 582900 161012125559510048 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1719,706⟩ sched3_0 (WindowCoverSemantic.more ⟨1719,706⟩ ⟨2799,1022⟩ sched3_1 (WindowCoverSemantic.last ⟨2799,1022⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4399,5144488,5177432⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3326 3350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3880 1278 663 1120000 135018405884076231096 := approveClipFast 3880 1278 663 1120000 97 912 3124 135018405884076231096 (by decide +kernel)
theorem e15 : Band.Earn 3880 1278 663 4399 361106895682978200 := approveClipFast 3880 1278 663 4399 97 912 3124 361106895682978200 (by decide +kernel)
theorem e16 : Band.Earn 3880 1156 578 4399 324503774918417664 := approveClipFast 3880 1156 578 4399 97 737 3218 324503774918417664 (by decide +kernel)
def r4 : Suite := ⟨⟨3880,1278,1120000,4399,6,660,329,608,663,578,1156,6⟩,656,660,610,9,8,0,19625,170502,2014284,393510,2014284,424028,82838,⟨3942,6,647,70,60,103,11,153,31,4006500650015,540,161⟩,⟨20178,6,647,95,278,236,17,326,72,36,893,260⟩,5360,1598,1289,131⟩
theorem ts4 : SoundFracSemi r4 3350 51075 9978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3326 3350 51075 9978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3326 3350 g0 g2 g0loss 135018405884076231096 361106895682978200 119910319889870838816 324503774918417664 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1719,706⟩) 3326 3350 51075 9978 522600) 36 184774001080638311 := ⟨r4,52,331,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1719,706⟩) 3350 193777336838083407 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1719,706⟩) 3326 3350 51075 9978 522600) := schedule (strip auxSeed4 empty ⟨1719,706⟩) 3350 193777336838083407 2831730971070965 [⟨36,100000000,184774001080638311⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1719,706⟩) 3326 3350 51075 9978 522600) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 522600) 36 184774001080638311 := ⟨r4,52,331,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 193777336838083407 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 522600) := schedule (strip auxSeed4 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 193777336838083407 5663461941071704 [⟨36,100000000,184774001080638311⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 522600) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2799,1022⟩ (finish auxSeed4)) 3326 3350 51075 9978 522600) 36 184774001080638311 := ⟨r4,52,331,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2799,1022⟩ (finish auxSeed4)) 3350 193777336838083407 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2799,1022⟩ (finish auxSeed4)) 3326 3350 51075 9978 522600) := schedule (strip auxSeed4 ⟨2799,1022⟩ (finish auxSeed4)) 3350 193777336838083407 8497814884192814 [⟨36,100000000,184774001080638311⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2799,1022⟩ (finish auxSeed4)) 3326 3350 51075 9978 522600) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3326 3350 51075 9978 522600 193777336838083407 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1719,706⟩ sched4_0 (WindowCoverSemantic.more ⟨1719,706⟩ ⟨2799,1022⟩ sched4_1 (WindowCoverSemantic.last ⟨2799,1022⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4218,5019450,5051492⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3326 3350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3880 1278 655 1120000 135805604881241326680 := approveClipFast 3880 1278 655 1120000 97 912 3132 135805604881241326680 (by decide +kernel)
theorem e18 : Band.Earn 3880 1278 655 4218 341856293315229144 := approveClipFast 3880 1278 655 4218 97 912 3132 341856293315229144 (by decide +kernel)
theorem e19 : Band.Earn 3880 1156 578 4218 305101647529856352 := approveClipFast 3880 1156 578 4218 97 737 3218 305101647529856352 (by decide +kernel)
def r5 : Suite := ⟨⟨3880,1278,1120000,4218,6,654,327,608,655,578,1156,7⟩,650,654,609,8,8,0,13108,171720,1727416,337467,1727416,367264,71748,⟨4597,6,647,77,63,101,12,159,34,4006900710017,582,177⟩,⟨23529,6,647,99,323,223,19,337,81,41,928,277⟩,5896,1794,1363,138⟩
theorem ts5 : SoundFracSemi r5 3350 51075 9978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3326 3350 51075 9978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3326 3350 g0 g2 g0loss 135805604881241326680 341856293315229144 119910319889870838816 305101647529856352 g0ok g2ok g0lossok fp e17 e18 e6 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1719,706⟩) 3326 3350 51075 9978 462300) 34 224624026869619632 := ⟨r5,46,327,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1719,706⟩) 3350 235208156079250300 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1719,706⟩) 3326 3350 51075 9978 462300) := schedule (strip auxSeed5 empty ⟨1719,706⟩) 3350 235208156079250300 3345438341169856 [⟨34,100000000,224624026869619632⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1719,706⟩) 3326 3350 51075 9978 462300) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 462300) 34 224624026869619632 := ⟨r5,46,327,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 235208156079250300 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 462300) := schedule (strip auxSeed5 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 235208156079250300 6690876681075336 [⟨34,100000000,224624026869619632⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 462300) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2799,1022⟩ (finish auxSeed5)) 3326 3350 51075 9978 462300) 34 224624026869619632 := ⟨r5,46,327,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2799,1022⟩ (finish auxSeed5)) 3350 235208156079250300 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2799,1022⟩ (finish auxSeed5)) 3326 3350 51075 9978 462300) := schedule (strip auxSeed5 ⟨2799,1022⟩ (finish auxSeed5)) 3350 235208156079250300 10039412649073321 [⟨34,100000000,224624026869619632⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2799,1022⟩ (finish auxSeed5)) 3326 3350 51075 9978 462300) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3326 3350 51075 9978 462300 235208156079250300 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1719,706⟩ sched5_0 (WindowCoverSemantic.more ⟨1719,706⟩ ⟨2799,1022⟩ sched5_1 (WindowCoverSemantic.last ⟨2799,1022⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4106,4936558,4968002⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3326 3350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3880 1278 651 1120000 136194213321545914008 := approveClipFast 3880 1278 651 1120000 97 912 3136 136194213321545914008 (by decide +kernel)
theorem e21 : Band.Earn 3880 1278 651 4106 329504172727399416 := approveClipFast 3880 1278 651 4106 97 912 3136 329504172727399416 (by decide +kernel)
theorem e22 : Band.Earn 3880 1156 578 4106 293095911245221728 := approveClipFast 3880 1156 578 4106 97 737 3218 293095911245221728 (by decide +kernel)
def r6 : Suite := ⟨⟨3880,1278,1120000,4106,6,650,325,608,651,578,1156,7⟩,646,650,609,8,7,0,13201,172938,1544123,301659,1544123,331679,64796,⟨5143,6,647,78,70,98,13,165,36,4007600730018,600,181⟩,⟨26322,6,647,108,321,248,19,356,85,42,1001,299⟩,6122,1848,1422,144⟩
theorem ts6 : SoundFracSemi r6 3350 51075 9978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3326 3350 51075 9978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3326 3350 g0 g2 g0loss 136194213321545914008 329504172727399416 119910319889870838816 293095911245221728 g0ok g2ok g0lossok fp e20 e21 e6 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1719,706⟩) 3326 3350 51075 9978 422100) 33 251014313382354100 := ⟨r6,42,325,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1719,706⟩) 3350 262532509402530876 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1719,706⟩) 3326 3350 51075 9978 422100) := schedule (strip auxSeed6 empty ⟨1719,706⟩) 3350 262532509402530876 3649391127561001 [⟨33,100000000,251014313382354100⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1719,706⟩) 3326 3350 51075 9978 422100) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 422100) 33 251014313382354100 := ⟨r6,42,325,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 262532509402530876 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 422100) := schedule (strip auxSeed6 ⟨1719,706⟩ ⟨2799,1022⟩) 3350 262532509402530876 7298782253742750 [⟨33,100000000,251014313382354100⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1719,706⟩ ⟨2799,1022⟩) 3326 3350 51075 9978 422100) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2799,1022⟩ (finish auxSeed6)) 3326 3350 51075 9978 422100) 33 251014313382354100 := ⟨r6,42,325,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2799,1022⟩ (finish auxSeed6)) 3350 262532509402530876 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2799,1022⟩ (finish auxSeed6)) 3326 3350 51075 9978 422100) := schedule (strip auxSeed6 ⟨2799,1022⟩ (finish auxSeed6)) 3350 262532509402530876 10951552445782074 [⟨33,100000000,251014313382354100⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2799,1022⟩ (finish auxSeed6)) 3326 3350 51075 9978 422100) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3326 3350 51075 9978 422100 262532509402530876 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1719,706⟩ sched6_0 (WindowCoverSemantic.more ⟨1719,706⟩ ⟨2799,1022⟩ sched6_1 (WindowCoverSemantic.last ⟨2799,1022⟩ sched6_2))⟩
def stops : List Stop := [⟨703500,146449709618372628,119691332297207083⟩,⟨633150,120400078557574129,145740963358005582⟩,⟨582900,105128916356069663,161012125559510048⟩,⟨522600,72363705077496304,193777336838083407⟩,⟨462300,30932885836329411,235208156079250300⟩,⟨422100,3608532513048835,262532509402530876⟩]
theorem gate : doorsSemantic d0 3326 3350 51075 9978 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨430439817274808471677,336847253575161043,1001147,[]⟩
theorem fit : fitAllPlus d0 g0loss 3326 3350 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3350 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20056],[41316,39632],[54931,53998,45569],[62248,61524,55393,42121],[65139,64479,58976,47885,32600],[69551,68973,64242,55365,45528,39002]],[(0,422100),(422100,47749),(469849,47749),(517598,5002),(522600,42747),(565347,5002),(570349,12551),(582900,30196),(613096,20054),(633150,27695),(660845,42655),(703500,5094),(708594,47749),(756343,47749),(804092,47749),(851841,47749),(899590,190996),(1090586,2130962731)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3326 3350 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3326 3350 51075 9978 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3326to3350

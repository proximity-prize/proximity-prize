import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3476to3500
theorem fp : FracPrice 3476 51225 10428 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3930,1294,2889,⟨1378964736,6282135105120,2319941895840,66252204972189504⟩,13726909096236⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 65460972221732736
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1170000,581295,581295⟩
def g1 : Grid := ⟨3930,1154,2864,⟨1120517736,5031571471990,1686526501760,54809160135254352⟩,11158539907116⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5148,5834425,5870654⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3476 3500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3930 1294 685 1170000 146924422209806274864 := approveClipFast 3930 1294 685 1170000 38 905 3151 146924422209806274864 (by decide +kernel)
theorem e1 : Band.Earn 3930 1294 685 5148 467008355486889360 := approveClipFast 3930 1294 685 5148 39 905 3151 467008355486889360 (by decide +kernel)
theorem e2 : Band.Earn 3930 1154 577 1170000 129188634734591368920 := approveClipFast 3930 1154 577 1170000 95 746 3269 129188634734591368920 (by decide +kernel)
theorem e3 : Band.Earn 3930 1154 577 5148 415721789287834752 := approveClipFast 3930 1154 577 5148 97 746 3269 415721789287834752 (by decide +kernel)
def r0 : Suite := ⟨⟨3930,1294,1170000,5148,5,686,344,615,685,577,1154,6⟩,680,681,617,13,12,1,20941,167535,3024830,615772,4773827,971819,197835,⟨2727,6,655,51,58,70,11,127,26,4006400470070,406,123⟩,⟨13391,6,655,72,264,157,17,268,57,28,697,199⟩,6017,1824,1128,94⟩
theorem ts0 : SoundFracSemi r0 3500 51225 10428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3476 3500 51225 10428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3476 3500 g0 g1 g0loss 146924422209806274864 467008355486889360 129188634734591368920 415721789287834752 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1741,716⟩) 3476 3500 51225 10428 745500) 44 104615961501257514 := ⟨r0,71,342,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1741,716⟩) 3500 110882082761211517 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1741,716⟩) 3476 3500 51225 10428 745500) := schedule (strip auxSeed0 empty ⟨1741,716⟩) 3500 110882082761211517 1638282139787809 [⟨44,100000000,104615961501257514⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1741,716⟩) 3476 3500 51225 10428 745500) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 745500) 44 104615961501257514 := ⟨r0,71,342,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 110882082761211517 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 745500) := schedule (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 110882082761211517 3276564278979390 [⟨44,100000000,104615961501257514⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 745500) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3476 3500 51225 10428 745500) 44 104615961501257514 := ⟨r0,71,342,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3500 110882082761211517 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3476 3500 51225 10428 745500) := schedule (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3500 110882082761211517 4916343933837509 [⟨44,100000000,104615961501257514⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3476 3500 51225 10428 745500) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3476 3500 51225 10428 745500 110882082761211517 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched0_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched0_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5026,5769613,5805395⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3476 3500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3930 1294 683 1170000 147164324507982725472 := approveClipFast 3930 1294 683 1170000 46 897 3153 147164324507982725472 (by decide +kernel)
theorem e5 : Band.Earn 3930 1294 683 5026 452621853254672136 := approveClipFast 3930 1294 683 5026 47 897 3153 452621853254672136 (by decide +kernel)
theorem e6 : Band.Earn 3930 1154 577 5026 402234873883732368 := approveClipFast 3930 1154 577 5026 97 746 3269 402234873883732368 (by decide +kernel)
def r1 : Suite := ⟨⟨3930,1294,1170000,5026,5,683,342,615,683,577,1154,6⟩,676,678,617,12,12,1,21094,168767,2805290,571079,5195557,1057672,215313,⟨2940,6,655,55,57,75,11,136,25,3006300510075,439,131⟩,⟨14439,6,655,74,282,153,18,280,59,29,721,205⟩,7733,2308,1158,89⟩
theorem ts1 : SoundFracSemi r1 3500 51225 10428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3476 3500 51225 10428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3476 3500 g0 g1 g0loss 147164324507982725472 452621853254672136 129188634734591368920 402234873883732368 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1741,716⟩) 3476 3500 51225 10428 714000) 43 114335722786744178 := ⟨r1,68,341,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1741,716⟩) 3500 120721835026777462 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1741,716⟩) 3476 3500 51225 10428 714000) := schedule (strip auxSeed1 empty ⟨1741,716⟩) 3500 120721835026777462 1752541087389229 [⟨43,100000000,114335722786744178⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1741,716⟩) 3476 3500 51225 10428 714000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 714000) 43 114335722786744178 := ⟨r1,68,341,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 120721835026777462 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 714000) := schedule (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 120721835026777462 3505082174140648 [⟨43,100000000,114335722786744178⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 714000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3476 3500 51225 10428 714000) 43 114335722786744178 := ⟨r1,68,341,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3500 120721835026777462 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3476 3500 51225 10428 714000) := schedule (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3500 120721835026777462 5259225218009755 [⟨43,100000000,114335722786744178⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3476 3500 51225 10428 714000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3476 3500 51225 10428 714000 120721835026777462 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched1_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched1_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4762,5617998,5652733⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3476 3500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3930 1294 673 1170000 148171166955121801680 := approveClipFast 3930 1294 673 1170000 53 892 3163 148171166955121801680 (by decide +kernel)
theorem e8 : Band.Earn 3930 1294 673 4762 423065809959706944 := approveClipFast 3930 1294 673 4762 53 892 3163 423065809959706944 (by decide +kernel)
theorem e9 : Band.Earn 3930 1154 577 4762 373050073337150160 := approveClipFast 3930 1154 577 4762 97 746 3269 373050073337150160 (by decide +kernel)
def r2 : Suite := ⟨⟨3930,1294,1170000,4762,5,676,340,615,673,577,1154,6⟩,670,671,616,11,10,1,14091,169999,2477043,504257,3971086,808403,164568,⟨3329,6,655,59,60,84,11,146,27,4006400560084,479,139⟩,⟨16353,6,655,82,272,172,18,304,61,30,793,223⟩,7411,2152,1199,99⟩
theorem ts2 : SoundFracSemi r2 3500 51225 10428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3476 3500 51225 10428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3476 3500 g0 g1 g0loss 148171166955121801680 423065809959706944 129188634734591368920 373050073337150160 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1741,716⟩) 3476 3500 51225 10428 640500) 41 134601125031106546 := ⟨r2,61,336,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1741,716⟩) 3500 141262312770476633 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1741,716⟩) 3476 3500 51225 10428 640500) := schedule (strip auxSeed2 empty ⟨1741,716⟩) 3500 141262312770476633 2015015386947469 [⟨41,100000000,134601125031106546⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1741,716⟩) 3476 3500 51225 10428 640500) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 640500) 41 134601125031106546 := ⟨r2,61,336,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 141262312770476633 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 640500) := schedule (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 141262312770476633 4030030773161604 [⟨41,100000000,134601125031106546⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 640500) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3476 3500 51225 10428 640500) 41 134601125031106546 := ⟨r2,61,336,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3500 141262312770476633 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3476 3500 51225 10428 640500) := schedule (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3500 141262312770476633 6046888038156557 [⟨41,100000000,134601125031106546⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3476 3500 51225 10428 640500) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3476 3500 51225 10428 640500 141262312770476633 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched2_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched2_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched2_2))⟩
def g2 : Grid := ⟨3930,1168,2867,⟨1145427075,5150938215150,1744391405640,55920454935579936⟩,11409614967780⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4607,5520887,5554952⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3476 3500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3930 1294 667 1170000 148793701504487887800 := approveClipFast 3930 1294 667 1170000 60 885 3169 148793701504487887800 (by decide +kernel)
theorem e11 : Band.Earn 3930 1294 667 4607 405660876677435736 := approveClipFast 3930 1294 667 4607 61 885 3169 405660876677435736 (by decide +kernel)
theorem e12 : Band.Earn 3930 1168 584 1170000 131389550124775208784 := approveClipFast 3930 1168 584 1170000 97 755 3261 131389550124775208784 (by decide +kernel)
theorem e13 : Band.Earn 3930 1168 584 4607 361781735999747832 := approveClipFast 3930 1168 584 4607 98 755 3261 361781735999747832 (by decide +kernel)
def r3 : Suite := ⟨⟨3930,1294,1170000,4607,5,671,338,615,667,584,1168,6⟩,667,671,616,11,10,0,14193,171230,2328386,473995,2328386,518860,105625,⟨3542,6,655,60,64,89,11,143,29,4006900560086,476,143⟩,⟨17397,6,655,84,285,167,19,319,62,30,820,228⟩,4602,1384,1217,123⟩
theorem ts3 : SoundFracSemi r3 3500 51225 10428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3476 3500 51225 10428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3476 3500 g0 g2 g0loss 148793701504487887800 405660876677435736 131389550124775208784 361781735999747832 g0ok g2ok g0lossok fp e10 e11 e12 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1741,716⟩) 3476 3500 51225 10428 588000) 39 153875089192648996 := ⟨r3,56,333,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1741,716⟩) 3500 161346490636745171 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1741,716⟩) 3476 3500 51225 10428 588000) := schedule (strip auxSeed3 empty ⟨1741,716⟩) 3500 161346490636745171 2332632187315064 [⟨39,100000000,153875089192648996⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1741,716⟩) 3476 3500 51225 10428 588000) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 588000) 39 153875089192648996 := ⟨r3,56,333,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 161346490636745171 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 588000) := schedule (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 161346490636745171 4665264373781202 [⟨39,100000000,153875089192648996⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 588000) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3476 3500 51225 10428 588000) 39 153875089192648996 := ⟨r3,56,333,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3500 161346490636745171 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3476 3500 51225 10428 588000) := schedule (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3500 161346490636745171 7000028765170984 [⟨39,100000000,153875089192648996⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3476 3500 51225 10428 588000) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3476 3500 51225 10428 588000 161346490636745171 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched3_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched3_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched3_2))⟩
def g3 : Grid := ⟨3930,1140,2862,⟨1095823801,4913490036560,1629853406750,53705375806295712⟩,10918969990416⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4396,5377688,5410764⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3476 3500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3930 1294 661 1170000 149448616922765446200 := approveClipFast 3930 1294 661 1170000 73 871 3175 149448616922765446200 (by decide +kernel)
theorem e15 : Band.Earn 3930 1294 661 4396 381027566558185560 := approveClipFast 3930 1294 661 4396 73 871 3175 381027566558185560 (by decide +kernel)
theorem e16 : Band.Earn 3930 1140 570 1170000 126984167711803360656 := approveClipFast 3930 1140 570 1170000 94 737 3277 126984167711803360656 (by decide +kernel)
theorem e17 : Band.Earn 3930 1140 570 4396 327102142751209008 := approveClipFast 3930 1140 570 4396 95 737 3277 327102142751209008 (by decide +kernel)
def r4 : Suite := ⟨⟨3930,1294,1170000,4396,5,664,334,614,661,570,1140,6⟩,661,664,615,9,9,0,14323,172797,2077273,422875,1820546,370613,75446,⟨3970,6,655,70,60,87,12,152,30,4006500650087,539,161⟩,⟨19500,6,655,90,295,158,21,318,70,35,855,248⟩,4690,1402,1258,142⟩
theorem ts4 : SoundFracSemi r4 3500 51225 10428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3476 3500 51225 10428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3476 3500 g0 g3 g0loss 149448616922765446200 381027566558185560 126984167711803360656 327102142751209008 g0ok g3ok g0lossok fp e14 e15 e16 e17 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1741,716⟩) 3476 3500 51225 10428 525000) 37 189783026554817454 := ⟨r4,50,330,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1741,716⟩) 3500 198451601762519095 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1741,716⟩) 3476 3500 51225 10428 525000) := schedule (strip auxSeed4 empty ⟨1741,716⟩) 3500 198451601762519095 2720667371121229 [⟨37,100000000,189783026554817454⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1741,716⟩) 3476 3500 51225 10428 525000) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 525000) 37 189783026554817454 := ⟨r4,50,330,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 198451601762519095 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 525000) := schedule (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 198451601762519095 5441334741252313 [⟨37,100000000,189783026554817454⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 525000) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3476 3500 51225 10428 525000) 37 189783026554817454 := ⟨r4,50,330,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3500 198451601762519095 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3476 3500 51225 10428 525000) := schedule (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3500 198451601762519095 8164489010259203 [⟨37,100000000,189783026554817454⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3476 3500 51225 10428 525000) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3476 3500 51225 10428 525000 198451601762519095 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched4_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched4_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4237,5260358,5292624⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3476 3500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 3930 1294 655 1170000 150082027250297447520 := approveClipFast 3930 1294 655 1170000 82 862 3181 150082027250297447520 (by decide +kernel)
theorem e19 : Band.Earn 3930 1294 655 4237 362784656453833872 := approveClipFast 3930 1294 655 4237 83 862 3181 362784656453833872 (by decide +kernel)
theorem e20 : Band.Earn 3930 1168 584 4237 320181869324970792 := approveClipFast 3930 1168 584 4237 98 755 3261 320181869324970792 (by decide +kernel)
def r5 : Suite := ⟨⟨3930,1294,1170000,4237,5,659,332,615,655,584,1168,6⟩,656,659,616,8,8,0,14499,174926,1786843,363752,1579223,321486,65445,⟨4615,6,655,78,62,100,12,169,32,4006800720100,598,179⟩,⟨22669,6,655,99,305,182,21,356,73,36,947,269⟩,5386,1614,1332,151⟩
theorem ts5 : SoundFracSemi r5 3500 51225 10428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3476 3500 51225 10428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3476 3500 g0 g2 g0loss 150082027250297447520 362784656453833872 131389550124775208784 320181869324970792 g0ok g2ok g0lossok fp e18 e19 e12 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1741,716⟩) 3476 3500 51225 10428 462000) 36 234597634307683178 := ⟨r5,44,327,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1741,716⟩) 3500 243964374449619679 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1741,716⟩) 3476 3500 51225 10428 462000) := schedule (strip auxSeed5 empty ⟨1741,716⟩) 3500 243964374449619679 2947277752318008 [⟨36,100000000,234597634307683178⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1741,716⟩) 3476 3500 51225 10428 462000) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 462000) 36 234597634307683178 := ⟨r5,44,327,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 243964374449619679 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 462000) := schedule (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 243964374449619679 5894555503563400 [⟨36,100000000,234597634307683178⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 462000) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3476 3500 51225 10428 462000) 36 234597634307683178 := ⟨r5,44,327,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3500 243964374449619679 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3476 3500 51225 10428 462000) := schedule (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3500 243964374449619679 8844527292972637 [⟨36,100000000,234597634307683178⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3476 3500 51225 10428 462000) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3476 3500 51225 10428 462000 243964374449619679 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched5_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched5_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched5_2))⟩
def g4 : Grid := ⟨3930,1150,2864,⟨1113440256,4997702522880,1670212896000,54493024448309760⟩,11095081523052⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def auxSeed6 : Seed := ⟨g0,4138,5182750,5214480⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3476 3500 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3930 1294 649 1170000 150692351682899982096 := approveClipFast 3930 1294 649 1170000 85 859 3187 150692351682899982096 (by decide +kernel)
theorem e22 : Band.Earn 3930 1294 649 4138 352009733877871056 := approveClipFast 3930 1294 649 4138 86 859 3187 352009733877871056 (by decide +kernel)
theorem e23 : Band.Earn 3930 1150 575 1170000 128559137520840440400 := approveClipFast 3930 1150 575 1170000 95 742 3271 128559137520840440400 (by decide +kernel)
theorem e24 : Band.Earn 3930 1150 575 4138 302643524473060320 := approveClipFast 3930 1150 575 4138 95 742 3271 302643524473060320 (by decide +kernel)
def r6 : Suite := ⟨⟨3930,1294,1170000,4138,5,655,331,614,649,575,1150,7⟩,652,655,615,8,7,0,14476,174642,1635428,332928,1452790,295748,60206,⟨5042,6,655,78,69,108,12,175,33,4007600720108,604,181⟩,⟨24768,6,655,107,299,170,23,374,75,36,1013,287⟩,5484,1644,1376,155⟩
theorem ts6 : SoundFracSemi r6 3500 51225 10428 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3476 3500 51225 10428 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3476 3500 g0 g4 g0loss 150692351682899982096 352009733877871056 128559137520840440400 302643524473060320 g0ok g4ok g0lossok fp e21 e22 e23 e24 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1741,716⟩) 3476 3500 51225 10428 430500) 35 252545989528464345 := ⟨r6,41,324,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1741,716⟩) 3500 262689908083266259 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1741,716⟩) 3476 3500 51225 10428 430500) := schedule (strip auxSeed6 empty ⟨1741,716⟩) 3500 262689908083266259 3199769804273064 [⟨35,100000000,252545989528464345⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1741,716⟩) 3476 3500 51225 10428 430500) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 430500) 35 252545989528464345 := ⟨r6,41,324,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 262689908083266259 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 430500) := schedule (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3500 262689908083266259 6399539607381621 [⟨35,100000000,252545989528464345⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3476 3500 51225 10428 430500) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3476 3500 51225 10428 430500) 35 252545989528464345 := ⟨r6,41,324,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3500 262689908083266259 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3476 3500 51225 10428 430500) := schedule (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3500 262689908083266259 9602234245776384 [⟨35,100000000,252545989528464345⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3476 3500 51225 10428 430500) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3476 3500 51225 10428 430500 262689908083266259 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched6_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched6_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched6_2))⟩
def stops : List Stop := [⟨745500,155093351099896194,110882082761211517⟩,⟨714000,145253598834330249,120721835026777462⟩,⟨640500,124713121090631078,141262312770476633⟩,⟨588000,104628943224362540,161346490636745171⟩,⟨525000,67523832098588616,198451601762519095⟩,⟨462000,22011059411488032,243964374449619679⟩,⟨430500,3285525777841452,262689908083266259⟩]
theorem gate : doorsSemantic d0 3476 3500 51225 10428 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨448001840916611778553,346255647512740309,1001132,[]⟩
theorem fit : fitAllPlus d0 g0loss 3476 3500 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3500 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[19174],[36369,34448],[52961,52084,46404],[61325,60674,56663,43333],[65038,64459,60945,50095,35268],[68442,67920,64780,55518,44670,35535],[69959,69460,66467,57778,48038,40523,27749]],[(0,430500),(430500,47749),(478249,47749),(525998,47749),(573747,14253),(588000,33496),(621496,19004),(640500,28745),(669245,19004),(688249,25751),(714000,2994),(716994,44755),(761749,2994),(764743,44755),(809498,2994),(812492,44755),(857247,2994),(860241,44755),(904996,2994),(907990,44755),(952745,2994),(955739,143247),(1098986,2130959431)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3476 3500 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3476 3500 51225 10428 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3476to3500

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3676to3684
theorem fp : FracPrice 3676 51425 11028 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1230000,588091,588091⟩
def g1 : Grid := ⟨3970,1156,2892,⟨1137472713,5154494866584,1715384041302,56852183187385824⟩,11449445698152⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3970 1156 578 1230000 139766028881073532128 := approveClipFast 3970 1156 578 1230000 96 747 3309 139766028881073532128 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,4938,6049231,6061103⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3676 3684 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 689 1230000 161455617867695701104 := approveClipFast 3970 1308 689 1230000 67 888 3188 161455617867695701104 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 689 4938 459048472634211624 := approveClipFast 3970 1308 689 4938 68 888 3188 459048472634211624 (by decide +kernel)
theorem e6 : Band.Earn 3970 1156 578 4938 402441169097349936 := approveClipFast 3970 1156 578 4938 97 747 3309 402441169097349936 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1230000,4938,5,684,340,620,689,578,1156,6⟩,677,679,621,12,12,1,16055,174483,2803632,601234,5332176,1143475,245216,⟨3036,6,662,56,58,77,11,134,27,4006400520077,443,133⟩,⟨14154,6,662,74,272,150,18,284,57,29,725,203⟩,8035,2414,1130,85⟩
theorem ts1 : SoundFracSemi r1 3684 51425 11028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3676 3684 51425 11028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3676 3684 g0 g1 g0loss 161455617867695701104 459048472634211624 139766028881073532128 402441169097349936 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3676 3684 51425 11028 707328) 43 115931569035054931 := ⟨r1,64,344,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3684 122525839834857904 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3676 3684 51425 11028 707328) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3684 122525839834857904 1813622327654640 [⟨43,100000000,115931569035054931⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3676 3684 51425 11028 707328) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 707328) 43 115931569035054931 := ⟨r1,64,344,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 122525839834857904 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 707328) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 122525839834857904 3627244654669724 [⟨43,100000000,115931569035054931⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 707328) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3676 3684 51425 11028 707328) 43 115931569035054931 := ⟨r1,64,344,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3684 122525839834857904 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3676 3684 51425 11028 707328) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3684 122525839834857904 5442508268858577 [⟨43,100000000,115931569035054931⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3676 3684 51425 11028 707328) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3676 3684 51425 11028 707328 122525839834857904 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def g2 : Grid := ⟨3970,1164,2894,⟨1151883821,5224121121120,1748832323370,57509393722107360⟩,11598791170356⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,4730,5917151,5928735⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3676 3684 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3970 1308 681 1230000 162346900183032470688 := approveClipFast 3970 1308 681 1230000 75 880 3196 162346900183032470688 (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 681 4730 434825745409881432 := approveClipFast 3970 1308 681 4730 76 880 3196 434825745409881432 (by decide +kernel)
theorem e9 : Band.Earn 3970 1164 582 1230000 141130989494125532352 := approveClipFast 3970 1164 582 1230000 97 752 3304 141130989494125532352 (by decide +kernel)
theorem e10 : Band.Earn 3970 1164 582 4730 382365277473469392 := approveClipFast 3970 1164 582 4730 97 752 3304 382365277473469392 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1230000,4730,5,678,338,620,681,582,1164,6⟩,671,673,621,11,10,1,16169,175725,2458263,527170,4736456,1015724,217820,⟨3462,6,662,60,62,76,12,139,29,4006900550076,466,143⟩,⟨16143,6,662,82,267,143,20,285,65,32,774,227⟩,8663,2660,1181,89⟩
theorem ts2 : SoundFracSemi r2 3684 51425 11028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3676 3684 51425 11028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3676 3684 g0 g2 g0loss 162346900183032470688 434825745409881432 141130989494125532352 382365277473469392 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3676 3684 51425 11028 641016) 42 134401422725896029 := ⟨r2,58,340,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3684 141131431597274205 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3676 3684 51425 11028 641016) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3684 141131431597274205 1943119528581544 [⟨42,100000000,134401422725896029⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3676 3684 51425 11028 641016) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 641016) 42 134401422725896029 := ⟨r2,58,340,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 141131431597274205 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 641016) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 141131431597274205 3886239056477867 [⟨42,100000000,134401422725896029⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 641016) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3676 3684 51425 11028 641016) 42 134401422725896029 := ⟨r2,58,340,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3684 141131431597274205 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3676 3684 51425 11028 641016) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3684 141131431597274205 5831117063584955 [⟨42,100000000,134401422725896029⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3676 3684 51425 11028 641016) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3676 3684 51425 11028 641016 141131431597274205 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def g3 : Grid := ⟨3970,1148,2891,⟨1123133125,5085298160000,1682331190050,56197513313725920⟩,11310207650652⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4554,5795968,5807289⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3676 3684 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 675 1230000 163018681872592510584 := approveClipFast 3970 1308 675 1230000 82 872 3202 163018681872592510584 (by decide +kernel)
theorem e12 : Band.Earn 3970 1308 675 4554 413827567117371144 := approveClipFast 3970 1308 675 4554 83 872 3202 413827567117371144 (by decide +kernel)
theorem e13 : Band.Earn 3970 1148 574 1230000 138399937992232972200 := approveClipFast 3970 1148 574 1230000 95 741 3314 138399937992232972200 (by decide +kernel)
theorem e14 : Band.Earn 3970 1148 574 4554 355363003016188920 := approveClipFast 3970 1148 574 4554 96 741 3314 355363003016188920 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1230000,4554,5,672,335,619,675,574,1148,6⟩,668,672,620,11,10,0,16257,176682,2352358,504459,2352358,555128,119046,⟨3618,6,662,60,65,79,12,151,28,4007100560079,484,143⟩,⟨16870,6,662,83,279,162,19,316,60,30,811,224⟩,4691,1386,1185,119⟩
theorem ts3 : SoundFracSemi r3 3684 51425 11028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3676 3684 51425 11028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3676 3684 g0 g3 g0loss 163018681872592510584 413827567117371144 138399937992232972200 355363003016188920 g0ok g3ok g0lossok fp e11 e12 e13 e14 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3676 3684 51425 11028 585756) 40 155128309102377101 := ⟨r3,53,337,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3684 162325210378063693 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3676 3684 51425 11028 585756) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3684 162325210378063693 2241575199996123 [⟨40,100000000,155128309102377101⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3676 3684 51425 11028 585756) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 585756) 40 155128309102377101 := ⟨r3,53,337,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 162325210378063693 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 585756) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 162325210378063693 4483150399201778 [⟨40,100000000,155128309102377101⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 585756) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3676 3684 51425 11028 585756) 40 155128309102377101 := ⟨r3,53,337,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3684 162325210378063693 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3676 3684 51425 11028 585756) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3684 162325210378063693 6726754173248343 [⟨40,100000000,155128309102377101⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3676 3684 51425 11028 585756) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3676 3684 51425 11028 585756 162325210378063693 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def g4 : Grid := ⟨3970,1172,2895,⟨1166366065,5294175883608,1782677427486,58169134476715488⟩,11739501147780⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4418,5695716,5706819⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3676 3684 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 3970 1308 667 1230000 163912367293510753512 := approveClipFast 3970 1308 667 1230000 87 868 3207 163912367293510753512 (by decide +kernel)
theorem e16 : Band.Earn 3970 1308 667 4418 398674215496274328 := approveClipFast 3970 1308 667 4418 88 868 3207 398674215496274328 (by decide +kernel)
theorem e17 : Band.Earn 3970 1172 586 1230000 142494861122807910840 := approveClipFast 3970 1172 586 1230000 97 758 3301 142494861122807910840 (by decide +kernel)
theorem e18 : Band.Earn 3970 1172 586 4418 349756404579880776 := approveClipFast 3970 1172 586 4418 98 758 3301 349756404579880776 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1230000,4418,5,668,335,620,667,586,1172,6⟩,665,668,621,10,9,0,16341,177588,2132497,457310,1976910,423945,90914,⟨3991,6,662,66,65,87,12,151,31,4007100610087,514,155⟩,⟨18609,6,662,89,280,151,21,316,67,34,847,243⟩,4687,1414,1226,135⟩
theorem ts4 : SoundFracSemi r4 3684 51425 11028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3676 3684 51425 11028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3676 3684 g0 g4 g0loss 163912367293510753512 398674215496274328 142494861122807910840 349756404579880776 g0ok g4ok g0lossok fp e15 e16 e17 e18 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3676 3684 51425 11028 530496) 39 180526306429567532 := ⟨r4,48,333,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3684 188255628094709169 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3676 3684 51425 11028 530496) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3684 188255628094709169 2413931318108325 [⟨39,100000000,180526306429567532⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3676 3684 51425 11028 530496) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 530496) 39 180526306429567532 := ⟨r4,48,333,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 188255628094709169 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 530496) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 188255628094709169 4827862635365402 [⟨39,100000000,180526306429567532⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 530496) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3676 3684 51425 11028 530496) 39 180526306429567532 := ⟨r4,48,333,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3684 188255628094709169 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3676 3684 51425 11028 530496) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3684 188255628094709169 7243978505850766 [⟨39,100000000,180526306429567532⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3676 3684 51425 11028 530496) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3676 3684 51425 11028 530496 188255628094709169 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4228,5544862,5555636⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3676 3684 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 3970 1308 659 1230000 164819234358003934800 := approveClipFast 3970 1308 659 1230000 99 857 3218 164819234358003934800 (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 659 4228 376144367863807296 := approveClipFast 3970 1308 659 4228 100 857 3218 376144367863807296 (by decide +kernel)
theorem e21 : Band.Earn 3970 1148 574 4228 318639654288226440 := approveClipFast 3970 1148 574 4228 96 741 3314 318639654288226440 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1230000,4228,5,661,332,619,659,574,1148,7⟩,658,661,620,8,8,0,16428,178542,1808421,387812,1692695,362995,77843,⟨4706,6,662,79,63,105,12,157,36,4007000720105,586,181⟩,⟨21944,6,662,98,296,156,23,341,76,38,926,270⟩,5584,1726,1302,143⟩
theorem ts5 : SoundFracSemi r5 3684 51425 11028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3676 3684 51425 11028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3676 3684 g0 g3 g0loss 164819234358003934800 376144367863807296 138399937992232972200 318639654288226440 g0ok g3ok g0lossok fp e19 e20 e13 e21 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3676 3684 51425 11028 464184) 37 233298405521121774 := ⟨r5,42,329,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3684 242266358382934396 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3676 3684 51425 11028 464184) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3684 242266358382934396 2815490675735034 [⟨37,100000000,233298405521121774⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3676 3684 51425 11028 464184) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 464184) 37 233298405521121774 := ⟨r5,42,329,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 242266358382934396 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 464184) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 242266358382934396 5630981350477215 [⟨37,100000000,233298405521121774⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 464184) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3676 3684 51425 11028 464184) 37 233298405521121774 := ⟨r5,42,329,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3684 242266358382934396 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3676 3684 51425 11028 464184) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3684 242266358382934396 8449019980581153 [⟨37,100000000,233298405521121774⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3676 3684 51425 11028 464184) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3676 3684 51425 11028 464184 242266358382934396 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4147,5476348,5486973⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3676 3684 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e22 : Band.Earn 3970 1308 655 1230000 165265518600496546056 := approveClipFast 3970 1308 655 1230000 99 857 3218 165265518600496546056 (by decide +kernel)
theorem e23 : Band.Earn 3970 1308 655 4147 366623125950461832 := approveClipFast 3970 1308 655 4147 100 857 3218 366623125950461832 (by decide +kernel)
theorem e24 : Band.Earn 3970 1148 574 4147 309515141260726560 := approveClipFast 3970 1148 574 4147 96 741 3314 309515141260726560 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1230000,4147,5,658,331,619,655,574,1148,7⟩,655,658,620,8,7,0,16485,179162,1653061,354496,1556008,333683,71557,⟨5148,6,662,79,69,98,13,162,37,4007600730098,597,183⟩,⟨24006,6,662,107,286,154,24,351,78,39,990,290⟩,5744,1762,1349,148⟩
theorem ts6 : SoundFracSemi r6 3684 51425 11028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3676 3684 51425 11028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3676 3684 g0 g3 g0loss 165265518600496546056 366623125950461832 138399937992232972200 309515141260726560 g0ok g3ok g0lossok fp e22 e23 e13 e24 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3676 3684 51425 11028 431028) 36 253557230341046597 := ⟨r6,39,327,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3684 263247531519686192 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3676 3684 51425 11028 431028) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3684 263247531519686192 3049999098946416 [⟨36,100000000,253557230341046597⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3676 3684 51425 11028 431028) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 431028) 36 253557230341046597 := ⟨r6,39,327,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 263247531519686192 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 431028) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3684 263247531519686192 6099998196817281 [⟨36,100000000,253557230341046597⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3676 3684 51425 11028 431028) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3676 3684 51425 11028 431028) 36 253557230341046597 := ⟨r6,39,327,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3684 263247531519686192 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3676 3684 51425 11028 431028) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3684 263247531519686192 9152757474867214 [⟨36,100000000,253557230341046597⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3676 3684 51425 11028 431028) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3676 3684 51425 11028 431028 263247531519686192 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨707328,143306464046181807,122525839834857904⟩,⟨641016,124700872283765506,141131431597274205⟩,⟨585756,103507093502976018,162325210378063693⟩,⟨530496,77576675786330542,188255628094709169⟩,⟨464184,23565945498105315,242266358382934396⟩,⟨431028,2584772361353519,263247531519686192⟩]
theorem gate : doorsSemantic d0 3676 3684 51425 11028 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨463614624319969146241,354487177821365281,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3676 3684 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3684 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17480],[36790,35383],[54851,54232,48586],[60411,59901,55405,37989],[64297,63848,59944,46415,35503],[67360,66951,63429,51890,43860,33983]],[(0,431028),(431028,47749),(478777,47749),(526526,3970),(530496,43779),(574275,3970),(578245,43779),(622024,3970),(625994,47749),(673743,43779),(717522,47749),(765271,47749),(813020,47749),(860769,47749),(908518,190996),(1099514,2130956659)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3676 3684 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3676 3684 51425 11028 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3676to3684

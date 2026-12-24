import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2526to2550
theorem fp : FracPrice 2526 50275 7578 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3650,1198,2682,⟨1098720000,4646861340000,1711456570400,45559043136000960⟩,10153618729848⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 45018581282389584
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,950000,534478,534478⟩
def g1 : Grid := ⟨3650,1098,2665,⟨938355000,3924901653750,1342937521200,39442611758000880⟩,8679430232760⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5574,4333641,4369694⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 2526 2550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3650 1198 689 950000 84884283113267512944 := approveClipFast 3650 1198 689 950000 0 940 2874 84884283113267512944 (by decide +kernel)
theorem e1 : Band.Earn 3650 1198 689 5574 376090075238722704 := approveClipFast 3650 1198 689 5574 0 940 2874 376090075238722704 (by decide +kernel)
theorem e2 : Band.Earn 3650 1098 549 950000 80731168506217797480 := approveClipFast 3650 1098 549 950000 100 760 3021 80731168506217797480 (by decide +kernel)
theorem e3 : Band.Earn 3650 1098 549 5574 364244531420740680 := approveClipFast 3650 1098 549 5574 100 760 3021 364244531420740680 (by decide +kernel)
def r0 : Suite := ⟨⟨3650,1198,950000,5574,7,672,328,579,689,549,1098,6⟩,664,665,581,12,12,1,10019,146145,2860763,431205,4220508,636161,95889,⟨2296,6,609,51,48,71,10,108,28,3005600450014,375,121⟩,⟨15233,6,609,74,314,215,16,296,69,34,737,215⟩,5140,1660,1302,117⟩
theorem ts0 : SoundFracSemi r0 2550 50275 7578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 2526 2550 50275 7578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 2526 2550 g0 g1 g0loss 84884283113267512944 376090075238722704 80731168506217797480 364244531420740680 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1616,662⟩) 2526 2550 50275 7578 711450) 34 98924622142247181 := ⟨r0,93,344,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1616,662⟩) 2550 107592298992893982 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1616,662⟩) 2526 2550 50275 7578 711450) := schedule (strip auxSeed0 empty ⟨1616,662⟩) 2550 107592298992893982 2735379748893861 [⟨34,100000000,98924622142247181⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1616,662⟩) 2526 2550 50275 7578 711450) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 711450) 34 98924622142247181 := ⟨r0,93,344,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1616,662⟩ ⟨2633,958⟩) 2550 107592298992893982 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 711450) := schedule (strip auxSeed0 ⟨1616,662⟩ ⟨2633,958⟩) 2550 107592298992893982 5470759496538350 [⟨34,100000000,98924622142247181⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 711450) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2633,958⟩ (finish auxSeed0)) 2526 2550 50275 7578 711450) 34 98924622142247181 := ⟨r0,93,344,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2633,958⟩ (finish auxSeed0)) 2550 107592298992893982 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2633,958⟩ (finish auxSeed0)) 2526 2550 50275 7578 711450) := schedule (strip auxSeed0 ⟨2633,958⟩ (finish auxSeed0)) 2550 107592298992893982 8206139244182839 [⟨34,100000000,98924622142247181⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2633,958⟩ (finish auxSeed0)) 2526 2550 50275 7578 711450) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 2526 2550 50275 7578 711450 107592298992893982 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1616,662⟩ sched0_0 (WindowCoverSemantic.more ⟨1616,662⟩ ⟨2633,958⟩ sched0_1 (WindowCoverSemantic.last ⟨2633,958⟩ sched0_2))⟩
def g2 : Grid := ⟨3650,1118,2668,⟨969651200,4064871126400,1412322533440,40642120357888896⟩,8963109508500⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5025,4164650,4199098⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2526 2550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3650 1198 675 950000 85781755058662774152 := approveClipFast 3650 1198 675 950000 30 940 2888 85781755058662774152 (by decide +kernel)
theorem e5 : Band.Earn 3650 1198 675 5025 331205927190967152 := approveClipFast 3650 1198 675 5025 30 940 2888 331205927190967152 (by decide +kernel)
theorem e6 : Band.Earn 3650 1118 559 950000 82768972015240877952 := approveClipFast 3650 1118 559 950000 100 760 3009 82768972015240877952 (by decide +kernel)
theorem e7 : Band.Earn 3650 1118 559 5025 325367744466710952 := approveClipFast 3650 1118 559 5025 100 760 3009 325367744466710952 (by decide +kernel)
def r1 : Suite := ⟨⟨3650,1198,950000,5025,7,661,324,579,675,559,1118,6⟩,653,654,581,11,10,1,10177,148465,2398575,361539,3586297,540566,81480,⟨2739,6,609,55,53,71,11,111,31,3006100490015,402,131⟩,⟨18168,6,609,83,317,224,17,311,76,38,806,240⟩,5652,1842,1350,121⟩
theorem ts1 : SoundFracSemi r1 2550 50275 7578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2526 2550 50275 7578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2526 2550 g0 g2 g0loss 85781755058662774152 331205927190967152 82768972015240877952 325367744466710952 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1616,662⟩) 2526 2550 50275 7578 627300) 32 113322076585180491 := ⟨r1,82,337,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1616,662⟩) 2550 123613155565642060 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1616,662⟩) 2526 2550 50275 7578 627300) := schedule (strip auxSeed1 empty ⟨1616,662⟩) 2550 123613155565642060 3263472374817717 [⟨32,100000000,113322076585180491⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1616,662⟩) 2526 2550 50275 7578 627300) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 627300) 32 113322076585180491 := ⟨r1,82,337,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1616,662⟩ ⟨2633,958⟩) 2550 123613155565642060 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 627300) := schedule (strip auxSeed1 ⟨1616,662⟩ ⟨2633,958⟩) 2550 123613155565642060 6526944748144858 [⟨32,100000000,113322076585180491⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 627300) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2633,958⟩ (finish auxSeed1)) 2526 2550 50275 7578 627300) 32 113322076585180491 := ⟨r1,82,337,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2633,958⟩ (finish auxSeed1)) 2550 123613155565642060 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2633,958⟩ (finish auxSeed1)) 2526 2550 50275 7578 627300) := schedule (strip auxSeed1 ⟨2633,958⟩ (finish auxSeed1)) 2550 123613155565642060 9790417121471999 [⟨32,100000000,113322076585180491⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2633,958⟩ (finish auxSeed1)) 2526 2550 50275 7578 627300) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2526 2550 50275 7578 627300 123613155565642060 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1616,662⟩ sched1_0 (WindowCoverSemantic.more ⟨1616,662⟩ ⟨2633,958⟩ sched1_1 (WindowCoverSemantic.last ⟨2633,958⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4759,4068753,4102289⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2526 2550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3650 1198 665 950000 86443725923471630592 := approveClipFast 3650 1198 665 950000 30 940 2898 86443725923471630592 (by decide +kernel)
theorem e9 : Band.Earn 3650 1198 665 4759 310076748130574952 := approveClipFast 3650 1198 665 4759 30 940 2898 310076748130574952 (by decide +kernel)
theorem e10 : Band.Earn 3650 1118 559 4759 302160782657111832 := approveClipFast 3650 1118 559 4759 100 760 3009 302160782657111832 (by decide +kernel)
def r2 : Suite := ⟨⟨3650,1198,950000,4759,7,655,323,579,665,559,1118,6⟩,650,655,581,11,10,0,10217,149045,2276935,343204,2255006,339899,51233,⟨2885,6,609,55,56,75,11,116,31,3006300500015,413,131⟩,⟨19138,6,609,84,339,236,17,326,72,36,827,238⟩,3857,1224,1348,150⟩
theorem ts2 : SoundFracSemi r2 2550 50275 7578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2526 2550 50275 7578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2526 2550 g0 g2 g0loss 86443725923471630592 310076748130574952 82768972015240877952 302160782657111832 g0ok g2ok g0lossok fp e8 e9 e6 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1616,662⟩) 2526 2550 50275 7578 581400) 30 124814421171997973 := ⟨r2,76,332,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1616,662⟩) 2550 137171355623066929 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1616,662⟩) 2526 2550 50275 7578 581400) := schedule (strip auxSeed2 empty ⟨1616,662⟩) 2550 137171355623066929 3936739509711802 [⟨30,100000000,124814421171997973⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1616,662⟩) 2526 2550 50275 7578 581400) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 581400) 30 124814421171997973 := ⟨r2,76,332,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1616,662⟩ ⟨2633,958⟩) 2550 137171355623066929 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 581400) := schedule (strip auxSeed2 ⟨1616,662⟩ ⟨2633,958⟩) 2550 137171355623066929 7873479017625516 [⟨30,100000000,124814421171997973⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 581400) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2633,958⟩ (finish auxSeed2)) 2526 2550 50275 7578 581400) 30 124814421171997973 := ⟨r2,76,332,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2633,958⟩ (finish auxSeed2)) 2550 137171355623066929 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2633,958⟩ (finish auxSeed2)) 2526 2550 50275 7578 581400) := schedule (strip auxSeed2 ⟨2633,958⟩ (finish auxSeed2)) 2550 137171355623066929 11810218525539231 [⟨30,100000000,124814421171997973⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2633,958⟩ (finish auxSeed2)) 2526 2550 50275 7578 581400) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2526 2550 50275 7578 581400 137171355623066929 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1616,662⟩ sched2_0 (WindowCoverSemantic.more ⟨1616,662⟩ ⟨2633,958⟩ sched2_1 (WindowCoverSemantic.last ⟨2633,958⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4374,3909300,3941321⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2526 2550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3650 1198 653 950000 87218728556780599632 := approveClipFast 3650 1198 653 950000 30 760 2910 87218728556780599632 (by decide +kernel)
theorem e15 : Band.Earn 3650 1198 653 4374 278663146948569456 := approveClipFast 3650 1198 653 4374 30 760 2910 278663146948569456 (by decide +kernel)
theorem e16 : Band.Earn 3650 1118 559 4374 268571758985323632 := approveClipFast 3650 1118 559 4374 100 760 3009 268571758985323632 (by decide +kernel)
def r4 : Suite := ⟨⟨3650,1198,950000,4374,7,644,318,578,653,559,1118,6⟩,639,644,580,9,8,0,10357,151103,1888174,284606,1888174,285016,42960,⟨3479,6,609,65,57,89,11,134,31,4006400590015,485,151⟩,⟨23079,6,609,96,336,233,19,349,81,40,922,271⟩,4708,1466,1420,157⟩
theorem ts4 : SoundFracSemi r4 2550 50275 7578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2526 2550 50275 7578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2526 2550 g0 g2 g0loss 87218728556780599632 278663146948569456 82768972015240877952 268571758985323632 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1616,662⟩) 2526 2550 50275 7578 504900) 28 157587797884821590 := ⟨r4,66,326,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1616,662⟩) 2550 172615450328279147 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1616,662⟩) 2526 2550 50275 7578 504900) := schedule (strip auxSeed4 empty ⟨1616,662⟩) 2550 172615450328279147 4808700919833708 [⟨28,100000000,157587797884821590⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1616,662⟩) 2526 2550 50275 7578 504900) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 504900) 28 157587797884821590 := ⟨r4,66,326,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1616,662⟩ ⟨2633,958⟩) 2550 172615450328279147 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 504900) := schedule (strip auxSeed4 ⟨1616,662⟩ ⟨2633,958⟩) 2550 172615450328279147 9617401837471063 [⟨28,100000000,157587797884821590⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 504900) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2633,958⟩ (finish auxSeed4)) 2526 2550 50275 7578 504900) 28 157587797884821590 := ⟨r4,66,326,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2633,958⟩ (finish auxSeed4)) 2550 172615450328279147 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2633,958⟩ (finish auxSeed4)) 2526 2550 50275 7578 504900) := schedule (strip auxSeed4 ⟨2633,958⟩ (finish auxSeed4)) 2550 172615450328279147 14426102755108418 [⟨28,100000000,157587797884821590⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2633,958⟩ (finish auxSeed4)) 2526 2550 50275 7578 504900) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2526 2550 50275 7578 504900 172615450328279147 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1616,662⟩ sched4_0 (WindowCoverSemantic.more ⟨1616,662⟩ ⟨2633,958⟩ sched4_1 (WindowCoverSemantic.last ⟨2633,958⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4046,3749521,3780024⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2526 2550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3650 1198 637 950000 88217871441674669568 := approveClipFast 3650 1198 637 950000 30 760 2926 88217871441674669568 (by decide +kernel)
theorem e18 : Band.Earn 3650 1198 637 4046 252365521887587808 := approveClipFast 3650 1198 637 4046 30 760 2926 252365521887587808 (by decide +kernel)
theorem e19 : Band.Earn 3650 1118 559 4046 239955655701306672 := approveClipFast 3650 1118 559 4046 100 760 3009 239955655701306672 (by decide +kernel)
def r5 : Suite := ⟨⟨3650,1198,950000,4046,7,634,316,578,637,559,1118,6⟩,629,634,580,8,7,0,10436,152261,1518448,228877,1518448,232281,35012,⟨4326,6,609,73,63,94,12,161,32,4006900670016,560,169⟩,⟨28698,6,609,107,375,259,20,403,85,42,1042,297⟩,5598,1690,1523,168⟩
theorem ts5 : SoundFracSemi r5 2550 50275 7578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2526 2550 50275 7578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2526 2550 g0 g2 g0loss 88217871441674669568 252365521887587808 82768972015240877952 239955655701306672 g0ok g2ok g0lossok fp e17 e18 e6 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1616,662⟩) 2526 2550 50275 7578 428400) 26 204397185472442756 := ⟨r5,56,318,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1616,662⟩) 2550 222940112500593032 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1616,662⟩) 2526 2550 50275 7578 428400) := schedule (strip auxSeed5 empty ⟨1616,662⟩) 2550 222940112500593032 5958411153473774 [⟨26,100000000,204397185472442756⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1616,662⟩) 2526 2550 50275 7578 428400) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 428400) 26 204397185472442756 := ⟨r5,56,318,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1616,662⟩ ⟨2633,958⟩) 2550 222940112500593032 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 428400) := schedule (strip auxSeed5 ⟨1616,662⟩ ⟨2633,958⟩) 2550 222940112500593032 11916822304226071 [⟨26,100000000,204397185472442756⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 428400) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2633,958⟩ (finish auxSeed5)) 2526 2550 50275 7578 428400) 26 204397185472442756 := ⟨r5,56,318,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2633,958⟩ (finish auxSeed5)) 2550 222940112500593032 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2633,958⟩ (finish auxSeed5)) 2526 2550 50275 7578 428400) := schedule (strip auxSeed5 ⟨2633,958⟩ (finish auxSeed5)) 2550 222940112500593032 17875233454978368 [⟨26,100000000,204397185472442756⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2633,958⟩ (finish auxSeed5)) 2526 2550 50275 7578 428400) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2526 2550 50275 7578 428400 222940112500593032 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1616,662⟩ sched5_0 (WindowCoverSemantic.more ⟨1616,662⟩ ⟨2633,958⟩ sched5_1 (WindowCoverSemantic.last ⟨2633,958⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,3924,3683277,3713151⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2526 2550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3650 1198 621 950000 89295466207397472792 := approveClipFast 3650 1198 621 950000 100 760 2942 89295466207397472792 (by decide +kernel)
theorem e21 : Band.Earn 3650 1198 621 3924 245056775590907352 := approveClipFast 3650 1198 621 3924 100 760 2942 245056775590907352 (by decide +kernel)
theorem e22 : Band.Earn 3650 1098 549 3924 223836045675520680 := approveClipFast 3650 1098 549 3924 100 760 3021 223836045675520680 (by decide +kernel)
def r6 : Suite := ⟨⟨3650,1198,950000,3924,7,629,319,577,621,549,1098,7⟩,624,629,579,7,6,0,10261,149687,1353135,203959,1353135,209015,31505,⟨4855,6,609,81,63,105,12,169,33,4007000740017,610,185⟩,⟨32204,6,609,118,364,276,20,409,90,44,1114,324⟩,6236,1892,1589,175⟩
theorem ts6 : SoundFracSemi r6 2550 50275 7578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2526 2550 50275 7578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2526 2550 g0 g1 g0loss 89295466207397472792 245056775590907352 80731168506217797480 223836045675520680 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1616,662⟩) 2526 2550 50275 7578 397800) 26 243145866574404640 := ⟨r6,52,310,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1616,662⟩) 2550 261688793602554916 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1616,662⟩) 2526 2550 50275 7578 397800) := schedule (strip auxSeed6 empty ⟨1616,662⟩) 2550 261688793602554916 5958411153473774 [⟨26,100000000,243145866574404640⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1616,662⟩) 2526 2550 50275 7578 397800) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 397800) 26 243145866574404640 := ⟨r6,52,310,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1616,662⟩ ⟨2633,958⟩) 2550 261688793602554916 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 397800) := schedule (strip auxSeed6 ⟨1616,662⟩ ⟨2633,958⟩) 2550 261688793602554916 11916822304226071 [⟨26,100000000,243145866574404640⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1616,662⟩ ⟨2633,958⟩) 2526 2550 50275 7578 397800) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2633,958⟩ (finish auxSeed6)) 2526 2550 50275 7578 397800) 26 243145866574404640 := ⟨r6,52,310,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2633,958⟩ (finish auxSeed6)) 2550 261688793602554916 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2633,958⟩ (finish auxSeed6)) 2526 2550 50275 7578 397800) := schedule (strip auxSeed6 ⟨2633,958⟩ (finish auxSeed6)) 2550 261688793602554916 17875233454978368 [⟨26,100000000,243145866574404640⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2633,958⟩ (finish auxSeed6)) 2526 2550 50275 7578 397800) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2526 2550 50275 7578 397800 261688793602554916 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1616,662⟩ sched6_0 (WindowCoverSemantic.more ⟨1616,662⟩ ⟨2633,958⟩ sched6_1 (WindowCoverSemantic.last ⟨2633,958⟩ sched6_2))⟩
def stops : List Stop := [⟨711450,159292366413205729,107592298992893982⟩,⟨627300,143271509840457651,123613155565642060⟩,⟨581400,129713309783032782,137171355623066929⟩,⟨504900,94269215077820564,172615450328279147⟩,⟨428400,43944552905506679,222940112500593032⟩,⟨397800,5195871803544795,261688793602554916⟩]
theorem gate : doorsSemantic d0 2526 2550 50275 7578 stops := ⟨f0,f1,f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨351838220040772379317,293723405167165543,1001223,[]⟩
theorem fit : fitAllPlus d0 g0loss 2526 2550 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2550 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24259],[49709,47656],[64190,62983,52020],[71427,70456,62191,46253],[73843,72936,65323,51558,33500],[76509,75664,68676,56683,43530,35433]],[(0,397800),(397800,47749),(445549,47749),(493298,11602),(504900,36147),(541047,11602),(552649,28751),(581400,7396),(588796,11602),(600398,28751),(629149,7396),(636545,47749),(684294,47749),(732043,47749),(779792,47749),(827541,143247),(970788,2130956780)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2526 2550 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2526 2550 50275 7578 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2526to2550

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3401to3425
theorem fp : FracPrice 3401 51150 10203 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3956,1304,2908,⟨1409281745,6463666246148,2389194083156,68595651038510496⟩,14117328181500⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 67774547130130824
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1150000,585986,585986⟩
def g1 : Grid := ⟨3956,1156,2883,⟨1132779339,5117290490886,1708151549266,56187587236222848⟩,11365807934760⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3956 1156 578 1150000 129476441024824615200 := approveClipFast 3956 1156 578 1150000 99 752 3294 129476441024824615200 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5052,5693894,5729897⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3401 3425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3956 1304 695 1150000 148065026816335769352 := approveClipFast 3956 1304 695 1150000 74 930 3166 148065026816335769352 (by decide +kernel)
theorem e5 : Band.Earn 3956 1304 695 5052 464754245995537416 := approveClipFast 3956 1304 695 5052 74 930 3166 464754245995537416 (by decide +kernel)
theorem e6 : Band.Earn 3956 1156 578 5052 412119349980580224 := approveClipFast 3956 1156 578 5052 99 752 3294 412119349980580224 (by decide +kernel)
def r1 : Suite := ⟨⟨3956,1304,1150000,5052,6,689,342,620,695,578,1156,6⟩,682,683,622,12,11,1,20788,173241,2868183,572122,4604053,918380,183191,⟨2939,6,660,55,57,65,12,114,32,4006600490016,405,133⟩,⟨14730,6,660,77,265,189,16,282,68,34,741,220⟩,6139,2016,1168,97⟩
theorem ts1 : SoundFracSemi r1 3425 51150 10203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3401 3425 51150 10203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3401 3425 g0 g1 g0loss 148065026816335769352 464754245995537416 129476441024824615200 412119349980580224 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1753,720⟩) 3401 3425 51150 10203 708975) 42 114009307773690704 := ⟨r1,69,347,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1753,720⟩) 3425 120666613965163148 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1753,720⟩) 3401 3425 51150 10203 708975) := schedule (strip auxSeed1 empty ⟨1753,720⟩) 3425 120666613965163148 1916872829844869 [⟨42,100000000,114009307773690704⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1753,720⟩) 3401 3425 51150 10203 708975) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 708975) 42 114009307773690704 := ⟨r1,69,347,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 120666613965163148 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 708975) := schedule (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 120666613965163148 3833745659007147 [⟨42,100000000,114009307773690704⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 708975) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3401 3425 51150 10203 708975) 42 114009307773690704 := ⟨r1,69,347,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3425 120666613965163148 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3401 3425 51150 10203 708975) := schedule (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3425 120666613965163148 5752359517078747 [⟨42,100000000,114009307773690704⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3401 3425 51150 10203 708975) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3401 3425 51150 10203 708975 120666613965163148 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched1_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched1_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4825,5567017,5602125⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3401 3425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3956 1304 687 1150000 148904158080681306864 := approveClipFast 3956 1304 687 1150000 74 930 3174 148904158080681306864 (by decide +kernel)
theorem e8 : Band.Earn 3956 1304 687 4825 438625581779589264 := approveClipFast 3956 1304 687 4825 74 930 3174 438625581779589264 (by decide +kernel)
theorem e9 : Band.Earn 3956 1156 578 4825 386530763407050600 := approveClipFast 3956 1156 578 4825 99 752 3294 386530763407050600 (by decide +kernel)
def r2 : Suite := ⟨⟨3956,1304,1150000,4825,6,683,340,620,687,578,1156,6⟩,679,683,622,12,11,0,20936,174483,2709431,540456,2709431,585787,116848,⟨3111,6,660,56,60,83,11,125,31,4006900500015,425,135⟩,⟨15593,6,660,78,283,209,16,289,68,34,754,222⟩,4037,1304,1174,119⟩
theorem ts2 : SoundFracSemi r2 3425 51150 10203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3401 3425 51150 10203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3401 3425 g0 g1 g0loss 148904158080681306864 438625581779589264 129476441024824615200 386530763407050600 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1753,720⟩) 3401 3425 51150 10203 647325) 40 131945040634012192 := ⟨r2,63,343,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1753,720⟩) 3425 139045915360678420 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1753,720⟩) 3401 3425 51150 10203 647325) := schedule (strip auxSeed2 empty ⟨1753,720⟩) 3425 139045915360678420 2211297109480071 [⟨40,100000000,131945040634012192⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1753,720⟩) 3401 3425 51150 10203 647325) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 647325) 40 131945040634012192 := ⟨r2,63,343,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 139045915360678420 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 647325) := schedule (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 139045915360678420 4422594218172708 [⟨40,100000000,131945040634012192⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 647325) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3401 3425 51150 10203 647325) 40 131945040634012192 := ⟨r2,63,343,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3425 139045915360678420 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3401 3425 51150 10203 647325) := schedule (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3425 139045915360678420 6635899771105757 [⟨40,100000000,131945040634012192⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3401 3425 51150 10203 647325) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3401 3425 51150 10203 647325 139045915360678420 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched2_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched2_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4650,5460750,5495108⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3401 3425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3956 1304 681 1150000 149524302925171850832 := approveClipFast 3956 1304 681 1150000 74 930 3180 149524302925171850832 (by decide +kernel)
theorem e11 : Band.Earn 3956 1304 681 4650 418164568830997632 := approveClipFast 3956 1304 681 4650 74 930 3180 418164568830997632 (by decide +kernel)
theorem e12 : Band.Earn 3956 1156 578 4650 366803879484726000 := approveClipFast 3956 1156 578 4650 99 752 3294 366803879484726000 (by decide +kernel)
def r3 : Suite := ⟨⟨3956,1304,1150000,4650,6,677,337,619,681,578,1156,6⟩,673,677,620,11,10,0,13962,175442,2436206,485955,2436206,529893,105698,⟨3460,6,660,60,62,76,12,128,32,4006900550016,455,143⟩,⟨17342,6,660,84,284,201,17,295,70,35,796,236⟩,4375,1376,1216,123⟩
theorem ts3 : SoundFracSemi r3 3425 51150 10203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3401 3425 51150 10203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3401 3425 g0 g1 g0loss 149524302925171850832 418164568830997632 129476441024824615200 366803879484726000 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1753,720⟩) 3401 3425 51150 10203 595950) 38 148172362504871722 := ⟨r3,58,340,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1753,720⟩) 3425 156378497835347963 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1753,720⟩) 3401 3425 51150 10203 595950) := schedule (strip auxSeed3 empty ⟨1753,720⟩) 3425 156378497835347963 2569241020288204 [⟨38,100000000,148172362504871722⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1753,720⟩) 3401 3425 51150 10203 595950) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 595950) 38 148172362504871722 := ⟨r3,58,340,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 156378497835347963 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 595950) := schedule (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 156378497835347963 5138482039661512 [⟨38,100000000,148172362504871722⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 595950) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3401 3425 51150 10203 595950) 38 148172362504871722 := ⟨r3,58,340,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3425 156378497835347963 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3401 3425 51150 10203 595950) := schedule (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3425 156378497835347963 7710056611277666 [⟨38,100000000,148172362504871722⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3401 3425 51150 10203 595950) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3401 3425 51150 10203 595950 156378497835347963 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched3_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched3_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4457,5333878,5367341⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3401 3425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 3956 1304 673 1150000 150338922610103425080 := approveClipFast 3956 1304 673 1150000 74 930 3188 150338922610103425080 (by decide +kernel)
theorem e14 : Band.Earn 3956 1304 673 4457 395833103601810624 := approveClipFast 3956 1304 673 4457 74 930 3188 395833103601810624 (by decide +kernel)
theorem e15 : Band.Earn 3956 1156 578 4457 345047944644676584 := approveClipFast 3956 1156 578 4457 99 752 3294 345047944644676584 (by decide +kernel)
def r4 : Suite := ⟨⟨3956,1304,1150000,4457,6,671,335,619,673,578,1156,6⟩,667,671,620,10,9,0,14060,176682,2120726,423025,2120726,465339,92822,⟨3974,6,660,65,66,87,12,141,33,4007400590017,492,155⟩,⟨19922,6,660,91,298,229,17,324,73,37,867,253⟩,4809,1516,1276,129⟩
theorem ts4 : SoundFracSemi r4 3425 51150 10203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3401 3425 51150 10203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3401 3425 g0 g1 g0loss 150338922610103425080 395833103601810624 129476441024824615200 345047944644676584 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1753,720⟩) 3401 3425 51150 10203 534300) 37 175195479631110289 := ⟨r4,52,336,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1753,720⟩) 3425 184043646995373757 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1753,720⟩) 3401 3425 51150 10203 534300) := schedule (strip auxSeed4 empty ⟨1753,720⟩) 3425 184043646995373757 2777460418473465 [⟨37,100000000,175195479631110289⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1753,720⟩) 3401 3425 51150 10203 534300) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 534300) 37 175195479631110289 := ⟨r4,52,336,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 184043646995373757 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 534300) := schedule (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 184043646995373757 5554920835957888 [⟨37,100000000,175195479631110289⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 534300) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3401 3425 51150 10203 534300) 37 175195479631110289 := ⟨r4,52,336,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3425 184043646995373757 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3401 3425 51150 10203 534300) := schedule (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3425 184043646995373757 8334903924121226 [⟨37,100000000,175195479631110289⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3401 3425 51150 10203 534300) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3401 3425 51150 10203 534300 184043646995373757 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched4_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched4_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4279,5206724,5239289⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3401 3425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 3956 1304 661 1150000 151534707703857404136 := approveClipFast 3956 1304 661 1150000 74 930 3200 151534707703857404136 (by decide +kernel)
theorem e17 : Band.Earn 3956 1304 661 4279 376462467902765304 := approveClipFast 3956 1304 661 4279 74 930 3200 376462467902765304 (by decide +kernel)
theorem e18 : Band.Earn 3956 1156 578 4279 324982885569397848 := approveClipFast 3956 1156 578 4279 99 752 3294 324982885569397848 (by decide +kernel)
def r5 : Suite := ⟨⟨3956,1304,1150000,4279,6,665,335,619,661,578,1156,6⟩,661,665,620,8,8,0,14060,176682,1805781,360203,1805781,400693,79927,⟨4667,6,660,78,63,101,12,152,36,4007000710018,575,179⟩,⟨23396,6,660,100,314,242,18,346,78,39,943,276⟩,5824,1814,1355,136⟩
theorem ts5 : SoundFracSemi r5 3425 51150 10203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3401 3425 51150 10203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3401 3425 g0 g1 g0loss 151534707703857404136 376462467902765304 129476441024824615200 324982885569397848 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1753,720⟩) 3401 3425 51150 10203 472650) 35 227905547035589511 := ⟨r5,46,330,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1753,720⟩) 3425 238259676711401051 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1753,720⟩) 3401 3425 51150 10203 472650) := schedule (strip auxSeed5 empty ⟨1753,720⟩) 3425 238259676711401051 3266563959243740 [⟨35,100000000,227905547035589511⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1753,720⟩) 3401 3425 51150 10203 472650) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 472650) 35 227905547035589511 := ⟨r5,46,330,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 238259676711401051 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 472650) := schedule (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 238259676711401051 6533127917324272 [⟨35,100000000,227905547035589511⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 472650) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3401 3425 51150 10203 472650) 35 227905547035589511 := ⟨r5,46,330,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3425 238259676711401051 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3401 3425 51150 10203 472650) := schedule (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3425 238259676711401051 9802658781815413 [⟨35,100000000,227905547035589511⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3401 3425 51150 10203 472650) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3401 3425 51150 10203 472650 238259676711401051 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched5_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched5_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4168,5121935,5153902⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3401 3425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 3956 1304 653 1150000 152314532263341046944 := approveClipFast 3956 1304 653 1150000 74 930 3208 152314532263341046944 (by decide +kernel)
theorem e20 : Band.Earn 3956 1304 653 4168 364312279928230560 := approveClipFast 3956 1304 653 4168 74 930 3208 364312279928230560 (by decide +kernel)
theorem e21 : Band.Earn 3956 1156 578 4168 312470404910094816 := approveClipFast 3956 1156 578 4168 99 752 3294 312470404910094816 (by decide +kernel)
def r6 : Suite := ⟨⟨3956,1304,1150000,4168,6,661,335,619,653,578,1156,7⟩,657,661,620,8,7,0,14060,176682,1604044,319962,1604044,359252,71660,⟨5254,6,660,79,71,80,15,138,47,4008000710080,561,187⟩,⟨26339,6,660,109,316,248,19,367,82,40,1018,298⟩,5690,1898,1419,142⟩
theorem ts6 : SoundFracSemi r6 3425 51150 10203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3401 3425 51150 10203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3401 3425 g0 g1 g0loss 152314532263341046944 364312279928230560 129476441024824615200 312470404910094816 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1753,720⟩) 3401 3425 51150 10203 431550) 35 253276872250875079 := ⟨r6,42,326,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1753,720⟩) 3425 263631001926686619 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1753,720⟩) 3401 3425 51150 10203 431550) := schedule (strip auxSeed6 empty ⟨1753,720⟩) 3425 263631001926686619 3266563959243740 [⟨35,100000000,253276872250875079⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1753,720⟩) 3401 3425 51150 10203 431550) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 431550) 35 253276872250875079 := ⟨r6,42,326,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 263631001926686619 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 431550) := schedule (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3425 263631001926686619 6533127917324272 [⟨35,100000000,253276872250875079⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3401 3425 51150 10203 431550) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3401 3425 51150 10203 431550) 35 253276872250875079 := ⟨r6,42,326,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3425 263631001926686619 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3401 3425 51150 10203 431550) := schedule (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3425 263631001926686619 9802658781815413 [⟨35,100000000,253276872250875079⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3401 3425 51150 10203 431550) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3401 3425 51150 10203 431550 263631001926686619 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched6_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched6_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched6_2))⟩
def stops : List Stop := [⟨708975,145210446021156563,120666613965163148⟩,⟨647325,126831144625641291,139045915360678420⟩,⟨595950,109498562150971748,156378497835347963⟩,⟨534300,81833412990945954,184043646995373757⟩,⟨472650,27617383274918660,238259676711401051⟩,⟨431550,2246058059633092,263631001926686619⟩]
theorem gate : doorsSemantic d0 3401 3425 51150 10203 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨457352848070109229057,350772146645566465,1001124,[]⟩
theorem fit : fitAllPlus d0 g0loss 3401 3425 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3425 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[16745],[38978,37884],[56095,55575,48869],[61839,61412,56106,39000],[64956,64569,59831,45910,33335],[67965,67612,63333,51493,42487,33998]],[(0,431550),(431550,41100),(472650,6649),(479299,41100),(520399,6649),(527048,7252),(534300,40497),(574797,7252),(582049,40497),(622546,7252),(629798,40497),(670295,7252),(677547,40497),(718044,47749),(765793,47749),(813542,47749),(861291,95498),(956789,143247),(1100036,2130952430)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3401 3425 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3401 3425 51150 10203 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3401to3425

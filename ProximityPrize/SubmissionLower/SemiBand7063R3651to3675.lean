import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3651to3675
theorem fp : FracPrice 3651 51400 10953 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3956,1304,2908,⟨1409281745,6463666246148,2389194083156,68595651038510496⟩,14117328181500⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 67774547130130824
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1230000,585966,585966⟩
def g1 : Grid := ⟨3956,1158,2883,⟨1136359200,5134528201400,1716438930280,56349671608064928⟩,11398135667028⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,4934,5999689,6035237⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3651 3675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3956 1304 679 1230000 160058452264358201928 := approveClipFast 3956 1304 679 1230000 50 901 3161 160058452264358201928 (by decide +kernel)
theorem e1 : Band.Earn 3956 1304 679 4934 455775909424780392 := approveClipFast 3956 1304 679 4934 51 901 3161 455775909424780392 (by decide +kernel)
theorem e2 : Band.Earn 3956 1158 579 1230000 138833450600321044224 := approveClipFast 3956 1158 579 1230000 95 748 3294 138833450600321044224 (by decide +kernel)
theorem e3 : Band.Earn 3956 1158 579 4934 399776421627532872 := approveClipFast 3956 1158 579 4934 97 748 3294 399776421627532872 (by decide +kernel)
def r0 : Suite := ⟨⟨3956,1304,1230000,4934,5,682,343,618,679,579,1158,6⟩,677,677,619,12,12,1,15514,170826,2846438,606557,3825058,815094,173691,⟨2961,6,660,55,58,76,11,128,27,3006300510076,431,131⟩,⟨13894,6,660,73,272,162,17,273,58,29,708,202⟩,5501,1672,1121,102⟩
theorem ts0 : SoundFracSemi r0 3675 51400 10953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3651 3675 51400 10953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3651 3675 g0 g1 g0loss 160058452264358201928 455775909424780392 138833450600321044224 399776421627532872 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1753,720⟩) 3651 3675 51400 10953 705600) 44 118222503548774673 := ⟨r0,64,339,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1753,720⟩) 3675 124629999170490186 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1753,720⟩) 3651 3675 51400 10953 705600) := schedule (strip auxSeed0 empty ⟨1753,720⟩) 3675 124629999170490186 1678703777267133 [⟨44,100000000,118222503548774673⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1753,720⟩) 3651 3675 51400 10953 705600) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 705600) 44 118222503548774673 := ⟨r0,64,339,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 124629999170490186 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 705600) := schedule (strip auxSeed0 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 124629999170490186 3357407553936488 [⟨44,100000000,118222503548774673⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 705600) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2854,1044⟩ (finish auxSeed0)) 3651 3675 51400 10953 705600) 44 118222503548774673 := ⟨r0,64,339,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2854,1044⟩ (finish auxSeed0)) 3675 124629999170490186 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2854,1044⟩ (finish auxSeed0)) 3651 3675 51400 10953 705600) := schedule (strip auxSeed0 ⟨2854,1044⟩ (finish auxSeed0)) 3675 124629999170490186 5037636038849865 [⟨44,100000000,118222503548774673⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2854,1044⟩ (finish auxSeed0)) 3651 3675 51400 10953 705600) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3651 3675 51400 10953 705600 124629999170490186 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched0_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched0_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched0_2))⟩
def g2 : Grid := ⟨3956,1150,2882,⟨1122066432,5065737172992,1683436828800,55702275476580864⟩,11259803237136⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,4710,5858712,5893333⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3651 3675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3956 1304 673 1230000 160770398516520060456 := approveClipFast 3956 1304 673 1230000 64 888 3174 160770398516520060456 (by decide +kernel)
theorem e5 : Band.Earn 3956 1304 673 4710 429068611172695176 := approveClipFast 3956 1304 673 4710 64 888 3174 429068611172695176 (by decide +kernel)
theorem e6 : Band.Earn 3956 1150 575 1230000 137482595267699637720 := approveClipFast 3956 1150 575 1230000 95 742 3300 137482595267699637720 (by decide +kernel)
theorem e7 : Band.Earn 3956 1150 575 4710 370932535226883240 := approveClipFast 3956 1150 575 4710 95 742 3300 370932535226883240 (by decide +kernel)
def r1 : Suite := ⟨⟨3956,1304,1230000,4710,5,675,339,617,673,575,1150,6⟩,669,670,618,11,10,1,15657,172404,2449828,522042,4002874,852986,181765,⟨3440,6,660,60,61,87,11,144,28,4006500570086,483,141⟩,⟨16143,6,660,82,267,156,19,303,61,29,792,223⟩,7637,2230,1180,97⟩
theorem ts1 : SoundFracSemi r1 3675 51400 10953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3651 3675 51400 10953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3651 3675 g0 g2 g0loss 160770398516520060456 429068611172695176 137482595267699637720 370932535226883240 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1753,720⟩) 3651 3675 51400 10953 639450) 42 137886038832481282 := ⟨r1,58,336,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1753,720⟩) 3675 144550854413387944 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1753,720⟩) 3651 3675 51400 10953 639450) := schedule (strip auxSeed1 empty ⟨1753,720⟩) 3675 144550854413387944 1924005203359044 [⟨42,100000000,137886038832481282⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1753,720⟩) 3651 3675 51400 10953 639450) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 639450) 42 137886038832481282 := ⟨r1,58,336,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 144550854413387944 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 639450) := schedule (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 144550854413387944 3848010406032958 [⟨42,100000000,137886038832481282⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 639450) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3651 3675 51400 10953 639450) 42 137886038832481282 := ⟨r1,58,336,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3675 144550854413387944 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3651 3675 51400 10953 639450) := schedule (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3675 144550854413387944 5773763115702944 [⟨42,100000000,137886038832481282⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2854,1044⟩ (finish auxSeed1)) 3651 3675 51400 10953 639450) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3651 3675 51400 10953 639450 144550854413387944 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched1_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched1_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4576,5767781,5801805⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3651 3675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3956 1304 665 1230000 161605368656090948160 := approveClipFast 3956 1304 665 1230000 64 888 3174 161605368656090948160 (by decide +kernel)
theorem e9 : Band.Earn 3956 1304 665 4576 414328909925051712 := approveClipFast 3956 1304 665 4576 64 888 3174 414328909925051712 (by decide +kernel)
theorem e10 : Band.Earn 3956 1150 575 4576 355937748028627032 := approveClipFast 3956 1150 575 4576 95 742 3300 355937748028627032 (by decide +kernel)
def r2 : Suite := ⟨⟨3956,1304,1230000,4576,5,671,339,617,665,575,1150,6⟩,667,671,618,11,10,0,15657,172404,2334469,497459,2334469,547006,116563,⟨3610,6,660,60,65,91,11,147,29,4007100560087,480,143⟩,⟨16941,6,660,83,281,163,19,309,62,30,804,226⟩,4647,1386,1192,120⟩
theorem ts2 : SoundFracSemi r2 3675 51400 10953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3651 3675 51400 10953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3651 3675 g0 g2 g0loss 161605368656090948160 414328909925051712 137482595267699637720 355937748028627032 g0ok g2ok g0lossok fp e8 e9 e6 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1753,720⟩) 3651 3675 51400 10953 595350) 41 155504557978022663 := ⟨r2,54,332,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1753,720⟩) 3675 162316704365069163 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1753,720⟩) 3651 3675 51400 10953 595350) := schedule (strip auxSeed2 empty ⟨1753,720⟩) 3675 162316704365069163 2064732233336944 [⟨41,100000000,155504557978022663⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1753,720⟩) 3651 3675 51400 10953 595350) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 595350) 41 155504557978022663 := ⟨r2,54,332,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 162316704365069163 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 595350) := schedule (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 162316704365069163 4129464465938646 [⟨41,100000000,155504557978022663⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 595350) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3651 3675 51400 10953 595350) 41 155504557978022663 := ⟨r2,54,332,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3675 162316704365069163 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3651 3675 51400 10953 595350) := schedule (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3675 162316704365069163 6196072023002294 [⟨41,100000000,155504557978022663⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2854,1044⟩ (finish auxSeed2)) 3651 3675 51400 10953 595350) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3651 3675 51400 10953 595350 162316704365069163 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched2_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched2_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4394,5635399,5668552⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3651 3675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3956 1304 661 1230000 162111676269618065160 := approveClipFast 3956 1304 661 1230000 78 873 3188 162111676269618065160 (by decide +kernel)
theorem e12 : Band.Earn 3956 1304 661 4394 392077251939171816 := approveClipFast 3956 1304 661 4394 79 873 3188 392077251939171816 (by decide +kernel)
theorem e13 : Band.Earn 3956 1158 579 4394 338755953370826952 := approveClipFast 3956 1158 579 4394 97 748 3294 338755953370826952 (by decide +kernel)
def r3 : Suite := ⟨⟨3956,1304,1230000,4394,5,665,335,617,661,579,1158,6⟩,662,665,618,10,9,0,15882,174876,2079276,443080,1916256,408341,87014,⟨4053,6,660,65,67,88,12,159,30,4007100620088,528,153⟩,⟨19020,6,660,90,283,154,21,315,70,34,852,248⟩,4797,1390,1238,137⟩
theorem ts3 : SoundFracSemi r3 3675 51400 10953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3651 3675 51400 10953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3651 3675 g0 g1 g0loss 162111676269618065160 392077251939171816 138833450600321044224 338755953370826952 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1753,720⟩) 3651 3675 51400 10953 529200) 39 183891976332707674 := ⟨r3,48,330,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1753,720⟩) 3675 191545445400206978 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1753,720⟩) 3651 3675 51400 10953 529200) := schedule (strip auxSeed3 empty ⟨1753,720⟩) 3675 191545445400206978 2390185651616680 [⟨39,100000000,183891976332707674⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1753,720⟩) 3651 3675 51400 10953 529200) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 529200) 39 183891976332707674 := ⟨r3,48,330,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 191545445400206978 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 529200) := schedule (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 191545445400206978 4780371302382225 [⟨39,100000000,183891976332707674⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 529200) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3651 3675 51400 10953 529200) 39 183891976332707674 := ⟨r3,48,330,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3675 191545445400206978 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3651 3675 51400 10953 529200) := schedule (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3675 191545445400206978 7172727875628030 [⟨39,100000000,183891976332707674⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2854,1044⟩ (finish auxSeed3)) 3651 3675 51400 10953 529200) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3651 3675 51400 10953 529200 191545445400206978 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched3_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched3_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched3_2))⟩
def g3 : Grid := ⟨3956,1172,2886,⟨1161542099,5255936305126,1775140781866,57488638741362432⟩,11653720705572⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4295,5558678,5591327⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3651 3675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3956 1304 655 1230000 162775064843356937472 := approveClipFast 3956 1304 655 1230000 83 869 3192 162775064843356937472 (by decide +kernel)
theorem e15 : Band.Earn 3956 1304 655 4295 381087145079236512 := approveClipFast 3956 1304 655 4295 83 869 3192 381087145079236512 (by decide +kernel)
theorem e16 : Band.Earn 3956 1172 586 1230000 141194672680759088112 := approveClipFast 3956 1172 586 1230000 97 759 3287 141194672680759088112 (by decide +kernel)
theorem e17 : Band.Earn 3956 1172 586 4295 332934968467973880 := approveClipFast 3956 1172 586 4295 98 759 3287 332934968467973880 (by decide +kernel)
def r4 : Suite := ⟨⟨3956,1304,1230000,4295,5,662,335,618,655,586,1172,7⟩,659,662,619,9,8,0,15964,175778,1868882,398246,1733003,369291,78693,⟨4510,6,660,72,67,98,12,162,32,4007100680098,567,167⟩,⟨21161,6,660,97,286,157,22,333,73,36,912,265⟩,5280,1556,1291,143⟩
theorem ts4 : SoundFracSemi r4 3675 51400 10953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3651 3675 51400 10953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3651 3675 g0 g3 g0loss 162775064843356937472 381087145079236512 141194672680759088112 332934968467973880 g0ok g3ok g0lossok fp e14 e15 e16 e17 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1753,720⟩) 3651 3675 51400 10953 485100) 38 215343426979315028 := ⟨r4,44,327,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1753,720⟩) 3675 223579012845689184 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1753,720⟩) 3651 3675 51400 10953 485100) := schedule (strip auxSeed4 empty ⟨1753,720⟩) 3675 223579012845689184 2578800750239679 [⟨38,100000000,215343426979315028⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1753,720⟩) 3651 3675 51400 10953 485100) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 485100) 38 215343426979315028 := ⟨r4,44,327,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 223579012845689184 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 485100) := schedule (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 223579012845689184 5157601499561058 [⟨38,100000000,215343426979315028⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 485100) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3651 3675 51400 10953 485100) 38 215343426979315028 := ⟨r4,44,327,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3675 223579012845689184 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3651 3675 51400 10953 485100) := schedule (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3675 223579012845689184 7738744483895445 [⟨38,100000000,215343426979315028⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2854,1044⟩ (finish auxSeed4)) 3651 3675 51400 10953 485100) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3651 3675 51400 10953 485100 223579012845689184 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched4_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched4_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4221,5498982,5531238⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3651 3675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 3956 1304 652 1230000 163104537492347613408 := approveClipFast 3956 1304 652 1230000 85 867 3194 163104537492347613408 (by decide +kernel)
theorem e19 : Band.Earn 3956 1304 652 4221 372317504069946240 := approveClipFast 3956 1304 652 4221 86 867 3194 372317504069946240 (by decide +kernel)
theorem e20 : Band.Earn 3956 1158 579 4221 319206803355252648 := approveClipFast 3956 1158 579 4221 97 748 3294 319206803355252648 (by decide +kernel)
def r5 : Suite := ⟨⟨3956,1304,1230000,4221,5,659,334,617,652,579,1158,7⟩,656,659,618,8,8,0,15938,175494,1758873,374804,1636801,348791,74325,⟨4792,6,660,79,64,103,12,167,33,4007100720103,599,181⟩,⟨22485,6,660,99,301,167,22,347,74,36,938,270⟩,5694,1722,1319,146⟩
theorem ts5 : SoundFracSemi r5 3675 51400 10953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3651 3675 51400 10953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3651 3675 g0 g1 g0loss 163104537492347613408 372317504069946240 138833450600321044224 319206803355252648 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1753,720⟩) 3651 3675 51400 10953 463050) 37 240431037152510905 := ⟨r5,42,325,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1753,720⟩) 3675 249311020676711670 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1753,720⟩) 3651 3675 51400 10953 463050) := schedule (strip auxSeed5 empty ⟨1753,720⟩) 3675 249311020676711670 2787794899100953 [⟨37,100000000,240431037152510905⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1753,720⟩) 3651 3675 51400 10953 463050) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 463050) 37 240431037152510905 := ⟨r5,42,325,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 249311020676711670 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 463050) := schedule (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 249311020676711670 5575589797209185 [⟨37,100000000,240431037152510905⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 463050) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3651 3675 51400 10953 463050) 37 240431037152510905 := ⟨r5,42,325,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3675 249311020676711670 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3651 3675 51400 10953 463050) := schedule (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3675 249311020676711670 8365916752445581 [⟨37,100000000,240431037152510905⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2854,1044⟩ (finish auxSeed5)) 3651 3675 51400 10953 463050) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3651 3675 51400 10953 463050 249311020676711670 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched5_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched5_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4156,5444792,5476693⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3651 3675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3956 1304 652 1230000 163134215389470842568 := approveClipFast 3956 1304 652 1230000 91 861 3200 163134215389470842568 (by decide +kernel)
theorem e22 : Band.Earn 3956 1304 652 4156 363793495334327928 := approveClipFast 3956 1304 652 4156 92 861 3200 363793495334327928 (by decide +kernel)
theorem e23 : Band.Earn 3956 1172 586 4156 316960684430763600 := approveClipFast 3956 1172 586 4156 98 759 3287 316960684430763600 (by decide +kernel)
def r6 : Suite := ⟨⟨3956,1304,1230000,4156,5,656,331,617,652,586,1172,7⟩,653,656,618,8,7,0,16106,177348,1616420,344448,1513184,322449,68711,⟨5214,6,660,79,70,79,15,137,47,4008000710079,560,187⟩,⟨24466,6,660,107,294,180,22,370,75,37,1009,287⟩,5321,1778,1365,150⟩
theorem ts6 : SoundFracSemi r6 3675 51400 10953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3651 3675 51400 10953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3651 3675 g0 g3 g0loss 163134215389470842568 363793495334327928 141194672680759088112 316960684430763600 g0ok g3ok g0lossok fp e21 e22 e16 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1753,720⟩) 3651 3675 51400 10953 429975) 36 254214218335050225 := ⟨r6,39,325,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1753,720⟩) 3675 263809482457564547 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1753,720⟩) 3651 3675 51400 10953 429975) := schedule (strip auxSeed6 empty ⟨1753,720⟩) 3675 263809482457564547 3019996480040027 [⟨36,100000000,254214218335050225⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1753,720⟩) 3651 3675 51400 10953 429975) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 429975) 36 254214218335050225 := ⟨r6,39,325,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 263809482457564547 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 429975) := schedule (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3675 263809482457564547 6039992959004648 [⟨36,100000000,254214218335050225⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1753,720⟩ ⟨2854,1044⟩) 3651 3675 51400 10953 429975) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3651 3675 51400 10953 429975) 36 254214218335050225 := ⟨r6,39,325,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3675 263809482457564547 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3651 3675 51400 10953 429975) := schedule (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3675 263809482457564547 9062732395715830 [⟨36,100000000,254214218335050225⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2854,1044⟩ (finish auxSeed6)) 3651 3675 51400 10953 429975) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3651 3675 51400 10953 429975 263809482457564547 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1753,720⟩ sched6_0 (WindowCoverSemantic.more ⟨1753,720⟩ ⟨2854,1044⟩ sched6_1 (WindowCoverSemantic.last ⟨2854,1044⟩ sched6_2))⟩
def stops : List Stop := [⟨705600,141247060815829525,124629999170490186⟩,⟨639450,121326205572931767,144550854413387944⟩,⟨595350,103560355621250548,162316704365069163⟩,⟨529200,74331614586112733,191545445400206978⟩,⟨485100,42298047140630527,223579012845689184⟩,⟨463050,16566039309608041,249311020676711670⟩,⟨429975,2067577528755164,263809482457564547⟩]
theorem gate : doorsSemantic d0 3651 3675 51400 10953 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨459054583985721325057,352077158850790465,1001124,[]⟩
theorem fit : fitAllPlus d0 g0loss 3651 3675 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3675 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[16262],[32792,31356],[44912,44164,38017],[54250,53740,49856,40915],[60620,60213,57184,50848,39677],[63920,63553,60855,55375,46525,33571],[67255,66924,64506,59703,52374,43207,34887]],[(0,429975),(429975,33075),(463050,14674),(477724,33075),(510799,14674),(525473,47749),(573222,22128),(595350,25621),(620971,47749),(668720,55125),(723845,40373),(764218,47749),(811967,47749),(859716,47749),(907465,47749),(955214,143247),(1098461,2130963657)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3651 3675 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3651 3675 51400 10953 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3651to3675

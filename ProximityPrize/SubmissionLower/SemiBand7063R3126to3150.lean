import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3126to3150
theorem fp : FracPrice 3126 50875 9378 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3962,1306,2912,⟨1415739960,6503149823910,2403823808960,69118917805989168⟩,14198724232980⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68291447223781608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1060000,586979,586979⟩
def g1 : Grid := ⟨3962,1192,2893,⟨1200029103,5448561481662,1864504575076,59428485248160288⟩,12049964356788⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5354,5425978,5463084⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3126 3150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3962 1306 697 1060000 137203186931266328928 := approveClipFast 3962 1306 697 1060000 74 931 3170 137203186931266328928 (by decide +kernel)
theorem e1 : Band.Earn 3962 1306 697 5354 506059455679853760 := approveClipFast 3962 1306 697 5354 74 931 3170 506059455679853760 (by decide +kernel)
theorem e2 : Band.Earn 3962 1192 596 1060000 125051056074199349424 := approveClipFast 3962 1192 596 1060000 99 753 3279 125051056074199349424 (by decide +kernel)
theorem e3 : Band.Earn 3962 1192 596 5354 466827998655731616 := approveClipFast 3962 1192 596 5354 99 753 3279 466827998655731616 (by decide +kernel)
def r0 : Suite := ⟨⟨3962,1306,1060000,5354,6,702,354,624,697,596,1192,6⟩,694,696,626,12,12,1,17357,169358,3048971,562029,5461805,1006797,185587,⟨2777,6,661,55,54,72,11,112,31,3006200490015,406,131⟩,⟨15064,6,661,75,294,193,16,287,68,34,734,216⟩,6856,2214,1215,95⟩
theorem ts0 : SoundFracSemi r0 3150 50875 9378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3126 3150 50875 9378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3126 3150 g0 g1 g0loss 137203186931266328928 506059455679853760 125051056074199349424 466827998655731616 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1756,722⟩) 3126 3150 50875 9378 737100) 42 111156010117154715 := ⟨r0,78,348,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1756,722⟩) 3150 117836285110470938 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1756,722⟩) 3126 3150 50875 9378 737100) := schedule (strip auxSeed0 empty ⟨1756,722⟩) 3150 117836285110470938 1918381446133207 [⟨42,100000000,111156010117154715⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1756,722⟩) 3126 3150 50875 9378 737100) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 737100) 42 111156010117154715 := ⟨r0,78,348,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 117836285110470938 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 737100) := schedule (strip auxSeed0 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 117836285110470938 3836762891586612 [⟨42,100000000,111156010117154715⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 737100) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2859,1044⟩ (finish auxSeed0)) 3126 3150 50875 9378 737100) 42 111156010117154715 := ⟨r0,78,348,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2859,1044⟩ (finish auxSeed0)) 3150 117836285110470938 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2859,1044⟩ (finish auxSeed0)) 3126 3150 50875 9378 737100) := schedule (strip auxSeed0 ⟨2859,1044⟩ (finish auxSeed0)) 3150 117836285110470938 5755144337040017 [⟨42,100000000,111156010117154715⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2859,1044⟩ (finish auxSeed0)) 3126 3150 50875 9378 737100) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3126 3150 50875 9378 737100 117836285110470938 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1756,722⟩ sched0_0 (WindowCoverSemantic.more ⟨1756,722⟩ ⟨2859,1044⟩ sched0_1 (WindowCoverSemantic.last ⟨2859,1044⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5181,5347639,5384143⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3126 3150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3962 1306 693 1060000 137593951903858456152 := approveClipFast 3962 1306 693 1060000 74 931 3174 137593951903858456152 (by decide +kernel)
theorem e5 : Band.Earn 3962 1306 693 5181 485349996883219920 := approveClipFast 3962 1306 693 5181 74 931 3174 485349996883219920 (by decide +kernel)
theorem e6 : Band.Earn 3962 1192 596 5181 446391689735895912 := approveClipFast 3962 1192 596 5181 99 753 3279 446391689735895912 (by decide +kernel)
def r1 : Suite := ⟨⟨3962,1306,1060000,5181,6,698,352,624,693,596,1192,6⟩,691,692,626,12,11,1,17484,170607,2897324,534075,4514863,832243,153410,⟨2922,6,661,55,57,89,10,130,28,4006400500014,430,131⟩,⟨15852,6,661,79,282,167,18,261,74,37,732,230⟩,6353,1936,1226,103⟩
theorem ts1 : SoundFracSemi r1 3150 50875 9378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3126 3150 50875 9378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3126 3150 g0 g1 g0loss 137593951903858456152 485349996883219920 125051056074199349424 446391689735895912 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1756,722⟩) 3126 3150 50875 9378 699300) 41 118663320447367639 := ⟨r1,74,346,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1756,722⟩) 3150 125490508941153628 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1756,722⟩) 3126 3150 50875 9378 699300) := schedule (strip auxSeed1 empty ⟨1756,722⟩) 3150 125490508941153628 2058697139046983 [⟨41,100000000,118663320447367639⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1756,722⟩) 3126 3150 50875 9378 699300) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 699300) 41 118663320447367639 := ⟨r1,74,346,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 125490508941153628 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 699300) := schedule (strip auxSeed1 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 125490508941153628 4117394277364441 [⟨41,100000000,118663320447367639⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 699300) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2859,1044⟩ (finish auxSeed1)) 3126 3150 50875 9378 699300) 41 118663320447367639 := ⟨r1,74,346,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2859,1044⟩ (finish auxSeed1)) 3150 125490508941153628 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2859,1044⟩ (finish auxSeed1)) 3126 3150 50875 9378 699300) := schedule (strip auxSeed1 ⟨2859,1044⟩ (finish auxSeed1)) 3150 125490508941153628 6176091415681900 [⟨41,100000000,118663320447367639⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2859,1044⟩ (finish auxSeed1)) 3126 3150 50875 9378 699300) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3126 3150 50875 9378 699300 125490508941153628 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1756,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1756,722⟩ ⟨2859,1044⟩ sched1_1 (WindowCoverSemantic.last ⟨2859,1044⟩ sched1_2))⟩
def g2 : Grid := ⟨3962,1156,2887,⟨1134790785,5133219131760,1711251188710,56471760304210848⟩,11402940003912⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,4925,5221619,5257156⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3126 3150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3962 1306 687 1060000 138174015089875818240 := approveClipFast 3962 1306 687 1060000 74 931 3180 138174015089875818240 (by decide +kernel)
theorem e8 : Band.Earn 3962 1306 687 4925 454481359399079640 := approveClipFast 3962 1306 687 4925 74 931 3180 454481359399079640 (by decide +kernel)
theorem e9 : Band.Earn 3962 1156 578 1060000 119799576962731963368 := approveClipFast 3962 1156 578 1060000 99 753 3300 119799576962731963368 (by decide +kernel)
theorem e10 : Band.Earn 3962 1156 578 4925 399147978448419768 := approveClipFast 3962 1156 578 4925 99 753 3300 399147978448419768 (by decide +kernel)
def r2 : Suite := ⟨⟨3962,1306,1060000,4925,6,691,348,623,687,578,1156,6⟩,687,691,625,12,11,0,17648,172206,2752857,507445,2742153,505472,93175,⟨3076,6,661,56,59,83,11,125,31,4006800500015,425,135⟩,⟨16684,6,661,80,299,193,17,292,70,35,769,228⟩,4019,1306,1226,130⟩
theorem ts2 : SoundFracSemi r2 3150 50875 9378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3126 3150 50875 9378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3126 3150 g0 g2 g0loss 138174015089875818240 454481359399079640 119799576962731963368 399147978448419768 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1756,722⟩) 3126 3150 50875 9378 642600) 39 133610441722966584 := ⟨r2,68,343,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1756,722⟩) 3150 141241739742346920 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1756,722⟩) 3126 3150 50875 9378 642600) := schedule (strip auxSeed2 empty ⟨1756,722⟩) 3150 141241739742346920 2383199275589263 [⟨39,100000000,133610441722966584⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1756,722⟩) 3126 3150 50875 9378 642600) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 642600) 39 133610441722966584 := ⟨r2,68,343,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 141241739742346920 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 642600) := schedule (strip auxSeed2 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 141241739742346920 4766398550334011 [⟨39,100000000,133610441722966584⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 642600) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2859,1044⟩ (finish auxSeed2)) 3126 3150 50875 9378 642600) 39 133610441722966584 := ⟨r2,68,343,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2859,1044⟩ (finish auxSeed2)) 3150 141241739742346920 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2859,1044⟩ (finish auxSeed2)) 3126 3150 50875 9378 642600) := schedule (strip auxSeed2 ⟨2859,1044⟩ (finish auxSeed2)) 3150 141241739742346920 7149597825078759 [⟨39,100000000,133610441722966584⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2859,1044⟩ (finish auxSeed2)) 3126 3150 50875 9378 642600) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3126 3150 50875 9378 642600 141241739742346920 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1756,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1756,722⟩ ⟨2859,1044⟩ sched2_1 (WindowCoverSemantic.last ⟨2859,1044⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4709,5104634,5139273⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3126 3150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3962 1306 663 1060000 140478642508272699960 := approveClipFast 3962 1306 663 1060000 99 931 3204 140478642508272699960 (by decide +kernel)
theorem e12 : Band.Earn 3962 1306 663 4709 435413654448418800 := approveClipFast 3962 1306 663 4709 99 931 3204 435413654448418800 (by decide +kernel)
theorem e13 : Band.Earn 3962 1156 578 4709 374703751582457400 := approveClipFast 3962 1156 578 4709 99 753 3300 374703751582457400 (by decide +kernel)
def r3 : Suite := ⟨⟨3962,1306,1060000,4709,6,685,354,623,663,578,1156,6⟩,681,685,625,11,10,0,17265,168463,2385935,439809,2385935,441130,81315,⟨3549,6,661,60,64,78,12,132,32,4006900560016,465,143⟩,⟨19250,6,661,87,312,222,17,312,72,36,831,244⟩,4479,1378,1288,136⟩
theorem ts3 : SoundFracSemi r3 3150 50875 9378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3126 3150 50875 9378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3126 3150 g0 g2 g0loss 140478642508272699960 435413654448418800 119799576962731963368 374703751582457400 g0ok g2ok g0lossok fp e11 e12 e9 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1756,722⟩) 3126 3150 50875 9378 585900) 39 155132897890893048 := ⟨r3,62,331,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1756,722⟩) 3150 162764195910273384 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1756,722⟩) 3126 3150 50875 9378 585900) := schedule (strip auxSeed3 empty ⟨1756,722⟩) 3150 162764195910273384 2383199275589263 [⟨39,100000000,155132897890893048⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1756,722⟩) 3126 3150 50875 9378 585900) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 585900) 39 155132897890893048 := ⟨r3,62,331,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 162764195910273384 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 585900) := schedule (strip auxSeed3 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 162764195910273384 4766398550334011 [⟨39,100000000,155132897890893048⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 585900) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2859,1044⟩ (finish auxSeed3)) 3126 3150 50875 9378 585900) 39 155132897890893048 := ⟨r3,62,331,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2859,1044⟩ (finish auxSeed3)) 3150 162764195910273384 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2859,1044⟩ (finish auxSeed3)) 3126 3150 50875 9378 585900) := schedule (strip auxSeed3 ⟨2859,1044⟩ (finish auxSeed3)) 3150 162764195910273384 7149597825078759 [⟨39,100000000,155132897890893048⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2859,1044⟩ (finish auxSeed3)) 3126 3150 50875 9378 585900) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3126 3150 50875 9378 585900 162764195910273384 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1756,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1756,722⟩ ⟨2859,1044⟩ sched3_1 (WindowCoverSemantic.last ⟨2859,1044⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4480,4968292,5001884⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3126 3150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3962 1306 669 1060000 139892332834613916864 := approveClipFast 3962 1306 669 1060000 99 931 3198 139892332834613916864 (by decide +kernel)
theorem e15 : Band.Earn 3962 1306 669 4480 402836443990294464 := approveClipFast 3962 1306 669 4480 99 931 3198 402836443990294464 (by decide +kernel)
theorem e16 : Band.Earn 3962 1156 578 4480 348788344395858408 := approveClipFast 3962 1156 578 4480 99 753 3300 348788344395858408 (by decide +kernel)
def r4 : Suite := ⟨⟨3962,1306,1060000,4480,6,678,344,623,669,578,1156,7⟩,674,678,625,9,9,0,17902,174702,2096078,386378,2096078,390936,72063,⟨4039,6,661,71,60,109,11,161,31,4006700650015,548,165⟩,⟨21911,6,661,94,323,228,18,338,75,38,899,261⟩,5460,1644,1341,141⟩
theorem ts4 : SoundFracSemi r4 3150 50875 9378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3126 3150 50875 9378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3126 3150 g0 g2 g0loss 139892332834613916864 402836443990294464 119799576962731963368 348788344395858408 g0ok g2ok g0lossok fp e14 e15 e9 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1756,722⟩) 3126 3150 50875 9378 519750) 36 193339496242283807 := ⟨r4,55,334,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1756,722⟩) 3150 202906423991373407 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1756,722⟩) 3126 3150 50875 9378 519750) := schedule (strip auxSeed4 empty ⟨1756,722⟩) 3150 202906423991373407 3011169202963553 [⟨36,100000000,193339496242283807⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1756,722⟩) 3126 3150 50875 9378 519750) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 519750) 36 193339496242283807 := ⟨r4,55,334,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 202906423991373407 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 519750) := schedule (strip auxSeed4 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 202906423991373407 6022338404860062 [⟨36,100000000,193339496242283807⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 519750) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2859,1044⟩ (finish auxSeed4)) 3126 3150 50875 9378 519750) 36 193339496242283807 := ⟨r4,55,334,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2859,1044⟩ (finish auxSeed4)) 3150 202906423991373407 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2859,1044⟩ (finish auxSeed4)) 3126 3150 50875 9378 519750) := schedule (strip auxSeed4 ⟨2859,1044⟩ (finish auxSeed4)) 3150 202906423991373407 9033507606756571 [⟨36,100000000,193339496242283807⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2859,1044⟩ (finish auxSeed4)) 3126 3150 50875 9378 519750) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3126 3150 50875 9378 519750 202906423991373407 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1756,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1756,722⟩ ⟨2859,1044⟩ sched4_1 (WindowCoverSemantic.last ⟨2859,1044⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4359,4890468,4923462⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3126 3150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3962 1306 669 4359 386846004147121944 := approveClipFast 3962 1306 669 4359 99 931 3198 386846004147121944 (by decide +kernel)
theorem e18 : Band.Earn 3962 1156 578 4359 335095050642240600 := approveClipFast 3962 1156 578 4359 99 753 3300 335095050642240600 (by decide +kernel)
def r5 : Suite := ⟨⟨3962,1306,1060000,4359,6,674,340,623,669,578,1156,7⟩,670,674,625,9,8,0,18157,177198,1920614,354034,1920614,360430,66439,⟨4408,6,661,71,66,95,12,162,32,4007100670016,561,165⟩,⟨23913,6,661,100,324,248,18,352,78,39,949,276⟩,5607,1650,1382,145⟩
theorem ts5 : SoundFracSemi r5 3150 50875 9378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3126 3150 50875 9378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3126 3150 g0 g2 g0loss 139892332834613916864 386846004147121944 119799576962731963368 335095050642240600 g0ok g2ok g0lossok fp e14 e17 e9 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1756,722⟩) 3126 3150 50875 9378 481950) 34 207318129002454067 := ⟨r5,51,334,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1756,722⟩) 3150 218564958533737511 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1756,722⟩) 3126 3150 50875 9378 481950) := schedule (strip auxSeed5 empty ⟨1756,722⟩) 3150 218564958533737511 3557428656273186 [⟨34,100000000,207318129002454067⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1756,722⟩) 3126 3150 50875 9378 481950) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 481950) 34 207318129002454067 := ⟨r5,51,334,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 218564958533737511 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 481950) := schedule (strip auxSeed5 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 218564958533737511 7114857311285754 [⟨34,100000000,207318129002454067⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 481950) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2859,1044⟩ (finish auxSeed5)) 3126 3150 50875 9378 481950) 34 207318129002454067 := ⟨r5,51,334,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2859,1044⟩ (finish auxSeed5)) 3150 218564958533737511 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2859,1044⟩ (finish auxSeed5)) 3126 3150 50875 9378 481950) := schedule (strip auxSeed5 ⟨2859,1044⟩ (finish auxSeed5)) 3150 218564958533737511 10672285966298323 [⟨34,100000000,207318129002454067⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2859,1044⟩ (finish auxSeed5)) 3126 3150 50875 9378 481950) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3126 3150 50875 9378 481950 218564958533737511 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1756,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1756,722⟩ ⟨2859,1044⟩ sched5_1 (WindowCoverSemantic.last ⟨2859,1044⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4217,4793443,4825692⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3126 3150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 3962 1306 669 4217 368080364000588904 := approveClipFast 3962 1306 669 4217 99 931 3198 368080364000588904 (by decide +kernel)
theorem e20 : Band.Earn 3962 1156 578 4217 319025234832209784 := approveClipFast 3962 1156 578 4217 99 753 3300 319025234832209784 (by decide +kernel)
def r6 : Suite := ⟨⟨3962,1306,1060000,4217,6,668,334,622,669,578,1156,7⟩,664,668,624,8,7,0,18446,180028,1701460,313637,1701460,322285,59408,⟨4976,6,661,79,67,107,12,173,34,4007300730016,608,183⟩,⟨26993,6,661,110,321,254,19,375,82,40,1032,300⟩,6219,1872,1444,151⟩
theorem ts6 : SoundFracSemi r6 3150 50875 9378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3126 3150 50875 9378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3126 3150 g0 g2 g0loss 139892332834613916864 368080364000588904 119799576962731963368 319025234832209784 g0ok g2ok g0lossok fp e14 e19 e9 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1756,722⟩) 3126 3150 50875 9378 434700) 32 248180807961710260 := ⟨r6,46,334,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1756,722⟩) 3150 261535904573377544 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1756,722⟩) 3126 3150 50875 9378 434700) := schedule (strip auxSeed6 empty ⟨1756,722⟩) 3150 261535904573377544 4244226107847423 [⟨32,100000000,248180807961710260⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1756,722⟩) 3126 3150 50875 9378 434700) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 434700) 32 248180807961710260 := ⟨r6,46,334,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 261535904573377544 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 434700) := schedule (strip auxSeed6 ⟨1756,722⟩ ⟨2859,1044⟩) 3150 261535904573377544 8488452214190854 [⟨32,100000000,248180807961710260⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1756,722⟩ ⟨2859,1044⟩) 3126 3150 50875 9378 434700) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2859,1044⟩ (finish auxSeed6)) 3126 3150 50875 9378 434700) 32 248180807961710260 := ⟨r6,46,334,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2859,1044⟩ (finish auxSeed6)) 3150 261535904573377544 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2859,1044⟩ (finish auxSeed6)) 3126 3150 50875 9378 434700) := schedule (strip auxSeed6 ⟨2859,1044⟩ (finish auxSeed6)) 3150 261535904573377544 12732678320534284 [⟨32,100000000,248180807961710260⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2859,1044⟩ (finish auxSeed6)) 3126 3150 50875 9378 434700) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3126 3150 50875 9378 434700 261535904573377544 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1756,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1756,722⟩ ⟨2859,1044⟩ sched6_1 (WindowCoverSemantic.last ⟨2859,1044⟩ sched6_2))⟩
def stops : List Stop := [⟨737100,148019819752068773,117836285110470938⟩,⟨699300,140365595921386083,125490508941153628⟩,⟨642600,124614365120192791,141241739742346920⟩,⟨585900,103091908952266327,162764195910273384⟩,⟨519750,62949680871166304,202906423991373407⟩,⟨481950,47291146328802200,218564958533737511⟩,⟨434700,4320200289162167,261535904573377544⟩]
theorem gate : doorsSemantic d0 3126 3150 50875 9378 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨457574260750991615197,350404700012236567,1001122,[]⟩
theorem fit : fitAllPlus d0 g0loss 3126 3150 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3150 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20883],[46674,45200],[51369,50160,32212],[60594,59732,49335,44179],[64564,63806,55032,51015,35844],[67188,66488,58556,55054,43095,32276],[68392,67717,60126,56819,45879,36867,25322]],[(0,434700),(434700,47749),(482449,47749),(530198,47749),(577947,7953),(585900,39796),(625696,7953),(633649,8951),(642600,30845),(673445,7953),(681398,17902),(699300,21894),(721194,47749),(768943,47749),(816692,47749),(864441,47749),(912190,47749),(959939,143247),(1103186,2130953131)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3126 3150 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3126 3150 50875 9378 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3126to3150

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3501to3525
theorem fp : FracPrice 3501 51250 10503 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3976,1310,2923,⟨1429576192,6589502571392,2434787735520,70293384313137792⟩,14397679607040⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69452765014477368
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1180000,589103,589103⟩
def g1 : Grid := ⟨3976,1180,2901,⟨1183014747,5381312523522,1820217241710,59128162994279328⟩,11929277137212⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3976 1180 590 1180000 138545272348048173744 := approveClipFast 3976 1180 590 1180000 98 763 3302 138545272348048173744 (by decide +kernel)
def g2 : Grid := ⟨3976,1162,2897,⟨1150306704,5222825381886,1743581206836,57633881441814384⟩,11594300634420⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5015,5838160,5874102⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3501 3525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3976 1310 685 1180000 156245545873153510416 := approveClipFast 3976 1310 685 1180000 44 912 3172 156245545873153510416 (by decide +kernel)
theorem e5 : Band.Earn 3976 1310 685 5015 473291145870790320 := approveClipFast 3976 1310 685 5015 45 912 3172 473291145870790320 (by decide +kernel)
theorem e6 : Band.Earn 3976 1162 581 1180000 135588772756495695960 := approveClipFast 3976 1162 581 1180000 96 750 3313 135588772756495695960 (by decide +kernel)
theorem e7 : Band.Earn 3976 1162 581 5015 415532684710114920 := approveClipFast 3976 1162 581 5015 97 750 3313 415532684710114920 (by decide +kernel)
def r1 : Suite := ⟨⟨3976,1310,1180000,5015,5,689,347,622,685,581,1162,6⟩,683,684,624,12,12,1,21778,171930,2870424,588254,4563866,935303,191677,⟨2979,6,663,56,57,76,11,129,27,4006400510076,432,133⟩,⟨14533,6,663,75,275,169,17,284,58,29,731,206⟩,6530,2012,1153,96⟩
theorem ts1 : SoundFracSemi r1 3525 51250 10503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3501 3525 51250 10503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3501 3525 g0 g2 g0loss 156245545873153510416 473291145870790320 135588772756495695960 415532684710114920 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1762,724⟩) 3501 3525 51250 10503 708525) 43 117600574776948516 := ⟨r1,67,342,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1762,724⟩) 3525 124221147243254937 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1762,724⟩) 3501 3525 51250 10503 708525) := schedule (strip auxSeed1 empty ⟨1762,724⟩) 3525 124221147243254937 1818167477429214 [⟨43,100000000,117600574776948516⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1762,724⟩) 3501 3525 51250 10503 708525) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 708525) 43 117600574776948516 := ⟨r1,67,342,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 124221147243254937 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 708525) := schedule (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 124221147243254937 3636334954220382 [⟨43,100000000,117600574776948516⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 708525) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3501 3525 51250 10503 708525) 43 117600574776948516 := ⟨r1,67,342,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3525 124221147243254937 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3501 3525 51250 10503 708525) := schedule (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3525 124221147243254937 5454502431011549 [⟨43,100000000,117600574776948516⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3501 3525 51250 10503 708525) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3501 3525 51250 10503 708525 124221147243254937 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched1_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched1_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4815,5720811,5755949⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3501 3525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3976 1310 683 1180000 156540460738448639448 := approveClipFast 3976 1310 683 1180000 59 897 3185 156540460738448639448 (by decide +kernel)
theorem e9 : Band.Earn 3976 1310 683 4815 447885658914123168 := approveClipFast 3976 1310 683 4815 59 897 3185 447885658914123168 (by decide +kernel)
theorem e10 : Band.Earn 3976 1180 590 4815 400816439727719184 := approveClipFast 3976 1180 590 4815 98 763 3302 400816439727719184 (by decide +kernel)
def r2 : Suite := ⟨⟨3976,1310,1180000,4815,5,683,342,622,683,590,1180,6⟩,678,678,623,11,11,1,14704,175045,2615992,536112,3510145,719357,147422,⟨3268,6,663,60,58,83,11,140,27,4006500550083,467,141⟩,⟨15946,6,663,79,285,168,18,301,60,30,772,216⟩,6037,1824,1184,108⟩
theorem ts2 : SoundFracSemi r2 3525 51250 10503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3501 3525 51250 10503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3501 3525 g0 g1 g0loss 156540460738448639448 447885658914123168 138545272348048173744 400816439727719184 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1762,724⟩) 3501 3525 51250 10503 645075) 41 136136605452203453 := ⟨r2,61,341,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1762,724⟩) 3525 143042413684612321 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1762,724⟩) 3501 3525 51250 10503 645075) := schedule (strip auxSeed2 empty ⟨1762,724⟩) 3525 143042413684612321 2090470499909975 [⟨41,100000000,136136605452203453⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1762,724⟩) 3501 3525 51250 10503 645075) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 645075) 41 136136605452203453 := ⟨r2,61,341,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 143042413684612321 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 645075) := schedule (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 143042413684612321 4180940999086343 [⟨41,100000000,136136605452203453⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 645075) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3501 3525 51250 10503 645075) 41 136136605452203453 := ⟨r2,61,341,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3525 143042413684612321 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3501 3525 51250 10503 645075) := schedule (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3525 143042413684612321 6271411498262712 [⟨41,100000000,136136605452203453⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3501 3525 51250 10503 645075) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3501 3525 51250 10503 645075 143042413684612321 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched2_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched2_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4642,5611150,5645535⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3501 3525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3976 1310 677 1180000 157194058481468662104 := approveClipFast 3976 1310 677 1180000 67 889 3193 157194058481468662104 (by decide +kernel)
theorem e12 : Band.Earn 3976 1310 677 4642 427260770211075048 := approveClipFast 3976 1310 677 4642 68 889 3193 427260770211075048 (by decide +kernel)
theorem e13 : Band.Earn 3976 1180 590 4642 380480074923761136 := approveClipFast 3976 1180 590 4642 98 763 3302 380480074923761136 (by decide +kernel)
def r3 : Suite := ⟨⟨3976,1310,1180000,4642,5,678,340,622,677,590,1180,6⟩,674,678,623,11,10,0,14808,176291,2400551,491960,2400551,539303,110523,⟨3562,6,663,60,64,90,11,146,28,4007000560090,479,143⟩,⟨17377,6,663,84,285,182,18,319,62,31,820,228⟩,4634,1384,1213,122⟩
theorem ts3 : SoundFracSemi r3 3525 51250 10503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3501 3525 51250 10503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3501 3525 g0 g1 g0loss 157194058481468662104 427260770211075048 138545272348048173744 380480074923761136 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1762,724⟩) 3501 3525 51250 10503 592200) 40 154819194314316521 := ⟨r3,56,338,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1762,724⟩) 3525 162032146082040464 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1762,724⟩) 3501 3525 51250 10503 592200) := schedule (strip auxSeed3 empty ⟨1762,724⟩) 3525 162032146082040464 2247192849745799 [⟨40,100000000,154819194314316521⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1762,724⟩) 3501 3525 51250 10503 592200) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 592200) 40 154819194314316521 := ⟨r3,56,338,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 162032146082040464 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 592200) := schedule (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 162032146082040464 4494385698702993 [⟨40,100000000,154819194314316521⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 592200) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3501 3525 51250 10503 592200) 40 154819194314316521 := ⟨r3,56,338,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3525 162032146082040464 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3501 3525 51250 10503 592200) := schedule (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3525 162032146082040464 6741578547660188 [⟨40,100000000,154819194314316521⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3501 3525 51250 10503 592200) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3501 3525 51250 10503 592200 162032146082040464 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched3_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched3_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4433,5467255,5500654⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3501 3525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3976 1310 665 1180000 158439459454551354096 := approveClipFast 3976 1310 665 1180000 70 885 3197 158439459454551354096 (by decide +kernel)
theorem e15 : Band.Earn 3976 1310 665 4433 403601079713066712 := approveClipFast 3976 1310 665 4433 71 885 3197 403601079713066712 (by decide +kernel)
theorem e16 : Band.Earn 3976 1162 581 4433 348577992095256648 := approveClipFast 3976 1162 581 4433 97 750 3313 348577992095256648 (by decide +kernel)
def r4 : Suite := ⟨⟨3976,1310,1180000,4433,5,671,339,621,665,581,1162,6⟩,668,671,622,10,9,0,14785,176008,2118381,434133,1872508,383745,78643,⟨4036,6,663,66,65,88,12,156,30,4007100620088,525,155⟩,⟨19692,6,663,91,292,147,22,321,71,34,864,251⟩,4575,1352,1262,142⟩
theorem ts4 : SoundFracSemi r4 3525 51250 10503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3501 3525 51250 10503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3501 3525 g0 g2 g0loss 158439459454551354096 403601079713066712 135588772756495695960 348577992095256648 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1762,724⟩) 3501 3525 51250 10503 528750) 38 186695936034731168 := ⟨r4,50,332,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1762,724⟩) 3525 195031641754183827 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1762,724⟩) 3501 3525 51250 10503 528750) := schedule (strip auxSeed4 empty ⟨1762,724⟩) 3525 195031641754183827 2610947224284465 [⟨38,100000000,186695936034731168⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1762,724⟩) 3501 3525 51250 10503 528750) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 528750) 38 186695936034731168 := ⟨r4,50,332,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 195031641754183827 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 528750) := schedule (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 195031641754183827 5221894447652674 [⟨38,100000000,186695936034731168⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 528750) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3501 3525 51250 10503 528750) 38 186695936034731168 := ⟨r4,50,332,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3525 195031641754183827 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3501 3525 51250 10503 528750) := schedule (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3525 195031641754183827 7832841671020883 [⟨38,100000000,186695936034731168⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3501 3525 51250 10503 528750) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3501 3525 51250 10503 528750 195031641754183827 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched4_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched4_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4316,5380619,5413424⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3501 3525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3976 1310 663 1180000 158706020174164970328 := approveClipFast 3976 1310 663 1180000 81 876 3206 158706020174164970328 (by decide +kernel)
theorem e18 : Band.Earn 3976 1310 663 4316 388766384163662112 := approveClipFast 3976 1310 663 4316 82 876 3206 388766384163662112 (by decide +kernel)
theorem e19 : Band.Earn 3976 1162 581 4316 335118028115981016 := approveClipFast 3976 1162 581 4316 97 750 3313 335118028115981016 (by decide +kernel)
def r5 : Suite := ⟨⟨3976,1310,1180000,4316,5,667,336,621,663,581,1162,6⟩,664,667,622,9,8,0,14941,177874,1920771,393636,1707388,349906,71708,⟨4451,6,663,72,66,96,12,159,33,4007300660096,552,169⟩,⟨21718,6,663,98,292,175,21,346,71,35,931,265⟩,4912,1504,1308,147⟩
theorem ts5 : SoundFracSemi r5 3525 51250 10503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3501 3525 51250 10503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3501 3525 g0 g2 g0loss 158706020174164970328 388766384163662112 135588772756495695960 335118028115981016 g0ok g2ok g0lossok fp e17 e18 e6 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1762,724⟩) 3501 3525 51250 10503 486450) 37 213525461268943365 := ⟨r5,46,331,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1762,724⟩) 3525 222513363287975186 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1762,724⟩) 3501 3525 51250 10503 486450) := schedule (strip auxSeed5 empty ⟨1762,724⟩) 3525 222513363287975186 2822546624823775 [⟨37,100000000,213525461268943365⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1762,724⟩) 3501 3525 51250 10503 486450) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 486450) 37 213525461268943365 := ⟨r5,46,331,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 222513363287975186 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 486450) := schedule (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 222513363287975186 5645093248657038 [⟨37,100000000,213525461268943365⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 486450) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3501 3525 51250 10503 486450) 37 213525461268943365 := ⟨r5,46,331,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3525 222513363287975186 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3501 3525 51250 10503 486450) := schedule (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3525 222513363287975186 8467639872490301 [⟨37,100000000,213525461268943365⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3501 3525 51250 10503 486450) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3501 3525 51250 10503 486450 222513363287975186 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched5_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched5_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4191,5282715,5314849⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3501 3525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3976 1310 657 1180000 159366072211449369408 := approveClipFast 3976 1310 657 1180000 89 868 3214 159366072211449369408 (by decide +kernel)
theorem e21 : Band.Earn 3976 1310 657 4191 374053396427850096 := approveClipFast 3976 1310 657 4191 90 868 3214 374053396427850096 (by decide +kernel)
theorem e22 : Band.Earn 3976 1180 590 4191 327464464943500560 := approveClipFast 3976 1180 590 4191 98 763 3302 327464464943500560 (by decide +kernel)
def r6 : Suite := ⟨⟨3976,1310,1180000,4191,5,662,334,621,657,590,1180,7⟩,659,662,622,8,7,0,15046,179118,1674709,343209,1496850,306759,62866,⟨5105,6,663,79,69,86,14,139,45,4007800710086,562,185⟩,⟨24909,6,663,108,296,159,24,352,81,40,997,295⟩,5092,1678,1380,155⟩
theorem ts6 : SoundFracSemi r6 3525 51250 10503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3501 3525 51250 10503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3501 3525 g0 g1 g0loss 159366072211449369408 374053396427850096 138545272348048173744 327464464943500560 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1762,724⟩) 3501 3525 51250 10503 433575) 35 251311359325579026 := ⟨r6,41,328,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1762,724⟩) 3525 261829071405870648 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1762,724⟩) 3501 3525 51250 10503 433575) := schedule (strip auxSeed6 empty ⟨1762,724⟩) 3525 261829071405870648 3319589729023709 [⟨35,100000000,251311359325579026⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1762,724⟩) 3501 3525 51250 10503 433575) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 433575) 35 251311359325579026 := ⟨r6,41,328,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 261829071405870648 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 433575) := schedule (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3525 261829071405870648 6639179456882480 [⟨35,100000000,251311359325579026⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3501 3525 51250 10503 433575) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3501 3525 51250 10503 433575) 35 251311359325579026 := ⟨r6,41,328,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3525 261829071405870648 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3501 3525 51250 10503 433575) := schedule (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3525 261829071405870648 9958769184741250 [⟨35,100000000,251311359325579026⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3501 3525 51250 10503 433575) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3501 3525 51250 10503 433575 261829071405870648 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched6_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched6_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched6_2))⟩
def stops : List Stop := [⟨708525,141590064916996774,124221147243254937⟩,⟨645075,122768798475639390,143042413684612321⟩,⟨592200,103779066078211247,162032146082040464⟩,⟨528750,70779570406067884,195031641754183827⟩,⟨486450,43297848872276525,222513363287975186⟩,⟨433575,3982140754381063,261829071405870648⟩]
theorem gate : doorsSemantic d0 3501 3525 51250 10503 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨464636335028936387401,354726097211178541,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 3501 3525 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3525 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20213],[45083,43648],[53153,52132,38709],[60420,59633,50426,41159],[63915,63214,55255,47934,34193],[67039,66403,59331,53161,43081,34090]],[(0,433575),(433575,47749),(481324,5126),(486450,42623),(529073,5126),(534199,42623),(576822,5126),(581948,10252),(592200,32371),(624571,5126),(629697,15378),(645075,27245),(672320,5126),(677446,42623),(720069,5126),(725195,42623),(767818,5126),(772944,42623),(815567,5126),(820693,42623),(863316,47749),(911065,47749),(958814,47749),(1006563,95498),(1102061,2130960556)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3501 3525 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3501 3525 51250 10503 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3501to3525

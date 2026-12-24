import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2576to2600
theorem fp : FracPrice 2576 50325 7728 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,980000,591742,591742⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 980000 120172242975303994272 := approveClipFast 4000 1204 602 980000 100 760 3310 120172242975303994272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5450,4628446,4666004⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2576 2600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 727 980000 128568037444234012728 := approveClipFast 4000 1312 727 980000 30 940 3177 128568037444234012728 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 727 5450 521600287871181528 := approveClipFast 4000 1312 727 5450 30 940 3177 521600287871181528 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5450 495424398773986272 := approveClipFast 4000 1204 602 5450 100 760 3310 495424398773986272 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,980000,5450,7,722,359,633,727,602,1204,6⟩,715,715,635,12,12,1,12398,174332,3206012,492321,4132943,634662,97459,⟨2694,6,667,55,52,71,11,111,31,3006100480015,396,131⟩,⟨17538,6,667,80,329,203,17,299,71,35,776,229⟩,4795,1586,1320,129⟩
theorem ts1 : SoundFracSemi r1 2600 50325 7728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2576 2600 50325 7728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2576 2600 g0 g1 g0loss 128568037444234012728 521600287871181528 120172242975303994272 495424398773986272 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2576 2600 50325 7728 694200) 36 115282148392733942 := ⟨r1,89,363,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2600 124960600236912497 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2576 2600 50325 7728 694200) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2600 124960600236912497 3044106211125668 [⟨36,100000000,115282148392733942⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2576 2600 50325 7728 694200) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 694200) 36 115282148392733942 := ⟨r1,89,363,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 124960600236912497 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 694200) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 124960600236912497 6090945012045861 [⟨36,100000000,115282148392733942⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 694200) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2576 2600 50325 7728 694200) 36 115282148392733942 := ⟨r1,89,363,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2600 124960600236912497 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2576 2600 50325 7728 694200) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2600 124960600236912497 9137783812966055 [⟨36,100000000,115282148392733942⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2576 2600 50325 7728 694200) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2576 2600 50325 7728 694200 124960600236912497 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,5189,4530987,4567638⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2576 2600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 699 980000 131045117028862794120 := approveClipFast 4000 1312 699 980000 75 940 3205 131045117028862794120 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 699 5189 499131463923909360 := approveClipFast 4000 1312 699 5189 75 940 3205 499131463923909360 (by decide +kernel)
theorem e9 : Band.Earn 4000 1204 602 5189 463373042098110912 := approveClipFast 4000 1204 602 5189 100 760 3310 463373042098110912 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,980000,5189,7,716,367,633,699,602,1204,6⟩,708,709,636,11,11,1,16137,169261,2781359,427110,4164159,639456,98196,⟨3105,6,667,60,55,79,11,132,29,3006200540015,453,141⟩,⟨20216,6,667,86,353,233,17,329,74,37,842,244⟩,6495,2022,1383,125⟩
theorem ts2 : SoundFracSemi r2 2600 50325 7728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2576 2600 50325 7728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2576 2600 g0 g1 g0loss 131045117028862794120 499131463923909360 120172242975303994272 463373042098110912 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2576 2600 50325 7728 647400) 36 134434113670929567 := ⟨r2,83,349,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2600 144112565515108122 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2576 2600 50325 7728 647400) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2600 144112565515108122 3044106211125668 [⟨36,100000000,134434113670929567⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2576 2600 50325 7728 647400) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 647400) 36 134434113670929567 := ⟨r2,83,349,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 144112565515108122 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 647400) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 144112565515108122 6090945012045861 [⟨36,100000000,134434113670929567⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 647400) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2576 2600 50325 7728 647400) 36 134434113670929567 := ⟨r2,83,349,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2600 144112565515108122 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2576 2600 50325 7728 647400) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2600 144112565515108122 9137783812966055 [⟨36,100000000,134434113670929567⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2576 2600 50325 7728 647400) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2576 2600 50325 7728 647400 144112565515108122 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4737,4336810,4371652⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2576 2600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 697 980000 131229716171303783304 := approveClipFast 4000 1312 697 980000 75 940 3207 131229716171303783304 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 697 4737 439390683587365128 := approveClipFast 4000 1312 697 4737 75 940 3207 439390683587365128 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4737 407866478046403392 := approveClipFast 4000 1204 602 4737 100 760 3310 407866478046403392 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,980000,4737,7,704,356,633,697,602,1204,6⟩,699,704,635,10,9,0,12533,176234,2430761,373272,2430761,378045,58053,⟨3553,6,667,65,58,96,11,140,32,4006400600016,497,151⟩,⟨23132,6,667,95,346,219,19,332,81,41,899,269⟩,4839,1472,1413,157⟩
theorem ts4 : SoundFracSemi r4 2600 50325 7728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2576 2600 50325 7728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2576 2600 g0 g1 g0loss 131229716171303783304 439390683587365128 120172242975303994272 407866478046403392 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2576 2600 50325 7728 553800) 32 164129445702929547 := ⟨r4,71,348,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2600 177639778145116904 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2576 2600 50325 7728 553800) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2600 177639778145116904 4290650636172982 [⟨32,100000000,164129445702929547⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2576 2600 50325 7728 553800) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 553800) 32 164129445702929547 := ⟨r4,71,348,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 177639778145116904 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 553800) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 177639778145116904 8585152842339622 [⟨32,100000000,164129445702929547⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 553800) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2576 2600 50325 7728 553800) 32 164129445702929547 := ⟨r4,71,348,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2600 177639778145116904 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2576 2600 50325 7728 553800) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2600 177639778145116904 12879655048506263 [⟨32,100000000,164129445702929547⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2576 2600 50325 7728 553800) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2576 2600 50325 7728 553800 177639778145116904 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4416,4174777,4208109⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2576 2600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 691 980000 131690764310877076608 := approveClipFast 4000 1312 691 980000 100 940 3213 131690764310877076608 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 691 4416 398226526568986752 := approveClipFast 4000 1312 691 4416 100 940 3213 398226526568986752 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4416 368446993399062432 := approveClipFast 4000 1204 602 4416 100 760 3310 368446993399062432 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,980000,4416,7,693,348,632,691,602,1204,6⟩,688,693,634,9,8,0,12827,180386,2012385,309025,2012385,316986,48676,⟨4291,6,667,72,63,93,12,156,32,4007000660016,549,167⟩,⟨27941,6,667,105,375,240,20,372,86,42,999,294⟩,5467,1664,1500,166⟩
theorem ts5 : SoundFracSemi r5 2600 50325 7728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2576 2600 50325 7728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2576 2600 g0 g1 g0loss 131690764310877076608 398226526568986752 120172242975303994272 368446993399062432 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2576 2600 50325 7728 475800) 29 202745665993281611 := ⟨r5,61,345,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2600 220608415473554004 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2576 2600 50325 7728 475800) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2600 220608415473554004 5710855996746238 [⟨29,100000000,202745665993281611⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2576 2600 50325 7728 475800) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 475800) 29 202745665993281611 := ⟨r5,61,345,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 220608415473554004 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 475800) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 220608415473554004 11426838433154037 [⟨29,100000000,202745665993281611⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 475800) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2576 2600 50325 7728 475800) 29 202745665993281611 := ⟨r5,61,345,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2600 220608415473554004 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2576 2600 50325 7728 475800) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2600 220608415473554004 17142820869561836 [⟨29,100000000,202745665993281611⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2576 2600 50325 7728 475800) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2576 2600 50325 7728 475800 220608415473554004 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4243,4077286,4109709⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2576 2600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 691 4243 374944462659897120 := approveClipFast 4000 1312 691 4243 100 940 3213 374944462659897120 (by decide +kernel)
theorem e20 : Band.Earn 4000 1204 602 4243 347202224414669952 := approveClipFast 4000 1204 602 4243 100 760 3310 347202224414669952 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,980000,4243,7,687,342,632,691,602,1204,6⟩,682,687,634,8,7,0,13096,184184,1781194,273523,1781194,283344,43510,⟨4848,6,667,79,65,104,12,167,34,4007100730016,605,181⟩,⟨31567,6,667,115,373,249,21,397,91,44,1084,319⟩,6163,1844,1563,172⟩
theorem ts6 : SoundFracSemi r6 2600 50325 7728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2576 2600 50325 7728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2576 2600 g0 g1 g0loss 131690764310877076608 374944462659897120 120172242975303994272 347202224414669952 g0ok g1ok g0lossok fp e16 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2576 2600 50325 7728 429000) 28 239860327109177195 := ⟨r6,55,345,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2600 259593686751113204 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2576 2600 50325 7728 429000) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2600 259593686751113204 6322240022639240 [⟨28,100000000,239860327109177195⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2576 2600 50325 7728 429000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 429000) 28 239860327109177195 := ⟨r6,55,345,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 259593686751113204 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 429000) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2600 259593686751113204 12650155303421994 [⟨28,100000000,239860327109177195⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2576 2600 50325 7728 429000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2576 2600 50325 7728 429000) 28 239860327109177195 := ⟨r6,55,345,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2600 259593686751113204 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2576 2600 50325 7728 429000) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2600 259593686751113204 18978070584204747 [⟨28,100000000,239860327109177195⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2576 2600 50325 7728 429000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2576 2600 50325 7728 429000 259593686751113204 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨694200,140804265853471214,124960600236912497⟩,⟨647400,121652300575275589,144112565515108122⟩,⟨553800,88125087945266807,177639778145116904⟩,⟨475800,45156450616829707,220608415473554004⟩,⟨429000,6171179339270507,259593686751113204⟩]
theorem gate : doorsSemantic d0 2576 2600 50325 7728 stops := ⟨f1,f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨462856163424562642945,352829260053338113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2576 2600 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2600 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[23460],[45782,43582],[57275,55900,45026],[63802,62700,54624,41432],[67001,66004,58868,48208,34335]],[(0,429000),(429000,47749),(476749,47749),(524498,47749),(572247,47749),(619996,29302),(649298,18447),(667745,29302),(697047,18447),(715494,47749),(763243,95498),(858741,238745),(1097486,2130971633)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2576 2600 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2576 2600 50325 7728 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2576to2600

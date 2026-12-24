import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2551to2575
theorem fp : FracPrice 2551 50300 7653 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,950000,591625,591625⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 950000 116488178989571194272 := approveClipFast 4000 1204 602 950000 100 760 3310 116488178989571194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5473,4597386,4635020⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2551 2575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 729 950000 124455581062350924312 := approveClipFast 4000 1312 729 950000 30 940 3175 124455581062350924312 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 729 5473 523733262713251704 := approveClipFast 4000 1312 729 5473 30 940 3175 523733262713251704 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5473 498248847829714752 := approveClipFast 4000 1204 602 5473 100 760 3310 498248847829714752 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,950000,5473,7,724,360,634,729,602,1204,6⟩,716,717,636,12,12,1,12189,174607,3180203,483858,4706867,716136,108958,⟨2716,6,667,56,51,72,11,112,31,3006000490015,403,133⟩,⟨17845,6,667,80,342,206,17,304,71,35,781,229⟩,5617,1854,1334,120⟩
theorem ts1 : SoundFracSemi r1 2575 50300 7653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2551 2575 50300 7653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2551 2575 g0 g1 g0loss 124455581062350924312 523733262713251704 116488178989571194272 498248847829714752 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2551 2575 50300 7653 695250) 36 114991946575820259 := ⟨r1,90,364,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2575 124666895243143823 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2551 2575 50300 7653 695250) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2575 124666895243143823 3042967723238069 [⟨36,100000000,114991946575820259⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2551 2575 50300 7653 695250) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 695250) 36 114991946575820259 := ⟨r1,90,364,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 124666895243143823 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 695250) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 124666895243143823 6088667014289114 [⟨36,100000000,114991946575820259⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 695250) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2551 2575 50300 7653 695250) 36 114991946575820259 := ⟨r1,90,364,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2575 124666895243143823 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2551 2575 50300 7653 695250) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2575 124666895243143823 9134366305340159 [⟨36,100000000,114991946575820259⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2551 2575 50300 7653 695250) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2551 2575 50300 7653 695250 124666895243143823 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,5210,4500933,4537660⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2551 2575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 701 950000 126847852527890846880 := approveClipFast 4000 1312 701 950000 75 940 3203 126847852527890846880 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 701 5210 501060682297438560 := approveClipFast 4000 1312 701 5210 75 940 3203 501060682297438560 (by decide +kernel)
theorem e9 : Band.Earn 4000 1204 602 5210 465951886888123872 := approveClipFast 4000 1204 602 5210 100 760 3310 465951886888123872 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,950000,5210,7,717,367,633,701,602,1204,6⟩,709,710,635,11,11,1,11817,169261,2803933,426610,4183301,636477,96838,⟨3080,6,667,60,54,78,11,130,29,3006200540015,451,141⟩,⟨20240,6,667,86,354,233,17,325,73,37,838,243⟩,6440,2014,1386,124⟩
theorem ts2 : SoundFracSemi r2 2575 50300 7653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2551 2575 50300 7653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2551 2575 g0 g1 g0loss 126847852527890846880 501060682297438560 116488178989571194272 465951886888123872 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2551 2575 50300 7653 648900) 36 133705607904324493 := ⟨r2,84,350,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2575 143380556571648057 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2551 2575 50300 7653 648900) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2575 143380556571648057 3042967723238069 [⟨36,100000000,133705607904324493⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2551 2575 50300 7653 648900) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 648900) 36 133705607904324493 := ⟨r2,84,350,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 143380556571648057 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 648900) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 143380556571648057 6088667014289114 [⟨36,100000000,133705607904324493⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 648900) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2551 2575 50300 7653 648900) 36 133705607904324493 := ⟨r2,84,350,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2575 143380556571648057 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2551 2575 50300 7653 648900) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2575 143380556571648057 9134366305340159 [⟨36,100000000,133705607904324493⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2551 2575 50300 7653 648900) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2551 2575 50300 7653 648900 143380556571648057 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4789,4324487,4359554⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2551 2575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 699 950000 127027538680907994120 := approveClipFast 4000 1312 699 950000 75 940 3205 127027538680907994120 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 699 4789 445563752617845360 := approveClipFast 4000 1312 699 4789 75 940 3205 445563752617845360 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4789 414252188955006912 := approveClipFast 4000 1204 602 4789 100 760 3310 414252188955006912 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,950000,4789,7,706,357,633,699,602,1204,6⟩,701,706,635,10,10,0,12258,175600,2495012,379608,2495012,380115,57833,⟨3461,6,667,65,56,90,11,135,31,3006300590015,486,151⟩,⟨22746,6,667,92,365,236,18,345,76,37,894,258⟩,4719,1468,1409,155⟩
theorem ts3 : SoundFracSemi r3 2575 50300 7653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2551 2575 50300 7653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2551 2575 g0 g1 g0loss 127027538680907994120 445563752617845360 116488178989571194272 414252188955006912 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2551 2575 50300 7653 563925) 32 160212557695993111 := ⟨r3,73,349,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2575 173717965484132070 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2551 2575 50300 7653 563925) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2575 173717965484132070 4289045943878952 [⟨32,100000000,160212557695993111⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2551 2575 50300 7653 563925) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 563925) 32 160212557695993111 := ⟨r3,73,349,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 173717965484132070 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 563925) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 173717965484132070 8581942017274299 [⟨32,100000000,160212557695993111⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 563925) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2551 2575 50300 7653 563925) 32 160212557695993111 := ⟨r3,73,349,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2575 173717965484132070 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2551 2575 50300 7653 563925) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2575 173717965484132070 12874838090669646 [⟨32,100000000,160212557695993111⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2551 2575 50300 7653 563925) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2551 2575 50300 7653 563925 173717965484132070 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4431,4148072,4181480⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2551 2575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 669 950000 129667574080479551976 := approveClipFast 4000 1312 669 950000 100 940 3235 129667574080479551976 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 669 4431 408484794728983320 := approveClipFast 4000 1312 669 4431 100 940 3235 408484794728983320 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4431 370289025391928832 := approveClipFast 4000 1204 602 4431 100 760 3310 370289025391928832 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,950000,4431,7,694,360,632,669,602,1204,6⟩,689,694,634,9,8,0,12063,172791,1966019,299124,1966019,303716,46209,⟨4392,6,667,72,65,95,12,162,32,4007100670016,561,167⟩,⟨28866,6,667,106,388,271,19,402,81,40,1035,291⟩,5603,1668,1527,168⟩
theorem ts4 : SoundFracSemi r4 2575 50300 7653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2551 2575 50300 7653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2551 2575 g0 g1 g0loss 129667574080479551976 408484794728983320 116488178989571194272 370289025391928832 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2551 2575 50300 7653 478950) 31 210141069573783393 := ⟨r4,62,334,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2575 224918871111928489 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2551 2575 50300 7653 478950) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2575 224918871111928489 4703840456700985 [⟨31,100000000,210141069573783393⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2551 2575 50300 7653 478950) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 478950) 31 210141069573783393 := ⟨r4,62,334,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 224918871111928489 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 478950) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 224918871111928489 9411903389733474 [⟨31,100000000,210141069573783393⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 478950) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2551 2575 50300 7653 478950) 31 210141069573783393 := ⟨r4,62,334,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2575 224918871111928489 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2551 2575 50300 7653 478950) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2575 224918871111928489 14119966322765963 [⟨31,100000000,210141069573783393⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2551 2575 50300 7653 478950) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2551 2575 50300 7653 478950 224918871111928489 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4313,4083509,4116308⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2551 2575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 669 4313 392354218815730488 := approveClipFast 4000 1312 669 4313 100 940 3235 392354218815730488 (by decide +kernel)
theorem e17 : Band.Earn 4000 1204 602 4313 355798373714713152 := approveClipFast 4000 1204 602 4313 100 760 3310 355798373714713152 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,950000,4313,7,690,356,632,669,602,1204,6⟩,685,690,634,8,7,0,12239,175323,1817459,276521,1817459,282487,42979,⟨4751,6,667,79,63,102,12,170,33,4007100720016,599,181⟩,⟨31225,6,667,114,373,268,20,419,85,41,1100,311⟩,6092,1842,1567,172⟩
theorem ts5 : SoundFracSemi r5 2575 50300 7653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2551 2575 50300 7653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2551 2575 g0 g1 g0loss 129667574080479551976 392354218815730488 116488178989571194272 355798373714713152 g0ok g1ok g0lossok fp e13 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2551 2575 50300 7653 448050) 30 237964285987582428 := ⟨r5,58,334,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2575 254182731186129139 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2551 2575 50300 7653 448050) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2575 254182731186129139 5173892923539924 [⟨30,100000000,237964285987582428⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2551 2575 50300 7653 448050) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 448050) 30 237964285987582428 := ⟨r5,58,334,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 254182731186129139 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 448050) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 254182731186129139 10352430273397552 [⟨30,100000000,237964285987582428⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 448050) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2551 2575 50300 7653 448050) 30 237964285987582428 := ⟨r5,58,334,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2575 254182731186129139 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2551 2575 50300 7653 448050) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2575 254182731186129139 15530967623255180 [⟨30,100000000,237964285987582428⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2551 2575 50300 7653 448050) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2551 2575 50300 7653 448050 254182731186129139 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4257,4051616,4084116⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2551 2575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 669 4257 384699030246729144 := approveClipFast 4000 1312 669 4257 100 940 3235 384699030246729144 (by decide +kernel)
theorem e19 : Band.Earn 4000 1204 602 4257 348921454274678592 := approveClipFast 4000 1204 602 4257 100 760 3310 348921454274678592 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,950000,4257,7,688,354,632,669,602,1204,6⟩,683,688,634,8,7,0,12327,176589,1743780,265311,1743780,271957,41377,⟨4952,6,667,79,66,107,12,172,33,4007300730016,607,183⟩,⟨32544,6,667,116,384,278,20,426,86,41,1119,316⟩,6193,1868,1589,174⟩
theorem ts6 : SoundFracSemi r6 2575 50300 7653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2551 2575 50300 7653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2551 2575 g0 g1 g0loss 129667574080479551976 384699030246729144 116488178989571194272 348921454274678592 g0ok g1ok g0lossok fp e13 e18 e2 e19 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2551 2575 50300 7653 432600) 29 247694404219590227 := ⟨r6,56,334,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2575 265550612016565826 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2551 2575 50300 7653 432600) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2575 265550612016565826 5708720151302885 [⟨29,100000000,247694404219590227⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2551 2575 50300 7653 432600) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 432600) 29 247694404219590227 := ⟨r6,56,334,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 265550612016565826 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 432600) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2575 265550612016565826 11422564824992092 [⟨29,100000000,247694404219590227⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2551 2575 50300 7653 432600) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2551 2575 50300 7653 432600) 29 247694404219590227 := ⟨r6,56,334,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2575 265550612016565826 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2551 2575 50300 7653 432600) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2575 265550612016565826 17136409498681298 [⟨29,100000000,247694404219590227⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2551 2575 50300 7653 432600) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2551 2575 50300 7653 432600 265550612016565826 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨695250,141097970847239888,124666895243143823⟩,⟨648900,122384309518735654,143380556571648057⟩,⟨563925,92046900606251641,173717965484132070⟩,⟨478950,40845994978455222,224918871111928489⟩,⟨448050,11582134904254572,254182731186129139⟩,⟨432600,214254073817885,265550612016565826⟩]
theorem gate : doorsSemantic d0 2551 2575 50300 7653 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨462683056410808172545,352697318731878913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2551 2575 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2575 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[7490],[29000,28819],[44274,44196,39590],[58124,58078,55565,47757],[63938,63901,61846,55812,40071],[67056,67022,65162,59809,47075,34073]],[(0,432600),(432600,15450),(448050,32299),(480349,15450),(495799,32299),(528098,15450),(543548,20377),(563925,11922),(575847,15450),(591297,32299),(623596,15450),(639046,20377),(659423,11922),(671345,25304),(696649,22445),(719094,15450),(734544,32299),(766843,47749),(814592,95498),(910090,190996),(1101086,2130969083)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2551 2575 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2551 2575 50300 7653 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2551to2575

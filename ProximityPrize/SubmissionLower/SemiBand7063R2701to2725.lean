import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2701to2725
theorem fp : FracPrice 2701 50450 8103 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,980000,591481,591481⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 980000 120172242975303994272 := approveClipFast 4000 1204 602 980000 100 760 3310 120172242975303994272 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5126,4695650,4732067⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2701 2725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 707 980000 130299069962883747312 := approveClipFast 4000 1312 707 980000 75 940 3197 130299069962883747312 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 707 5126 487206960153793344 := approveClipFast 4000 1312 707 5126 75 940 3197 487206960153793344 (by decide +kernel)
theorem e9 : Band.Earn 4000 1204 602 5126 455636507728072032 := approveClipFast 4000 1204 602 5126 100 760 3310 455636507728072032 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,980000,5126,7,711,358,632,707,602,1204,6⟩,703,704,634,11,11,1,13541,174057,2766962,444414,4209186,676056,108584,⟨3121,6,667,60,55,79,11,130,29,3006300540015,451,141⟩,⟨19429,6,667,85,337,224,17,320,72,36,827,240⟩,6569,2054,1347,118⟩
theorem ts2 : SoundFracSemi r2 2725 50450 8103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2701 2725 50450 8103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2701 2725 g0 g1 g0loss 130299069962883747312 487206960153793344 120172242975303994272 455636507728072032 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2701 2725 50450 8103 645825) 36 132769215083536274 := ⟨r2,79,353,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2725 142465192640668140 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2701 2725 50450 8103 645825) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2725 142465192640668140 3049801844759024 [⟨36,100000000,132769215083536274⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2701 2725 50450 8103 645825) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 645825) 36 132769215083536274 := ⟨r2,79,353,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 142465192640668140 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 645825) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 142465192640668140 6102341392087642 [⟨36,100000000,132769215083536274⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 645825) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2701 2725 50450 8103 645825) 36 132769215083536274 := ⟨r2,79,353,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2725 142465192640668140 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2701 2725 50450 8103 645825) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2725 142465192640668140 9154880939416260 [⟨36,100000000,132769215083536274⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2701 2725 50450 8103 645825) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2701 2725 50450 8103 645825 142465192640668140 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4718,4508863,4543620⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2701 2725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 707 4718 432878667364044288 := approveClipFast 4000 1312 707 4718 75 940 3197 432878667364044288 (by decide +kernel)
theorem e11 : Band.Earn 4000 1204 602 4718 405533237522105952 := approveClipFast 4000 1204 602 4718 100 760 3310 405533237522105952 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,980000,4718,7,699,346,631,707,602,1204,6⟩,694,699,633,10,9,0,14058,180733,2444988,392700,2444988,417312,67026,⟨3532,6,667,65,58,91,11,134,32,3006300600016,491,151⟩,⟨21987,6,667,94,325,228,18,340,74,37,901,260⟩,4776,1470,1375,145⟩
theorem ts3 : SoundFracSemi r3 2725 50450 8103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2701 2725 50450 8103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2701 2725 g0 g1 g0loss 130299069962883747312 432878667364044288 120172242975303994272 405533237522105952 g0ok g1ok g0lossok fp e7 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2701 2725 50450 8103 555900) 32 161525375262018582 := ⟨r3,68,353,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2725 175060344791289810 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2701 2725 50450 8103 555900) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2725 175060344791289810 4298678599843583 [⟨32,100000000,161525375262018582⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2701 2725 50450 8103 555900) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 555900) 32 161525375262018582 := ⟨r3,68,353,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 175060344791289810 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 555900) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 175060344791289810 8601215976108616 [⟨32,100000000,161525375262018582⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 555900) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2701 2725 50450 8103 555900) 32 161525375262018582 := ⟨r3,68,353,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2725 175060344791289810 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2701 2725 50450 8103 555900) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2725 175060344791289810 12903753352373649 [⟨32,100000000,161525375262018582⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2701 2725 50450 8103 555900) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2701 2725 50450 8103 555900 175060344791289810 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4553,4423819,4457821⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2701 2725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 701 980000 130859753326341086880 := approveClipFast 4000 1312 701 980000 75 940 3203 130859753326341086880 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 701 4553 413200054811378304 := approveClipFast 4000 1312 701 4553 75 940 3203 413200054811378304 (by decide +kernel)
theorem e14 : Band.Earn 4000 1204 602 4553 385270885600575552 := approveClipFast 4000 1204 602 4553 100 760 3310 385270885600575552 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,980000,4553,7,694,344,631,701,602,1204,6⟩,689,694,633,9,8,0,14156,181997,2215565,355851,2215565,380615,61132,⟨3898,6,667,71,58,98,11,143,32,4006400650016,530,163⟩,⟨24264,6,667,101,325,230,19,344,81,41,947,281⟩,5243,1614,1419,150⟩
theorem ts4 : SoundFracSemi r4 2725 50450 8103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2701 2725 50450 8103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2701 2725 g0 g1 g0loss 130859753326341086880 413200054811378304 120172242975303994272 385270885600575552 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2701 2725 50450 8103 515025) 31 184634743409587591 := ⟨r4,63,350,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2725 199444944126046072 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2701 2725 50450 8103 515025) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2725 199444944126046072 4714404688799403 [⟨31,100000000,184634743409587591⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2701 2725 50450 8103 515025) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 515025) 31 184634743409587591 := ⟨r4,63,350,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 199444944126046072 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 515025) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 199444944126046072 9433041337079326 [⟨31,100000000,184634743409587591⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 515025) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2701 2725 50450 8103 515025) 31 184634743409587591 := ⟨r4,63,350,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2725 199444944126046072 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2701 2725 50450 8103 515025) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2725 199444944126046072 14151677985359248 [⟨31,100000000,184634743409587591⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2701 2725 50450 8103 515025) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2701 2725 50450 8103 515025 199444944126046072 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4283,4270526,4303166⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2701 2725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 689 980000 131960477273951893392 := approveClipFast 4000 1312 689 980000 75 940 3215 131960477273951893392 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 689 4283 381301579548592272 := approveClipFast 4000 1312 689 4283 75 940 3215 381301579548592272 (by decide +kernel)
theorem e17 : Band.Earn 4000 1204 602 4283 352114309728980352 := approveClipFast 4000 1204 602 4283 100 760 3310 352114309728980352 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,980000,4283,7,685,341,631,689,602,1204,6⟩,681,685,633,8,7,0,14303,183893,1864170,299412,1645141,264233,42439,⟨4632,6,667,79,62,100,12,156,35,4007000710017,579,181⟩,⟨28838,6,667,112,342,248,20,376,89,43,1045,311⟩,5174,1618,1501,175⟩
theorem ts5 : SoundFracSemi r5 2725 50450 8103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2701 2725 50450 8103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2701 2725 g0 g1 g0loss 131960477273951893392 381301579548592272 120172242975303994272 352114309728980352 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2701 2725 50450 8103 441450) 29 232901372300154710 := ⟨r5,54,344,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2725 250796848550566541 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2701 2725 50450 8103 441450) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2725 250796848550566541 5721541216391809 [⟨29,100000000,232901372300154710⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2701 2725 50450 8103 441450) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 441450) 29 232901372300154710 := ⟨r5,54,344,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 250796848550566541 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 441450) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 250796848550566541 11448218464200568 [⟨29,100000000,232901372300154710⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 441450) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2701 2725 50450 8103 441450) 29 232901372300154710 := ⟨r5,54,344,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2725 250796848550566541 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2701 2725 50450 8103 441450) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2725 250796848550566541 17174895712009327 [⟨29,100000000,232901372300154710⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2701 2725 50450 8103 441450) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2701 2725 50450 8103 441450 250796848550566541 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4228,4236900,4269241⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2701 2725 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 687 980000 132141261282929337096 := approveClipFast 4000 1312 687 980000 75 940 3217 132141261282929337096 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 687 4228 374567198491635912 := approveClipFast 4000 1312 687 4228 75 940 3217 374567198491635912 (by decide +kernel)
theorem e20 : Band.Earn 4000 1204 602 4228 345360192421803552 := approveClipFast 4000 1204 602 4228 100 760 3310 345360192421803552 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,980000,4228,7,683,340,631,687,602,1204,6⟩,679,683,633,8,7,0,14352,184525,1779292,285780,1575138,252990,40633,⟨4853,6,667,79,65,105,12,158,36,4007100730018,593,181⟩,⟨30213,6,667,113,361,259,20,385,90,44,1060,314⟩,5334,1628,1526,178⟩
theorem ts6 : SoundFracSemi r6 2725 50450 8103 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2701 2725 50450 8103 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2701 2725 g0 g1 g0loss 132141261282929337096 374567198491635912 120172242975303994272 345360192421803552 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2701 2725 50450 8103 425100) 28 243120839732402976 := ⟨r6,52,343,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2725 262890405699274081 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2701 2725 50450 8103 425100) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2725 262890405699274081 6334069164073100 [⟨28,100000000,243120839732402976⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2701 2725 50450 8103 425100) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 425100) 28 243120839732402976 := ⟨r6,52,343,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 262890405699274081 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 425100) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2725 262890405699274081 12673824204904479 [⟨28,100000000,243120839732402976⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2701 2725 50450 8103 425100) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2701 2725 50450 8103 425100) 28 243120839732402976 := ⟨r6,52,343,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2725 262890405699274081 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2701 2725 50450 8103 425100) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2725 262890405699274081 19013579245735857 [⟨28,100000000,243120839732402976⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2701 2725 50450 8103 425100) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2701 2725 50450 8103 425100 262890405699274081 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨645825,123299673449715571,142465192640668140⟩,⟨555900,90704521299093901,175060344791289810⟩,⟨515025,66319921964337639,199444944126046072⟩,⟨441450,14968017539817170,250796848550566541⟩,⟨425100,2874460391109630,262890405699274081⟩]
theorem gate : doorsSemantic d0 2701 2725 50450 8103 stops := ⟨f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨463722184170544594945,353489336841434113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2701 2725 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2725 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[18118],[31587,29403],[52042,51275,47768],[57795,57175,54408,37212],[64050,63546,61335,49462,41017]],[(0,425100),(425100,47749),(472849,47749),(520598,47749),(568347,47749),(616096,47749),(663845,47749),(711594,47749),(759343,47749),(807092,47749),(854841,95498),(950339,190996),(1141335,2130927158)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2701 2725 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2701 2725 50450 8103 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2701to2725

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3076to3100
theorem fp : FracPrice 3076 50825 9228 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3982,1312,2927,⟨1436096223,6629560877682,2449626213456,70826979036230784⟩,14480285586048⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69979871975111184
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1040000,590110,590110⟩
def g1 : Grid := ⟨3982,1190,2906,⟨1203471808,5487260789976,1867048767360,60265982720421408⟩,12144621392184⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5741,5520787,5559211⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3076 3100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3982 1312 715 1040000 135863416119617871768 := approveClipFast 3982 1312 715 1040000 62 898 3171 135863416119617871768 (by decide +kernel)
theorem e1 : Band.Earn 3982 1312 715 5741 559302028445250432 := approveClipFast 3982 1312 715 5741 63 898 3171 559302028445250432 (by decide +kernel)
theorem e2 : Band.Earn 3982 1190 595 1040000 124018820289617460408 := approveClipFast 3982 1190 595 1040000 98 770 3300 124018820289617460408 (by decide +kernel)
theorem e3 : Band.Earn 3982 1190 595 5741 517351652099472024 := approveClipFast 3982 1190 595 5741 99 770 3300 517351652099472024 (by decide +kernel)
def r0 : Suite := ⟨⟨3982,1312,1040000,5741,6,714,357,627,715,595,1190,6⟩,706,708,629,14,13,1,16919,170170,3534661,641767,6220282,1129380,205055,⟨2430,6,664,49,53,63,11,121,24,3005900450063,388,117⟩,⟨13382,6,664,71,274,157,17,271,57,28,694,197⟩,6356,1918,1183,93⟩
theorem ts0 : SoundFracSemi r0 3100 50825 9228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3076 3100 50825 9228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3076 3100 g0 g1 g0loss 135863416119617871768 559302028445250432 124018820289617460408 517351652099472024 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1764,726⟩) 3076 3100 50825 9228 809100) 43 96523350683879276 := ⟨r0,87,357,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1764,726⟩) 3100 103161279054278436 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1764,726⟩) 3076 3100 50825 9228 809100) := schedule (strip auxSeed0 empty ⟨1764,726⟩) 3100 103161279054278436 1814089256580116 [⟨43,100000000,96523350683879276⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1764,726⟩) 3076 3100 50825 9228 809100) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 809100) 43 96523350683879276 := ⟨r0,87,357,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 103161279054278436 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 809100) := schedule (strip auxSeed0 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 103161279054278436 3629361182500063 [⟨43,100000000,96523350683879276⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 809100) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2873,1050⟩ (finish auxSeed0)) 3076 3100 50825 9228 809100) 43 96523350683879276 := ⟨r0,87,357,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2873,1050⟩ (finish auxSeed0)) 3100 103161279054278436 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2873,1050⟩ (finish auxSeed0)) 3076 3100 50825 9228 809100) := schedule (strip auxSeed0 ⟨2873,1050⟩ (finish auxSeed0)) 3100 103161279054278436 5444860303244057 [⟨43,100000000,96523350683879276⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2873,1050⟩ (finish auxSeed0)) 3076 3100 50825 9228 809100) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3076 3100 50825 9228 809100 103161279054278436 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2873,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2873,1050⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5231,5308739,5345508⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3076 3100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3982 1312 713 1040000 136058449112154513144 := approveClipFast 3982 1312 713 1040000 62 898 3173 136058449112154513144 (by decide +kernel)
theorem e5 : Band.Earn 3982 1312 713 5231 493472315397036384 := approveClipFast 3982 1312 713 5231 63 898 3173 493472315397036384 (by decide +kernel)
theorem e6 : Band.Earn 3982 1190 595 5231 456452273019805704 := approveClipFast 3982 1190 595 5231 99 770 3300 456452273019805704 (by decide +kernel)
def r1 : Suite := ⟨⟨3982,1312,1040000,5231,6,703,347,627,713,595,1190,6⟩,696,697,629,12,12,1,17541,176450,3043593,552607,4708138,854829,155206,⟨2822,6,664,55,55,72,11,131,25,3006000510072,437,129⟩,⟨15541,6,664,76,301,164,18,294,61,29,747,211⟩,6412,1894,1217,102⟩
theorem ts1 : SoundFracSemi r1 3100 50825 9228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3076 3100 50825 9228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3076 3100 g0 g1 g0loss 136058449112154513144 493472315397036384 124018820289617460408 456452273019805704 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1764,726⟩) 3076 3100 50825 9228 706800) 39 115282493615632892 := ⟨r1,76,356,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1764,726⟩) 3100 123016741289668837 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1764,726⟩) 3076 3100 50825 9228 706800) := schedule (strip auxSeed1 empty ⟨1764,726⟩) 3100 123016741289668837 2414552800508135 [⟨39,100000000,115282493615632892⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1764,726⟩) 3076 3100 50825 9228 706800) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 706800) 39 115282493615632892 := ⟨r1,76,356,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 123016741289668837 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 706800) := schedule (strip auxSeed1 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 123016741289668837 4830679733907583 [⟨39,100000000,115282493615632892⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 706800) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2873,1050⟩ (finish auxSeed1)) 3076 3100 50825 9228 706800) 39 115282493615632892 := ⟨r1,76,356,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2873,1050⟩ (finish auxSeed1)) 3100 123016741289668837 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2873,1050⟩ (finish auxSeed1)) 3076 3100 50825 9228 706800) := schedule (strip auxSeed1 ⟨2873,1050⟩ (finish auxSeed1)) 3100 123016741289668837 7247109063617840 [⟨39,100000000,115282493615632892⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2873,1050⟩ (finish auxSeed1)) 3076 3100 50825 9228 706800) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3076 3100 50825 9228 706800 123016741289668837 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2873,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2873,1050⟩ sched1_2))⟩
def g2 : Grid := ⟨3982,1180,2905,⟨1185110433,5397992088396,1823513756970,59425952832781440⟩,11968065659040⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,4943,5169667,5205351⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3076 3100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3982 1312 699 1040000 137369871713348281368 := approveClipFast 3982 1312 699 1040000 79 882 3187 137369871713348281368 (by decide +kernel)
theorem e8 : Band.Earn 3982 1312 699 4943 461410443997585056 := approveClipFast 3982 1312 699 4943 80 882 3187 461410443997585056 (by decide +kernel)
theorem e9 : Band.Earn 3982 1180 590 1040000 122567078841107235912 := approveClipFast 3982 1180 590 1040000 98 763 3306 122567078841107235912 (by decide +kernel)
theorem e10 : Band.Earn 3982 1180 590 4943 417271544339706720 := approveClipFast 3982 1180 590 4943 98 763 3306 417271544339706720 (by decide +kernel)
def r2 : Suite := ⟨⟨3982,1312,1040000,4943,6,695,346,626,699,590,1180,6⟩,687,689,628,11,10,1,17513,176169,2595116,471180,4694660,852382,154762,⟨3310,6,664,60,59,84,11,141,27,4006500550084,468,141⟩,⟨18227,6,664,85,300,175,19,326,63,31,833,231⟩,8149,2456,1281,100⟩
theorem ts2 : SoundFracSemi r2 3100 50825 9228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3076 3100 50825 9228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3076 3100 g0 g2 g0loss 137369871713348281368 461410443997585056 122567078841107235912 417271544339706720 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1764,726⟩) 3076 3100 50825 9228 641700) 38 134224097205393185 := ⟨r2,69,349,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1764,726⟩) 3100 142546487215232622 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1764,726⟩) 3076 3100 50825 9228 641700) := schedule (strip auxSeed2 empty ⟨1764,726⟩) 3100 142546487215232622 2605090767418881 [⟨38,100000000,134224097205393185⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1764,726⟩) 3076 3100 50825 9228 641700) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 641700) 38 134224097205393185 := ⟨r2,69,349,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 142546487215232622 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 641700) := schedule (strip auxSeed2 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 142546487215232622 5211879886209904 [⟨38,100000000,134224097205393185⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 641700) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2873,1050⟩ (finish auxSeed2)) 3076 3100 50825 9228 641700) 38 134224097205393185 := ⟨r2,69,349,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2873,1050⟩ (finish auxSeed2)) 3100 142546487215232622 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2873,1050⟩ (finish auxSeed2)) 3076 3100 50825 9228 641700) := schedule (strip auxSeed2 ⟨2873,1050⟩ (finish auxSeed2)) 3100 142546487215232622 7818995264106640 [⟨38,100000000,134224097205393185⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2873,1050⟩ (finish auxSeed2)) 3076 3100 50825 9228 641700) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3076 3100 50825 9228 641700 142546487215232622 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2873,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2873,1050⟩ sched2_2))⟩
def g3 : Grid := ⟨3982,1198,2907,⟨1218240000,5559157500000,1902330076800,60940848337920960⟩,12288569333832⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4745,5064264,5099125⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3076 3100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3982 1312 689 1040000 138316382999869808304 := approveClipFast 3982 1312 689 1040000 90 872 3197 138316382999869808304 (by decide +kernel)
theorem e12 : Band.Earn 3982 1312 689 4745 439137869389075512 := approveClipFast 3982 1312 689 4745 91 872 3197 439137869389075512 (by decide +kernel)
theorem e13 : Band.Earn 3982 1198 599 1040000 125178757427578836888 := approveClipFast 3982 1198 599 1040000 99 775 3296 125178757427578836888 (by decide +kernel)
theorem e14 : Band.Earn 3982 1198 599 4745 402022708976927808 := approveClipFast 3982 1198 599 4745 100 775 3296 402022708976927808 (by decide +kernel)
def r3 : Suite := ⟨⟨3982,1312,1040000,4745,6,690,346,627,689,599,1198,6⟩,686,690,629,11,10,0,17603,177078,2499049,453737,2465248,447600,81268,⟨3437,6,664,60,61,87,11,150,27,4006500570087,489,141⟩,⟨18927,6,664,86,311,153,21,310,70,34,823,240⟩,4667,1346,1279,136⟩
theorem ts3 : SoundFracSemi r3 3100 50825 9228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3076 3100 50825 9228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3076 3100 g0 g3 g0loss 138316382999869808304 439137869389075512 125178757427578836888 402022708976927808 g0ok g3ok g0lossok fp e11 e12 e13 e14 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1764,726⟩) 3076 3100 50825 9228 585900) 37 153322261288660646 := ⟨r3,63,344,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1764,726⟩) 3100 162295718054426470 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1764,726⟩) 3076 3100 50825 9228 585900) := schedule (strip auxSeed3 empty ⟨1764,726⟩) 3100 162295718054426470 2816215542216807 [⟨37,100000000,153322261288660646⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1764,726⟩) 3076 3100 50825 9228 585900) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 585900) 37 153322261288660646 := ⟨r3,63,344,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 162295718054426470 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 585900) := schedule (strip auxSeed3 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 162295718054426470 5634267075559216 [⟨37,100000000,153322261288660646⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 585900) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2873,1050⟩ (finish auxSeed3)) 3076 3100 50825 9228 585900) 37 153322261288660646 := ⟨r3,63,344,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2873,1050⟩ (finish auxSeed3)) 3100 162295718054426470 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2873,1050⟩ (finish auxSeed3)) 3076 3100 50825 9228 585900) := schedule (strip auxSeed3 ⟨2873,1050⟩ (finish auxSeed3)) 3100 162295718054426470 8452671309074606 [⟨37,100000000,153322261288660646⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2873,1050⟩ (finish auxSeed3)) 3076 3100 50825 9228 585900) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3076 3100 50825 9228 585900 162295718054426470 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2873,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2873,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4503,4922852,4956611⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3076 3100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 3982 1312 659 1040000 141222259224923201928 := approveClipFast 3982 1312 659 1040000 104 859 3227 141222259224923201928 (by decide +kernel)
theorem e16 : Band.Earn 3982 1312 659 4503 418248291579904872 := approveClipFast 3982 1312 659 4503 105 859 3227 418248291579904872 (by decide +kernel)
theorem e17 : Band.Earn 3982 1190 595 4503 369521394647262408 := approveClipFast 3982 1190 595 4503 99 770 3300 369521394647262408 (by decide +kernel)
def r4 : Suite := ⟨⟨3982,1312,1040000,4503,6,682,353,626,659,595,1190,7⟩,678,682,628,9,9,0,17078,171780,2080905,377817,2071547,376118,68289,⟨4127,6,664,71,62,90,12,158,30,4006600670090,557,163⟩,⟨22731,6,664,95,335,168,22,353,74,36,920,262⟩,5529,1618,1366,145⟩
theorem ts4 : SoundFracSemi r4 3100 50825 9228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3076 3100 50825 9228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3076 3100 g0 g1 g0loss 141222259224923201928 418248291579904872 124018820289617460408 369521394647262408 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1764,726⟩) 3076 3100 50825 9228 520800) 37 198134559548166999 := ⟨r4,56,329,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1764,726⟩) 3100 207108016313932823 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1764,726⟩) 3076 3100 50825 9228 520800) := schedule (strip auxSeed4 empty ⟨1764,726⟩) 3100 207108016313932823 2816215542216807 [⟨37,100000000,198134559548166999⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1764,726⟩) 3076 3100 50825 9228 520800) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 520800) 37 198134559548166999 := ⟨r4,56,329,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 207108016313932823 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 520800) := schedule (strip auxSeed4 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 207108016313932823 5634267075559216 [⟨37,100000000,198134559548166999⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 520800) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2873,1050⟩ (finish auxSeed4)) 3076 3100 50825 9228 520800) 37 198134559548166999 := ⟨r4,56,329,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2873,1050⟩ (finish auxSeed4)) 3100 207108016313932823 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2873,1050⟩ (finish auxSeed4)) 3076 3100 50825 9228 520800) := schedule (strip auxSeed4 ⟨2873,1050⟩ (finish auxSeed4)) 3100 207108016313932823 8452671309074606 [⟨37,100000000,198134559548166999⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2873,1050⟩ (finish auxSeed4)) 3076 3100 50825 9228 520800) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3076 3100 50825 9228 520800 207108016313932823 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2873,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2873,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4390,4851483,4884685⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3076 3100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 3982 1312 657 1040000 141415485019568368704 := approveClipFast 3982 1312 657 1040000 106 856 3229 141415485019568368704 (by decide +kernel)
theorem e19 : Band.Earn 3982 1312 657 4390 403625733556941072 := approveClipFast 3982 1312 657 4390 107 856 3229 403625733556941072 (by decide +kernel)
theorem e20 : Band.Earn 3982 1198 599 4390 359235469071470808 := approveClipFast 3982 1198 599 4390 100 775 3296 359235469071470808 (by decide +kernel)
def r5 : Suite := ⟨⟨3982,1312,1040000,4390,6,678,350,626,657,599,1198,7⟩,674,678,628,9,8,0,17265,173661,1903675,345639,1903675,346156,62849,⟨4512,6,664,72,67,98,12,165,32,4007200680098,570,167⟩,⟨24847,6,664,102,330,183,22,369,77,36,978,279⟩,5716,1676,1410,149⟩
theorem ts5 : SoundFracSemi r5 3100 50825 9228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3076 3100 50825 9228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3076 3100 g0 g3 g0loss 141415485019568368704 403625733556941072 125178757427578836888 359235469071470808 g0ok g3ok g0lossok fp e18 e19 e13 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1764,726⟩) 3076 3100 50825 9228 483600) 35 215804791343375381 := ⟨r5,52,328,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1764,726⟩) 3100 226305403000115080 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1764,726⟩) 3076 3100 50825 9228 483600) := schedule (strip auxSeed5 empty ⟨1764,726⟩) 3100 226305403000115080 3312143759270418 [⟨35,100000000,215804791343375381⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1764,726⟩) 3076 3100 50825 9228 483600) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 483600) 35 215804791343375381 := ⟨r5,52,328,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 226305403000115080 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 483600) := schedule (strip auxSeed5 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 226305403000115080 6626446822918495 [⟨35,100000000,215804791343375381⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 483600) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2873,1050⟩ (finish auxSeed5)) 3076 3100 50825 9228 483600) 35 215804791343375381 := ⟨r5,52,328,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2873,1050⟩ (finish auxSeed5)) 3100 226305403000115080 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2873,1050⟩ (finish auxSeed5)) 3076 3100 50825 9228 483600) := schedule (strip auxSeed5 ⟨2873,1050⟩ (finish auxSeed5)) 3100 226305403000115080 9941164696320768 [⟨35,100000000,215804791343375381⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2873,1050⟩ (finish auxSeed5)) 3076 3100 50825 9228 483600) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3076 3100 50825 9228 483600 226305403000115080 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2873,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2873,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4246,4755031,4787480⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3076 3100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3982 1312 673 1040000 139844032746896517048 := approveClipFast 3982 1312 673 1040000 107 855 3213 139844032746896517048 (by decide +kernel)
theorem e22 : Band.Earn 3982 1312 673 4246 378288192240879480 := approveClipFast 3982 1312 673 4246 108 855 3213 378288192240879480 (by decide +kernel)
theorem e23 : Band.Earn 3982 1198 599 4246 341879518236581208 := approveClipFast 3982 1198 599 4246 100 775 3296 341879518236581208 (by decide +kernel)
def r6 : Suite := ⟨⟨3982,1312,1040000,4246,6,673,337,626,673,599,1198,7⟩,669,673,628,8,7,0,18072,181811,1734582,314938,1734582,318149,57764,⟨4951,6,664,79,66,107,12,176,33,4007200740107,617,181⟩,⟨27269,6,664,110,326,162,25,371,85,40,1028,303⟩,6317,1854,1453,153⟩
theorem ts6 : SoundFracSemi r6 3100 50825 9228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3076 3100 50825 9228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3076 3100 g0 g3 g0loss 139844032746896517048 378288192240879480 125178757427578836888 341879518236581208 g0ok g3ok g0lossok fp e21 e22 e13 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1764,726⟩) 3076 3100 50825 9228 437100) 32 247937069748210703 := ⟨r6,47,336,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1764,726⟩) 3100 261472795134584307 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1764,726⟩) 3076 3100 50825 9228 437100) := schedule (strip auxSeed6 empty ⟨1764,726⟩) 3100 261472795134584307 4300063423004720 [⟨32,100000000,247937069748210703⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1764,726⟩) 3076 3100 50825 9228 437100) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 437100) 32 247937069748210703 := ⟨r6,47,336,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 261472795134584307 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 437100) := schedule (strip auxSeed6 ⟨1764,726⟩ ⟨2873,1050⟩) 3100 261472795134584307 8602930210370518 [⟨32,100000000,247937069748210703⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1764,726⟩ ⟨2873,1050⟩) 3076 3100 50825 9228 437100) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2873,1050⟩ (finish auxSeed6)) 3076 3100 50825 9228 437100) 32 247937069748210703 := ⟨r6,47,336,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2873,1050⟩ (finish auxSeed6)) 3100 261472795134584307 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2873,1050⟩ (finish auxSeed6)) 3076 3100 50825 9228 437100) := schedule (strip auxSeed6 ⟨2873,1050⟩ (finish auxSeed6)) 3100 261472795134584307 12906335533615543 [⟨32,100000000,247937069748210703⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2873,1050⟩ (finish auxSeed6)) 3076 3100 50825 9228 437100) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3076 3100 50825 9228 437100 261472795134584307 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2873,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2873,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨809100,162628777184201275,103161279054278436⟩,⟨706800,142773314948810874,123016741289668837⟩,⟨641700,123243569023247089,142546487215232622⟩,⟨585900,103494338184053241,162295718054426470⟩,⟨520800,58682039924546888,207108016313932823⟩,⟨483600,39484653238364631,226305403000115080⟩,⟨437100,4317261103895404,261472795134584307⟩]
theorem gate : doorsSemantic d0 3076 3100 50825 9228 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨463814980017533054977,353559513058386049,1001117,[]⟩
theorem fit : fitAllPlus d0 g0loss 3076 3100 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3100 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20784],[43738,42072],[49949,48686,34338],[60400,59545,51424,45633],[64036,63276,56270,51572,34667],[67267,66579,60360,56345,43661,34537],[70262,69632,64019,60488,50077,43701,34729]],[(0,437100),(437100,47749),(484849,47749),(532598,47749),(580347,5553),(585900,42196),(628096,5553),(633649,8051),(641700,34145),(675845,5553),(681398,30398),(711796,11798),(723594,5553),(729147,42196),(771343,47749),(819092,47749),(866841,47749),(914590,190996),(1105586,2130950731)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3076 3100 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3076 3100 50825 9228 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3076to3100

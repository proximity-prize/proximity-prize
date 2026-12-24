import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2626to2650
theorem fp : FracPrice 2626 50375 7878 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,980000,591638,591638⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5688,4789341,4827655⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 2626 2650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 741 980000 127319358115947910680 := approveClipFast 4000 1312 741 980000 30 940 3163 127319358115947910680 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 741 5688 546303820907995992 := approveClipFast 4000 1312 741 5688 30 940 3163 546303820907995992 (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 980000 120172242975303994272 := approveClipFast 4000 1204 602 980000 100 760 3310 120172242975303994272 (by decide +kernel)
theorem e3 : Band.Earn 4000 1204 602 5688 524651306394133152 := approveClipFast 4000 1204 602 5688 100 760 3310 524651306394133152 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,980000,5688,7,726,356,633,741,602,1204,6⟩,718,719,635,13,12,1,12998,176234,3460006,541100,5135469,803121,125597,⟨2496,6,667,52,51,64,11,111,29,3005800470015,390,123⟩,⟨15957,7,656,73,309,168,18,259,75,38,767,219⟩,5404,1706,1286,115⟩
theorem ts0 : SoundFracSemi r0 2650 50375 7878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 2626 2650 50375 7878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 2626 2650 g0 g1 g0loss 127319358115947910680 546303820907995992 120172242975303994272 524651306394133152 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2626 2650 50375 7878 739350) 37 104216771495929869 := ⟨r0,93,370,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 2650 113180458653648133 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2626 2650 50375 7878 739350) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 2650 113180458653648133 2812153373764490 [⟨37,100000000,104216771495929869⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2626 2650 50375 7878 739350) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 739350) 37 104216771495929869 := ⟨r0,93,370,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 113180458653648133 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 739350) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 113180458653648133 5626831121212692 [⟨37,100000000,104216771495929869⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 739350) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2626 2650 50375 7878 739350) 37 104216771495929869 := ⟨r0,93,370,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2650 113180458653648133 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2626 2650 50375 7878 739350) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2650 113180458653648133 8441508868660894 [⟨37,100000000,104216771495929869⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2626 2650 50375 7878 739350) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 2626 2650 50375 7878 739350 113180458653648133 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed2 : Seed := ⟨g0,5149,4591226,4627729⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2626 2650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 705 980000 130486730275273017888 := approveClipFast 4000 1312 705 980000 75 940 3199 130486730275273017888 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 705 5149 491150595196705824 := approveClipFast 4000 1312 705 5149 75 940 3199 491150595196705824 (by decide +kernel)
theorem e9 : Band.Earn 4000 1204 602 5149 458460956783800512 := approveClipFast 4000 1204 602 5149 100 760 3310 458460956783800512 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,980000,5149,7,714,362,633,705,602,1204,6⟩,706,707,635,11,11,1,12718,172430,2778338,434496,4187199,654823,102406,⟨3108,6,667,60,55,79,11,129,29,3006200540015,450,141⟩,⟨19872,6,667,85,353,229,17,322,73,37,829,241⟩,6491,2034,1366,122⟩
theorem ts2 : SoundFracSemi r2 2650 50375 7878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2626 2650 50375 7878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2626 2650 g0 g1 g0loss 130486730275273017888 491150595196705824 120172242975303994272 458460956783800512 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2626 2650 50375 7878 643950) 36 132962575334269189 := ⟨r2,81,352,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2650 142648035497893396 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2626 2650 50375 7878 643950) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2650 142648035497893396 3046383825739938 [⟨36,100000000,132962575334269189⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2626 2650 50375 7878 643950) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 643950) 36 132962575334269189 := ⟨r2,81,352,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 142648035497893396 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 643950) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 142648035497893396 6095502285810965 [⟨36,100000000,132962575334269189⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 643950) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2626 2650 50375 7878 643950) 36 132962575334269189 := ⟨r2,81,352,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2650 142648035497893396 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2626 2650 50375 7878 643950) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2650 142648035497893396 9144620745881992 [⟨36,100000000,132962575334269189⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2626 2650 50375 7878 643950) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2626 2650 50375 7878 643950 142648035497893396 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4737,4409396,4444238⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2626 2650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 707 980000 130299069962883747312 := approveClipFast 4000 1312 707 980000 75 940 3197 130299069962883747312 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 707 4737 435408661391017896 := approveClipFast 4000 1312 707 4737 75 940 3197 435408661391017896 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4737 407866478046403392 := approveClipFast 4000 1204 602 4737 100 760 3310 407866478046403392 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,980000,4737,7,702,349,632,707,602,1204,6⟩,697,702,634,10,9,0,13256,179754,2471368,386490,2471368,398933,62388,⟨3494,6,667,65,57,77,12,131,32,4006400590016,485,151⟩,⟨22341,6,667,94,334,232,18,338,76,38,899,262⟩,4710,1468,1389,151⟩
theorem ts3 : SoundFracSemi r3 2650 50375 7878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2626 2650 50375 7878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2626 2650 g0 g1 g0loss 130299069962883747312 435408661391017896 120172242975303994272 407866478046403392 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2626 2650 50375 7878 556500) 32 159791787679085173 := ⟨r3,70,353,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2650 173311972192737704 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2626 2650 50375 7878 556500) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2650 173311972192737704 4293860921201132 [⟨32,100000000,159791787679085173⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2626 2650 50375 7878 556500) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 556500) 32 159791787679085173 := ⟨r3,70,353,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 173311972192737704 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 556500) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 173311972192737704 8591576294158745 [⟨32,100000000,159791787679085173⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 556500) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2626 2650 50375 7878 556500) 32 159791787679085173 := ⟨r3,70,353,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2650 173311972192737704 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2626 2650 50375 7878 556500) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2650 173311972192737704 12889291667116358 [⟨32,100000000,159791787679085173⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2626 2650 50375 7878 556500) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2626 2650 50375 7878 556500 173311972192737704 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4416,4244218,4277550⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2626 2650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 677 980000 133033770776373143688 := approveClipFast 4000 1312 677 980000 75 940 3227 133033770776373143688 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 677 4416 403501856213556360 := approveClipFast 4000 1312 677 4416 75 940 3227 403501856213556360 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4416 368446993399062432 := approveClipFast 4000 1204 602 4416 100 760 3310 368446993399062432 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,980000,4416,7,692,354,632,677,602,1204,6⟩,687,692,634,9,8,0,13024,176589,1973170,308578,1973170,322868,50492,⟨4376,6,667,72,65,95,12,162,32,4007000670016,561,167⟩,⟨27981,6,667,105,376,241,20,376,85,42,1003,293⟩,5604,1670,1501,163⟩
theorem ts4 : SoundFracSemi r4 2650 50375 7878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2626 2650 50375 7878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2626 2650 g0 g1 g0loss 133033770776373143688 403501856213556360 120172242975303994272 368446993399062432 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2626 2650 50375 7878 477000) 31 208706642427967372 := ⟨r4,60,338,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2650 223500639012360253 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2626 2650 50375 7878 477000) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2650 223500639012360253 4709121091467440 [⟨31,100000000,208706642427967372⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2626 2650 50375 7878 477000) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 477000) 31 208706642427967372 := ⟨r4,60,338,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 223500639012360253 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 477000) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 223500639012360253 9422469399511194 [⟨31,100000000,208706642427967372⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 477000) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2626 2650 50375 7878 477000) 31 208706642427967372 := ⟨r4,60,338,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2650 223500639012360253 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2626 2650 50375 7878 477000) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2650 223500639012360253 14135817707554948 [⟨31,100000000,208706642427967372⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2626 2650 50375 7878 477000) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2626 2650 50375 7878 477000 223500639012360253 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4271,4161466,4194041⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2626 2650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 677 4271 383789162080172520 := approveClipFast 4000 1312 677 4271 75 940 3227 383789162080172520 (by decide +kernel)
theorem e17 : Band.Earn 4000 1204 602 4271 350640684134687232 := approveClipFast 4000 1204 602 4271 100 760 3310 350640684134687232 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,980000,4271,7,686,348,631,677,602,1204,6⟩,681,686,633,8,7,0,13235,179470,1779620,278309,1779620,293465,45894,⟨4852,6,667,79,65,105,12,169,33,4007100730016,604,181⟩,⟨31025,6,667,114,370,245,21,398,89,44,1079,315⟩,6152,1844,1554,168⟩
theorem ts5 : SoundFracSemi r5 2650 50375 7878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2626 2650 50375 7878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2626 2650 g0 g1 g0loss 133033770776373143688 383789162080172520 120172242975303994272 350640684134687232 g0ok g1ok g0lossok fp e13 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2626 2650 50375 7878 437250) 29 241439705255711425 := ⟨r5,55,338,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2650 259315541773308499 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2626 2650 50375 7878 437250) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2650 259315541773308499 5715128886118706 [⟨29,100000000,241439705255711425⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2626 2650 50375 7878 437250) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 437250) 29 241439705255711425 := ⟨r5,55,338,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 259315541773308499 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 437250) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 259315541773308499 11435388047525289 [⟨29,100000000,241439705255711425⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 437250) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2626 2650 50375 7878 437250) 29 241439705255711425 := ⟨r5,55,338,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2650 259315541773308499 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2626 2650 50375 7878 437250) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2650 259315541773308499 17155647208931872 [⟨29,100000000,241439705255711425⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2626 2650 50375 7878 437250) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2626 2650 50375 7878 437250 259315541773308499 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4243,4144835,4177258⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2626 2650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 677 4243 379982572868208744 := approveClipFast 4000 1312 677 4243 75 940 3227 379982572868208744 (by decide +kernel)
theorem e19 : Band.Earn 4000 1204 602 4243 347202224414669952 := approveClipFast 4000 1204 602 4243 100 760 3310 347202224414669952 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,980000,4243,7,685,347,631,677,602,1204,6⟩,681,685,633,8,7,0,13282,180101,1784964,279145,1533187,239770,37497,⟨4838,6,667,79,65,104,12,168,33,4007100730016,603,181⟩,⟨30932,6,667,114,368,244,21,397,89,44,1078,315⟩,5274,1584,1547,186⟩
theorem ts6 : SoundFracSemi r6 2650 50375 7878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2626 2650 50375 7878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2626 2650 g0 g1 g0loss 133033770776373143688 379982572868208744 120172242975303994272 347202224414669952 g0ok g1ok g0lossok fp e13 e18 e2 e19 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2626 2650 50375 7878 429300) 29 246741151101565688 := ⟨r6,54,338,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2650 264616987619162762 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2626 2650 50375 7878 429300) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2650 264616987619162762 5715128886118706 [⟨29,100000000,246741151101565688⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2626 2650 50375 7878 429300) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 429300) 29 246741151101565688 := ⟨r6,54,338,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 264616987619162762 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 429300) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2650 264616987619162762 11435388047525289 [⟨29,100000000,246741151101565688⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2626 2650 50375 7878 429300) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2626 2650 50375 7878 429300) 29 246741151101565688 := ⟨r6,54,338,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2650 264616987619162762 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2626 2650 50375 7878 429300) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2650 264616987619162762 17155647208931872 [⟨29,100000000,246741151101565688⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2626 2650 50375 7878 429300) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2626 2650 50375 7878 429300 264616987619162762 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨739350,152584407436735578,113180458653648133⟩,⟨643950,123116830592490315,142648035497893396⟩,⟨556500,92452893897646007,173311972192737704⟩,⟨477000,42264227078023458,223500639012360253⟩,⟨437250,6449324317075212,259315541773308499⟩,⟨429300,1147878471220949,264616987619162762⟩]
theorem gate : doorsSemantic d0 2626 2650 50375 7878 stops := ⟨f0,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨463202474587513503745,353093216732416513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2626 2650 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2650 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[13283],[23805,22284],[44766,44355,42349],[58187,57944,56796,47420],[64042,63842,62899,55633,40200],[68809,68636,67822,61733,50381,39667]],[(0,429300),(429300,7950),(437250,39799),(477049,7950),(484999,39799),(524798,47749),(572547,47749),(620296,47749),(668045,47749),(715794,47749),(763543,95498),(859041,238745),(1097786,2130968832)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2626 2650 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2626 2650 50375 7878 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2626to2650

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2876to2900
theorem fp : FracPrice 2876 50625 8628 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1050000,591519,591519⟩
def g1 : Grid := ⟨4000,1192,2919,⟨1213572645,5556408706608,1886025270876,61349748929736384⟩,12306904394172⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5554,5138433,5176329⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 2876 2900 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 729 1050000 137576629777701324312 := approveClipFast 4000 1312 729 1050000 30 940 3175 137576629777701324312 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 729 5554 534361312172685528 := approveClipFast 4000 1312 729 5554 30 940 3175 534361312172685528 (by decide +kernel)
theorem e2 : Band.Earn 4000 1192 596 1050000 126987275014995731760 := approveClipFast 4000 1192 596 1050000 100 760 3317 126987275014995731760 (by decide +kernel)
theorem e3 : Band.Earn 4000 1192 596 5554 501341807158724592 := approveClipFast 4000 1192 596 5554 100 760 3317 501341807158724592 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,1050000,5554,6,717,353,631,729,596,1192,6⟩,709,711,633,13,12,1,15443,176310,3358268,572348,5785662,986048,168051,⟨2572,6,667,52,53,77,10,115,28,3005800480014,400,123⟩,⟨15086,6,667,76,285,200,16,279,68,34,732,218⟩,6452,1984,1236,102⟩
theorem ts0 : SoundFracSemi r0 2900 50625 8628 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 2876 2900 50625 8628 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 2876 2900 g0 g1 g0loss 137576629777701324312 534361312172685528 126987275014995731760 501341807158724592 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2876 2900 50625 8628 748200) 39 102796650141916185 := ⟨r0,86,364,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 2900 110550500952194209 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2876 2900 50625 8628 748200) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 2900 110550500952194209 2420093237074983 [⟨39,100000000,102796650141916185⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2876 2900 50625 8628 748200) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 748200) 39 102796650141916185 := ⟨r0,86,364,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 110550500952194209 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 748200) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 110550500952194209 4842358908888695 [⟨39,100000000,102796650141916185⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 748200) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2876 2900 50625 8628 748200) 39 102796650141916185 := ⟨r0,86,364,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2900 110550500952194209 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2876 2900 50625 8628 748200) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2900 110550500952194209 7264624580702407 [⟨39,100000000,102796650141916185⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2876 2900 50625 8628 748200) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 2876 2900 50625 8628 748200 110550500952194209 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def g2 : Grid := ⟨4000,1212,2922,⟨1250884355,5738947622938,1975761410766,63069677522559840⟩,12677433863040⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5100,4949468,4985787⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2876 2900 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 715 1050000 138880982678052408840 := approveClipFast 4000 1312 715 1050000 30 940 3189 138880982678052408840 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 715 5100 480480850085439240 := approveClipFast 4000 1312 715 5100 30 940 3189 480480850085439240 (by decide +kernel)
theorem e9 : Band.Earn 4000 1212 606 1050000 129953922147411539544 := approveClipFast 4000 1212 606 1050000 100 760 3306 129953922147411539544 (by decide +kernel)
theorem e10 : Band.Earn 4000 1212 606 5100 456485973370288344 := approveClipFast 4000 1212 606 5100 100 760 3306 456485973370288344 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,1050000,5100,6,706,349,631,715,606,1212,6⟩,698,700,633,11,11,1,15664,178838,2784498,474560,4873291,830553,141550,⟨3101,6,667,60,55,79,11,130,29,3006200540015,451,141⟩,⟨18195,6,667,83,318,210,17,314,71,36,809,235⟩,7562,2364,1300,107⟩
theorem ts2 : SoundFracSemi r2 2900 50625 8628 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2876 2900 50625 8628 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2876 2900 g0 g2 g0loss 138880982678052408840 480480850085439240 129953922147411539544 456485973370288344 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2876 2900 50625 8628 652500) 36 128225421176750453 := ⟨r2,75,357,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2900 137945962252316356 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2876 2900 50625 8628 652500) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2900 137945962252316356 3057784675592736 [⟨36,100000000,128225421176750453⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2876 2900 50625 8628 652500) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 652500) 36 128225421176750453 := ⟨r2,75,357,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 137945962252316356 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 652500) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 137945962252316356 6118314219668656 [⟨36,100000000,128225421176750453⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 652500) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2876 2900 50625 8628 652500) 36 128225421176750453 := ⟨r2,75,357,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2900 137945962252316356 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2876 2900 50625 8628 652500) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2900 137945962252316356 9178843763744576 [⟨36,100000000,128225421176750453⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2876 2900 50625 8628 652500) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2876 2900 50625 8628 652500 137945962252316356 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4679,4741476,4776060⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2876 2900 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 701 1050000 140220855189391646880 := approveClipFast 4000 1312 701 1050000 75 940 3203 140220855189391646880 (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 701 4679 430050038164869312 := approveClipFast 4000 1312 701 4679 75 940 3203 430050038164869312 (by decide +kernel)
theorem e16 : Band.Earn 4000 1192 596 4679 395376356042192592 := approveClipFast 4000 1192 596 4679 100 760 3317 395376356042192592 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,1050000,4679,6,694,344,630,701,596,1192,6⟩,690,694,632,10,9,0,15859,181078,2444121,416550,2260142,385195,65648,⟨3533,6,667,65,58,93,11,137,32,3006300600016,494,151⟩,⟨20729,6,667,92,310,253,17,341,74,37,890,256⟩,4449,1360,1329,152⟩
theorem ts4 : SoundFracSemi r4 2900 50625 8628 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2876 2900 50625 8628 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2876 2900 g0 g1 g0loss 140220855189391646880 430050038164869312 126987275014995731760 395376356042192592 g0ok g1ok g0lossok fp e14 e15 e2 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2876 2900 50625 8628 556800) 34 163818992265679230 := ⟨r4,64,350,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2900 175246392659428089 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2876 2900 50625 8628 556800) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2900 175246392659428089 3612500692076942 [⟨34,100000000,163818992265679230⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2876 2900 50625 8628 556800) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 556800) 34 163818992265679230 := ⟨r4,64,350,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 175246392659428089 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 556800) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 175246392659428089 7228244202189538 [⟨34,100000000,163818992265679230⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 556800) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2876 2900 50625 8628 556800) 34 163818992265679230 := ⟨r4,64,350,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2900 175246392659428089 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2876 2900 50625 8628 556800) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2900 175246392659428089 10843987712302135 [⟨34,100000000,163818992265679230⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2876 2900 50625 8628 556800) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2876 2900 50625 8628 556800 175246392659428089 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4409,4587184,4620480⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2876 2900 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 687 1050000 141593949601420377096 := approveClipFast 4000 1312 687 1050000 75 940 3217 141593949601420377096 (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 687 4409 399009149715162744 := approveClipFast 4000 1312 687 4409 75 940 3217 399009149715162744 (by decide +kernel)
theorem e19 : Band.Earn 4000 1212 606 4409 370848373220740536 := approveClipFast 4000 1212 606 4409 100 760 3306 370848373220740536 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,1050000,4409,6,685,342,630,687,606,1212,6⟩,681,685,632,9,8,0,15970,182340,2009353,342453,1879129,320259,54581,⟨4298,6,667,72,63,93,12,156,32,4007000660016,549,167⟩,⟨25213,6,667,102,338,218,20,353,82,41,962,284⟩,5118,1558,1424,162⟩
theorem ts5 : SoundFracSemi r5 2900 50625 8628 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2876 2900 50625 8628 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2876 2900 g0 g2 g0loss 141593949601420377096 399009149715162744 129953922147411539544 370848373220740536 g0ok g2ok g0lossok fp e17 e18 e9 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2876 2900 50625 8628 478500) 32 205807193495351739 := ⟨r5,55,343,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2900 219376693633697636 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2876 2900 50625 8628 478500) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2900 219376693633697636 4309930355143692 [⟨32,100000000,205807193495351739⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2876 2900 50625 8628 478500) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 478500) 32 205807193495351739 := ⟨r5,55,343,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 219376693633697636 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 478500) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 219376693633697636 8623729587023860 [⟨32,100000000,205807193495351739⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 478500) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2876 2900 50625 8628 478500) 32 205807193495351739 := ⟨r5,55,343,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2900 219376693633697636 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2876 2900 50625 8628 478500) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2900 219376693633697636 12937528818904027 [⟨32,100000000,205807193495351739⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2876 2900 50625 8628 478500) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2876 2900 50625 8628 478500 219376693633697636 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4264,4496261,4528798⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2876 2900 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 683 1050000 141978910797767443608 := approveClipFast 4000 1312 683 1050000 75 940 3221 141978910797767443608 (by decide +kernel)
theorem e21 : Band.Earn 4000 1312 683 4264 380799596490848856 := approveClipFast 4000 1312 683 4264 75 940 3221 380799596490848856 (by decide +kernel)
theorem e22 : Band.Earn 4000 1212 606 4264 352878109802962776 := approveClipFast 4000 1212 606 4264 100 760 3306 352878109802962776 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,1050000,4264,6,680,339,630,683,606,1212,6⟩,676,680,632,8,7,0,16135,184233,1788714,304850,1686165,287372,48976,⟨4828,6,667,79,65,104,12,169,33,4007100730017,604,181⟩,⟨28323,6,667,111,339,244,20,384,84,42,1047,304⟩,5805,1740,1484,168⟩
theorem ts6 : SoundFracSemi r6 2900 50625 8628 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2876 2900 50625 8628 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2876 2900 g0 g2 g0loss 141978910797767443608 380799596490848856 129953922147411539544 352878109802962776 g0ok g2ok g0lossok fp e20 e21 e9 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2876 2900 50625 8628 435000) 30 242877820174798717 := ⟨r6,50,341,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2900 259173477754827436 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2876 2900 50625 8628 435000) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2900 259173477754827436 5199085870658886 [⟨30,100000000,242877820174798717⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2876 2900 50625 8628 435000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 435000) 30 242877820174798717 := ⟨r6,50,341,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 259173477754827436 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 435000) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2900 259173477754827436 10402838782480496 [⟨30,100000000,242877820174798717⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2876 2900 50625 8628 435000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2876 2900 50625 8628 435000) 30 242877820174798717 := ⟨r6,50,341,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2900 259173477754827436 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2876 2900 50625 8628 435000) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2900 259173477754827436 15606591694302105 [⟨30,100000000,242877820174798717⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2876 2900 50625 8628 435000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2876 2900 50625 8628 435000 259173477754827436 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨748200,155214365138189502,110550500952194209⟩,⟨652500,127818903838067355,137945962252316356⟩,⟨556800,90518473430955622,175246392659428089⟩,⟨478500,46388172456686075,219376693633697636⟩,⟨435000,6591388335556275,259173477754827436⟩]
theorem gate : doorsSemantic d0 2876 2900 50625 8628 stops := ⟨f0,f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨464935973111106207745,354414480851008513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2876 2900 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2900 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[23951],[46128,43818],[57705,56262,45363],[64769,63632,55696,42876],[69118,68121,61375,51566,38660]],[(0,435000),(435000,47749),(482749,47749),(530498,47749),(578247,47749),(625996,26504),(652500,21245),(673745,26504),(700249,21245),(721494,26706),(748200,21043),(769243,47749),(816992,47749),(864741,47749),(912490,190996),(1103486,2130971480)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2876 2900 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2876 2900 50625 8628 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2876to2900

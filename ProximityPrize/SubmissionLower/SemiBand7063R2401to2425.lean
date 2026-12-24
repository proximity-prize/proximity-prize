import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2401to2425
theorem fp : FracPrice 2401 50150 7203 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,900000,591658,591658⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 900000 110348072346683194272 := approveClipFast 4000 1204 602 900000 100 760 3310 110348072346683194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5283,4297495,4334482⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2401 2425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 735 900000 117349340367381699240 := approveClipFast 4000 1312 735 900000 0 940 3169 117349340367381699240 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 735 5283 495924492561386472 := approveClipFast 4000 1312 735 5283 0 940 3169 495924492561386472 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5283 474916442586740352 := approveClipFast 4000 1204 602 5283 100 760 3310 474916442586740352 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,900000,5283,7,724,357,635,735,602,1204,6⟩,716,717,638,11,11,1,14793,177426,3011985,432608,4399032,631829,90749,⟨2867,6,667,60,50,64,12,113,32,3005700540016,434,139⟩,⟨19959,6,667,85,356,208,18,317,73,37,824,241⟩,6033,1932,1386,126⟩
theorem ts1 : SoundFracSemi r1 2425 50150 7203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2401 2425 50150 7203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2401 2425 g0 g1 g0loss 117349340367381699240 495924492561386472 110348072346683194272 474916442586740352 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2401 2425 50150 7203 647475) 32 123766964780008593 := ⟨r1,89,367,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2425 137242843987435781 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2401 2425 50150 7203 647475) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2425 137242843987435781 4279424093195406 [⟨32,100000000,123766964780008593⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2401 2425 50150 7203 647475) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 647475) 32 123766964780008593 := ⟨r1,89,367,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2425 137242843987435781 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 647475) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2425 137242843987435781 8562689678701683 [⟨32,100000000,123766964780008593⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 647475) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2401 2425 50150 7203 647475) 32 123766964780008593 := ⟨r1,89,367,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2425 137242843987435781 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2401 2425 50150 7203 647475) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2425 137242843987435781 12845955264207960 [⟨32,100000000,123766964780008593⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2401 2425 50150 7203 647475) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2401 2425 50150 7203 647475 137242843987435781 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed4 : Seed := ⟨g0,4610,4025522,4059791⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2401 2425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 713 900000 119169953274174945192 := approveClipFast 4000 1312 713 900000 30 940 3191 119169953274174945192 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 713 4610 416293656627431592 := approveClipFast 4000 1312 713 4610 30 940 3191 416293656627431592 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4610 392270607173467872 := approveClipFast 4000 1204 602 4610 100 760 3310 392270607173467872 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,900000,4610,7,705,349,634,713,602,1204,6⟩,700,705,636,9,9,0,11296,181591,2352389,337871,2224945,319566,45899,⟨3671,6,667,71,54,99,11,144,32,3006100640016,525,163⟩,⟨25555,6,667,98,382,261,19,380,83,41,965,277⟩,4901,1522,1466,167⟩
theorem ts4 : SoundFracSemi r4 2425 50150 7203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2401 2425 50150 7203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2401 2425 g0 g1 g0loss 119169953274174945192 416293656627431592 110348072346683194272 392270607173467872 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2401 2425 50150 7203 516525) 29 177654151289845293 := ⟨r4,71,356,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2425 195471134682157786 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2401 2425 50150 7203 516525) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2425 195471134682157786 5695913468043085 [⟨29,100000000,177654151289845293⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2401 2425 50150 7203 516525) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 516525) 29 177654151289845293 := ⟨r4,71,356,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2425 195471134682157786 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 516525) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2425 195471134682157786 11396939962351940 [⟨29,100000000,177654151289845293⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 516525) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2401 2425 50150 7203 516525) 29 177654151289845293 := ⟨r4,71,356,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2425 195471134682157786 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2401 2425 50150 7203 516525) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2425 195471134682157786 17097966456660795 [⟨29,100000000,177654151289845293⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2401 2425 50150 7203 516525) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2401 2425 50150 7203 516525 195471134682157786 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4305,3874271,3907028⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2401 2425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 695 900000 120552119590303113624 := approveClipFast 4000 1312 695 900000 30 940 3209 120552119590303113624 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 695 4305 381686439500789544 := approveClipFast 4000 1312 695 4305 30 940 3209 381686439500789544 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4305 354815956651851072 := approveClipFast 4000 1204 602 4305 100 760 3310 354815956651851072 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,900000,4305,7,695,348,634,695,602,1204,6⟩,690,695,636,8,7,0,11335,182226,1921680,276009,1841688,264520,37992,⟨4494,6,667,79,60,97,12,154,34,4006600720017,583,181⟩,⟨31283,6,667,114,375,268,20,404,88,43,1085,314⟩,5656,1756,1567,178⟩
theorem ts5 : SoundFracSemi r5 2425 50150 7203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2401 2425 50150 7203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2401 2425 g0 g1 g0loss 120552119590303113624 381686439500789544 110348072346683194272 354815956651851072 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2401 2425 50150 7203 443775) 27 223736783104208756 := ⟨r5,61,347,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2425 245559582293888127 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2401 2425 50150 7203 443775) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2425 245559582293888127 7005724473267278 [⟨27,100000000,223736783104208756⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2401 2425 50150 7203 443775) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 443775) 27 223736783104208756 := ⟨r5,61,347,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2425 245559582293888127 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 443775) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2425 245559582293888127 14017737745239722 [⟨27,100000000,223736783104208756⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 443775) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2401 2425 50150 7203 443775) 27 223736783104208756 := ⟨r5,61,347,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2425 245559582293888127 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2401 2425 50150 7203 443775) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2425 245559582293888127 21029751017212166 [⟨27,100000000,223736783104208756⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2401 2425 50150 7203 443775) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2401 2425 50150 7203 443775 245559582293888127 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4222,3829329,3861637⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2401 2425 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 689 900000 121000650983871221520 := approveClipFast 4000 1312 689 900000 30 940 3215 121000650983871221520 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 689 4222 372412930804212528 := approveClipFast 4000 1312 689 4222 30 940 3215 372412930804212528 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4222 344623379624656992 := approveClipFast 4000 1204 602 4222 100 760 3310 344623379624656992 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,900000,4222,7,691,347,633,689,602,1204,6⟩,686,691,635,8,7,0,11317,181939,1794837,257790,1726996,248046,35626,⟨4811,6,667,79,64,104,12,158,36,4007100730018,593,181⟩,⟨33494,6,667,117,395,264,21,418,91,44,1117,323⟩,5791,1768,1606,182⟩
theorem ts6 : SoundFracSemi r6 2425 50150 7203 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2401 2425 50150 7203 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2401 2425 g0 g1 g0loss 121000650983871221520 372412930804212528 110348072346683194272 344623379624656992 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2401 2425 50150 7203 421950) 26 236486463332119662 := ⟨r6,58,344,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2425 260776172838831778 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2401 2425 50150 7203 421950) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2425 260776172838831778 7813324373172956 [⟨26,100000000,236486463332119662⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2401 2425 50150 7203 421950) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 421950) 26 236486463332119662 := ⟨r6,58,344,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2425 260776172838831778 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 421950) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2425 260776172838831778 15633662499796900 [⟨26,100000000,236486463332119662⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2401 2425 50150 7203 421950) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2401 2425 50150 7203 421950) 26 236486463332119662 := ⟨r6,58,344,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2425 260776172838831778 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2401 2425 50150 7203 421950) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2425 260776172838831778 23454000626420843 [⟨26,100000000,236486463332119662⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2401 2425 50150 7203 421950) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2401 2425 50150 7203 421950 260776172838831778 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨647475,128522022102947930,137242843987435781⟩,⟨516525,70293731408225925,195471134682157786⟩,⟨443775,20205283796495584,245559582293888127⟩,⟨421950,4988693251551933,260776172838831778⟩]
theorem gate : doorsSemantic d0 2401 2425 50150 7203 stops := ⟨f1,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨461645094276374790145,351906189056243713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2401 2425 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2425 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[21857],[34989,31810],[53146,51852,47442],[65043,64187,61424,49897]],[(0,421950),(421950,47749),(469699,47749),(517448,47749),(565197,47749),(612946,34529),(647475,13220),(660695,34529),(695224,13220),(708444,34529),(742973,13220),(756193,47749),(803942,95498),(899440,238745),(1138185,2130931958)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2401 2425 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2401 2425 50150 7203 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2401to2425

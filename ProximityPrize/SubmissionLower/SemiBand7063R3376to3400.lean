import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3376to3400
theorem fp : FracPrice 3376 51125 10128 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3910,1288,2874,⟨1359153675,6160739771850,2275975434180,64633225761748032⟩,13456440853920⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 63860522140488000
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1140000,578188,578188⟩
def g1 : Grid := ⟨3910,1146,2849,⟨1099790888,4912270200054,1643929816872,53265096134299056⟩,10896276638940⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5186,5686946,5723222⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3376 3400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3910 1288 695 1140000 139083294729096764136 := approveClipFast 3910 1288 695 1140000 29 919 3121 139083294729096764136 (by decide +kernel)
theorem e1 : Band.Earn 3910 1288 695 5186 458112139493965128 := approveClipFast 3910 1288 695 5186 29 919 3121 458112139493965128 (by decide +kernel)
theorem e2 : Band.Earn 3910 1146 573 1140000 123010372682450948952 := approveClipFast 3910 1146 573 1140000 98 743 3253 123010372682450948952 (by decide +kernel)
theorem e3 : Band.Earn 3910 1146 573 5186 411161386251412872 := approveClipFast 3910 1146 573 5186 98 743 3253 411161386251412872 (by decide +kernel)
def r0 : Suite := ⟨⟨3910,1288,1140000,5186,6,686,339,613,695,573,1146,6⟩,678,680,615,12,12,1,19982,168833,2961558,586692,5491500,1087881,215512,⟨2745,6,652,54,54,62,12,109,32,3006100490016,400,129⟩,⟨13853,6,652,73,271,179,16,270,66,33,705,210⟩,6978,2252,1154,89⟩
theorem ts0 : SoundFracSemi r0 3400 51125 10128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3376 3400 51125 10128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3376 3400 g0 g1 g0loss 139083294729096764136 458112139493965128 123010372682450948952 411161386251412872 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1732,712⟩) 3376 3400 51125 10128 744600) 42 105491954549786553 := ⟨r0,73,347,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1732,712⟩) 3400 111912358985158866 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1732,712⟩) 3376 3400 51125 10128 744600) := schedule (strip auxSeed0 empty ⟨1732,712⟩) 3400 111912358985158866 1847353307125242 [⟨42,100000000,105491954549786553⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1732,712⟩) 3376 3400 51125 10128 744600) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 744600) 42 105491954549786553 := ⟨r0,73,347,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 111912358985158866 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 744600) := schedule (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 111912358985158866 3696404548592452 [⟨42,100000000,105491954549786553⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 744600) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3376 3400 51125 10128 744600) 42 105491954549786553 := ⟨r0,73,347,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3400 111912358985158866 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3376 3400 51125 10128 744600) := schedule (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3400 111912358985158866 5545455790059662 [⟨42,100000000,105491954549786553⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3376 3400 51125 10128 744600) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3376 3400 51125 10128 744600 111912358985158866 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched0_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched0_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5021,5603217,5638898⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3376 3400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3910 1288 689 1140000 139703990004510985800 := approveClipFast 3910 1288 689 1140000 73 919 3127 139703990004510985800 (by decide +kernel)
theorem e5 : Band.Earn 3910 1288 689 5021 440429722265403432 := approveClipFast 3910 1288 689 5021 73 919 3127 440429722265403432 (by decide +kernel)
theorem e6 : Band.Earn 3910 1146 573 5021 393335672201469072 := approveClipFast 3910 1146 573 5021 98 743 3253 393335672201469072 (by decide +kernel)
def r1 : Suite := ⟨⟨3910,1288,1140000,5021,6,682,338,613,689,573,1146,6⟩,674,676,615,12,11,1,20055,169447,2738594,542522,5115912,1013475,200772,⟨2968,6,652,55,58,66,12,114,32,4006700490016,408,133⟩,⟨14981,6,652,77,272,192,16,286,68,34,745,220⟩,7201,2348,1181,90⟩
theorem ts1 : SoundFracSemi r1 3400 51125 10128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3376 3400 51125 10128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3376 3400 g0 g1 g0loss 139703990004510985800 440429722265403432 123010372682450948952 393335672201469072 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1732,712⟩) 3376 3400 51125 10128 703800) 41 112964262054555946 := ⟨r1,69,344,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1732,712⟩) 3400 119526203093626229 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1732,712⟩) 3376 3400 51125 10128 703800) := schedule (strip auxSeed1 empty ⟨1732,712⟩) 3400 119526203093626229 1982473806684033 [⟨41,100000000,112964262054555946⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1732,712⟩) 3376 3400 51125 10128 703800) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 703800) 41 112964262054555946 := ⟨r1,69,344,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 119526203093626229 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 703800) := schedule (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 119526203093626229 3966769739295704 [⟨41,100000000,112964262054555946⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 703800) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3376 3400 51125 10128 703800) 41 112964262054555946 := ⟨r1,69,344,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3400 119526203093626229 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3376 3400 51125 10128 703800) := schedule (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3400 119526203093626229 5951065671907375 [⟨41,100000000,112964262054555946⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3376 3400 51125 10128 703800) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3376 3400 51125 10128 703800 119526203093626229 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched1_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched1_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched1_2))⟩
def g2 : Grid := ⟨3910,1166,2853,⟨1135034368,5080322939744,1725449449152,54821290503150912⟩,11247098246460⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,4814,5490060,5524937⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3376 3400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3910 1288 681 1140000 140510343031408823472 := approveClipFast 3910 1288 681 1140000 73 919 3135 140510343031408823472 (by decide +kernel)
theorem e8 : Band.Earn 3910 1288 681 4814 418064007270555216 := approveClipFast 3910 1288 681 4814 73 919 3135 418064007270555216 (by decide +kernel)
theorem e9 : Band.Earn 3910 1166 583 1140000 126027862107837637968 := approveClipFast 3910 1166 583 1140000 98 743 3242 126027862107837637968 (by decide +kernel)
theorem e10 : Band.Earn 3910 1166 583 4814 379817277191811648 := approveClipFast 3910 1166 583 4814 98 743 3242 379817277191811648 (by decide +kernel)
def r2 : Suite := ⟨⟨3910,1288,1140000,4814,6,676,336,613,681,583,1166,6⟩,672,676,615,12,11,0,20199,170674,2641014,523192,2641014,563254,111582,⟨3078,6,652,55,60,92,10,133,28,4006600510014,436,133⟩,⟨15534,6,652,78,281,203,16,282,68,34,747,222⟩,4148,1288,1178,120⟩
theorem ts2 : SoundFracSemi r2 3400 51125 10128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3376 3400 51125 10128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3376 3400 g0 g2 g0loss 140510343031408823472 418064007270555216 126027862107837637968 379817277191811648 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1732,712⟩) 3376 3400 51125 10128 642600) 40 131807711808908666 := ⟨r2,63,340,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1732,712⟩) 3400 138655934103419138 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1732,712⟩) 3376 3400 51125 10128 642600) := schedule (strip auxSeed2 empty ⟨1732,712⟩) 3400 138655934103419138 2131099655977229 [⟨40,100000000,131807711808908666⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1732,712⟩) 3376 3400 51125 10128 642600) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 642600) 40 131807711808908666 := ⟨r2,63,340,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 138655934103419138 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 642600) := schedule (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 138655934103419138 4264158042468044 [⟨40,100000000,131807711808908666⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 642600) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3376 3400 51125 10128 642600) 40 131807711808908666 := ⟨r2,63,340,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3400 138655934103419138 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3376 3400 51125 10128 642600) := schedule (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3400 138655934103419138 6397216428958860 [⟨40,100000000,131807711808908666⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3376 3400 51125 10128 642600) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3376 3400 51125 10128 642600 138655934103419138 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched2_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched2_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4635,5384061,5418185⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3376 3400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3910 1288 669 1140000 141694410647022651864 := approveClipFast 3910 1288 669 1140000 73 919 3147 141694410647022651864 (by decide +kernel)
theorem e12 : Band.Earn 3910 1288 669 4635 400254232925100384 := approveClipFast 3910 1288 669 4635 73 919 3147 400254232925100384 (by decide +kernel)
theorem e13 : Band.Earn 3910 1166 583 4635 360004664963784168 := approveClipFast 3910 1166 583 4635 98 743 3242 360004664963784168 (by decide +kernel)
def r3 : Suite := ⟨⟨3910,1288,1140000,4635,6,671,337,613,669,583,1166,6⟩,667,671,615,11,10,0,20127,170060,2356549,466838,2356549,505666,100173,⟨3449,6,652,59,63,91,11,136,31,4007000540015,460,141⟩,⟨17409,6,652,84,286,229,16,311,70,35,812,236⟩,4423,1356,1224,124⟩
theorem ts3 : SoundFracSemi r3 3400 51125 10128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3376 3400 51125 10128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3376 3400 g0 g2 g0loss 141694410647022651864 400254232925100384 126027862107837637968 360004664963784168 g0ok g2ok g0lossok fp e11 e12 e9 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1732,712⟩) 3376 3400 51125 10128 591600) 39 148168783146500908 := ⟨r3,58,334,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1732,712⟩) 3400 155523506091878518 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1732,712⟩) 3376 3400 51125 10128 591600) := schedule (strip auxSeed3 empty ⟨1732,712⟩) 3400 155523506091878518 2294961240462603 [⟨39,100000000,148168783146500908⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1732,712⟩) 3376 3400 51125 10128 591600) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 591600) 39 148168783146500908 := ⟨r3,58,334,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 155523506091878518 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 591600) := schedule (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 155523506091878518 4592031819452189 [⟨39,100000000,148168783146500908⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 591600) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3376 3400 51125 10128 591600) 39 148168783146500908 := ⟨r3,58,334,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3400 155523506091878518 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3376 3400 51125 10128 591600) := schedule (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3400 155523506091878518 6889102398441774 [⟨39,100000000,148168783146500908⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3376 3400 51125 10128 591600) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3376 3400 51125 10128 591600 155523506091878518 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched3_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched3_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4420,5245399,5278536⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3376 3400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3910 1288 661 1140000 142466870791710590256 := approveClipFast 3910 1288 661 1140000 73 919 3155 142466870791710590256 (by decide +kernel)
theorem e15 : Band.Earn 3910 1288 661 4420 376152459617524176 := approveClipFast 3910 1288 661 4420 73 919 3155 376152459617524176 (by decide +kernel)
theorem e16 : Band.Earn 3910 1146 573 4420 328406859207431352 := approveClipFast 3910 1146 573 4420 98 743 3253 328406859207431352 (by decide +kernel)
def r4 : Suite := ⟨⟨3910,1288,1140000,4420,6,664,334,612,661,573,1146,6⟩,660,664,614,9,9,0,20239,171009,2047830,405680,2047830,443296,87818,⟨3969,6,652,70,60,103,11,153,31,4006500650015,540,161⟩,⟨20034,6,652,91,300,237,17,323,73,36,866,253⟩,5361,1600,1282,130⟩
theorem ts4 : SoundFracSemi r4 3400 51125 10128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3376 3400 51125 10128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3376 3400 g0 g1 g0loss 142466870791710590256 376152459617524176 123010372682450948952 328406859207431352 g0ok g1ok g0lossok fp e14 e15 e2 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1732,712⟩) 3376 3400 51125 10128 530400) 37 185879084053565099 := ⟨r4,52,330,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1732,712⟩) 3400 194412122414270121 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1732,712⟩) 3376 3400 51125 10128 530400) := schedule (strip auxSeed4 empty ⟨1732,712⟩) 3400 194412122414270121 2676729832876633 [⟨37,100000000,185879084053565099⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1732,712⟩) 3376 3400 51125 10128 530400) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 530400) 37 185879084053565099 := ⟨r4,52,330,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 194412122414270121 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 530400) := schedule (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 194412122414270121 5355919894389490 [⟨37,100000000,185879084053565099⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 530400) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3376 3400 51125 10128 530400) 37 185879084053565099 := ⟨r4,52,330,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3400 194412122414270121 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3376 3400 51125 10128 530400) := schedule (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3400 194412122414270121 8035109955902346 [⟨37,100000000,185879084053565099⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3376 3400 51125 10128 530400) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3376 3400 51125 10128 530400 194412122414270121 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched4_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched4_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4241,5119231,5151472⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3376 3400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3910 1288 659 1140000 142684144723397418912 := approveClipFast 3910 1288 659 1140000 98 919 3157 142684144723397418912 (by decide +kernel)
theorem e18 : Band.Earn 3910 1288 659 4241 354476526449342904 := approveClipFast 3910 1288 659 4241 98 919 3157 354476526449342904 (by decide +kernel)
theorem e19 : Band.Earn 3910 1146 573 4241 309068660329007472 := approveClipFast 3910 1146 573 4241 98 743 3253 309068660329007472 (by decide +kernel)
def r5 : Suite := ⟨⟨3910,1288,1140000,4241,6,658,329,612,659,573,1146,6⟩,654,658,613,8,8,0,13663,174074,1770367,350714,1770367,387472,76759,⟨4591,6,652,78,62,101,12,160,34,4006900710017,583,179⟩,⟨23174,6,652,99,316,243,18,337,80,40,928,276⟩,5917,1818,1351,136⟩
theorem ts5 : SoundFracSemi r5 3400 51125 10128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3376 3400 51125 10128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3376 3400 g0 g1 g0loss 142684144723397418912 354476526449342904 123010372682450948952 309068660329007472 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1732,712⟩) 3376 3400 51125 10128 469200) 34 225793504307574570 := ⟨r5,46,329,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1732,712⟩) 3400 236632710283945277 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1732,712⟩) 3376 3400 51125 10128 469200) := schedule (strip auxSeed5 empty ⟨1732,712⟩) 3400 236632710283945277 3425714737950008 [⟨34,100000000,225793504307574570⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1732,712⟩) 3376 3400 51125 10128 469200) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 469200) 34 225793504307574570 := ⟨r5,46,329,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 236632710283945277 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 469200) := schedule (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 236632710283945277 6854578109502976 [⟨34,100000000,225793504307574570⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 469200) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3376 3400 51125 10128 469200) 34 225793504307574570 := ⟨r5,46,329,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3400 236632710283945277 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3376 3400 51125 10128 469200) := schedule (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3400 236632710283945277 10283441481055943 [⟨34,100000000,225793504307574570⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3376 3400 51125 10128 469200) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3376 3400 51125 10128 469200 236632710283945277 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched5_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched5_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4129,5034726,5066366⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3376 3400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3910 1288 653 1140000 143289066515755112136 := approveClipFast 3910 1288 653 1140000 98 919 3163 143289066515755112136 (by decide +kernel)
theorem e21 : Band.Earn 3910 1288 653 4129 342357034438106784 := approveClipFast 3910 1288 653 4129 98 919 3163 342357034438106784 (by decide +kernel)
theorem e22 : Band.Earn 3910 1146 573 4129 296968781701166832 := approveClipFast 3910 1146 573 4129 98 743 3253 296968781701166832 (by decide +kernel)
def r6 : Suite := ⟨⟨3910,1288,1140000,4129,6,654,328,612,653,573,1146,6⟩,650,654,613,8,7,0,13711,174687,1577458,312498,1577458,348456,69030,⟨5153,6,652,78,70,98,13,166,36,4007700720018,595,183⟩,⟨26008,6,652,108,315,245,19,356,84,42,1001,298⟩,6072,1868,1412,142⟩
theorem ts6 : SoundFracSemi r6 3400 51125 10128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3376 3400 51125 10128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3376 3400 g0 g1 g0loss 143289066515755112136 342357034438106784 123010372682450948952 296968781701166832 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1732,712⟩) 3376 3400 51125 10128 428400) 33 251879446825431025 := ⟨r6,42,326,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1732,712⟩) 3400 263675302453539641 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1732,712⟩) 3376 3400 51125 10128 428400) := schedule (strip auxSeed6 empty ⟨1732,712⟩) 3400 263675302453539641 3736961108019708 [⟨33,100000000,251879446825431025⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1732,712⟩) 3376 3400 51125 10128 428400) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 428400) 33 251879446825431025 := ⟨r6,42,326,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 263675302453539641 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 428400) := schedule (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3400 263675302453539641 7477356921558622 [⟨33,100000000,251879446825431025⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3376 3400 51125 10128 428400) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3376 3400 51125 10128 428400) 33 251879446825431025 := ⟨r6,42,326,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3400 263675302453539641 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3376 3400 51125 10128 428400) := schedule (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3400 263675302453539641 11217752735097536 [⟨33,100000000,251879446825431025⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3376 3400 51125 10128 428400) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3376 3400 51125 10128 428400 263675302453539641 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched6_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched6_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched6_2))⟩
def stops : List Stop := [⟨744600,154127352512840845,111912358985158866⟩,⟨703800,146513508404373482,119526203093626229⟩,⟨642600,127383777394580573,138655934103419138⟩,⟨591600,110516205406121193,155523506091878518⟩,⟨530400,71627589083729590,194412122414270121⟩,⟨469200,29407001214054434,236632710283945277⟩,⟨428400,2364409044460070,263675302453539641⟩]
theorem gate : doorsSemantic d0 3376 3400 51125 10128 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨440902553446023062017,342356147706301633,1001138,[]⟩
theorem fit : fitAllPlus d0 g0loss 3376 3400 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3400 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17248],[40297,39179],[54307,53700,45492],[62793,62340,56615,44256],[65850,65439,60312,49936,33438],[69006,68632,64022,55122,43124,34882],[70186,69824,65386,56938,45989,39033,25591]],[(0,428400),(428400,40800),(469200,6949),(476149,40800),(516949,6949),(523898,6502),(530400,34298),(564698,6949),(571647,6502),(578149,13451),(591600,20847),(612447,6949),(619396,6502),(625898,16702),(642600,17596),(660196,6949),(667145,6502),(673647,16702),(690349,24545),(714894,47749),(762643,47749),(810392,47749),(858141,47749),(905890,190996),(1096886,2130917382)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3376 3400 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3376 3400 51125 10128 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3376to3400

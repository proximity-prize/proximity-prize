import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2751to2775
theorem fp : FracPrice 2751 50500 8253 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1000000,591492,591492⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 1000000 122628285632459194272 := approveClipFast 4000 1204 602 1000000 100 760 3310 122628285632459194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5375,4873436,4910742⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2751 2775 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 729 1000000 131016105420026124312 := approveClipFast 4000 1312 729 1000000 30 940 3175 131016105420026124312 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 729 5375 510874634972208312 := approveClipFast 4000 1312 729 5375 30 940 3175 510874634972208312 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5375 486214238809654272 := approveClipFast 4000 1204 602 5375 100 760 3310 486214238809654272 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,1000000,5375,7,716,352,632,729,602,1204,6⟩,708,709,634,12,12,1,14325,177855,3133411,512080,4751100,776452,126892,⟨2756,6,667,56,52,71,11,117,29,3005800510015,420,131⟩,⟨16862,6,667,79,316,195,17,286,70,35,757,226⟩,6018,1878,1285,113⟩
theorem ts1 : SoundFracSemi r1 2775 50500 8253 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2751 2775 50500 8253 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2751 2775 g0 g1 g0loss 131016105420026124312 510874634972208312 122628285632459194272 486214238809654272 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2751 2775 50500 8253 699300) 37 115021124609024906 := ⟨r1,84,364,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2775 124001006707585065 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2751 2775 50500 8253 699300) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2775 124001006707585065 2817413047079639 [⟨37,100000000,115021124609024906⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2751 2775 50500 8253 699300) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 699300) 37 115021124609024906 := ⟨r1,84,364,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 124001006707585065 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 699300) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 124001006707585065 5637355189271424 [⟨37,100000000,115021124609024906⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 699300) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2751 2775 50500 8253 699300) 37 115021124609024906 := ⟨r1,84,364,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2775 124001006707585065 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2751 2775 50500 8253 699300) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2775 124001006707585065 8457297331463210 [⟨37,100000000,115021124609024906⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2751 2775 50500 8253 699300) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2751 2775 50500 8253 699300 124001006707585065 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4891,4665817,4701312⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2751 2775 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 705 1000000 133153713838506297888 := approveClipFast 4000 1312 705 1000000 75 940 3199 133153713838506297888 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 705 4891 456746507230996512 := approveClipFast 4000 1312 705 4891 75 940 3199 456746507230996512 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4891 426778006506498432 := approveClipFast 4000 1204 602 4891 100 760 3310 426778006506498432 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,1000000,4891,7,703,351,631,705,602,1204,6⟩,698,703,633,11,10,0,14302,177574,2654822,433866,2654822,467052,76328,⟨3253,6,667,60,58,82,11,135,29,4006400550015,462,141⟩,⟨19901,6,667,88,321,208,18,311,78,39,836,252⟩,4436,1354,1332,140⟩
theorem ts3 : SoundFracSemi r3 2775 50500 8253 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2751 2775 50500 8253 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2751 2775 g0 g1 g0loss 133153713838506297888 456746507230996512 122628285632459194272 426778006506498432 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2751 2775 50500 8253 599400) 34 145471806821351260 := ⟨r3,72,352,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2775 156878502455039825 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2751 2775 50500 8253 599400) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2775 156878502455039825 3605763002200675 [⟨34,100000000,145471806821351260⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2751 2775 50500 8253 599400) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 599400) 34 145471806821351260 := ⟨r3,72,352,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 156878502455039825 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 599400) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 156878502455039825 7214762774243769 [⟨34,100000000,145471806821351260⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 599400) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2751 2775 50500 8253 599400) 34 145471806821351260 := ⟨r3,72,352,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2775 156878502455039825 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2751 2775 50500 8253 599400) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2775 156878502455039825 10823762546286863 [⟨34,100000000,145471806821351260⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2751 2775 50500 8253 599400) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2751 2775 50500 8253 599400 156878502455039825 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4550,4493024,4527011⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2751 2775 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 699 1000000 133723502594165994120 := approveClipFast 4000 1312 699 1000000 75 940 3205 133723502594165994120 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 699 4550 413557045112472120 := approveClipFast 4000 1312 699 4550 75 940 3205 413557045112472120 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4550 384902479202002272 := approveClipFast 4000 1204 602 4550 100 760 3310 384902479202002272 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,1000000,4550,7,693,344,631,699,602,1204,6⟩,688,693,633,9,8,0,14657,181997,2207386,360743,2207386,393147,64250,⟨3912,6,667,71,58,85,12,140,33,4006400650017,527,163⟩,⟨23935,6,667,101,318,248,18,356,77,38,959,277⟩,5210,1612,1409,148⟩
theorem ts4 : SoundFracSemi r4 2775 50500 8253 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2751 2775 50500 8253 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2751 2775 g0 g1 g0loss 133723502594165994120 413557045112472120 122628285632459194272 384902479202002272 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2751 2775 50500 8253 516150) 31 184678470546682152 := ⟨r4,62,349,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2775 199499479065527595 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2751 2775 50500 8253 516150) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2775 199499479065527595 4717928732890440 [⟨31,100000000,184678470546682152⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2751 2775 50500 8253 516150) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 516150) 31 184678470546682152 := ⟨r4,62,349,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 199499479065527595 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 516150) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 199499479065527595 9440092588674975 [⟨31,100000000,184678470546682152⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 516150) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2751 2775 50500 8253 516150) 31 184678470546682152 := ⟨r4,62,349,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2775 199499479065527595 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2751 2775 50500 8253 516150) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2775 199499479065527595 14162256444459510 [⟨31,100000000,184678470546682152⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2751 2775 50500 8253 516150) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2751 2775 50500 8253 516150 199499479065527595 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4281,4337296,4369925⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2751 2775 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 687 1000000 134842029373926777096 := approveClipFast 4000 1312 687 1000000 75 940 3217 134842029373926777096 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 687 4281 381724233932779128 := approveClipFast 4000 1312 687 4281 75 940 3217 381724233932779128 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4281 351868705463264832 := approveClipFast 4000 1204 602 4281 100 760 3310 351868705463264832 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,1000000,4281,7,683,340,630,687,602,1204,6⟩,679,683,632,8,7,0,14786,183602,1847721,301965,1661774,271576,44382,⟨4673,6,667,79,62,101,12,163,33,4006900720016,592,181⟩,⟨28594,6,667,112,338,246,20,376,88,43,1045,310⟩,5409,1654,1494,173⟩
theorem ts5 : SoundFracSemi r5 2775 50500 8253 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2751 2775 50500 8253 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2751 2775 g0 g1 g0loss 134842029373926777096 381724233932779128 122628285632459194272 351868705463264832 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2751 2775 50500 8253 441225) 29 236163796451727745 := ⟨r5,53,343,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2775 254072371975234569 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2751 2775 50500 8253 441225) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2775 254072371975234569 5725818100716812 [⟨29,100000000,236163796451727745⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2751 2775 50500 8253 441225) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 441225) 29 236163796451727745 := ⟨r5,53,343,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 254072371975234569 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 441225) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 254072371975234569 11456776072063021 [⟨29,100000000,236163796451727745⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 441225) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2751 2775 50500 8253 441225) 29 236163796451727745 := ⟨r5,53,343,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2775 254072371975234569 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2751 2775 50500 8253 441225) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2775 254072371975234569 17187734043409231 [⟨29,100000000,236163796451727745⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2751 2775 50500 8253 441225) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2751 2775 50500 8253 441225 254072371975234569 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4225,4302384,4334708⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2751 2775 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 683 1000000 135208649890555843608 := approveClipFast 4000 1312 683 1000000 75 940 3221 135208649890555843608 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 683 4225 375518792983223808 := approveClipFast 4000 1312 683 4225 75 940 3221 375518792983223808 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4225 344991786023230272 := approveClipFast 4000 1204 602 4225 100 760 3310 344991786023230272 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,1000000,4225,7,681,340,630,683,602,1204,6⟩,677,681,632,8,7,0,14786,183602,1756840,287112,1585227,259066,42338,⟨4915,6,667,79,66,106,12,167,34,4007100740016,608,181⟩,⟨30073,6,667,113,359,238,21,387,89,43,1062,313⟩,5596,1666,1522,176⟩
theorem ts6 : SoundFracSemi r6 2775 50500 8253 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2751 2775 50500 8253 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2751 2775 g0 g1 g0loss 135208649890555843608 375518792983223808 122628285632459194272 344991786023230272 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2751 2775 50500 8253 424575) 29 247830320903829532 := ⟨r6,51,341,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2775 265738896427336356 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2751 2775 50500 8253 424575) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2775 265738896427336356 5725818100716812 [⟨29,100000000,247830320903829532⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2751 2775 50500 8253 424575) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 424575) 29 247830320903829532 := ⟨r6,51,341,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 265738896427336356 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 424575) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2775 265738896427336356 11456776072063021 [⟨29,100000000,247830320903829532⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2751 2775 50500 8253 424575) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2751 2775 50500 8253 424575) 29 247830320903829532 := ⟨r6,51,341,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2775 265738896427336356 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2751 2775 50500 8253 424575) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2775 265738896427336356 17187734043409231 [⟨29,100000000,247830320903829532⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2751 2775 50500 8253 424575) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2751 2775 50500 8253 424575 265738896427336356 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨699300,141763859382798646,124001006707585065⟩,⟨599400,108886363635343886,156878502455039825⟩,⟨516150,66265387024856116,199499479065527595⟩,⟨441225,11692494115149142,254072371975234569⟩,⟨424575,25969663047355,265738896427336356⟩]
theorem gate : doorsSemantic d0 2751 2775 50500 8253 stops := ⟨f1,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨464068819118301855745,353753540307712513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2751 2775 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2775 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[3587],[29064,29042],[52015,52008,48739],[61424,61420,59133,44865],[67095,67091,65190,54337,41125]],[(0,424575),(424575,16650),(441225,31099),(472324,16650),(488974,27176),(516150,3923),(520073,16650),(536723,31099),(567822,16650),(584472,31099),(615571,16650),(632221,31099),(663320,16650),(679970,31099),(711069,16650),(727719,31099),(758818,16650),(775468,47749),(823217,47749),(870966,222095),(1093061,2130976756)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2751 2775 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2751 2775 50500 8253 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2751to2775

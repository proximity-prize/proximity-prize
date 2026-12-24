import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1376to1400
theorem fp : FracPrice 1376 49125 4128 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,420000,590348,590348⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6500,2917725,2958199⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1376 1400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 843 420000 50362363309305600792 := approveClipFast 4000 1312 843 420000 0 1070 3061 50362363309305600792 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 843 6500 594207957814740792 := approveClipFast 4000 1312 843 6500 0 1070 3061 594207957814740792 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 420000 55635157359472014288 := approveClipFast 4000 1276 638 420000 100 760 3269 55635157359472014288 (by decide +kernel)
theorem e3 : Band.Earn 4000 1276 638 6500 674485883653374288 := approveClipFast 4000 1276 638 6500 100 760 3269 674485883653374288 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,420000,6500,12,807,386,648,843,638,1276,5⟩,797,807,652,13,12,0,6122,170669,4101094,344617,4101094,352559,29625,⟨2106,6,667,51,43,77,10,116,28,14,419,128⟩,⟨25055,6,667,92,463,269,20,414,86,43,963,268⟩,4000,1312,1723,167⟩
theorem ts0 : SoundFracSemi r0 1400 49125 4128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1376 1400 49125 4128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1376 1400 g0 g1 g0loss 50362363309305600792 594207957814740792 55635157359472014288 674485883653374288 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1376 1400 49125 4128 667800) 24 120338189357610601 := ⟨r0,159,421,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1400 150359122189776624 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1376 1400 49125 4128 667800) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1400 150359122189776624 9691982287680110 [⟨24,100000000,120338189357610601⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1376 1400 49125 4128 667800) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 667800) 24 120338189357610601 := ⟨r0,159,421,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1400 150359122189776624 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 667800) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1400 150359122189776624 19392664735621137 [⟨24,100000000,120338189357610601⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 667800) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1376 1400 49125 4128 667800) 24 120338189357610601 := ⟨r0,159,421,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1400 150359122189776624 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1376 1400 49125 4128 667800) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1400 150359122189776624 29093347183562163 [⟨24,100000000,120338189357610601⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1376 1400 49125 4128 667800) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1376 1400 49125 4128 667800 150359122189776624 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5250,2711100,2747971⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1376 1400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 813 420000 51648803900266956480 := approveClipFast 4000 1312 813 420000 0 1070 3091 51648803900266956480 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 813 5250 457629253269396480 := approveClipFast 4000 1312 813 5250 0 1070 3091 457629253269396480 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5250 508341169397574288 := approveClipFast 4000 1276 638 5250 100 760 3269 508341169397574288 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,420000,5250,12,782,388,647,813,638,1276,5⟩,772,782,651,11,10,0,6044,168463,3113685,261644,3113685,271467,22811,⟨2774,6,667,59,49,71,11,119,29,3005800520015,431,137⟩,⟨33001,6,667,106,523,260,21,424,88,44,1057,298⟩,4083,1312,1778,172⟩
theorem ts1 : SoundFracSemi r1 1400 49125 4128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1376 1400 49125 4128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1376 1400 g0 g1 g0loss 51648803900266956480 457629253269396480 55635157359472014288 508341169397574288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1376 1400 49125 4128 567000) 22 128324113428195672 := ⟨r1,135,394,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1400 166736166379573756 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1376 1400 49125 4128 567000) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1400 166736166379573756 12446554059751929 [⟨22,100000000,128324113428195672⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1376 1400 49125 4128 567000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 567000) 22 128324113428195672 := ⟨r1,135,394,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1400 166736166379573756 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 567000) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1400 166736166379573756 24904280964418530 [⟨22,100000000,128324113428195672⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 567000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1376 1400 49125 4128 567000) 22 128324113428195672 := ⟨r1,135,394,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1400 166736166379573756 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1376 1400 49125 4128 567000) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1400 166736166379573756 37362007869085131 [⟨22,100000000,128324113428195672⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1376 1400 49125 4128 567000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1376 1400 49125 4128 567000 166736166379573756 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,5050,2668549,2704678⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1376 1400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 807 420000 51897453080167120176 := approveClipFast 4000 1312 807 420000 0 1070 3097 51897453080167120176 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 807 5050 435518325018839376 := approveClipFast 4000 1312 807 5050 0 1070 3097 435518325018839376 (by decide +kernel)
theorem e12 : Band.Earn 4000 1276 638 5050 481758015116646288 := approveClipFast 4000 1276 638 5050 100 760 3269 481758015116646288 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,420000,5050,12,777,381,665,807,638,1276,5⟩,767,777,668,9,8,0,5414,189791,2542432,213641,2542432,225115,18916,⟨3397,6,667,71,50,86,11,129,31,3005700630016,504,161⟩,⟨40415,6,667,119,543,291,22,470,98,47,1181,334⟩,4927,1574,1930,186⟩
theorem ts3 : SoundFracSemi r3 1400 49125 4128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1376 1400 49125 4128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1376 1400 g0 g1 g0loss 51897453080167120176 435518325018839376 55635157359472014288 481758015116646288 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1376 1400 49125 4128 470400) 21 173087877694777225 := ⟨r3,112,396,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1400 216902740558938295 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1376 1400 49125 4128 470400) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1400 216902740558938295 14222128403925781 [⟨21,100000000,173087877694777225⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1376 1400 49125 4128 470400) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 470400) 21 173087877694777225 := ⟨r3,112,396,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1400 216902740558938295 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 470400) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1400 216902740558938295 28457023524988754 [⟨21,100000000,173087877694777225⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 470400) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1376 1400 49125 4128 470400) 21 173087877694777225 := ⟨r3,112,396,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1400 216902740558938295 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1376 1400 49125 4128 470400) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1400 216902740558938295 42691918646051727 [⟨21,100000000,173087877694777225⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1376 1400 49125 4128 470400) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1376 1400 49125 4128 470400 216902740558938295 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed6 : Seed := ⟨g0,5250,2711100,2747971⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1376 1400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,420000,5250,12,782,376,683,813,638,1276,5⟩,772,782,686,8,7,0,6006,210650,2293927,192759,2293927,205554,17272,⟨3764,6,667,78,50,82,12,135,33,3005800690016,546,175⟩,⟨44794,6,667,128,530,298,23,495,103,49,1260,357⟩,5437,1744,2072,198⟩
theorem ts6 : SoundFracSemi r6 1400 49125 4128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1376 1400 49125 4128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1376 1400 g0 g1 g0loss 51648803900266956480 457629253269396480 55635157359472014288 508341169397574288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1376 1400 49125 4128 415800) 21 215452850959253405 := ⟨r6,99,406,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1400 259267713823414475 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1376 1400 49125 4128 415800) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1400 259267713823414475 14222128403925781 [⟨21,100000000,215452850959253405⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1376 1400 49125 4128 415800) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 415800) 21 215452850959253405 := ⟨r6,99,406,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1400 259267713823414475 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 415800) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1400 259267713823414475 28457023524988754 [⟨21,100000000,215452850959253405⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1376 1400 49125 4128 415800) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1376 1400 49125 4128 415800) 21 215452850959253405 := ⟨r6,99,406,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1400 259267713823414475 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1376 1400 49125 4128 415800) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1400 259267713823414475 42691918646051727 [⟨21,100000000,215452850959253405⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1376 1400 49125 4128 415800) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1376 1400 49125 4128 415800 259267713823414475 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨667800,115405743900607087,150359122189776624⟩,⟨567000,99028699710809955,166736166379573756⟩,⟨470400,48862125531445416,216902740558938295⟩,⟨415800,6497152266969236,259267713823414475⟩]
theorem gate : doorsSemantic d0 1376 1400 49125 4128 stops := ⟨f0,f1,f3,f6,trivial⟩
def ticket : Ticket := ⟨454583549690509983745,346523914219456513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1376 1400 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1400 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24016],[47293,45085],[59917,58571,47713],[63066,61855,52449,32775]],[(0,415800),(415800,47749),(463549,6851),(470400,40898),(511298,6851),(518149,40898),(559047,47749),(606796,47749),(654545,61004),(715549,47749),(763298,34494),(797792,95498),(893290,238745),(1132035,2130905382)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1376 1400 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1376 1400 49125 4128 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1376to1400

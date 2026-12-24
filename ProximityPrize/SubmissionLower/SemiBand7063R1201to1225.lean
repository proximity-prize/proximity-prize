import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1201to1225
theorem fp : FracPrice 1201 48950 3603 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,320000,589333,589333⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,7000,2676704,2718260⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1201 1225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 875 320000 37221037282547024832 := approveClipFast 4000 1312 875 320000 0 1070 3029 37221037282547024832 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 875 7000 632797775219912832 := approveClipFast 4000 1312 875 7000 0 1070 3029 632797775219912832 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 320000 42343580219008014288 := approveClipFast 4000 1276 638 320000 100 760 3269 42343580219008014288 (by decide +kernel)
theorem e3 : Band.Earn 4000 1276 638 7000 740943769355694288 := approveClipFast 4000 1276 638 7000 100 760 3269 740943769355694288 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,320000,7000,14,835,405,654,875,638,1276,5⟩,823,835,658,13,12,0,4509,163733,4280097,315039,4280097,336964,24802,⟨2018,6,667,51,41,53,11,95,29,15,398,129⟩,⟨27407,7,656,89,527,284,18,397,78,39,1017,254⟩,4000,1312,1871,165⟩
theorem ts0 : SoundFracSemi r0 1225 48950 3603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1201 1225 48950 3603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1201 1225 g0 g1 g0loss 37221037282547024832 632797775219912832 42343580219008014288 740943769355694288 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1201 1225 48950 3603 665175) 23 124200378540423692 := ⟨r0,181,430,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1225 157981129775624201 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1201 1225 48950 3603 665175) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1225 157981129775624201 10925737788697633 [⟨23,100000000,124200378540423692⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1201 1225 48950 3603 665175) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 665175) 23 124200378540423692 := ⟨r0,181,430,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1225 157981129775624201 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 665175) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1225 157981129775624201 21861283237676615 [⟨23,100000000,124200378540423692⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 665175) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1201 1225 48950 3603 665175) 23 124200378540423692 := ⟨r0,181,430,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1225 157981129775624201 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1201 1225 48950 3603 665175) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1225 157981129775624201 32796828686655597 [⟨23,100000000,124200378540423692⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1201 1225 48950 3603 665175) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1201 1225 48950 3603 665175 157981129775624201 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
theorem e4 : Band.Earn 4000 1312 837 320000 38526846612663080448 := approveClipFast 4000 1312 837 320000 0 1070 3067 38526846612663080448 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 837 5250 446587600658096448 := approveClipFast 4000 1312 837 5250 0 1070 3067 446587600658096448 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5250 508341169397574288 := approveClipFast 4000 1276 638 5250 100 760 3269 508341169397574288 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5250,2442251,2479122⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1201 1225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,320000,5250,14,802,396,662,837,638,1276,5⟩,790,802,666,10,9,0,4871,177003,2934884,216024,2934884,236495,17407,⟨2942,6,667,64,48,75,11,119,30,3005500570015,458,147⟩,⟨39969,6,667,116,598,288,22,471,96,47,1164,326⟩,4390,1410,1957,172⟩
theorem ts2 : SoundFracSemi r2 1225 48950 3603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1201 1225 48950 3603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1201 1225 g0 g1 g0loss 38526846612663080448 446587600658096448 42343580219008014288 508341169397574288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1201 1225 48950 3603 514500) 20 143289113723359381 := ⟨r2,140,406,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1225 193449015413515852 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1201 1225 48950 3603 514500) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1225 193449015413515852 16308973025694426 [⟨20,100000000,143289113723359381⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1201 1225 48950 3603 514500) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 514500) 20 143289113723359381 := ⟨r2,140,406,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1225 193449015413515852 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 514500) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1225 193449015413515852 32632586057406493 [⟨20,100000000,143289113723359381⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 514500) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1201 1225 48950 3603 514500) 20 143289113723359381 := ⟨r2,140,406,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1225 193449015413515852 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1201 1225 48950 3603 514500) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1225 193449015413515852 48956199089118559 [⟨20,100000000,143289113723359381⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1201 1225 48950 3603 514500) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1201 1225 48950 3603 514500 193449015413515852 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,5050,2405112,2441241⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1201 1225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 831 320000 38724962418968668272 := approveClipFast 4000 1312 831 320000 0 1070 3073 38724962418968668272 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 831 5050 425067086311151472 := approveClipFast 4000 1312 831 5050 0 1070 3073 425067086311151472 (by decide +kernel)
theorem e12 : Band.Earn 4000 1276 638 5050 481758015116646288 := approveClipFast 4000 1276 638 5050 100 760 3269 481758015116646288 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,320000,5050,14,797,388,679,831,638,1276,5⟩,785,797,682,8,7,0,4345,198540,2433855,179145,2433855,199579,14690,⟨3548,6,667,78,47,78,12,133,32,3005300700016,550,173⟩,⟨48198,6,667,131,576,349,22,562,96,48,1345,356⟩,5472,1722,2108,184⟩
theorem ts4 : SoundFracSemi r4 1225 48950 3603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1201 1225 48950 3603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1201 1225 g0 g1 g0loss 38724962418968668272 425067086311151472 42343580219008014288 481758015116646288 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1201 1225 48950 3603 433650) 19 194530710928013597 := ⟨r4,118,409,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1225 252501340045292542 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1201 1225 48950 3603 433650) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1225 252501340045292542 18879674898869510 [⟨19,100000000,194530710928013597⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1201 1225 48950 3603 433650) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 433650) 19 194530710928013597 := ⟨r4,118,409,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1225 252501340045292542 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 433650) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1225 252501340045292542 37776297434705191 [⟨19,100000000,194530710928013597⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 433650) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1201 1225 48950 3603 433650) 19 194530710928013597 := ⟨r4,118,409,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1225 252501340045292542 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1201 1225 48950 3603 433650) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1225 252501340045292542 56672919970540872 [⟨19,100000000,194530710928013597⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1201 1225 48950 3603 433650) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1201 1225 48950 3603 433650 252501340045292542 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,5250,2442251,2479122⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1201 1225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,320000,5250,14,802,396,690,837,638,1276,5⟩,790,802,693,8,7,0,4460,203824,2293386,168806,2293386,189230,13928,⟨3765,6,667,78,50,82,12,133,34,3005800690017,544,175⟩,⟨51150,6,667,134,610,314,24,533,108,51,1334,374⟩,5411,1742,2214,193⟩
theorem ts6 : SoundFracSemi r6 1225 48950 3603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1201 1225 48950 3603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1201 1225 g0 g1 g0loss 38526846612663080448 446587600658096448 42343580219008014288 508341169397574288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1201 1225 48950 3603 411600) 20 214935429218329579 := ⟨r6,112,406,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1225 265095330908486050 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1201 1225 48950 3603 411600) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1225 265095330908486050 16308973025694426 [⟨20,100000000,214935429218329579⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1201 1225 48950 3603 411600) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 411600) 20 214935429218329579 := ⟨r6,112,406,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1225 265095330908486050 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 411600) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1225 265095330908486050 32632586057406493 [⟨20,100000000,214935429218329579⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1201 1225 48950 3603 411600) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1201 1225 48950 3603 411600) 20 214935429218329579 := ⟨r6,112,406,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1225 265095330908486050 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1201 1225 48950 3603 411600) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1225 265095330908486050 48956199089118559 [⟨20,100000000,214935429218329579⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1201 1225 48950 3603 411600) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1201 1225 48950 3603 411600 265095330908486050 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨665175,107783736314759510,157981129775624201⟩,⟨514500,72315850676867859,193449015413515852⟩,⟨433650,13263526045091169,252501340045292542⟩,⟨411600,669535181897661,265095330908486050⟩]
theorem gate : doorsSemantic d0 1201 1225 48950 3603 stops := ⟨f0,f2,f4,f6,trivial⟩
def ticket : Ticket := ⟨453383359711817170945,345609135272282113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1201 1225 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1225 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[11139],[30560,30033],[53979,53811,50437],[61695,61566,59042,42515]],[(0,411600),(411600,22050),(433650,25699),(459349,47749),(507098,7402),(514500,40347),(554847,7402),(562249,40347),(602596,22050),(624646,25699),(650345,22050),(672395,25699),(698094,22050),(720144,25699),(745843,47749),(793592,47749),(841341,47749),(889090,47749),(936839,47749),(984588,143247),(1127835,2130952580)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1201 1225 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1201 1225 48950 3603 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1201to1225

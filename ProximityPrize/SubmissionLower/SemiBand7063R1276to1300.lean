import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1276to1300
theorem fp : FracPrice 1276 49025 3828 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,420000,590836,590836⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6500,2749081,2789555⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1276 1300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 855 420000 49827582568044681840 := approveClipFast 4000 1312 855 420000 0 1070 3049 49827582568044681840 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 855 6500 586878431714817840 := approveClipFast 4000 1312 855 6500 0 1070 3049 586878431714817840 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 420000 55635157359472014288 := approveClipFast 4000 1276 638 420000 100 760 3269 55635157359472014288 (by decide +kernel)
theorem e3 : Band.Earn 4000 1276 638 6500 674485883653374288 := approveClipFast 4000 1276 638 6500 100 760 3269 674485883653374288 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,420000,6500,13,818,395,647,855,638,1276,5⟩,807,818,652,12,12,0,6130,163927,4154516,324395,4154516,338067,26397,⟨2079,6,667,54,40,80,9,117,25,3004300510012,420,125⟩,⟨26617,7,656,88,509,278,19,398,84,42,1011,258⟩,4000,1312,1776,177⟩
theorem ts0 : SoundFracSemi r0 1300 49025 3828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1276 1300 49025 3828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1276 1300 g0 g1 g0loss 49827582568044681840 586878431714817840 55635157359472014288 674485883653374288 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1276 1300 49025 3828 666900) 23 119015024581821239 := ⟨r0,171,423,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1300 152833574818559389 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1276 1300 49025 3828 666900) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1300 152833574818559389 10938128446089741 [⟨23,100000000,119015024581821239⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1276 1300 49025 3828 666900) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 666900) 23 119015024581821239 := ⟨r0,171,423,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1300 152833574818559389 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 666900) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1300 152833574818559389 21886075675129223 [⟨23,100000000,119015024581821239⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 666900) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1276 1300 49025 3828 666900) 23 119015024581821239 := ⟨r0,171,423,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1300 152833574818559389 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1276 1300 49025 3828 666900) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1300 152833574818559389 32834022904168705 [⟨23,100000000,119015024581821239⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1276 1300 49025 3828 666900) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1276 1300 49025 3828 666900 152833574818559389 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed2 : Seed := ⟨g0,5250,2557472,2594343⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1276 1300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 825 420000 51142875143516395848 := approveClipFast 4000 1312 825 420000 0 1070 3079 51142875143516395848 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 825 5250 452162239432891848 := approveClipFast 4000 1312 825 5250 0 1070 3079 452162239432891848 (by decide +kernel)
theorem e9 : Band.Earn 4000 1276 638 5250 508341169397574288 := approveClipFast 4000 1276 638 5250 100 760 3269 508341169397574288 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,420000,5250,13,793,394,660,825,638,1276,5⟩,782,793,664,10,9,0,5465,176469,2891214,225753,2891214,240456,18775,⟨2987,6,667,65,48,66,12,116,32,3005600570016,455,149⟩,⟨38247,6,667,114,568,276,22,474,91,46,1155,317⟩,4364,1430,1914,190⟩
theorem ts2 : SoundFracSemi r2 1300 49025 3828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1276 1300 49025 3828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1276 1300 g0 g1 g0loss 51142875143516395848 452162239432891848 55635157359472014288 508341169397574288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1276 1300 49025 3828 518700) 21 146400183278841074 := ⟨r2,133,399,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1300 190149658999567298 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1276 1300 49025 3828 518700) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1300 190149658999567298 14200665630986530 [⟨21,100000000,146400183278841074⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1276 1300 49025 3828 518700) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 518700) 21 146400183278841074 := ⟨r2,133,399,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1300 190149658999567298 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 518700) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1300 190149658999567298 28414078712714724 [⟨21,100000000,146400183278841074⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 518700) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1276 1300 49025 3828 518700) 21 146400183278841074 := ⟨r2,133,399,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1300 190149658999567298 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1276 1300 49025 3828 518700) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1300 190149658999567298 42627491794442917 [⟨21,100000000,146400183278841074⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1276 1300 49025 3828 518700) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1276 1300 49025 3828 518700 190149658999567298 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,5250,2557472,2594343⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1276 1300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,420000,5250,13,793,394,673,825,638,1276,5⟩,782,793,677,9,8,0,5840,188701,2583222,201704,2583222,216959,16940,⟨3343,6,667,71,49,74,12,121,33,3005600630016,496,161⟩,⟨42807,6,667,122,568,308,22,501,96,47,1230,338⟩,4838,1572,2025,200⟩
theorem ts3 : SoundFracSemi r3 1300 49025 3828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1276 1300 49025 3828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1276 1300 g0 g1 g0loss 51142875143516395848 452162239432891848 55635157359472014288 508341169397574288 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1276 1300 49025 3828 468000) 21 176210066186647104 := ⟨r3,120,399,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1300 219959541907373328 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1276 1300 49025 3828 468000) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1300 219959541907373328 14200665630986530 [⟨21,100000000,176210066186647104⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1276 1300 49025 3828 468000) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 468000) 21 176210066186647104 := ⟨r3,120,399,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1300 219959541907373328 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 468000) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1300 219959541907373328 28414078712714724 [⟨21,100000000,176210066186647104⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 468000) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1276 1300 49025 3828 468000) 21 176210066186647104 := ⟨r3,120,399,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1300 219959541907373328 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1276 1300 49025 3828 468000) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1300 219959541907373328 42627491794442917 [⟨21,100000000,176210066186647104⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1276 1300 49025 3828 468000) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1276 1300 49025 3828 468000 219959541907373328 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed6 : Seed := ⟨g0,4850,2475302,2510627⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1276 1300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 813 420000 51648803900266956480 := approveClipFast 4000 1312 813 420000 0 1070 3091 51648803900266956480 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 813 4850 408258620698452480 := approveClipFast 4000 1312 813 4850 0 1070 3091 408258620698452480 (by decide +kernel)
theorem e18 : Band.Earn 4000 1276 638 4850 455174860835718288 := approveClipFast 4000 1276 638 4850 100 760 3269 455174860835718288 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,420000,4850,13,783,380,676,813,638,1276,5⟩,772,783,680,8,7,0,6219,201048,2269289,177192,2269289,192937,15065,⟨3805,6,667,78,51,74,13,130,35,3005800690017,544,175⟩,⟨48729,6,667,132,574,323,23,534,102,49,1323,364⟩,5413,1742,2077,204⟩
theorem ts6 : SoundFracSemi r6 1300 49025 3828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1276 1300 49025 3828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1276 1300 g0 g1 g0loss 51648803900266956480 408258620698452480 55635157359472014288 455174860835718288 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1276 1300 49025 3828 417300) 19 201003577393939063 := ⟨r6,107,403,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1300 259039349008075986 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1276 1300 49025 3828 417300) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1300 259039349008075986 18901085954843072 [⟨19,100000000,201003577393939063⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1276 1300 49025 3828 417300) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 417300) 19 201003577393939063 := ⟨r6,107,403,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1300 259039349008075986 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 417300) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1300 259039349008075986 37819138766623297 [⟨19,100000000,201003577393939063⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1276 1300 49025 3828 417300) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1276 1300 49025 3828 417300) 19 201003577393939063 := ⟨r6,107,403,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1300 259039349008075986 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1276 1300 49025 3828 417300) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1300 259039349008075986 56737191578403522 [⟨19,100000000,201003577393939063⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1276 1300 49025 3828 417300) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1276 1300 49025 3828 417300 259039349008075986 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨666900,112931291271824322,152833574818559389⟩,⟨518700,75615207090816413,190149658999567298⟩,⟨468000,45805324183010383,219959541907373328⟩,⟨417300,6725517082307725,259039349008075986⟩]
theorem gate : doorsSemantic d0 1276 1300 49025 3828 stops := ⟨f0,f2,f3,f6,trivial⟩
def ticket : Ticket := ⟨453897532574658822145,346001035320179713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1276 1300 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1300 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24310],[46304,43904],[54770,53088,40093],[62642,61368,52629,43229]],[(0,417300),(417300,47749),(465049,2951),(468000,44798),(512798,47749),(560547,47749),(608296,47749),(656045,10855),(666900,36894),(703794,10855),(714649,36894),(751543,58604),(810147,47749),(857896,47749),(905645,227890),(1133535,2130951080)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1276 1300 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1276 1300 49025 3828 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1276to1300

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1526to1550
theorem fp : FracPrice 1526 49275 4578 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,520000,591071,591071⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 520000 66314760857186035536 := approveClipFast 4000 1240 620 520000 100 760 3289 66314760857186035536 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5700,3035611,3073961⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1526 1550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 809 520000 64197158606856112752 := approveClipFast 4000 1312 809 520000 0 1070 3095 64197158606856112752 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 809 5700 515147800174557552 := approveClipFast 4000 1312 809 5700 0 1070 3095 515147800174557552 (by decide +kernel)
theorem e6 : Band.Earn 4000 1240 620 5700 547273619831947536 := approveClipFast 4000 1240 620 5700 100 760 3289 547273619831947536 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,520000,5700,11,779,385,645,809,620,1240,5⟩,770,779,649,12,11,0,7394,168589,3444260,319996,3444260,329957,30655,⟨2507,6,667,55,48,65,11,110,29,3005100520015,419,131⟩,⟨26983,6,667,96,467,254,19,390,79,39,963,269⟩,4000,1312,1675,172⟩
theorem ts1 : SoundFracSemi r1 1550 49275 4578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1526 1550 49275 4578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1526 1550 g0 g1 g0loss 64197158606856112752 515147800174557552 66314760857186035536 547273619831947536 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1526 1550 49275 4578 623100) 25 125474436475716077 := ⟨r1,134,394,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1550 152273748824780731 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1526 1550 49275 4578 623100) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1550 152273748824780731 8635659435909351 [⟨25,100000000,125474436475716077⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1526 1550 49275 4578 623100) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1526 1550 49275 4578 623100) 25 125474436475716077 := ⟨r1,134,394,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1550 152273748824780731 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1526 1550 49275 4578 623100) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1550 152273748824780731 17279070807266067 [⟨25,100000000,125474436475716077⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1526 1550 49275 4578 623100) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1526 1550 49275 4578 623100) 25 125474436475716077 := ⟨r1,134,394,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1550 152273748824780731 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1526 1550 49275 4578 623100) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1550 152273748824780731 25922482178622783 [⟨25,100000000,125474436475716077⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1526 1550 49275 4578 623100) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1526 1550 49275 4578 623100 152273748824780731 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def g2 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1276 638 520000 68926734499936014288 := approveClipFast 4000 1276 638 520000 100 760 3269 68926734499936014288 (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,5050,2894352,2930481⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1526 1550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 789 520000 65202480992914338744 := approveClipFast 4000 1312 789 520000 0 940 3115 65202480992914338744 (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 789 5050 443632149329725944 := approveClipFast 4000 1312 789 5050 0 940 3115 443632149329725944 (by decide +kernel)
theorem e13 : Band.Earn 4000 1276 638 5050 481758015116646288 := approveClipFast 4000 1276 638 5050 100 760 3269 481758015116646288 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,520000,5050,11,764,370,661,789,638,1276,6⟩,755,764,664,9,8,0,6740,193284,2539988,235983,2539988,248770,23112,⟨3400,6,667,71,50,75,12,123,33,3005700630016,498,161⟩,⟨36589,6,667,115,487,287,21,446,93,46,1133,321⟩,4864,1574,1836,187⟩
theorem ts3 : SoundFracSemi r3 1550 49275 4578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1526 1550 49275 4578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1526 1550 g0 g2 g0loss 65202480992914338744 443632149329725944 68926734499936014288 481758015116646288 g0ok g2ok g0lossok fp e11 e12 e9 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1526 1550 49275 4578 478950) 22 172665579357729597 := ⟨r3,103,394,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1550 211163606429063956 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1526 1550 49275 4578 478950) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1550 211163606429063956 12474755506332107 [⟨22,100000000,172665579357729597⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1526 1550 49275 4578 478950) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1526 1550 49275 4578 478950) 22 172665579357729597 := ⟨r3,103,394,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1550 211163606429063956 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1526 1550 49275 4578 478950) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1550 211163606429063956 24960709173050743 [⟨22,100000000,172665579357729597⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1526 1550 49275 4578 478950) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1526 1550 49275 4578 478950) 22 172665579357729597 := ⟨r3,103,394,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1550 211163606429063956 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1526 1550 49275 4578 478950) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1550 211163606429063956 37446662839769379 [⟨22,100000000,172665579357729597⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1526 1550 49275 4578 478950) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1526 1550 49275 4578 478950 211163606429063956 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed6 : Seed := ⟨g0,5050,2894352,2930481⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1526 1550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,520000,5050,11,764,370,674,789,638,1276,6⟩,755,764,677,8,7,0,7176,205854,2188913,203365,2188913,217388,20196,⟨3945,6,667,78,53,76,13,131,36,3006100690017,542,177⟩,⟨42457,6,667,126,499,283,23,483,100,48,1236,350⟩,5402,1764,1978,200⟩
theorem ts6 : SoundFracSemi r6 1550 49275 4578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1526 1550 49275 4578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1526 1550 g0 g2 g0loss 65202480992914338744 443632149329725944 68926734499936014288 481758015116646288 g0ok g2ok g0lossok fp e11 e12 e9 e13 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1526 1550 49275 4578 418500) 22 218007128989477664 := ⟨r6,90,394,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1550 256505156060812023 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1526 1550 49275 4578 418500) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1550 256505156060812023 12474755506332107 [⟨22,100000000,218007128989477664⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1526 1550 49275 4578 418500) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1526 1550 49275 4578 418500) 22 218007128989477664 := ⟨r6,90,394,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1550 256505156060812023 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1526 1550 49275 4578 418500) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1550 256505156060812023 24960709173050743 [⟨22,100000000,218007128989477664⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1526 1550 49275 4578 418500) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1526 1550 49275 4578 418500) 22 218007128989477664 := ⟨r6,90,394,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1550 256505156060812023 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1526 1550 49275 4578 418500) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1550 256505156060812023 37446662839769379 [⟨22,100000000,218007128989477664⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1526 1550 49275 4578 418500) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1526 1550 49275 4578 418500 256505156060812023 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨623100,113491117265602980,152273748824780731⟩,⟨478950,54601259661319755,211163606429063956⟩,⟨418500,9259710029571688,256505156060812023⟩]
theorem gate : doorsSemantic d0 1526 1550 49275 4578 stops := ⟨f1,f3,f6,trivial⟩
def ticket : Ticket := ⟨455613546718705926145,347308972929971713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1526 1550 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1550 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[27038],[49049,46088],[62666,60906,50308]],[(0,418500),(418500,47749),(466249,47749),(513998,47749),(561747,47749),(609496,13604),(623100,34145),(657245,13604),(670849,34145),(704994,13604),(718598,34145),(752743,13604),(766347,34145),(800492,13604),(814096,34145),(848241,13604),(861845,34145),(895990,13604),(909594,34145),(943739,47749),(991488,143247),(1134735,2130911033)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1526 1550 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1526 1550 49275 4578 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1526to1550

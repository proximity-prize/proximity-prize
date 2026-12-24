import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3276to3300
theorem fp : FracPrice 3276 51025 9828 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1110000,588136,588136⟩
def g1 : Grid := ⟨3970,1162,2893,⟨1148274360,5206674344118,1740433104816,57344853477093360⟩,11556668919804⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5612,5777126,5815097⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3276 3300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3970 1308 701 1110000 144426418406128811160 := approveClipFast 3970 1308 701 1110000 35 887 3174 144426418406128811160 (by decide +kernel)
theorem e1 : Band.Earn 3970 1308 701 5612 541802959080400728 := approveClipFast 3970 1308 701 5612 35 887 3174 541802959080400728 (by decide +kernel)
theorem e2 : Band.Earn 3970 1162 581 1110000 127031001856575545304 := approveClipFast 3970 1162 581 1110000 88 887 3304 127031001856575545304 (by decide +kernel)
theorem e3 : Band.Earn 3970 1162 581 5612 481622625566256600 := approveClipFast 3970 1162 581 5612 88 887 3304 481622625566256600 (by decide +kernel)
def r0 : Suite := ⟨⟨3970,1308,1110000,5612,6,706,356,624,701,581,1162,6⟩,698,700,626,14,13,1,18810,168108,3407337,656292,6165760,1187596,228744,⟨2498,6,662,49,55,76,10,114,28,3006300440014,378,119⟩,⟨12967,6,662,70,268,187,15,281,61,31,698,199⟩,6362,2004,1153,89⟩
theorem ts0 : SoundFracSemi r0 3300 51025 9828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3276 3300 51025 9828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3276 3300 g0 g1 g0loss 144426418406128811160 541802959080400728 127031001856575545304 481622625566256600 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3276 3300 51025 9828 811800) 45 96565309499959972 := ⟨r0,82,350,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1759,722⟩) 3300 102912231463039921 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3276 3300 51025 9828 811800) := schedule (strip auxSeed0 empty ⟨1759,722⟩) 3300 102912231463039921 1578166581593777 [⟨45,100000000,96565309499959972⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3276 3300 51025 9828 811800) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 811800) 45 96565309499959972 := ⟨r0,82,350,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 102912231463039921 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 811800) := schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 102912231463039921 3156333162631030 [⟨45,100000000,96565309499959972⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 811800) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3276 3300 51025 9828 811800) 45 96565309499959972 := ⟨r0,82,350,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3300 102912231463039921 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3276 3300 51025 9828 811800) := schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3300 102912231463039921 4735927948718996 [⟨45,100000000,96565309499959972⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3276 3300 51025 9828 811800) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3276 3300 51025 9828 811800 102912231463039921 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched0_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched0_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5126,5553813,5590148⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3276 3300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 701 5126 478484702174978424 := approveClipFast 3970 1308 701 5126 35 887 3174 478484702174978424 (by decide +kernel)
theorem e5 : Band.Earn 3970 1162 581 5126 425932960062583512 := approveClipFast 3970 1162 581 5126 88 887 3304 425932960062583512 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1110000,5126,6,695,345,624,701,581,1162,6⟩,687,689,626,12,11,1,19577,174982,2855864,550072,5256555,1012472,195013,⟨2980,6,662,56,57,76,11,120,30,4006400510015,426,133⟩,⟨15471,6,662,78,279,222,15,299,64,32,764,218⟩,7439,2324,1204,93⟩
theorem ts1 : SoundFracSemi r1 3300 51025 9828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3276 3300 51025 9828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3276 3300 g0 g1 g0loss 144426418406128811160 478484702174978424 127031001856575545304 425932960062583512 g0ok g1ok g0lossok fp e0 e4 e2 e5 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3276 3300 51025 9828 702900) 41 116679655776134059 := ⟨r1,71,350,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3300 123545963881967455 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3276 3300 51025 9828 702900) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3300 123545963881967455 2073377907164614 [⟨41,100000000,116679655776134059⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3276 3300 51025 9828 702900) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 702900) 41 116679655776134059 := ⟨r1,71,350,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 123545963881967455 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 702900) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 123545963881967455 4146755813598072 [⟨41,100000000,116679655776134059⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 702900) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3276 3300 51025 9828 702900) 41 116679655776134059 := ⟨r1,71,350,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3300 123545963881967455 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3276 3300 51025 9828 702900) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3300 123545963881967455 6222010080127850 [⟨41,100000000,116679655776134059⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3276 3300 51025 9828 702900) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3276 3300 51025 9828 702900 123545963881967455 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4895,5432127,5467570⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3276 3300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 3970 1308 691 1110000 145359295995806101152 := approveClipFast 3970 1308 691 1110000 35 887 3184 145359295995806101152 (by decide +kernel)
theorem e7 : Band.Earn 3970 1308 691 4895 452122021074638232 := approveClipFast 3970 1308 691 4895 35 887 3184 452122021074638232 (by decide +kernel)
theorem e8 : Band.Earn 3970 1162 581 4895 399463180779973464 := approveClipFast 3970 1162 581 4895 88 887 3304 399463180779973464 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1110000,4895,6,689,344,624,691,581,1162,6⟩,685,689,626,12,11,0,19646,175607,2749247,529536,2749247,552938,106502,⟨3096,6,662,56,59,79,11,122,30,4006700510015,425,135⟩,⟨16071,6,662,79,289,206,16,302,65,33,773,221⟩,4036,1308,1199,124⟩
theorem ts2 : SoundFracSemi r2 3300 51025 9828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3276 3300 51025 9828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3276 3300 g0 g1 g0loss 145359295995806101152 452122021074638232 127031001856575545304 399463180779973464 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3276 3300 51025 9828 643500) 40 133129435335887515 := ⟨r2,65,345,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3300 140286989345232868 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3276 3300 51025 9828 643500) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3300 140286989345232868 2228818827150098 [⟨40,100000000,133129435335887515⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3276 3300 51025 9828 643500) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 643500) 40 133129435335887515 := ⟨r2,65,345,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 140286989345232868 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 643500) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 140286989345232868 4457637653514226 [⟨40,100000000,133129435335887515⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 643500) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3276 3300 51025 9828 643500) 40 133129435335887515 := ⟨r2,65,345,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3300 140286989345232868 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3276 3300 51025 9828 643500) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3300 140286989345232868 6688473510490448 [⟨40,100000000,133129435335887515⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3276 3300 51025 9828 643500) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3276 3300 51025 9828 643500 140286989345232868 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4683,5309887,5344435⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3276 3300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 3970 1308 687 1110000 145859111906308299504 := approveClipFast 3970 1308 687 1110000 88 887 3188 145859111906308299504 (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 687 4683 426220944991171272 := approveClipFast 3970 1308 687 4683 88 887 3188 426220944991171272 (by decide +kernel)
theorem e11 : Band.Earn 3970 1162 581 4683 375170569490305368 := approveClipFast 3970 1162 581 4683 88 887 3304 375170569490305368 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1110000,4683,6,682,339,623,687,581,1162,6⟩,678,682,625,10,10,0,19893,177822,2441402,470242,2441402,494003,95150,⟨3486,6,662,65,57,77,12,126,34,4006500580016,471,153⟩,⟨18097,6,662,85,297,174,19,275,79,39,782,247⟩,4572,1486,1244,128⟩
theorem ts3 : SoundFracSemi r3 3300 51025 9828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3276 3300 51025 9828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3276 3300 g0 g1 g0loss 145859111906308299504 426220944991171272 127031001856575545304 375170569490305368 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3276 3300 51025 9828 584100) 37 157383790874848160 := ⟨r3,59,343,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3300 166302420328335340 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3276 3300 51025 9828 584100) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3300 166302420328335340 2799468260424477 [⟨37,100000000,157383790874848160⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3276 3300 51025 9828 584100) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 584100) 37 157383790874848160 := ⟨r3,59,343,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 166302420328335340 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 584100) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 166302420328335340 5598936519861750 [⟨37,100000000,157383790874848160⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 584100) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3276 3300 51025 9828 584100) 37 157383790874848160 := ⟨r3,59,343,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3300 166302420328335340 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3276 3300 51025 9828 584100) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3300 166302420328335340 8400938234737428 [⟨37,100000000,157383790874848160⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3276 3300 51025 9828 584100) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3276 3300 51025 9828 584100 166302420328335340 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4490,5188567,5222226⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3276 3300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 3970 1308 677 1110000 146892121176786053616 := approveClipFast 3970 1308 677 1110000 88 887 3198 146892121176786053616 (by decide +kernel)
theorem e13 : Band.Earn 3970 1308 677 4490 404548018888417056 := approveClipFast 3970 1308 677 4490 88 887 3198 404548018888417056 (by decide +kernel)
theorem e14 : Band.Earn 3970 1162 581 4490 353055126193579224 := approveClipFast 3970 1162 581 4490 88 887 3304 353055126193579224 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1110000,4490,6,676,338,623,677,581,1162,6⟩,672,676,625,9,9,0,19963,178446,2124734,409248,2124734,433876,83569,⟨4006,6,662,71,60,100,11,149,32,4006500660016,542,163⟩,⟨20794,6,662,92,311,216,18,316,76,38,865,258⟩,5388,1622,1306,134⟩
theorem ts4 : SoundFracSemi r4 3300 51025 9828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3276 3300 51025 9828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3276 3300 g0 g1 g0loss 146892121176786053616 404548018888417056 127031001856575545304 353055126193579224 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3276 3300 51025 9828 524700) 36 189787465162251467 := ⟨r4,53,338,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3300 199424370074114957 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3276 3300 51025 9828 524700) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3300 199424370074114957 3032642141354153 [⟨36,100000000,189787465162251467⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3276 3300 51025 9828 524700) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 524700) 36 189787465162251467 := ⟨r4,53,338,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 199424370074114957 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 524700) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 199424370074114957 6065284281638875 [⟨36,100000000,189787465162251467⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 524700) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3276 3300 51025 9828 524700) 36 189787465162251467 := ⟨r4,53,338,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3300 199424370074114957 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3276 3300 51025 9828 524700) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3300 199424370074114957 9100670894448742 [⟨36,100000000,189787465162251467⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3276 3300 51025 9828 524700) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3276 3300 51025 9828 524700 199424370074114957 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def g2 : Grid := ⟨3970,1186,2897,⟨1191880008,5417799661494,1842865331472,59329738698733008⟩,11989807919640⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed5 : Seed := ⟨g0,4379,5113949,5147061⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3276 3300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 3970 1308 673 1110000 147299319975437470944 := approveClipFast 3970 1308 673 1110000 88 887 3202 147299319975437470944 (by decide +kernel)
theorem e16 : Band.Earn 3970 1308 673 4379 391268861364485592 := approveClipFast 3970 1308 673 4379 88 887 3202 391268861364485592 (by decide +kernel)
theorem e17 : Band.Earn 3970 1186 593 1110000 130716163683708633000 := approveClipFast 3970 1186 593 1110000 88 887 3290 130716163683708633000 (by decide +kernel)
theorem e18 : Band.Earn 3970 1186 593 4379 350012161712901240 := approveClipFast 3970 1186 593 4379 88 887 3290 350012161712901240 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1110000,4379,6,672,336,623,673,593,1186,6⟩,668,672,625,9,8,0,20102,179694,1928583,371467,1928583,396489,76368,⟨4413,6,662,72,65,96,12,148,36,4007400650018,538,169⟩,⟨22909,6,662,99,310,238,18,342,77,38,933,273⟩,5363,1686,1354,139⟩
theorem ts5 : SoundFracSemi r5 3300 51025 9828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3276 3300 51025 9828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3276 3300 g0 g2 g0loss 147299319975437470944 391268861364485592 130716163683708633000 350012161712901240 g0ok g2ok g0lossok fp e15 e16 e17 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3276 3300 51025 9828 485100) 35 207099797343012261 := ⟨r5,49,336,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3300 217536269711435517 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3276 3300 51025 9828 485100) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3300 217536269711435517 3292447324803067 [⟨35,100000000,207099797343012261⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3276 3300 51025 9828 485100) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 485100) 35 207099797343012261 := ⟨r5,49,336,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 217536269711435517 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 485100) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 217536269711435517 6584894648445086 [⟨35,100000000,207099797343012261⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 485100) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3276 3300 51025 9828 485100) 35 207099797343012261 := ⟨r5,49,336,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3300 217536269711435517 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3276 3300 51025 9828 485100) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3300 217536269711435517 9880321562425243 [⟨35,100000000,207099797343012261⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3276 3300 51025 9828 485100) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3276 3300 51025 9828 485100 217536269711435517 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4227,5005414,5037731⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3276 3300 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 3970 1308 667 1110000 147903699104751428928 := approveClipFast 3970 1308 667 1110000 88 887 3208 147903699104751428928 (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 667 4227 373113522870744960 := approveClipFast 3970 1308 667 4227 88 887 3208 373113522870744960 (by decide +kernel)
theorem e21 : Band.Earn 3970 1162 581 4227 322918537659698520 := approveClipFast 3970 1162 581 4227 88 887 3304 322918537659698520 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1110000,4227,6,667,334,623,667,581,1162,6⟩,663,667,625,8,7,0,20241,180941,1686795,324896,1686795,350349,67481,⟨5045,6,662,79,68,96,13,159,37,4007400730018,594,183⟩,⟨26193,6,662,109,313,247,19,351,87,43,1002,303⟩,6058,1868,1423,146⟩
theorem ts6 : SoundFracSemi r6 3300 51025 9828 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3276 3300 51025 9828 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3276 3300 g0 g1 g0loss 147903699104751428928 373113522870744960 127031001856575545304 322918537659698520 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3276 3300 51025 9828 435600) 33 249291433341764622 := ⟨r6,44,333,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3300 261620635792914863 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3276 3300 51025 9828 435600) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3300 261620635792914863 3908315244911762 [⟨33,100000000,249291433341764622⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3276 3300 51025 9828 435600) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 435600) 33 249291433341764622 := ⟨r6,44,333,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 261620635792914863 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 435600) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3300 261620635792914863 7816630488445297 [⟨33,100000000,249291433341764622⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3276 3300 51025 9828 435600) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3276 3300 51025 9828 435600) 33 249291433341764622 := ⟨r6,44,333,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3300 261620635792914863 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3276 3300 51025 9828 435600) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3300 261620635792914863 11728482668850808 [⟨33,100000000,249291433341764622⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3276 3300 51025 9828 435600) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3276 3300 51025 9828 435600 261620635792914863 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨811800,162920072417999790,102912231463039921⟩,⟨702900,142286339999072256,123545963881967455⟩,⟨643500,125545314535806843,140286989345232868⟩,⟨584100,99529883552704371,166302420328335340⟩,⟨524700,66407933806924754,199424370074114957⟩,⟨485100,48296034169604194,217536269711435517⟩,⟨435600,4211668088124848,261620635792914863⟩]
theorem gate : doorsSemantic d0 3276 3300 51025 9828 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨460976282762342311297,352470097119815713,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3276 3300 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3300 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20653],[46888,45476],[52168,51035,33743],[59737,58879,47825,41319],[64565,63832,54878,50180,38104],[67327,66654,58603,54550,45012,32862],[70448,69833,62629,59125,51362,43027,35252]],[(0,435600),(435600,47749),(483349,1751),(485100,45998),(531098,1751),(532849,45998),(578847,1751),(580598,3502),(584100,42496),(626596,1751),(628347,15153),(643500,30845),(674345,1751),(676096,26804),(702900,20945),(723845,15153),(738998,30845),(769843,47749),(817592,47749),(865341,47749),(913090,190996),(1104086,2130950431)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3276 3300 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3276 3300 51025 9828 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3276to3300

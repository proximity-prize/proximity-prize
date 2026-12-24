import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3351to3375
theorem fp : FracPrice 3351 51100 10053 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1130000,588108,588108⟩
def g1 : Grid := ⟨3970,1184,2897,⟨1188221971,5400059187110,1834192122960,59163467595955296⟩,11956696197264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5233,5721292,5758013⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3351 3375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3970 1308 705 1130000 146635159782578961456 := approveClipFast 3970 1308 705 1130000 74 933 3170 146635159782578961456 (by decide +kernel)
theorem e1 : Band.Earn 3970 1308 705 5233 490621518871973136 := approveClipFast 3970 1308 705 5233 74 933 3170 490621518871973136 (by decide +kernel)
theorem e2 : Band.Earn 3970 1184 592 1130000 132773412035973330144 := approveClipFast 3970 1184 592 1130000 99 754 3292 132773412035973330144 (by decide +kernel)
theorem e3 : Band.Earn 3970 1184 592 5233 450495157557439944 := approveClipFast 3970 1184 592 5233 99 754 3292 450495157557439944 (by decide +kernel)
def r0 : Suite := ⟨⟨3970,1308,1130000,5233,6,696,344,623,705,592,1184,6⟩,688,690,625,12,12,1,20396,174702,3030818,596258,5601993,1102090,216816,⟨2808,6,662,55,54,73,11,113,31,3006100500015,410,131⟩,⟨14273,6,662,74,276,184,16,282,67,34,723,213⟩,7155,2286,1168,90⟩
theorem ts0 : SoundFracSemi r0 3375 51100 10053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3351 3375 51100 10053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3351 3375 g0 g1 g0loss 146635159782578961456 490621518871973136 132773412035973330144 450495157557439944 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3351 3375 51100 10053 739125) 42 109525978062174225 := ⟨r0,73,352,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1759,722⟩) 3375 116246617380572370 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3351 3375 51100 10053 739125) := schedule (strip auxSeed0 empty ⟨1759,722⟩) 3375 116246617380572370 1934218879584024 [⟨42,100000000,109525978062174225⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3351 3375 51100 10053 739125) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 739125) 42 109525978062174225 := ⟨r0,73,352,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 116246617380572370 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 739125) := schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 116246617380572370 3868437758485965 [⟨42,100000000,109525978062174225⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 739125) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3351 3375 51100 10053 739125) 42 109525978062174225 := ⟨r0,73,352,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3375 116246617380572370 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3351 3375 51100 10053 739125) := schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3375 116246617380572370 5804407061712704 [⟨42,100000000,109525978062174225⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3351 3375 51100 10053 739125) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3351 3375 51100 10053 739125 116246617380572370 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched0_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched0_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched0_2))⟩
def g2 : Grid := ⟨3970,1164,2893,⟨1151883821,5224121121120,1748832323370,57509393722107360⟩,11589361759740⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5043,5623948,5659971⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3351 3375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 699 1130000 147270899206827569232 := approveClipFast 3970 1308 699 1130000 74 933 3176 147270899206827569232 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 699 5043 468467397937420056 := approveClipFast 3970 1308 699 5043 74 933 3176 468467397937420056 (by decide +kernel)
theorem e6 : Band.Earn 3970 1164 582 1130000 129643039745637893640 := approveClipFast 3970 1164 582 1130000 99 754 3303 129643039745637893640 (by decide +kernel)
theorem e7 : Band.Earn 3970 1164 582 5043 418313993623756560 := approveClipFast 3970 1164 582 5043 99 754 3303 418313993623756560 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1130000,5043,6,691,342,622,699,582,1164,6⟩,683,685,624,12,11,1,20436,175045,2799251,550702,5212532,1025471,201742,⟨3041,6,662,56,58,90,10,131,28,4006400520014,440,133⟩,⟨15453,6,662,78,278,163,18,262,73,37,727,227⟩,7801,2358,1193,91⟩
theorem ts1 : SoundFracSemi r1 3375 51100 10053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3351 3375 51100 10053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3351 3375 g0 g2 g0loss 147270899206827569232 468467397937420056 129643039745637893640 418313993623756560 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3351 3375 51100 10053 698625) 41 118481792296885063 := ⟨r1,69,349,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3375 125350534587073410 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3351 3375 51100 10053 698625) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3375 125350534587073410 2075692965920081 [⟨41,100000000,118481792296885063⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3351 3375 51100 10053 698625) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 698625) 41 118481792296885063 := ⟨r1,69,349,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 125350534587073410 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 698625) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 125350534587073410 4151385931108190 [⟨41,100000000,118481792296885063⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 698625) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3351 3375 51100 10053 698625) 41 118481792296885063 := ⟨r1,69,349,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3375 125350534587073410 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3351 3375 51100 10053 698625) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3375 125350534587073410 6228957351468415 [⟨41,100000000,118481792296885063⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3351 3375 51100 10053 698625) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3351 3375 51100 10053 698625 125350534587073410 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4839,5510922,5546136⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3351 3375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 691 1130000 148106378158853273352 := approveClipFast 3970 1308 691 1130000 74 933 3184 148106378158853273352 (by decide +kernel)
theorem e9 : Band.Earn 3970 1308 691 4839 445030363423441008 := approveClipFast 3970 1308 691 4839 74 933 3184 445030363423441008 (by decide +kernel)
theorem e10 : Band.Earn 3970 1184 592 4839 404143131537743544 := approveClipFast 3970 1184 592 4839 99 754 3292 404143131537743544 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1130000,4839,6,686,341,623,691,592,1184,6⟩,682,686,625,12,11,0,20614,176574,2703633,531890,2703633,568486,111839,⟨3148,6,662,56,61,95,10,137,28,4006600520014,446,135⟩,⟨16000,6,662,79,287,208,16,288,68,34,759,224⟩,4258,1308,1189,121⟩
theorem ts2 : SoundFracSemi r2 3375 51100 10053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3351 3375 51100 10053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3351 3375 g0 g1 g0loss 148106378158853273352 445030363423441008 132773412035973330144 404143131537743544 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3351 3375 51100 10053 637875) 39 135922747629204035 := ⟨r2,63,345,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3375 143617985558068462 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3351 3375 51100 10053 637875) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3375 143617985558068462 2402874069673234 [⟨39,100000000,135922747629204035⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3351 3375 51100 10053 637875) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 637875) 39 135922747629204035 := ⟨r2,63,345,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 143617985558068462 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 637875) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 143617985558068462 4805748138499118 [⟨39,100000000,135922747629204035⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 637875) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3351 3375 51100 10053 637875) 39 135922747629204035 := ⟨r2,63,345,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3375 143617985558068462 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3351 3375 51100 10053 637875) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3375 143617985558068462 7210796753993624 [⟨39,100000000,135922747629204035⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3351 3375 51100 10053 637875) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3351 3375 51100 10053 637875 143617985558068462 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4664,5406087,5440550⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3351 3375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 685 1130000 148723876959064787880 := approveClipFast 3970 1308 685 1130000 74 933 3190 148723876959064787880 (by decide +kernel)
theorem e12 : Band.Earn 3970 1308 685 4664 424326264659533800 := approveClipFast 3970 1308 685 4664 74 933 3190 424326264659533800 (by decide +kernel)
theorem e13 : Band.Earn 3970 1184 592 4664 383555302721888544 := approveClipFast 3970 1184 592 4664 99 754 3292 383555302721888544 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1130000,4664,6,680,338,622,685,592,1184,6⟩,676,680,624,11,10,0,20726,177537,2431486,478350,2431486,514339,101187,⟨3500,6,662,60,63,90,11,135,31,4007000550015,462,143⟩,⟨17790,6,662,85,288,206,17,310,71,36,817,239⟩,4449,1378,1231,125⟩
theorem ts3 : SoundFracSemi r3 3375 51100 10053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3351 3375 51100 10053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3351 3375 g0 g1 g0loss 148723876959064787880 424326264659533800 132773412035973330144 383555302721888544 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3351 3375 51100 10053 587250) 38 150864738188328783 := ⟨r3,58,342,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3375 159145177929127248 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3351 3375 51100 10053 587250) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3375 159145177929127248 2592490440821439 [⟨38,100000000,150864738188328783⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3351 3375 51100 10053 587250) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 587250) 38 150864738188328783 := ⟨r3,58,342,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 159145177929127248 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 587250) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 159145177929127248 5184980880728663 [⟨38,100000000,150864738188328783⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 587250) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3351 3375 51100 10053 587250) 38 150864738188328783 := ⟨r3,58,342,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3375 159145177929127248 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3351 3375 51100 10053 587250) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3375 159145177929127248 7779817465830374 [⟨38,100000000,150864738188328783⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3351 3375 51100 10053 587250) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3351 3375 51100 10053 587250 159145177929127248 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4470,5280278,5313840⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3351 3375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 677 1130000 149515100108511076584 := approveClipFast 3970 1308 677 1130000 99 933 3198 149515100108511076584 (by decide +kernel)
theorem e15 : Band.Earn 3970 1308 677 4470 401555613399020424 := approveClipFast 3970 1308 677 4470 99 933 3198 401555613399020424 (by decide +kernel)
theorem e16 : Band.Earn 3970 1184 592 4470 360732223920312144 := approveClipFast 3970 1184 592 4470 99 754 3292 360732223920312144 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1130000,4470,6,674,336,622,677,592,1184,6⟩,670,674,623,10,9,0,13843,178783,2117209,416522,2117209,451795,88882,⟨4020,6,662,66,65,102,11,152,31,4007000620015,521,155⟩,⟨20431,6,662,92,303,213,18,324,73,37,873,255⟩,5128,1526,1292,131⟩
theorem ts4 : SoundFracSemi r4 3375 51100 10053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3351 3375 51100 10053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3351 3375 g0 g1 g0loss 149515100108511076584 401555613399020424 132773412035973330144 360732223920312144 g0ok g1ok g0lossok fp e14 e15 e2 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3351 3375 51100 10053 526500) 36 181486741444002679 := ⟨r4,52,338,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3375 191134063340141237 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3351 3375 51100 10053 526500) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3375 191134063340141237 3036028279846938 [⟨36,100000000,181486741444002679⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3351 3375 51100 10053 526500) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 526500) 36 181486741444002679 := ⟨r4,52,338,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 191134063340141237 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 526500) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 191134063340141237 6072056558623252 [⟨36,100000000,181486741444002679⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 526500) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3351 3375 51100 10053 526500) 36 181486741444002679 := ⟨r4,52,338,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3375 191134063340141237 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3351 3375 51100 10053 526500) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3375 191134063340141237 9110832374303436 [⟨36,100000000,181486741444002679⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3351 3375 51100 10053 526500) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3351 3375 51100 10053 526500 191134063340141237 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4291,5154109,5186767⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3351 3375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 669 1130000 150363074800282872384 := approveClipFast 3970 1308 669 1130000 99 933 3206 150363074800282872384 (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 669 4291 380661005412627120 := approveClipFast 3970 1308 669 4291 99 933 3206 380661005412627120 (by decide +kernel)
theorem e19 : Band.Earn 3970 1184 592 4291 339673816160094744 := approveClipFast 3970 1184 592 4291 99 754 3292 339673816160094744 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1130000,4291,6,668,334,622,669,592,1184,6⟩,664,668,623,8,8,0,13939,180028,1814434,356957,1814434,391502,77021,⟨4691,6,662,79,63,90,13,159,35,4007000720018,588,181⟩,⟨23840,6,662,100,323,226,19,339,81,41,936,279⟩,5982,1842,1368,138⟩
theorem ts5 : SoundFracSemi r5 3375 51100 10053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3351 3375 51100 10053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3351 3375 g0 g1 g0loss 150363074800282872384 380661005412627120 132773412035973330144 339673816160094744 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3351 3375 51100 10053 465750) 35 232782722550798222 := ⟨r5,46,334,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3375 243230496825062817 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3351 3375 51100 10053 465750) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3375 243230496825062817 3296123552363832 [⟨35,100000000,232782722550798222⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3351 3375 51100 10053 465750) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 465750) 35 232782722550798222 := ⟨r5,46,334,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 243230496825062817 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 465750) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 243230496825062817 6592247103565320 [⟨35,100000000,232782722550798222⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 465750) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3351 3375 51100 10053 465750) 35 232782722550798222 := ⟨r5,46,334,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3375 243230496825062817 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3351 3375 51100 10053 465750) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3375 243230496825062817 9891353572007715 [⟨35,100000000,232782722550798222⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3351 3375 51100 10053 465750) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3351 3375 51100 10053 465750 243230496825062817 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4207,5091200,5123408⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3351 3375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 665 1130000 150781793549370992064 := approveClipFast 3970 1308 665 1130000 99 933 3210 150781793549370992064 (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 665 4207 370833208586329248 := approveClipFast 3970 1308 665 4207 99 933 3210 370833208586329248 (by decide +kernel)
theorem e22 : Band.Earn 3970 1184 592 4207 329791658328484344 := approveClipFast 3970 1184 592 4207 99 754 3292 329791658328484344 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1130000,4207,6,665,333,622,665,592,1184,6⟩,661,665,623,8,7,0,13988,180651,1667310,328013,1667310,362190,71254,⟨5104,6,662,79,69,97,13,164,36,4007500730018,599,183⟩,⟨25944,6,662,109,309,245,19,352,85,42,1003,301⟩,6119,1870,1413,143⟩
theorem ts6 : SoundFracSemi r6 3375 51100 10053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3351 3375 51100 10053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3351 3375 g0 g1 g0loss 150781793549370992064 370833208586329248 132773412035973330144 329791658328484344 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3351 3375 51100 10053 435375) 34 251901471863759463 := ⟨r6,43,332,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3375 263242985374953238 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3351 3375 51100 10053 435375) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3375 263242985374953238 3586797445109900 [⟨34,100000000,251901471863759463⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3351 3375 51100 10053 435375) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 435375) 34 251901471863759463 := ⟨r6,43,332,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 263242985374953238 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 435375) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3375 263242985374953238 7173594888954952 [⟨34,100000000,251901471863759463⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3351 3375 51100 10053 435375) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3351 3375 51100 10053 435375) 34 251901471863759463 := ⟨r6,43,332,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3375 263242985374953238 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3351 3375 51100 10053 435375) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3375 263242985374953238 10763638303337421 [⟨34,100000000,251901471863759463⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3351 3375 51100 10053 435375) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3351 3375 51100 10053 435375 263242985374953238 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨739125,149585686500467341,116246617380572370⟩,⟨698625,140481769293966301,125350534587073410⟩,⟨637875,122214318322971249,143617985558068462⟩,⟨587250,106687125951912463,159145177929127248⟩,⟨526500,74698240540898474,191134063340141237⟩,⟨465750,22601807055976894,243230496825062817⟩,⟨435375,2589318506086473,263242985374953238⟩]
theorem gate : doorsSemantic d0 3351 3375 51100 10053 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨461490992201361612097,352863605865243313,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3351 3375 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3375 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17518],[36333,34879],[54244,53607,48076],[61119,60619,56437,40824],[63963,63506,59732,46616,32030],[67015,66599,63195,51984,41583,33827],[68438,68039,64788,54290,45046,38744,26767]],[(0,435375),(435375,30375),(465750,17374),(483124,47749),(530873,47749),(578622,8628),(587250,39121),(626371,47749),(674120,30375),(704495,17374),(721869,30375),(752244,17374),(769618,47749),(817367,47749),(865116,47749),(912865,47749),(960614,143247),(1103861,2130953806)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3351 3375 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3351 3375 51100 10053 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3351to3375

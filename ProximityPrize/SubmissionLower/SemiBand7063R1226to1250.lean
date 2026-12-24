import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1226to1250
theorem fp : FracPrice 1226 48975 3678 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,320000,589173,589173⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,7000,2719991,2761547⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1226 1250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 871 320000 37362649967566892424 := approveClipFast 4000 1312 871 320000 0 1070 3033 37362649967566892424 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 871 7000 635556388461020424 := approveClipFast 4000 1312 871 7000 0 1070 3033 635556388461020424 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 320000 42343580219008014288 := approveClipFast 4000 1276 638 320000 100 760 3269 42343580219008014288 (by decide +kernel)
theorem e3 : Band.Earn 4000 1276 638 7000 740943769355694288 := approveClipFast 4000 1276 638 7000 100 760 3269 740943769355694288 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,320000,7000,14,831,398,653,871,638,1276,5⟩,819,831,657,13,12,0,4799,167407,4302826,323140,4302826,352896,26502,⟨2007,6,667,51,41,71,10,108,28,14,411,128⟩,⟨26720,7,656,88,515,267,20,409,86,43,1022,260⟩,4000,1312,1847,160⟩
theorem ts0 : SoundFracSemi r0 1250 48975 3678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1226 1250 48975 3678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1226 1250 g0 g1 g0loss 37362649967566892424 635556388461020424 42343580219008014288 740943769355694288 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1226 1250 48975 3678 667500) 23 123445578666947543 := ⟨r0,178,433,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1250 157238927189049488 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1226 1250 48975 3678 667500) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1250 157238927189049488 10929867227564169 [⟨23,100000000,123445578666947543⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1226 1250 48975 3678 667500) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 667500) 23 123445578666947543 := ⟨r0,178,433,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1250 157238927189049488 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 667500) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1250 157238927189049488 21869545822265401 [⟨23,100000000,123445578666947543⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 667500) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1226 1250 48975 3678 667500) 23 123445578666947543 := ⟨r0,178,433,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1250 157238927189049488 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1226 1250 48975 3678 667500) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1250 157238927189049488 32809224416966633 [⟨23,100000000,123445578666947543⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1226 1250 48975 3678 667500) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1226 1250 48975 3678 667500 157238927189049488 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
theorem e4 : Band.Earn 4000 1312 833 320000 38659167834102998352 := approveClipFast 4000 1312 833 320000 0 1070 3071 38659167834102998352 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 833 5250 448457739716438352 := approveClipFast 4000 1312 833 5250 0 1070 3071 448457739716438352 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5250 508341169397574288 := approveClipFast 4000 1276 638 5250 100 760 3269 508341169397574288 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5250,2480658,2517529⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1226 1250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,320000,5250,14,799,391,661,833,638,1276,5⟩,787,799,664,10,9,0,4090,179384,2954179,221857,2954179,248009,18625,⟨2923,6,667,64,48,75,11,116,30,3005300580015,461,145⟩,⟨38919,7,656,108,577,281,22,458,96,47,1211,310⟩,4417,1390,1931,166⟩
theorem ts2 : SoundFracSemi r2 1250 48975 3678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1226 1250 48975 3678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1226 1250 g0 g1 g0loss 38659167834102998352 448457739716438352 42343580219008014288 508341169397574288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1226 1250 48975 3678 517500) 20 141637412869633154 := ⟨r2,138,408,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1250 191816081064955075 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1226 1250 48975 3678 517500) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1250 191816081064955075 16315137086043307 [⟨20,100000000,141637412869633154⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1226 1250 48975 3678 517500) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 517500) 20 141637412869633154 := ⟨r2,138,408,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1250 191816081064955075 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 517500) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1250 191816081064955075 32644919711369928 [⟨20,100000000,141637412869633154⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 517500) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1226 1250 48975 3678 517500) 20 141637412869633154 := ⟨r2,138,408,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1250 191816081064955075 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1226 1250 48975 3678 517500) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1250 191816081064955075 48974702336696548 [⟨20,100000000,141637412869633154⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1226 1250 48975 3678 517500) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1226 1250 48975 3678 517500 191816081064955075 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,5250,2480658,2517529⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1226 1250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,320000,5250,14,799,391,683,833,638,1276,5⟩,787,799,686,8,7,0,4566,200391,2439227,183184,2439227,208612,15666,⟨3540,6,667,78,47,78,12,128,33,3005300700016,545,173⟩,⟨47135,7,656,123,566,313,23,504,106,50,1362,350⟩,5416,1720,2125,181⟩
theorem ts4 : SoundFracSemi r4 1250 48975 3678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1226 1250 48975 3678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1226 1250 g0 g1 g0loss 38659167834102998352 448457739716438352 42343580219008014288 508341169397574288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1226 1250 48975 3678 435000) 20 200937085187397538 := ⟨r4,116,408,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1250 251115753382719459 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1226 1250 48975 3678 435000) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1250 251115753382719459 16315137086043307 [⟨20,100000000,200937085187397538⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1226 1250 48975 3678 435000) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 435000) 20 200937085187397538 := ⟨r4,116,408,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1250 251115753382719459 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 435000) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1250 251115753382719459 32644919711369928 [⟨20,100000000,200937085187397538⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 435000) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1226 1250 48975 3678 435000) 20 200937085187397538 := ⟨r4,116,408,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1250 251115753382719459 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1226 1250 48975 3678 435000) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1250 251115753382719459 48974702336696548 [⟨20,100000000,200937085187397538⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1226 1250 48975 3678 435000) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1226 1250 48975 3678 435000 251115753382719459 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,5250,2480658,2517529⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1226 1250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,320000,5250,14,799,391,689,833,638,1276,5⟩,787,799,692,8,7,0,4699,206289,2298785,172637,2298785,197841,14857,⟨3757,6,667,78,50,82,12,131,34,3005700690017,542,175⟩,⟨50014,7,656,125,608,307,24,519,109,51,1391,357⟩,5389,1740,2189,186⟩
theorem ts6 : SoundFracSemi r6 1250 48975 3678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1226 1250 48975 3678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1226 1250 g0 g1 g0loss 38659167834102998352 448457739716438352 42343580219008014288 508341169397574288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1226 1250 48975 3678 412500) 20 213932873640557615 := ⟨r6,110,408,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1250 264111541835879536 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1226 1250 48975 3678 412500) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1250 264111541835879536 16315137086043307 [⟨20,100000000,213932873640557615⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1226 1250 48975 3678 412500) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 412500) 20 213932873640557615 := ⟨r6,110,408,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1250 264111541835879536 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 412500) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1250 264111541835879536 32644919711369928 [⟨20,100000000,213932873640557615⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1226 1250 48975 3678 412500) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1226 1250 48975 3678 412500) 20 213932873640557615 := ⟨r6,110,408,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1250 264111541835879536 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1226 1250 48975 3678 412500) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1250 264111541835879536 48974702336696548 [⟨20,100000000,213932873640557615⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1226 1250 48975 3678 412500) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1226 1250 48975 3678 412500 264111541835879536 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨667500,108525938901334223,157238927189049488⟩,⟨517500,73948785025428636,191816081064955075⟩,⟨435000,14649112707664252,251115753382719459⟩,⟨412500,1653324254504175,264111541835879536⟩]
theorem gate : doorsSemantic d0 1226 1250 48975 3678 stops := ⟨f0,f2,f4,f6,trivial⟩
def ticket : Ticket := ⟨453554718287617081345,345739743942861313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1226 1250 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1250 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[15140],[31594,30348],[54377,53967,50501],[61829,61512,58899,42149]],[(0,412500),(412500,47749),(460249,47749),(507998,9502),(517500,38247),(555747,9502),(565249,38247),(603496,9502),(612998,38247),(651245,22500),(673745,25249),(698994,47749),(746743,47749),(794492,47749),(842241,47749),(889990,47749),(937739,190996),(1128735,2130954680)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1226 1250 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1226 1250 48975 3678 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1226to1250

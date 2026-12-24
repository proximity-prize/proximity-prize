import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan811to836
theorem fp : FracPrice 811 48560 2433 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,178420,589018,589018⟩
def g1 : Grid := ⟨4680,1540,3440,⟨2324858751,12611586941610,4655149518250,158391377275297632⟩,27554565557760⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 156503020842415560
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4960,1995152,2034691⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 811 836 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4680 1540 1045 178420 38077655988083483664 := approveClipFast 4680 1540 1045 178420 13 1834 3523 38077655988083483664 (by decide +kernel)
theorem e1 : Band.Earn 4680 1540 1045 4960 649496187606381984 := approveClipFast 4680 1540 1045 4960 13 1808 3523 649496187606381984 (by decide +kernel)
theorem e2 : Band.Earn 4680 1540 770 178420 45846747781322919696 := approveClipFast 4680 1540 770 178420 123 1009 3798 45846747781322919696 (by decide +kernel)
theorem e3 : Band.Earn 4680 1540 770 4960 852169498713129456 := approveClipFast 4680 1540 770 4960 123 1009 3798 852169498713129456 (by decide +kernel)
def r0 : Suite := ⟨⟨4680,1540,178420,4960,20,994,474,788,1045,770,1540,5⟩,979,994,792,10,9,0,3164,248510,4746521,237814,4288619,214872,10765,⟨2931,6,780,74,41,65,12,127,27,3004500670065,526,163⟩,⟨58489,6,780,140,741,312,32,855,108,54,1692,386⟩,4680,1540,2124,188⟩
theorem ts0 : SoundFracSemi r0 836 48560 2433 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 811 836 48560 2433 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 811 836 g1 g1 g1loss 38077655988083483664 649496187606381984 45846747781322919696 852169498713129456 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨680,224⟩) 811 836 48560 2433 516648) 15 140277552572032272 := ⟨r0,206,520,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨680,224⟩) 836 180898691862638188 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨680,224⟩) 811 836 48560 2433 516648) := schedule (strip auxSeed0 empty ⟨680,224⟩) 836 180898691862638188 4381635275889417 [⟨15,100000000,140277552572032272⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨680,224⟩) 811 836 48560 2433 516648) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 916 178420 19930709261910794688 := approveClipFast 4000 1316 916 178420 2 1636 2988 19930709261910794688 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 916 4960 367320115808621568 := approveClipFast 4000 1316 916 4960 2 1636 2988 367320115808621568 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 178420 24507029047075079328 := approveClipFast 4000 1316 658 178420 105 862 3246 24507029047075079328 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4960 488602906007506848 := approveClipFast 4000 1316 658 4960 105 862 3246 488602906007506848 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,178420,4960,20,869,489,679,916,658,1316,5⟩,854,869,685,9,8,0,2366,129867,2745286,137546,2529620,126741,6350,⟨3163,6,667,70,47,70,12,132,28,3005300630070,507,157⟩,⟨63120,6,667,145,793,312,32,855,108,54,1722,396⟩,4551,1410,2387,208⟩
theorem ts1 : SoundFracSemi r1 836 48560 2433 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 811 836 48560 2433 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 811 836 g0 g0 g0loss 19930709261910794688 367320115808621568 24507029047075079328 488602906007506848 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨680,224⟩ (finish auxSeed0)) 811 836 48560 2433 516648) 22 160034692870543149 := ⟨r1,190,380,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,178420,4960,20,869,412,663,916,658,1316,5⟩,854,869,668,10,9,0,2580,167311,3624639,181605,3295674,165123,8273,⟨2396,6,667,64,39,62,11,116,25,3004400570062,455,143⟩,⟨47806,6,667,126,697,312,32,855,108,54,1608,358⟩,4000,1316,2077,182⟩
theorem ts2 : SoundFracSemi r2 836 48560 2433 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 811 836 48560 2433 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 811 836 g0 g0 g0loss 19930709261910794688 367320115808621568 24507029047075079328 488602906007506848 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨680,224⟩ (finish auxSeed0)) 811 836 48560 2433 516648) 18 114549714774184190 := ⟨r2,206,457,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨680,224⟩ (finish auxSeed0)) 836 180898691862638188 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨680,224⟩ (finish auxSeed0)) 811 836 48560 2433 516648) := schedule (strip auxSeed0 ⟨680,224⟩ (finish auxSeed0)) 836 180898691862638188 59677240121546264 [⟨22,17540168,160034692870543149⟩,⟨18,100000000,114549714774184190⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨680,224⟩ (finish auxSeed0)) 811 836 48560 2433 516648) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 811 836 48560 2433 516648 180898691862638188 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨680,224⟩ sched0_0 (WindowCoverSemantic.last ⟨680,224⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4960,1995152,2034691⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 811 836 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4680,1540,178420,4960,20,994,474,836,1045,770,1540,5⟩,979,994,839,7,7,0,3076,303800,3559636,178348,3294738,165076,8270,⟨3908,6,780,101,39,76,13,146,31,3004300920075,695,215⟩,⟨77991,6,780,164,787,312,32,855,108,54,1836,434⟩,6795,2102,2453,214⟩
theorem ts3 : SoundFracSemi r3 836 48560 2433 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 811 836 48560 2433 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 811 836 g1 g1 g1loss 38077655988083483664 649496187606381984 45846747781322919696 852169498713129456 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨680,224⟩) 811 836 48560 2433 396264) 15 235745406773100098 := ⟨r3,158,520,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨680,224⟩) 836 253130040788546159 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨680,224⟩) 811 836 48560 2433 396264) := schedule (strip auxSeed1 empty ⟨680,224⟩) 836 253130040788546159 4381635275889417 [⟨15,100000000,235745406773100098⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨680,224⟩) 811 836 48560 2433 396264) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,178420,4960,20,869,489,711,916,658,1316,5⟩,854,869,716,7,6,0,2453,158760,2245851,112523,2106077,105520,5286,⟨3866,6,667,87,46,75,13,145,31,3005200780075,610,191⟩,⟨77156,6,667,163,785,312,32,855,108,54,1830,432⟩,5830,1826,2639,228⟩
theorem ts4 : SoundFracSemi r4 836 48560 2433 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 811 836 48560 2433 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 811 836 g0 g0 g0loss 19930709261910794688 367320115808621568 24507029047075079328 488602906007506848 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨680,224⟩ (finish auxSeed1)) 811 836 48560 2433 396264) 22 233209129514667763 := ⟨r4,158,380,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,178420,4960,20,869,412,711,916,658,1316,5⟩,854,869,715,7,6,0,2722,213578,2718285,136194,2531906,126856,6355,⟨3194,6,667,86,38,71,12,133,28,3004300770070,592,185⟩,⟨63746,6,667,151,658,312,32,855,108,54,1758,408⟩,5574,1742,2399,208⟩
theorem ts5 : SoundFracSemi r5 836 48560 2433 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 811 836 48560 2433 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 811 836 g0 g0 g0loss 19930709261910794688 367320115808621568 24507029047075079328 488602906007506848 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨680,224⟩ (finish auxSeed1)) 811 836 48560 2433 396264) 18 186781063700092161 := ⟨r5,158,457,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨680,224⟩ (finish auxSeed1)) 836 253130040788546159 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨680,224⟩ (finish auxSeed1)) 811 836 48560 2433 396264) := schedule (strip auxSeed1 ⟨680,224⟩ (finish auxSeed1)) 836 253130040788546159 59677240121546264 [⟨22,17540168,233209129514667763⟩,⟨18,100000000,186781063700092161⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨680,224⟩ (finish auxSeed1)) 811 836 48560 2433 396264) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 811 836 48560 2433 396264 253130040788546159 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨680,224⟩ sched1_0 (WindowCoverSemantic.last ⟨680,224⟩ sched1_1)⟩
def stops : List Stop := [⟨516648,84840411545537523,180898691862638188⟩,⟨396264,12609062619629552,253130040788546159⟩]
theorem gate : doorsSemantic d0 811 836 48560 2433 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨453202464927377277505,344421206984088145,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 811 836 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 836 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[30050],[56953,53965]],[(0,396264),(396264,47749),(444013,47749),(491762,24886),(516648,22863),(539511,24886),(564397,22863),(587260,24886),(612146,22863),(635009,24886),(659895,22863),(682758,24886),(707644,22863),(730507,24886),(755393,22863),(778256,24886),(803142,22863),(826005,24886),(850891,22863),(873754,24886),(898640,22863),(921503,24886),(946389,22863),(969252,24886),(994138,22863),(1017001,24886),(1041887,22863),(1064750,24886),(1089636,22863),(1112499,24886),(1137385,22863),(1160248,24886),(1185134,22863),(1207997,24886),(1232883,22863),(1255746,24886),(1280632,22863),(1303495,24886),(1328381,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 811 836 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 811 836 48560 2433 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan811to836

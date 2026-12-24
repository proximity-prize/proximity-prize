import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1155to1160
theorem fp : FracPrice 1155 48904 3465 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,254100,589265,589265⟩
def g1 : Grid := ⟨4160,1368,3057,⟨1631495325,7866268082400,2901913891140,87841166180076096⟩,17180469027708⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 86795289188485512
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4700,2320369,2327708⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1155 1160 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4160 1368 856 254100 36103656525147019656 := approveClipFast 4160 1368 856 254100 41 1412 3204 36103656525147019656 (by decide +kernel)
theorem e1 : Band.Earn 4160 1368 856 4700 435973340808840456 := approveClipFast 4160 1368 856 4700 41 1412 3204 435973340808840456 (by decide +kernel)
theorem e2 : Band.Earn 4160 1368 684 254100 40888723961144938392 := approveClipFast 4160 1368 684 254100 109 896 3376 40888723961144938392 (by decide +kernel)
theorem e3 : Band.Earn 4160 1368 684 4700 519824842618551192 := approveClipFast 4160 1368 684 4700 109 896 3376 519824842618551192 (by decide +kernel)
def r0 : Suite := ⟨⟨4160,1368,254100,4700,15,823,398,678,856,684,1368,5⟩,813,823,681,10,9,0,3869,190779,3227670,228690,2801039,198462,14061,⟨3024,6,694,67,47,67,12,130,28,3005200610067,493,151⟩,⟨42668,6,694,120,613,312,32,855,108,54,1572,346⟩,4160,1368,1873,169⟩
theorem ts0 : SoundFracSemi r0 1160 48904 3465 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1155 1160 48904 3465 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1155 1160 g1 g1 g1loss 36103656525147019656 435973340808840456 40888723961144938392 519824842618551192 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨160,52⟩) 1155 1160 48904 3465 504600) 17 142581910406763414 := ⟨r0,145,425,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨160,52⟩) 1160 178664943774997891 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨160,52⟩) 1155 1160 48904 3465 504600) := schedule (strip auxSeed0 empty ⟨160,52⟩) 1160 178664943774997891 150821921402208 [⟨17,100000000,142581910406763414⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨160,52⟩) 1155 1160 48904 3465 504600) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 828 254100 30777256337084915040 := approveClipFast 4000 1316 828 254100 37 1372 3076 30777256337084915040 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 828 4700 378653984045022240 := approveClipFast 4000 1316 828 4700 37 1372 3076 378653984045022240 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 254100 34986185569362603168 := approveClipFast 4000 1316 658 254100 105 862 3246 34986185569362603168 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4700 452601575460535968 := approveClipFast 4000 1316 658 4700 105 862 3246 452601575460535968 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,254100,4700,15,796,451,651,828,658,1316,5⟩,786,796,655,9,9,0,3354,131038,2518974,178477,2199218,155821,11040,⟨3447,6,667,71,51,68,13,138,29,3005700640068,519,161⟩,⟨48644,6,667,127,711,312,32,855,108,54,1614,360⟩,4442,1378,2039,183⟩
theorem ts1 : SoundFracSemi r1 1160 48904 3465 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1155 1160 48904 3465 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1155 1160 g0 g0 g0loss 30777256337084915040 378653984045022240 34986185569362603168 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨160,52⟩ (finish auxSeed0)) 1155 1160 48904 3465 504600) 23 170572745181709977 := ⟨r1,145,345,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,254100,4700,15,796,384,651,828,658,1316,5⟩,786,796,654,10,9,0,3545,174718,3022734,214170,2626283,186080,13184,⟨2873,6,667,64,47,64,12,125,27,3005100590064,476,145⟩,⟨40537,6,667,117,596,312,32,855,108,54,1554,340⟩,4000,1316,1862,167⟩
theorem ts2 : SoundFracSemi r2 1160 48904 3465 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1155 1160 48904 3465 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1155 1160 g0 g0 g0loss 30777256337084915040 378653984045022240 34986185569362603168 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨160,52⟩ (finish auxSeed0)) 1155 1160 48904 3465 504600) 18 135445810745740141 := ⟨r2,145,412,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨160,52⟩ (finish auxSeed0)) 1160 178664943774997891 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨160,52⟩ (finish auxSeed0)) 1155 1160 48904 3465 504600) := schedule (strip auxSeed0 ⟨160,52⟩ (finish auxSeed0)) 1160 178664943774997891 37027384550295135 [⟨23,21081349,170572745181709977⟩,⟨18,100000000,135445810745740141⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨160,52⟩ (finish auxSeed0)) 1155 1160 48904 3465 504600) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 1155 1160 48904 3465 504600 178664943774997891 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨160,52⟩ sched0_0 (WindowCoverSemantic.last ⟨160,52⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4700,2320369,2327708⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1155 1160 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4160,1368,254100,4700,15,823,398,707,856,684,1368,5⟩,813,823,710,8,7,0,4448,219458,2536598,179725,2242667,158899,11258,⟨3847,6,694,81,49,75,13,145,31,3005400740075,586,179⟩,⟨54292,6,694,139,612,312,32,855,108,54,1686,384⟩,5217,1594,2113,189⟩
theorem ts3 : SoundFracSemi r3 1160 48904 3465 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1155 1160 48904 3465 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1155 1160 g1 g1 g1loss 36103656525147019656 435973340808840456 40888723961144938392 519824842618551192 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨160,52⟩) 1155 1160 48904 3465 403680) 17 203950744303392835 := ⟨r3,116,425,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨160,52⟩) 1160 241806487157530755 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨160,52⟩) 1155 1160 48904 3465 403680) := schedule (strip auxSeed1 empty ⟨160,52⟩) 1160 241806487157530755 150821921402208 [⟨17,100000000,203950744303392835⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨160,52⟩) 1155 1160 48904 3465 403680) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,254100,4700,15,796,437,680,828,658,1316,5⟩,786,796,683,8,7,0,3373,166147,2062365,146125,1832263,129821,9198,⟨4210,6,667,79,56,81,13,152,32,3006200720077,581,179⟩,⟨59414,6,667,143,688,312,32,855,108,54,1710,392⟩,5192,1600,2254,201⟩
theorem ts4 : SoundFracSemi r4 1160 48904 3465 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1155 1160 48904 3465 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1155 1160 g0 g0 g0loss 30777256337084915040 378653984045022240 34986185569362603168 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨160,52⟩ (finish auxSeed1)) 1155 1160 48904 3465 403680) 22 229224952880449297 := ⟨r4,116,359,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,254100,4700,15,796,384,680,828,658,1316,5⟩,786,796,683,8,7,0,4100,202236,2375540,168314,2102747,148986,10556,⟨3655,6,667,78,49,71,13,142,30,3005400710071,568,173⟩,⟨51581,6,667,135,605,312,32,855,108,54,1662,376⟩,5022,1530,2100,187⟩
theorem ts5 : SoundFracSemi r5 1160 48904 3465 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1155 1160 48904 3465 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1155 1160 g0 g0 g0loss 30777256337084915040 378653984045022240 34986185569362603168 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨160,52⟩ (finish auxSeed1)) 1155 1160 48904 3465 403680) 18 193544666843006379 := ⟨r5,116,412,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨160,52⟩ (finish auxSeed1)) 1160 241806487157530755 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨160,52⟩ (finish auxSeed1)) 1155 1160 48904 3465 403680) := schedule (strip auxSeed1 ⟨160,52⟩ (finish auxSeed1)) 1160 241806487157530755 42070071835561761 [⟨22,17540168,229224952880449297⟩,⟨18,100000000,193544666843006379⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨160,52⟩ (finish auxSeed1)) 1155 1160 48904 3465 403680) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1155 1160 48904 3465 403680 241806487157530755 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨160,52⟩ sched1_0 (WindowCoverSemantic.last ⟨160,52⟩ sched1_1)⟩
def stops : List Stop := [⟨504600,87074159633177820,178664943774997891⟩,⟨403680,23932616250644956,241806487157530755⟩]
theorem gate : doorsSemantic d0 1155 1160 48904 3465 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨455431455734816147329,346114968995819809,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1155 1160 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1160 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[37204],[57356,51504]],[(0,403680),(403680,47749),(451429,47749),(499178,5422),(504600,42327),(546927,5422),(552349,42327),(594676,5422),(600098,42327),(642425,5422),(647847,42327),(690174,5422),(695596,42327),(737923,5422),(743345,42327),(785672,5422),(791094,42327),(833421,5422),(838843,42327),(881170,5422),(886592,42327),(928919,5422),(934341,42327),(976668,5422),(982090,42327),(1024417,5422),(1029839,42327),(1072166,5422),(1077588,42327),(1119915,5422),(1125337,42327),(1167664,5422),(1173086,42327),(1215413,5422),(1220835,42327),(1263162,5422),(1268584,42327),(1310911,5422),(1316333,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1155 1160 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1155 1160 48904 3465 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1155to1160

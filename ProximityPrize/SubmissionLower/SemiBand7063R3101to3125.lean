import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3101to3125
theorem fp : FracPrice 3101 50850 9303 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3950,1302,2904,⟨1402843200,6424362732248,2374631236096,68075558184660192⟩,14036282168460⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 67260785158085208
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1050000,584996,584996⟩
def g1 : Grid := ⟨3950,1162,2879,⟨1141499880,5153013688038,1729939431416,56388582296386800⟩,11425470115500⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5706,5520475,5558627⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3101 3125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3950 1302 681 1050000 135573827776575965856 := approveClipFast 3950 1302 681 1050000 83 843 3174 135573827776575965856 (by decide +kernel)
theorem e1 : Band.Earn 3950 1302 681 5706 552352210522463232 := approveClipFast 3950 1302 681 5706 83 843 3174 552352210522463232 (by decide +kernel)
theorem e2 : Band.Earn 3950 1162 581 1050000 118585008069849085248 := approveClipFast 3950 1162 581 1050000 83 843 3284 118585008069849085248 (by decide +kernel)
theorem e3 : Band.Earn 3950 1162 581 5706 487070842995659664 := approveClipFast 3950 1162 581 5706 83 843 3284 487070842995659664 (by decide +kernel)
def r0 : Suite := ⟨⟨3950,1302,1050000,5706,6,708,368,622,681,581,1162,6⟩,700,702,624,14,13,1,16041,158849,3318787,607171,5869996,1073915,196472,⟨2528,6,659,49,56,78,10,128,24,3006000460012,401,117⟩,⟨13817,6,659,71,291,178,16,280,56,28,703,196⟩,6623,1934,1203,94⟩
theorem ts0 : SoundFracSemi r0 3125 50850 9303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3101 3125 50850 9303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3101 3125 g0 g1 g0loss 135573827776575965856 552352210522463232 118585008069849085248 487070842995659664 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1750,720⟩) 3101 3125 50850 9303 806250) 46 101757027777588076 := ⟨r0,86,340,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1750,720⟩) 3125 107907603453654890 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1750,720⟩) 3101 3125 50850 9303 806250) := schedule (strip auxSeed0 empty ⟨1750,720⟩) 3125 107907603453654890 1454262358701987 [⟨46,100000000,101757027777588076⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1750,720⟩) 3101 3125 50850 9303 806250) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 806250) 46 101757027777588076 := ⟨r0,86,340,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 107907603453654890 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 806250) := schedule (strip auxSeed0 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 107907603453654890 2909847976536157 [⟨46,100000000,101757027777588076⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 806250) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2850,1042⟩ (finish auxSeed0)) 3101 3125 50850 9303 806250) 46 101757027777588076 := ⟨r0,86,340,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2850,1042⟩ (finish auxSeed0)) 3125 107907603453654890 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2850,1042⟩ (finish auxSeed0)) 3101 3125 50850 9303 806250) := schedule (strip auxSeed0 ⟨2850,1042⟩ (finish auxSeed0)) 3125 107907603453654890 4365433594370326 [⟨46,100000000,101757027777588076⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2850,1042⟩ (finish auxSeed0)) 3101 3125 50850 9303 806250) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3101 3125 50850 9303 806250 107907603453654890 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1750,720⟩ sched0_0 (WindowCoverSemantic.more ⟨1750,720⟩ ⟨2850,1042⟩ sched0_1 (WindowCoverSemantic.last ⟨2850,1042⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5198,5308342,5344852⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3101 3125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3950 1302 681 5198 486670602098441664 := approveClipFast 3950 1302 681 5198 83 843 3174 486670602098441664 (by decide +kernel)
theorem e5 : Band.Earn 3950 1162 581 5198 429621741390899376 := approveClipFast 3950 1162 581 5198 83 843 3284 429621741390899376 (by decide +kernel)
def r1 : Suite := ⟨⟨3950,1302,1050000,5198,6,697,357,622,681,581,1162,6⟩,689,691,624,12,11,1,16730,165701,2809144,513932,5040144,922093,168696,⟨2987,6,659,55,58,76,11,137,25,4006400510013,440,131⟩,⟨16323,6,659,80,288,189,17,303,61,29,780,219⟩,7503,2234,1248,97⟩
theorem ts1 : SoundFracSemi r1 3125 50850 9303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3101 3125 50850 9303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3101 3125 g0 g1 g0loss 135573827776575965856 486670602098441664 118585008069849085248 429621741390899376 g0ok g1ok g0lossok fp e0 e4 e2 e5 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1750,720⟩) 3101 3125 50850 9303 703125) 42 120205126570056657 := ⟨r1,75,340,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1750,720⟩) 3125 126822955798530764 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1750,720⟩) 3101 3125 50850 9303 703125) := schedule (strip auxSeed1 empty ⟨1750,720⟩) 3125 126822955798530764 1899026260172267 [⟨42,100000000,120205126570056657⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1750,720⟩) 3101 3125 50850 9303 703125) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 703125) 42 120205126570056657 := ⟨r1,75,340,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 126822955798530764 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 703125) := schedule (strip auxSeed1 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 126822955798530764 3799780478044869 [⟨42,100000000,120205126570056657⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 703125) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2850,1042⟩ (finish auxSeed1)) 3101 3125 50850 9303 703125) 42 120205126570056657 := ⟨r1,75,340,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2850,1042⟩ (finish auxSeed1)) 3125 126822955798530764 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2850,1042⟩ (finish auxSeed1)) 3101 3125 50850 9303 703125) := schedule (strip auxSeed1 ⟨2850,1042⟩ (finish auxSeed1)) 3125 126822955798530764 5700534695917471 [⟨42,100000000,120205126570056657⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2850,1042⟩ (finish auxSeed1)) 3101 3125 50850 9303 703125) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3101 3125 50850 9303 703125 126822955798530764 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1750,720⟩ sched1_0 (WindowCoverSemantic.more ⟨1750,720⟩ ⟨2850,1042⟩ sched1_1 (WindowCoverSemantic.last ⟨2850,1042⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4919,5173199,5208663⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3101 3125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 3950 1302 681 4919 450597435267138480 := approveClipFast 3950 1302 681 4919 83 843 3174 450597435267138480 (by decide +kernel)
theorem e7 : Band.Earn 3950 1162 581 4919 398069971021355832 := approveClipFast 3950 1162 581 4919 83 843 3284 398069971021355832 (by decide +kernel)
def r2 : Suite := ⟨⟨3950,1302,1050000,4919,6,690,350,622,681,581,1162,6⟩,686,690,624,12,11,0,17168,170061,2704101,494715,2674657,489328,89522,⟨3103,6,659,56,60,79,11,138,26,4006500520013,447,133⟩,⟨16957,6,659,80,308,196,17,309,62,30,786,220⟩,4214,1302,1237,131⟩
theorem ts2 : SoundFracSemi r2 3125 50850 9303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3101 3125 50850 9303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3101 3125 g0 g1 g0loss 135573827776575965856 450597435267138480 118585008069849085248 398069971021355832 g0ok g1ok g0lossok fp e0 e6 e2 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1750,720⟩) 3101 3125 50850 9303 637500) 39 137616767843236323 := ⟨r2,68,340,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1750,720⟩) 3125 145175911725948980 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1750,720⟩) 3101 3125 50850 9303 637500) := schedule (strip auxSeed2 empty ⟨1750,720⟩) 3125 145175911725948980 2359154388554944 [⟨39,100000000,137616767843236323⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1750,720⟩) 3101 3125 50850 9303 637500) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 637500) 39 137616767843236323 := ⟨r2,68,340,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 145175911725948980 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 637500) := schedule (strip auxSeed2 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 145175911725948980 4720455413561147 [⟨39,100000000,137616767843236323⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 637500) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2850,1042⟩ (finish auxSeed2)) 3101 3125 50850 9303 637500) 39 137616767843236323 := ⟨r2,68,340,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2850,1042⟩ (finish auxSeed2)) 3125 145175911725948980 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2850,1042⟩ (finish auxSeed2)) 3101 3125 50850 9303 637500) := schedule (strip auxSeed2 ⟨2850,1042⟩ (finish auxSeed2)) 3125 145175911725948980 7081756438567350 [⟨39,100000000,137616767843236323⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2850,1042⟩ (finish auxSeed2)) 3101 3125 50850 9303 637500) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3101 3125 50850 9303 637500 145175911725948980 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1750,720⟩ sched2_0 (WindowCoverSemantic.more ⟨1750,720⟩ ⟨2850,1042⟩ sched2_1 (WindowCoverSemantic.last ⟨2850,1042⟩ sched2_2))⟩
def g2 : Grid := ⟨3950,1184,2884,⟨1181188991,5344350952530,1823091732240,58175881746965376⟩,11830572104256⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4711,5062035,5096638⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3101 3125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3950 1302 685 1050000 135189534993173942976 := approveClipFast 3950 1302 685 1050000 83 843 3170 135189534993173942976 (by decide +kernel)
theorem e9 : Band.Earn 3950 1302 685 4711 422146306998163008 := approveClipFast 3950 1302 685 4711 83 843 3170 422146306998163008 (by decide +kernel)
theorem e10 : Band.Earn 3950 1184 592 1050000 121732897655650553352 := approveClipFast 3950 1184 592 1050000 111 843 3272 121732897655650553352 (by decide +kernel)
theorem e11 : Band.Earn 3950 1184 592 4711 384290479335498480 := approveClipFast 3950 1184 592 4711 111 843 3272 384290479335498480 (by decide +kernel)
def r3 : Suite := ⟨⟨3950,1302,1050000,4711,6,684,342,622,685,592,1184,6⟩,680,684,624,10,10,0,17670,175045,2446973,447673,2432106,444953,81404,⟨3429,6,659,64,57,87,11,146,27,3006300590013,497,149⟩,⟨18739,6,659,86,306,216,17,330,64,31,843,234⟩,4812,1444,1273,135⟩
theorem ts3 : SoundFracSemi r3 3125 50850 9303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3101 3125 50850 9303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3101 3125 g0 g2 g0loss 135189534993173942976 422146306998163008 121732897655650553352 384290479335498480 g0ok g2ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1750,720⟩) 3101 3125 50850 9303 581250) 36 157849772700731098 := ⟨r3,62,342,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1750,720⟩) 3125 167326286343245827 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1750,720⟩) 3101 3125 50850 9303 581250) := schedule (strip auxSeed3 empty ⟨1750,720⟩) 3125 167326286343245827 2980788519288421 [⟨36,100000000,157849772700731098⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1750,720⟩) 3101 3125 50850 9303 581250) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 581250) 36 157849772700731098 := ⟨r3,62,342,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 167326286343245827 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 581250) := schedule (strip auxSeed3 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 167326286343245827 5964289310957167 [⟨36,100000000,157849772700731098⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 581250) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2850,1042⟩ (finish auxSeed3)) 3101 3125 50850 9303 581250) 36 157849772700731098 := ⟨r3,62,342,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2850,1042⟩ (finish auxSeed3)) 3125 167326286343245827 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2850,1042⟩ (finish auxSeed3)) 3101 3125 50850 9303 581250) := schedule (strip auxSeed3 ⟨2850,1042⟩ (finish auxSeed3)) 3125 167326286343245827 8947790102625913 [⟨36,100000000,157849772700731098⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2850,1042⟩ (finish auxSeed3)) 3101 3125 50850 9303 581250) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3101 3125 50850 9303 581250 167326286343245827 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1750,720⟩ sched3_0 (WindowCoverSemantic.more ⟨1750,720⟩ ⟨2850,1042⟩ sched3_1 (WindowCoverSemantic.last ⟨2850,1042⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4479,4925866,4959416⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3101 3125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 3950 1302 675 1050000 136144253531446753608 := approveClipFast 3950 1302 675 1050000 83 843 3180 136144253531446753608 (by decide +kernel)
theorem e13 : Band.Earn 3950 1302 675 4479 395897351141741616 := approveClipFast 3950 1302 675 4479 83 843 3180 395897351141741616 (by decide +kernel)
theorem e14 : Band.Earn 3950 1184 592 4479 357357375796759344 := approveClipFast 3950 1184 592 4479 111 843 3272 357357375796759344 (by decide +kernel)
def r4 : Suite := ⟨⟨3950,1302,1050000,4479,6,677,340,622,675,592,1184,6⟩,673,677,624,9,8,0,17795,176291,2098960,384004,2098960,385540,70534,⟨3997,6,659,71,59,87,12,158,29,4006500660014,551,163⟩,⟨21846,6,659,98,294,190,20,344,72,35,929,266⟩,5487,1624,1340,142⟩
theorem ts4 : SoundFracSemi r4 3125 50850 9303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3101 3125 50850 9303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3101 3125 g0 g2 g0loss 136144253531446753608 395897351141741616 121732897655650553352 357357375796759344 g0ok g2ok g0lossok fp e12 e13 e10 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1750,720⟩) 3101 3125 50850 9303 515625) 35 190992450338364161 := ⟨r4,55,337,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1750,720⟩) 3125 201255176055081333 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1750,720⟩) 3101 3125 50850 9303 515625) := schedule (strip auxSeed4 empty ⟨1750,720⟩) 3125 201255176055081333 3236151424629552 [⟨35,100000000,190992450338364161⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1750,720⟩) 3101 3125 50850 9303 515625) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 515625) 35 190992450338364161 := ⟨r4,55,337,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 201255176055081333 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 515625) := schedule (strip auxSeed4 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 201255176055081333 6475247480879488 [⟨35,100000000,190992450338364161⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 515625) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2850,1042⟩ (finish auxSeed4)) 3101 3125 50850 9303 515625) 35 190992450338364161 := ⟨r4,55,337,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2850,1042⟩ (finish auxSeed4)) 3125 201255176055081333 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2850,1042⟩ (finish auxSeed4)) 3101 3125 50850 9303 515625) := schedule (strip auxSeed4 ⟨2850,1042⟩ (finish auxSeed4)) 3125 201255176055081333 9714343537129423 [⟨35,100000000,190992450338364161⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2850,1042⟩ (finish auxSeed4)) 3101 3125 50850 9303 515625) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3101 3125 50850 9303 515625 201255176055081333 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1750,720⟩ sched4_0 (WindowCoverSemantic.more ⟨1750,720⟩ ⟨2850,1042⟩ sched4_1 (WindowCoverSemantic.last ⟨2850,1042⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4357,4848443,4881394⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3101 3125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 3950 1302 667 1050000 136852414979693004216 := approveClipFast 3950 1302 667 1050000 111 843 3188 136852414979693004216 (by decide +kernel)
theorem e16 : Band.Earn 3950 1302 667 4357 382736098275416280 := approveClipFast 3950 1302 667 4357 111 843 3188 382736098275416280 (by decide +kernel)
theorem e17 : Band.Earn 3950 1184 592 4357 343194278246215488 := approveClipFast 3950 1184 592 4357 111 843 3272 343194278246215488 (by decide +kernel)
def r5 : Suite := ⟨⟨3950,1302,1050000,4357,6,672,339,621,667,592,1184,7⟩,668,672,623,8,8,0,17766,176008,1900251,347650,1900251,350745,64168,⟨4415,6,659,78,59,85,13,163,31,4006500720016,592,177⟩,⟨24130,6,659,100,329,228,19,374,73,35,971,271⟩,6008,1798,1390,147⟩
theorem ts5 : SoundFracSemi r5 3125 50850 9303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3101 3125 50850 9303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3101 3125 g0 g2 g0loss 136852414979693004216 382736098275416280 121732897655650553352 343194278246215488 g0ok g2ok g0lossok fp e15 e16 e10 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1750,720⟩) 3101 3125 50850 9303 478125) 34 221429896475697173 := ⟨r5,51,333,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1750,720⟩) 3125 232570458264368807 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1750,720⟩) 3101 3125 50850 9303 478125) := schedule (strip auxSeed5 empty ⟨1750,720⟩) 3125 232570458264368807 3521536580000382 [⟨34,100000000,221429896475697173⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1750,720⟩) 3101 3125 50850 9303 478125) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 478125) 34 221429896475697173 := ⟨r5,51,333,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 232570458264368807 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 478125) := schedule (strip auxSeed5 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 232570458264368807 7046277468639379 [⟨34,100000000,221429896475697173⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 478125) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2850,1042⟩ (finish auxSeed5)) 3101 3125 50850 9303 478125) 34 221429896475697173 := ⟨r5,51,333,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2850,1042⟩ (finish auxSeed5)) 3125 232570458264368807 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2850,1042⟩ (finish auxSeed5)) 3101 3125 50850 9303 478125) := schedule (strip auxSeed5 ⟨2850,1042⟩ (finish auxSeed5)) 3125 232570458264368807 10571018357278376 [⟨34,100000000,221429896475697173⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2850,1042⟩ (finish auxSeed5)) 3101 3125 50850 9303 478125) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3101 3125 50850 9303 478125 232570458264368807 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1750,720⟩ sched5_0 (WindowCoverSemantic.more ⟨1750,720⟩ ⟨2850,1042⟩ sched5_1 (WindowCoverSemantic.last ⟨2850,1042⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4213,4751291,4783489⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3101 3125 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 3950 1302 667 4213 363942271167192792 := approveClipFast 3950 1302 667 4213 111 843 3188 363942271167192792 (by decide +kernel)
theorem e19 : Band.Earn 3950 1184 592 4213 326477179498032576 := approveClipFast 3950 1184 592 4213 111 843 3272 326477179498032576 (by decide +kernel)
def r6 : Suite := ⟨⟨3950,1302,1050000,4213,6,667,334,621,667,592,1184,7⟩,663,667,623,8,7,0,18079,179118,1686498,308544,1686498,314597,57555,⟨4975,6,659,79,67,107,12,172,33,4007300730016,607,183⟩,⟨27189,6,659,110,325,199,22,376,83,40,1033,301⟩,6207,1872,1451,153⟩
theorem ts6 : SoundFracSemi r6 3125 50850 9303 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3101 3125 50850 9303 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3101 3125 g0 g2 g0loss 136852414979693004216 363942271167192792 121732897655650553352 326477179498032576 g0ok g2ok g0lossok fp e15 e18 e10 e19 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1750,720⟩) 3101 3125 50850 9303 431250) 32 248329123345726765 := ⟨r6,46,333,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1750,720⟩) 3125 261558049772099176 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1750,720⟩) 3101 3125 50850 9303 431250) := schedule (strip auxSeed6 empty ⟨1750,720⟩) 3125 261558049772099176 4201404704552867 [⟨32,100000000,248329123345726765⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1750,720⟩) 3101 3125 50850 9303 431250) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 431250) 32 248329123345726765 := ⟨r6,46,333,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 261558049772099176 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 431250) := schedule (strip auxSeed6 ⟨1750,720⟩ ⟨2850,1042⟩) 3125 261558049772099176 8406632341817997 [⟨32,100000000,248329123345726765⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1750,720⟩ ⟨2850,1042⟩) 3101 3125 50850 9303 431250) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2850,1042⟩ (finish auxSeed6)) 3101 3125 50850 9303 431250) 32 248329123345726765 := ⟨r6,46,333,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2850,1042⟩ (finish auxSeed6)) 3125 261558049772099176 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2850,1042⟩ (finish auxSeed6)) 3101 3125 50850 9303 431250) := schedule (strip auxSeed6 ⟨2850,1042⟩ (finish auxSeed6)) 3125 261558049772099176 12611859979083128 [⟨32,100000000,248329123345726765⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2850,1042⟩ (finish auxSeed6)) 3101 3125 50850 9303 431250) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3101 3125 50850 9303 431250 261558049772099176 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1750,720⟩ sched6_0 (WindowCoverSemantic.more ⟨1750,720⟩ ⟨2850,1042⟩ sched6_1 (WindowCoverSemantic.last ⟨2850,1042⟩ sched6_2))⟩
def stops : List Stop := [⟨806250,157990347761148821,107907603453654890⟩,⟨703125,139074995416272947,126822955798530764⟩,⟨637500,120722039488854731,145175911725948980⟩,⟨581250,98571664871557884,167326286343245827⟩,⟨515625,64642775159722378,201255176055081333⟩,⟨478125,33327492950434904,232570458264368807⟩,⟨431250,4339901442704535,261558049772099176⟩]
theorem gate : doorsSemantic d0 3101 3125 50850 9303 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨453232412014281540985,348146081111350693,1001126,[]⟩
theorem fit : fitAllPlus d0 g0loss 3101 3125 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3125 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20982],[41640,39736],[51992,50796,40779],[59882,58986,52154,41890],[64086,63305,57517,49575,36306],[67194,66484,61307,54507,44453,34085],[70122,69472,64778,58800,50545,43230,34432]],[(0,431250),(431250,47749),(478999,47749),(526748,47749),(574497,6753),(581250,40996),(622246,15254),(637500,32495),(669995,15254),(685249,32495),(717744,47749),(765493,47749),(813242,47749),(860991,47749),(908740,190996),(1099736,2130951931)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3101 3125 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3101 3125 50850 9303 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3101to3125

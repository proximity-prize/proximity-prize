import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3526to3550
theorem fp : FracPrice 3526 51275 10578 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3902,1286,2868,⟨1352039360,6116351302040,2260511664320,64027350198256032⟩,13356096192180⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 63261132490746192
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1190000,577032,577032⟩
def g1 : Grid := ⟨3902,1144,2845,⟨1093663899,4875085683474,1631904880892,52749388434446592⟩,10829192959080⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,4946,5779185,5814555⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3526 3550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3902 1286 675 1190000 146002922720687569032 := approveClipFast 3902 1286 675 1190000 45 892 3115 146002922720687569032 (by decide +kernel)
theorem e1 : Band.Earn 3902 1286 675 4946 433180671652837008 := approveClipFast 3902 1286 675 4946 46 892 3115 433180671652837008 (by decide +kernel)
theorem e2 : Band.Earn 3902 1144 572 1190000 127420955118899727048 := approveClipFast 3902 1144 572 1190000 95 740 3248 127420955118899727048 (by decide +kernel)
theorem e3 : Band.Earn 3902 1144 572 4946 382559476968830808 := approveClipFast 3902 1144 572 4946 95 740 3248 382559476968830808 (by decide +kernel)
def r0 : Suite := ⟨⟨3902,1286,1190000,4946,5,676,339,610,675,572,1144,6⟩,669,671,611,12,11,1,14145,166175,2690846,555119,5022489,1036136,213754,⟨3005,6,651,55,59,77,11,134,26,4006400510077,437,131⟩,⟨14564,6,651,76,268,187,16,274,61,187,727,211⟩,7755,2326,1157,89⟩
theorem ts0 : SoundFracSemi r0 3550 51275 10578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3526 3550 51275 10578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3526 3550 g0 g1 g0loss 146002922720687569032 433180671652837008 127420955118899727048 382559476968830808 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1729,710⟩) 3526 3550 51275 10578 702900) 43 115282297973607279 := ⟨r0,66,337,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1729,710⟩) 3550 121545053383223897 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1729,710⟩) 3526 3550 51275 10578 702900) := schedule (strip auxSeed0 empty ⟨1729,710⟩) 3550 121545053383223897 1719557664576763 [⟨43,100000000,115282297973607279⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1729,710⟩) 3526 3550 51275 10578 702900) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 702900) 43 115282297973607279 := ⟨r0,66,337,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 121545053383223897 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 702900) := schedule (strip auxSeed0 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 121545053383223897 3439115328515243 [⟨43,100000000,115282297973607279⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 702900) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2815,1028⟩ (finish auxSeed0)) 3526 3550 51275 10578 702900) 43 115282297973607279 := ⟨r0,66,337,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2815,1028⟩ (finish auxSeed0)) 3550 121545053383223897 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2815,1028⟩ (finish auxSeed0)) 3526 3550 51275 10578 702900) := schedule (strip auxSeed0 ⟨2815,1028⟩ (finish auxSeed0)) 3550 121545053383223897 5160256378884604 [⟨43,100000000,115282297973607279⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2815,1028⟩ (finish auxSeed0)) 3526 3550 51275 10578 702900) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3526 3550 51275 10578 702900 121545053383223897 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1729,710⟩ sched0_0 (WindowCoverSemantic.more ⟨1729,710⟩ ⟨2815,1028⟩ sched0_1 (WindowCoverSemantic.last ⟨2815,1028⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,4722,5647379,5681851⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3526 3550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3902 1286 667 1190000 146820371518742079024 := approveClipFast 3902 1286 667 1190000 53 883 3123 146820371518742079024 (by decide +kernel)
theorem e5 : Band.Earn 3902 1286 667 4722 408620159875065312 := approveClipFast 3902 1286 667 4722 54 883 3123 408620159875065312 (by decide +kernel)
theorem e6 : Band.Earn 3902 1144 572 4722 358546562263009368 := approveClipFast 3902 1144 572 4722 95 740 3248 358546562263009368 (by decide +kernel)
def r1 : Suite := ⟨⟨3902,1286,1190000,4722,5,670,337,610,667,572,1144,6⟩,663,665,611,11,10,1,14249,167397,2366867,488283,4476886,923578,190533,⟨3416,6,651,59,62,86,11,146,27,4006600560086,479,139⟩,⟨16558,6,651,82,278,174,18,292,65,174,781,227⟩,8745,2538,1205,92⟩
theorem ts1 : SoundFracSemi r1 3550 51275 10578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3526 3550 51275 10578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3526 3550 g0 g1 g0loss 146820371518742079024 408620159875065312 127420955118899727048 358546562263009368 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1729,710⟩) 3526 3550 51275 10578 639000) 41 134212844168631262 := ⟨r1,60,333,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1729,710⟩) 3550 140745522016282939 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1729,710⟩) 3526 3550 51275 10578 639000) := schedule (strip auxSeed1 empty ⟨1729,710⟩) 3550 140745522016282939 1977092108024336 [⟨41,100000000,134212844168631262⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1729,710⟩) 3526 3550 51275 10578 639000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 639000) 41 134212844168631262 := ⟨r1,60,333,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 140745522016282939 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 639000) := schedule (strip auxSeed1 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 140745522016282939 3954184215314793 [⟨41,100000000,134212844168631262⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 639000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2815,1028⟩ (finish auxSeed1)) 3526 3550 51275 10578 639000) 41 134212844168631262 := ⟨r1,60,333,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2815,1028⟩ (finish auxSeed1)) 3550 140745522016282939 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2815,1028⟩ (finish auxSeed1)) 3526 3550 51275 10578 639000) := schedule (strip auxSeed1 ⟨2815,1028⟩ (finish auxSeed1)) 3550 140745522016282939 5933096849407544 [⟨41,100000000,134212844168631262⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2815,1028⟩ (finish auxSeed1)) 3526 3550 51275 10578 639000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3526 3550 51275 10578 639000 140745522016282939 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1729,710⟩ sched1_0 (WindowCoverSemantic.more ⟨1729,710⟩ ⟨2815,1028⟩ sched1_1 (WindowCoverSemantic.last ⟨2815,1028⟩ sched1_2))⟩
def g2 : Grid := ⟨3902,1132,2842,⟨1072808793,4776083877852,1584417480786,51830319084042240⟩,10616732141760⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,4546,5534706,5568411⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3526 3550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3902 1286 665 1190000 147089623255837660656 := approveClipFast 3902 1286 665 1190000 68 870 3136 147089623255837660656 (by decide +kernel)
theorem e8 : Band.Earn 3902 1286 665 4546 387832668176943576 := approveClipFast 3902 1286 665 4546 69 870 3136 387832668176943576 (by decide +kernel)
theorem e9 : Band.Earn 3902 1132 566 1190000 125539642775709833112 := approveClipFast 3902 1132 566 1190000 94 730 3257 125539642775709833112 (by decide +kernel)
theorem e10 : Band.Earn 3902 1132 566 4546 334824560131157784 := approveClipFast 3902 1132 566 4546 94 730 3257 334824560131157784 (by decide +kernel)
def r2 : Suite := ⟨⟨3902,1286,1190000,4546,5,665,333,610,665,566,1132,6⟩,661,665,611,11,10,0,14457,169841,2284752,471343,2284752,517561,106772,⟨3539,6,651,60,63,89,11,150,28,4006900560089,483,143⟩,⟨17153,6,651,83,287,199,17,301,66,199,796,230⟩,4678,1386,1204,121⟩
theorem ts2 : SoundFracSemi r2 3550 51275 10578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3526 3550 51275 10578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3526 3550 g0 g2 g0loss 147089623255837660656 387832668176943576 125539642775709833112 334824560131157784 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1729,710⟩) 3526 3550 51275 10578 585750) 39 153368198519402336 := ⟨r2,55,332,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1729,710⟩) 3550 160700561648700279 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1729,710⟩) 3526 3550 51275 10578 585750) := schedule (strip auxSeed2 empty ⟨1729,710⟩) 3550 160700561648700279 2288731251551672 [⟨39,100000000,153368198519402336⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1729,710⟩) 3526 3550 51275 10578 585750) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 585750) 39 153368198519402336 := ⟨r2,55,332,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 160700561648700279 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 585750) := schedule (strip auxSeed2 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 160700561648700279 4577462502253788 [⟨39,100000000,153368198519402336⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 585750) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2815,1028⟩ (finish auxSeed2)) 3526 3550 51275 10578 585750) 39 153368198519402336 := ⟨r2,55,332,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2815,1028⟩ (finish auxSeed2)) 3550 160700561648700279 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2815,1028⟩ (finish auxSeed2)) 3526 3550 51275 10578 585750) := schedule (strip auxSeed2 ⟨2815,1028⟩ (finish auxSeed2)) 3550 160700561648700279 6868301240295408 [⟨39,100000000,153368198519402336⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2815,1028⟩ (finish auxSeed2)) 3526 3550 51275 10578 585750) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3526 3550 51275 10578 585750 160700561648700279 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1729,710⟩ sched2_0 (WindowCoverSemantic.more ⟨1729,710⟩ ⟨2815,1028⟩ sched2_1 (WindowCoverSemantic.last ⟨2815,1028⟩ sched2_2))⟩
def g3 : Grid := ⟨3902,1140,2843,⟨1086694653,4841981420276,1615980139510,52442429679982848⟩,10749254969664⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4357,5403577,5436390⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3526 3550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3902 1286 655 1190000 148093091896434993072 := approveClipFast 3902 1286 655 1190000 72 865 3141 148093091896434993072 (by decide +kernel)
theorem e12 : Band.Earn 3902 1286 655 4357 367772383357976952 := approveClipFast 3902 1286 655 4357 74 865 3141 367772383357976952 (by decide +kernel)
theorem e13 : Band.Earn 3902 1140 570 1190000 126794139655705278912 := approveClipFast 3902 1140 570 1190000 94 736 3252 126794139655705278912 (by decide +kernel)
theorem e14 : Band.Earn 3902 1140 570 4357 317902544498510712 := approveClipFast 3902 1140 570 4357 95 736 3252 317902544498510712 (by decide +kernel)
def r3 : Suite := ⟨⟨3902,1286,1190000,4357,5,659,332,610,655,570,1140,6⟩,656,659,611,9,9,0,14509,170451,2020590,416846,1800570,371456,76631,⟨4002,6,651,70,61,87,12,154,30,4006600650087,544,161⟩,⟨19395,6,651,90,292,224,17,327,68,224,864,246⟩,4820,1428,1253,141⟩
theorem ts3 : SoundFracSemi r3 3550 51275 10578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3526 3550 51275 10578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3526 3550 g0 g3 g0loss 148093091896434993072 367772383357976952 126794139655705278912 317902544498510712 g0ok g3ok g0lossok fp e11 e12 e13 e14 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1729,710⟩) 3526 3550 51275 10578 521850) 37 190619656104199313 := ⟨r3,49,327,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1729,710⟩) 3550 199126782545899512 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1729,710⟩) 3526 3550 51275 10578 521850) := schedule (strip auxSeed3 empty ⟨1729,710⟩) 3550 199126782545899512 2669463480450995 [⟨37,100000000,190619656104199313⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1729,710⟩) 3526 3550 51275 10578 521850) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 521850) 37 190619656104199313 := ⟨r3,49,327,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 199126782545899512 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 521850) := schedule (strip auxSeed3 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 199126782545899512 5338926959911110 [⟨37,100000000,190619656104199313⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 521850) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2815,1028⟩ (finish auxSeed3)) 3526 3550 51275 10578 521850) 37 190619656104199313 := ⟨r3,49,327,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2815,1028⟩ (finish auxSeed3)) 3550 199126782545899512 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2815,1028⟩ (finish auxSeed3)) 3526 3550 51275 10578 521850) := schedule (strip auxSeed3 ⟨2815,1028⟩ (finish auxSeed3)) 3550 199126782545899512 8010848508873490 [⟨37,100000000,190619656104199313⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2815,1028⟩ (finish auxSeed3)) 3526 3550 51275 10578 521850) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3526 3550 51275 10578 521850 199126782545899512 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1729,710⟩ sched3_0 (WindowCoverSemantic.more ⟨1729,710⟩ ⟨2815,1028⟩ sched3_1 (WindowCoverSemantic.last ⟨2815,1028⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4239,5315781,5347996⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3526 3550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 3902 1286 651 1190000 148535668476771796152 := approveClipFast 3902 1286 651 1190000 83 856 3150 148535668476771796152 (by decide +kernel)
theorem e16 : Band.Earn 3902 1286 651 4239 354488664736129536 := approveClipFast 3902 1286 651 4239 84 856 3150 354488664736129536 (by decide +kernel)
theorem e17 : Band.Earn 3902 1140 570 4239 305315123159372328 := approveClipFast 3902 1140 570 4239 95 736 3252 305315123159372328 (by decide +kernel)
def r4 : Suite := ⟨⟨3902,1286,1190000,4239,5,654,329,609,651,570,1140,6⟩,651,654,610,9,8,0,14589,171392,1819840,375431,1631250,336525,69425,⟨4443,6,651,71,67,96,12,164,31,4007200670096,563,165⟩,⟨21535,6,651,97,294,224,18,342,72,224,921,264⟩,5054,1482,1303,146⟩
theorem ts4 : SoundFracSemi r4 3550 51275 10578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3526 3550 51275 10578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3526 3550 g0 g3 g0loss 148535668476771796152 354488664736129536 126794139655705278912 305315123159372328 g0ok g3ok g0lossok fp e15 e16 e13 e17 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1729,710⟩) 3526 3550 51275 10578 479250) 36 211182243823279980 := ⟨r4,45,325,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1729,710⟩) 3550 220374463597051902 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1729,710⟩) 3526 3550 51275 10578 479250) := schedule (strip auxSeed4 empty ⟨1729,710⟩) 3550 220374463597051902 2891808976749788 [⟨36,100000000,211182243823279980⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1729,710⟩) 3526 3550 51275 10578 479250) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 479250) 36 211182243823279980 := ⟨r4,45,325,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 220374463597051902 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 479250) := schedule (strip auxSeed4 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 220374463597051902 5783617952426162 [⟨36,100000000,211182243823279980⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 479250) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2815,1028⟩ (finish auxSeed4)) 3526 3550 51275 10578 479250) 36 211182243823279980 := ⟨r4,45,325,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2815,1028⟩ (finish auxSeed4)) 3550 220374463597051902 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2815,1028⟩ (finish auxSeed4)) 3526 3550 51275 10578 479250) := schedule (strip auxSeed4 ⟨2815,1028⟩ (finish auxSeed4)) 3550 220374463597051902 8678089735630784 [⟨36,100000000,211182243823279980⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2815,1028⟩ (finish auxSeed4)) 3526 3550 51275 10578 479250) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3526 3550 51275 10578 479250 220374463597051902 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1729,710⟩ sched4_0 (WindowCoverSemantic.more ⟨1729,710⟩ ⟨2815,1028⟩ sched4_1 (WindowCoverSemantic.last ⟨2815,1028⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4129,5229418,5261045⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3526 3550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 3902 1286 645 1190000 149145486502377725928 := approveClipFast 3902 1286 645 1190000 86 853 3153 149145486502377725928 (by decide +kernel)
theorem e19 : Band.Earn 3902 1286 645 4129 342644049165230280 := approveClipFast 3902 1286 645 4129 87 853 3153 342644049165230280 (by decide +kernel)
theorem e20 : Band.Earn 3902 1144 572 4129 294976658599830288 := approveClipFast 3902 1144 572 4129 95 740 3248 294976658599830288 (by decide +kernel)
def r5 : Suite := ⟨⟨3902,1286,1190000,4129,5,650,328,609,645,572,1144,7⟩,647,650,610,8,7,0,14641,172002,1621500,334514,1463791,301979,62298,⟨4986,6,651,78,68,107,12,171,34,4007500720107,600,181⟩,⟨24169,6,651,106,294,250,18,357,77,250,990,287⟩,5531,1670,1362,153⟩
theorem ts5 : SoundFracSemi r5 3550 51275 10578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3526 3550 51275 10578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3526 3550 g0 g1 g0loss 149145486502377725928 342644049165230280 127420955118899727048 294976658599830288 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1729,710⟩) 3526 3550 51275 10578 436650) 35 249017365518750619 := ⟨r5,41,322,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1729,710⟩) 3550 258972210976147060 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1729,710⟩) 3526 3550 51275 10578 436650) := schedule (strip auxSeed5 empty ⟨1729,710⟩) 3550 258972210976147060 3139549041909015 [⟨35,100000000,249017365518750619⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1729,710⟩) 3526 3550 51275 10578 436650) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 436650) 35 249017365518750619 := ⟨r5,41,322,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 258972210976147060 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 436650) := schedule (strip auxSeed5 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 258972210976147060 6279098082652658 [⟨35,100000000,249017365518750619⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 436650) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2815,1028⟩ (finish auxSeed5)) 3526 3550 51275 10578 436650) 35 249017365518750619 := ⟨r5,41,322,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2815,1028⟩ (finish auxSeed5)) 3550 258972210976147060 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2815,1028⟩ (finish auxSeed5)) 3526 3550 51275 10578 436650) := schedule (strip auxSeed5 ⟨2815,1028⟩ (finish auxSeed5)) 3550 258972210976147060 9421538052531424 [⟨35,100000000,249017365518750619⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2815,1028⟩ (finish auxSeed5)) 3526 3550 51275 10578 436650) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3526 3550 51275 10578 436650 258972210976147060 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1729,710⟩ sched5_0 (WindowCoverSemantic.more ⟨1729,710⟩ ⟨2815,1028⟩ sched5_1 (WindowCoverSemantic.last ⟨2815,1028⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4102,5207512,5238990⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3526 3550 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3902 1286 643 1190000 149343907446433666584 := approveClipFast 3902 1286 643 1190000 86 853 3153 149343907446433666584 (by decide +kernel)
theorem e22 : Band.Earn 3902 1286 643 4102 339868623145605840 := approveClipFast 3902 1286 643 4102 87 853 3153 339868623145605840 (by decide +kernel)
theorem e23 : Band.Earn 3902 1144 572 4102 292082244773682168 := approveClipFast 3902 1144 572 4102 95 740 3248 292082244773682168 (by decide +kernel)
def r6 : Suite := ⟨⟨3902,1286,1190000,4102,5,649,328,609,643,572,1144,7⟩,646,649,610,8,7,0,14641,172002,1571541,324207,1421536,293262,60499,⟨5145,6,651,78,70,111,12,173,34,4007700720111,605,181⟩,⟨24937,6,651,107,302,258,18,364,78,258,1003,290⟩,5596,1674,1379,155⟩
theorem ts6 : SoundFracSemi r6 3550 51275 10578 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3526 3550 51275 10578 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3526 3550 g0 g1 g0loss 149343907446433666584 339868623145605840 127420955118899727048 292082244773682168 g0ok g1ok g0lossok fp e21 e22 e2 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1729,710⟩) 3526 3550 51275 10578 426000) 35 255978560184135431 := ⟨r6,40,321,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1729,710⟩) 3550 265933405641531872 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1729,710⟩) 3526 3550 51275 10578 426000) := schedule (strip auxSeed6 empty ⟨1729,710⟩) 3550 265933405641531872 3139549041909015 [⟨35,100000000,255978560184135431⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1729,710⟩) 3526 3550 51275 10578 426000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 426000) 35 255978560184135431 := ⟨r6,40,321,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 265933405641531872 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 426000) := schedule (strip auxSeed6 ⟨1729,710⟩ ⟨2815,1028⟩) 3550 265933405641531872 6279098082652658 [⟨35,100000000,255978560184135431⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1729,710⟩ ⟨2815,1028⟩) 3526 3550 51275 10578 426000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2815,1028⟩ (finish auxSeed6)) 3526 3550 51275 10578 426000) 35 255978560184135431 := ⟨r6,40,321,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2815,1028⟩ (finish auxSeed6)) 3550 265933405641531872 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2815,1028⟩ (finish auxSeed6)) 3526 3550 51275 10578 426000) := schedule (strip auxSeed6 ⟨2815,1028⟩ (finish auxSeed6)) 3550 265933405641531872 9421538052531424 [⟨35,100000000,255978560184135431⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2815,1028⟩ (finish auxSeed6)) 3526 3550 51275 10578 426000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3526 3550 51275 10578 426000 265933405641531872 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1729,710⟩ sched6_0 (WindowCoverSemantic.more ⟨1729,710⟩ ⟨2815,1028⟩ sched6_1 (WindowCoverSemantic.last ⟨2815,1028⟩ sched6_2))⟩
def stops : List Stop := [⟨702900,144517739135995814,121545053383223897⟩,⟨639000,125317270502936772,140745522016282939⟩,⟨585750,105362230870519432,160700561648700279⟩,⟨521850,66936009973320199,199126782545899512⟩,⟨479250,45688328922167809,220374463597051902⟩,⟨436650,7090581543072651,258972210976147060⟩,⟨426000,129386877687839,265933405641531872⟩]
theorem gate : doorsSemantic d0 3526 3550 51275 10578 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨439571279324534536357,341853131526360247,1001140,[]⟩
theorem fit : fitAllPlus d0 g0loss 3526 3550 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3550 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[6402],[25010,24855],[46759,46715,44189],[53142,53107,51185,36169],[61860,61834,60434,51136,44123],[65557,65534,64291,56324,50762,35415],[68759,68739,67612,60548,55835,44402,34960]],[(0,426000),(426000,10650),(436650,37099),(473749,10650),(484399,37099),(521498,10650),(532148,37099),(569247,10650),(579897,5853),(585750,31246),(616996,10650),(627646,11354),(639000,25745),(664745,22004),(686749,26097),(712846,21652),(734498,26097),(760595,47749),(808344,47397),(855741,47749),(903490,47749),(951239,58399),(1009638,84848),(1094486,2130961681)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3526 3550 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3526 3550 51275 10578 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3526to3550

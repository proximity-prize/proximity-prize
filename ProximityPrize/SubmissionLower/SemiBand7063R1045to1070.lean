import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1045to1070
theorem fp : FracPrice 1045 48794 3135 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,229900,589083,589083⟩
def g1 : Grid := ⟨4260,1402,3131,⟨1754382240,8663014411038,3197989476396,99039350367343152⟩,18923120662524⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 97857997407119400
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4700,2189062,2226067⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1045 1070 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4260 1402 890 229900 35560395454256257680 := approveClipFast 4260 1402 890 229900 37 1485 3268 35560395454256257680 (by decide +kernel)
theorem e1 : Band.Earn 4260 1402 890 4700 466530685090667280 := approveClipFast 4260 1402 890 4700 37 1485 3268 466530685090667280 (by decide +kernel)
theorem e2 : Band.Earn 4260 1402 701 229900 40689573926263810056 := approveClipFast 4260 1402 701 229900 112 918 3457 40689573926263810056 (by decide +kernel)
theorem e3 : Band.Earn 4260 1402 701 4700 565786198928712456 := approveClipFast 4260 1402 701 4700 112 918 3457 565786198928712456 (by decide +kernel)
def r0 : Suite := ⟨⟨4260,1402,229900,4700,16,854,411,694,890,701,1402,5⟩,842,854,697,10,9,0,3291,197360,3452558,221825,3249884,208804,13415,⟨3040,6,710,68,46,68,12,130,28,3005300610068,496,153⟩,⟨47305,6,710,126,660,312,32,855,108,54,1608,358⟩,4529,1402,1948,168⟩
theorem ts0 : SoundFracSemi r0 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1045 1070 g1 g1 g1loss 35560395454256257680 466530685090667280 40689573926263810056 565786198928712456 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨260,86⟩) 1045 1070 48794 3135 513600) 16 134793214731762094 := ⟨r0,160,443,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨260,86⟩) 1070 176461130584764931 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨260,86⟩) 1045 1070 48794 3135 513600) := schedule (strip auxSeed0 empty ⟨260,86⟩) 1070 176461130584764931 498846803905978 [⟨16,100000000,134793214731762094⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨260,86⟩) 1045 1070 48794 3135 513600) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 845 229900 27431228797402531032 := approveClipFast 4000 1316 845 229900 30 1423 3059 27431228797402531032 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 845 4700 370897355179852632 := approveClipFast 4000 1316 845 4700 30 1423 3059 370897355179852632 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 229900 31635292495375313568 := approveClipFast 4000 1316 658 229900 105 862 3246 31635292495375313568 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4700 452601575460535968 := approveClipFast 4000 1316 658 4700 105 862 3246 452601575460535968 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,229900,4700,16,810,455,651,845,658,1316,5⟩,798,810,656,9,9,0,3266,128431,2586505,166182,2454738,157716,10133,⟨3357,6,667,71,49,74,12,135,29,3005400650071,522,159⟩,⟨52243,6,667,132,714,312,32,855,108,54,1644,370⟩,4852,1478,2114,182⟩
theorem ts1 : SoundFracSemi r1 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1045 1070 g0 g0 g0loss 27431228797402531032 370897355179852632 31635292495375313568 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1045 1070 48794 3135 513600) 22 162392341719491875 := ⟨r1,159,355,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,229900,4700,16,810,389,651,845,658,1316,5⟩,798,810,654,10,9,0,2861,171458,3084159,198156,2911076,187035,12016,⟨2815,6,667,64,46,63,12,126,26,3005100580063,471,145⟩,⟨43813,6,667,121,645,312,32,855,108,54,1578,348⟩,4267,1316,1935,167⟩
theorem ts2 : SoundFracSemi r2 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1045 1070 g0 g0 g0loss 27431228797402531032 370897355179852632 31635292495375313568 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1045 1070 48794 3135 513600) 17 124857852677993679 := ⟨r2,159,421,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1070 176461130584764931 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1045 1070 48794 3135 513600) := schedule (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1070 176461130584764931 45180803756643476 [⟨22,22018607,162392341719491875⟩,⟨17,100000000,124857852677993679⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1045 1070 48794 3135 513600) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 1045 1070 48794 3135 513600 176461130584764931 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨260,86⟩ sched0_0 (WindowCoverSemantic.last ⟨260,86⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4700,2189062,2226067⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1045 1070 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4260,1402,229900,4700,16,854,411,726,890,701,1402,5⟩,842,854,729,8,7,0,3827,229709,2707622,173963,2601242,167129,10737,⟨3876,6,710,83,48,75,13,145,31,3005400750075,592,183⟩,⟨60320,6,710,145,673,312,32,855,108,54,1722,396⟩,5748,1778,2200,189⟩
theorem ts3 : SoundFracSemi r3 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1045 1070 g1 g1 g1loss 35560395454256257680 466530685090667280 40689573926263810056 565786198928712456 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨260,86⟩) 1045 1070 48794 3135 410880) 16 201424966957843613 := ⟨r3,128,443,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨260,86⟩) 1070 242312297557061970 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨260,86⟩) 1045 1070 48794 3135 410880) := schedule (strip auxSeed1 empty ⟨260,86⟩) 1070 242312297557061970 498846803905978 [⟨16,100000000,201424966957843613⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨260,86⟩) 1045 1070 48794 3135 410880) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,229900,4700,16,810,439,682,845,658,1316,5⟩,798,810,686,7,7,0,3498,166635,2137479,137332,2066254,132756,8529,⟨4062,6,667,87,48,79,13,148,32,3005400780076,616,191⟩,⟨63218,6,667,146,754,312,32,855,108,54,1728,398⟩,6083,1886,2325,198⟩
theorem ts4 : SoundFracSemi r4 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1045 1070 g0 g0 g0loss 27431228797402531032 370897355179852632 31635292495375313568 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨260,86⟩ (finish auxSeed1)) 1045 1070 48794 3135 410880) 21 231337721773026236 := ⟨r4,128,371,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,229900,4700,16,810,389,682,845,658,1316,5⟩,798,810,685,8,7,0,3348,200781,2435155,156458,2344704,150646,9678,⟨3566,6,667,78,47,70,13,142,30,3005300700070,559,173⟩,⟨55490,6,667,139,647,312,32,855,108,54,1686,384⟩,5363,1660,2178,186⟩
theorem ts5 : SoundFracSemi r5 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1045 1070 g0 g0 g0loss 27431228797402531032 370897355179852632 31635292495375313568 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨260,86⟩ (finish auxSeed1)) 1045 1070 48794 3135 410880) 17 184263711526103881 := ⟨r5,128,421,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨260,86⟩ (finish auxSeed1)) 1070 242312297557061970 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨260,86⟩ (finish auxSeed1)) 1045 1070 48794 3135 410880) := schedule (strip auxSeed1 ⟨260,86⟩ (finish auxSeed1)) 1070 242312297557061970 51626111880830313 [⟨21,18350701,231337721773026236⟩,⟨17,100000000,184263711526103881⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨260,86⟩ (finish auxSeed1)) 1045 1070 48794 3135 410880) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1045 1070 48794 3135 410880 242312297557061970 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨260,86⟩ sched1_0 (WindowCoverSemantic.last ⟨260,86⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4700,2189062,2226067⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 1045 1070 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4260,1402,229900,4700,16,854,411,731,890,701,1402,5⟩,842,854,734,7,6,0,3914,234948,2591043,166473,2499733,160607,10318,⟨4050,6,710,92,45,78,13,147,32,3005100830076,642,201⟩,⟨63034,6,710,153,615,312,32,855,108,54,1770,412⟩,6407,2006,2249,192⟩
theorem ts6 : SoundFracSemi r6 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1045 1070 g1 g1 g1loss 35560395454256257680 466530685090667280 40689573926263810056 565786198928712456 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨260,86⟩) 1045 1070 48794 3135 394830) 16 229674801189470995 := ⟨r6,123,443,t6,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨260,86⟩) 1070 263745352135193339 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨260,86⟩) 1045 1070 48794 3135 394830) := schedule (strip auxSeed2 empty ⟨260,86⟩) 1070 263745352135193339 498846803905978 [⟨16,100000000,229674801189470995⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨260,86⟩) 1045 1070 48794 3135 394830) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,229900,4700,16,810,455,687,845,658,1316,5⟩,798,810,691,7,6,0,3366,160287,1954294,125562,1899995,122074,7843,⟨4443,6,667,88,52,76,14,156,33,3005900790076,627,195⟩,⟨69144,6,667,156,707,312,32,855,108,54,1788,418⟩,6259,1948,2432,207⟩
theorem ts7 : SoundFracSemi r7 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 1045 1070 g0 g0 g0loss 27431228797402531032 370897355179852632 31635292495375313568 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨260,86⟩ (finish auxSeed2)) 1045 1070 48794 3135 394830) 22 257875413973161131 := ⟨r7,123,355,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,229900,4700,16,810,439,687,845,658,1316,5⟩,798,810,690,7,6,0,2859,171294,2045449,131419,1985622,127575,8196,⟨4245,6,667,87,50,82,13,153,32,3005600790077,624,193⟩,⟨66062,6,667,153,682,312,32,855,108,54,1770,412⟩,6208,1920,2377,202⟩
theorem ts8 : SoundFracSemi r8 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 1045 1070 g0 g0 g0loss 27431228797402531032 370897355179852632 31635292495375313568 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨260,86⟩ (finish auxSeed2)) 1045 1070 48794 3135 394830) 21 244348875876770807 := ⟨r8,123,371,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,229900,4700,16,810,389,687,845,658,1316,5⟩,798,810,690,7,6,0,3429,205691,2330308,149721,2253206,144767,9301,⟨3726,6,667,87,44,73,13,144,31,3005000780073,609,191⟩,⟨57987,6,667,146,599,312,32,855,108,54,1728,398⟩,6005,1884,2227,190⟩
theorem ts9 : SoundFracSemi r9 1070 48794 3135 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 1045 1070 48794 3135 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 1045 1070 g0 g0 g0loss 27431228797402531032 370897355179852632 31635292495375313568 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨260,86⟩ (finish auxSeed2)) 1045 1070 48794 3135 394830) 17 210954306684267182 := ⟨r9,123,421,t9,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨260,86⟩ (finish auxSeed2)) 1070 263745352135193339 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨260,86⟩ (finish auxSeed2)) 1045 1070 48794 3135 394830) := schedule (strip auxSeed2 ⟨260,86⟩ (finish auxSeed2)) 1070 263745352135193339 45180803756643476 [⟨22,4350452,257875413973161131⟩,⟨21,22018607,244348875876770807⟩,⟨17,100000000,210954306684267182⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨260,86⟩ (finish auxSeed2)) 1045 1070 48794 3135 394830) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
theorem f2 : windowSemantic d0 1045 1070 48794 3135 394830 263745352135193339 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨260,86⟩ sched2_0 (WindowCoverSemantic.last ⟨260,86⟩ sched2_1)⟩
def stops : List Stop := [⟨513600,89277972823410780,176461130584764931⟩,⟨410880,23426805851113741,242312297557061970⟩,⟨394830,1993751272982372,263745352135193339⟩]
theorem gate : doorsSemantic d0 1045 1070 48794 3135 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨454811743105885676449,345644062742833129,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1045 1070 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1070 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[16116],[36955,35868],[57864,57429,52258]],[(0,394830),(394830,16050),(410880,31699),(442579,16050),(458629,31699),(490328,16050),(506378,7222),(513600,24477),(538077,16050),(554127,7222),(561349,24477),(585826,16050),(601876,7222),(609098,24477),(633575,16050),(649625,7222),(656847,24477),(681324,16050),(697374,7222),(704596,24477),(729073,16050),(745123,7222),(752345,24477),(776822,16050),(792872,7222),(800094,24477),(824571,16050),(840621,7222),(847843,24477),(872320,16050),(888370,7222),(895592,24477),(920069,16050),(936119,7222),(943341,24477),(967818,16050),(983868,7222),(991090,24477),(1015567,16050),(1031617,7222),(1038839,24477),(1063316,16050),(1079366,7222),(1086588,24477),(1111065,16050),(1127115,7222),(1134337,24477),(1158814,16050),(1174864,7222),(1182086,24477),(1206563,16050),(1222613,7222),(1229835,24477),(1254312,16050),(1270362,7222),(1277584,24477),(1302061,16050),(1318111,7222),(1325333,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1045 1070 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1045 1070 48794 3135 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1045to1070

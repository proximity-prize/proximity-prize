import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1019to1044
theorem fp : FracPrice 1019 48768 3057 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,224180,589077,589077⟩
def g1 : Grid := ⟨4300,1414,3160,⟨1801542816,8978447363640,3312154024200,103632852608679840⟩,19611269636100⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 102398950936903416
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4700,2161094,2198201⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1019 1044 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4300 1414 903 224180 35801061408593283240 := approveClipFast 4300 1414 903 224180 35 1514 3294 35801061408593283240 (by decide +kernel)
theorem e1 : Band.Earn 4300 1414 903 4700 478268054138854440 := approveClipFast 4300 1414 903 4700 35 1514 3294 478268054138854440 (by decide +kernel)
theorem e2 : Band.Earn 4300 1414 707 224180 41133172826460843216 := approveClipFast 4300 1414 707 224180 113 926 3490 41133172826460843216 (by decide +kernel)
theorem e3 : Band.Earn 4300 1414 707 4700 584069946236719056 := approveClipFast 4300 1414 707 4700 113 926 3490 584069946236719056 (by decide +kernel)
def r0 : Suite := ⟨⟨4300,1414,224180,4700,16,866,417,702,903,707,1414,5⟩,854,866,706,10,9,0,4010,201037,3569102,223727,3267708,204834,12839,⟨3020,6,717,69,45,67,12,130,28,3005100620067,499,155⟩,⟨48165,6,717,128,637,312,32,855,108,54,1620,362⟩,4440,1414,1958,172⟩
theorem ts0 : SoundFracSemi r0 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1019 1044 g1 g1 g1loss 35801061408593283240 478268054138854440 41133172826460843216 584069946236719056 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨300,98⟩) 1019 1044 48768 3057 513648) 16 136413295382589700 := ⟨r0,164,449,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨300,98⟩) 1044 174509738705364175 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨300,98⟩) 1019 1044 48768 3057 513648) := schedule (strip auxSeed0 empty ⟨300,98⟩) 1044 174509738705364175 652738207084426 [⟨16,100000000,136413295382589700⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨300,98⟩) 1019 1044 48768 3057 513648) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 851 224180 26604054557711838432 := approveClipFast 4000 1316 851 224180 28 1441 3053 26604054557711838432 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 851 4700 368110182839350752 := approveClipFast 4000 1316 851 4700 28 1441 3053 368110182839350752 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 224180 30843263223341954208 := approveClipFast 4000 1316 658 224180 105 862 3246 30843263223341954208 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4700 452601575460535968 := approveClipFast 4000 1316 658 4700 105 862 3246 452601575460535968 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,224180,4700,16,815,475,651,851,658,1316,5⟩,803,815,656,9,9,0,2806,115392,2519273,157919,2328730,145975,9150,⟨3447,6,667,71,51,68,13,138,29,3005700640068,519,161⟩,⟨54977,6,667,135,760,312,32,855,108,54,1662,376⟩,4701,1460,2168,189⟩
theorem ts1 : SoundFracSemi r1 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1019 1044 g0 g0 g0loss 26604054557711838432 368110182839350752 30843263223341954208 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1019 1044 48768 3057 513648) 23 168691524012014108 := ⟨r1,164,340,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,224180,4700,16,815,460,651,851,658,1316,5⟩,803,815,656,9,9,0,3037,125171,2634102,165117,2431465,152415,9554,⟨3296,6,667,71,48,73,12,133,29,3005400640071,514,159⟩,⟨52580,6,667,132,744,312,32,855,108,54,1644,370⟩,4638,1436,2120,185⟩
theorem ts2 : SoundFracSemi r2 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1019 1044 g0 g0 g0loss 26604054557711838432 368110182839350752 30843263223341954208 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1019 1044 48768 3057 513648) 22 159625903039163487 := ⟨r2,164,355,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4000,1316,224180,4700,16,815,396,651,851,658,1316,5⟩,803,815,655,10,9,0,3335,166895,3125581,195925,2869801,179892,11276,⟨2778,6,667,64,45,62,12,125,26,3005100580062,470,145⟩,⟨44312,6,667,122,636,312,32,855,108,54,1584,350⟩,4141,1316,1946,170⟩
theorem ts3 : SoundFracSemi r3 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1019 1044 g0 g0 g0loss 26604054557711838432 368110182839350752 30843263223341954208 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1019 1044 48768 3057 513648) 18 125528128630814954 := ⟨r3,164,419,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1044 174509738705364175 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1019 1044 48768 3057 513648) := schedule (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1044 174509738705364175 40819233560891552 [⟨23,4168982,168691524012014108⟩,⟨22,21081349,159625903039163487⟩,⟨18,100000000,125528128630814954⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨300,98⟩ (finish auxSeed0)) 1019 1044 48768 3057 513648) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,leaf0_1_2,trivial⟩
theorem f0 : windowSemantic d0 1019 1044 48768 3057 513648 174509738705364175 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨300,98⟩ sched0_0 (WindowCoverSemantic.last ⟨300,98⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4700,2161094,2198201⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1019 1044 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r4 : Suite := ⟨⟨4300,1414,224180,4700,16,866,417,735,903,707,1414,5⟩,854,866,738,8,7,0,3723,234760,2799360,175476,2614166,163867,10271,⟨3850,6,717,84,47,75,13,145,31,3005400750075,592,185⟩,⟨61409,6,717,147,666,312,32,855,108,54,1734,400⟩,5593,1748,2211,192⟩
theorem ts4 : SoundFracSemi r4 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1019 1044 g1 g1 g1loss 35801061408593283240 478268054138854440 41133172826460843216 584069946236719056 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨300,98⟩) 1019 1044 48768 3057 410292) 16 200996238433811935 := ⟨r4,131,449,t4,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨300,98⟩) 1044 241142086660884999 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨300,98⟩) 1019 1044 48768 3057 410292) := schedule (strip auxSeed1 empty ⟨300,98⟩) 1044 241142086660884999 652738207084426 [⟨16,100000000,200996238433811935⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨300,98⟩) 1019 1044 48768 3057 410292) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r5 : Suite := ⟨⟨4000,1316,224180,4700,16,815,444,684,851,658,1316,5⟩,803,815,688,7,7,0,3301,165068,2162380,135547,2032839,127427,7987,⟨4015,6,667,87,47,78,13,147,32,3005400780076,612,191⟩,⟨64051,6,667,147,758,312,32,855,108,54,1734,400⟩,5871,1834,2341,202⟩
theorem ts5 : SoundFracSemi r5 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1019 1044 g0 g0 g0loss 26604054557711838432 368110182839350752 30843263223341954208 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1019 1044 48768 3057 410292) 21 229373007611888574 := ⟨r5,131,371,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,224180,4700,16,815,391,684,851,658,1316,5⟩,803,815,687,8,7,0,3197,201369,2481608,155558,2323236,145631,9128,⟨3499,6,667,78,46,68,13,140,29,3005200700068,557,173⟩,⟨55811,6,667,139,657,312,32,855,108,54,1686,384⟩,5193,1614,2185,189⟩
theorem ts6 : SoundFracSemi r6 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1019 1044 g0 g0 g0loss 26604054557711838432 368110182839350752 30843263223341954208 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1019 1044 48768 3057 410292) 17 181688749462055149 := ⟨r6,131,424,t6,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1044 241142086660884999 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1019 1044 48768 3057 410292) := schedule (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1044 241142086660884999 52994467012186779 [⟨21,18350701,229373007611888574⟩,⟨17,100000000,181688749462055149⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨300,98⟩ (finish auxSeed1)) 1019 1044 48768 3057 410292) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1019 1044 48768 3057 410292 241142086660884999 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨300,98⟩ sched1_0 (WindowCoverSemantic.last ⟨300,98⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4700,2161094,2198201⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 1019 1044 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r7 : Suite := ⟨⟨4300,1414,224180,4700,16,866,417,740,903,707,1414,5⟩,854,866,743,7,6,0,3807,240059,2682399,168144,2515797,157701,9885,⟨4018,6,717,93,44,78,13,147,32,3004900850076,654,201⟩,⟨64087,6,717,154,624,312,32,855,108,54,1776,414⟩,6363,1956,2259,196⟩
theorem ts7 : SoundFracSemi r7 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 1019 1044 g1 g1 g1loss 35801061408593283240 478268054138854440 41133172826460843216 584069946236719056 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨300,98⟩) 1019 1044 48768 3057 394632) 16 229388069898125051 := ⟨r7,126,449,t7,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨300,98⟩) 1044 261797802936695599 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨300,98⟩) 1019 1044 48768 3057 394632) := schedule (strip auxSeed2 empty ⟨300,98⟩) 1044 261797802936695599 652738207084426 [⟨16,100000000,229388069898125051⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨300,98⟩) 1019 1044 48768 3057 394632) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r8 : Suite := ⟨⟨4000,1316,224180,4700,16,815,460,689,851,658,1316,5⟩,803,815,693,7,6,0,3176,158684,1979689,124095,1871977,117344,7355,⟨4386,6,667,88,52,75,14,156,33,3005800790075,627,195⟩,⟨69961,6,667,156,730,312,32,855,108,54,1788,418⟩,6087,1894,2446,211⟩
theorem ts8 : SoundFracSemi r8 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 1019 1044 g0 g0 g0loss 26604054557711838432 368110182839350752 30843263223341954208 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨300,98⟩ (finish auxSeed2)) 1019 1044 48768 3057 394632) 22 255902538689187846 := ⟨r8,126,355,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,224180,4700,16,815,444,689,851,658,1316,5⟩,803,815,693,7,6,0,3393,169723,2072033,129884,1956345,122632,7687,⟨4190,6,667,87,50,81,13,152,32,3005500790077,623,193⟩,⟨66843,6,667,154,684,312,32,855,108,54,1776,414⟩,6026,1868,2391,206⟩
theorem ts9 : SoundFracSemi r9 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 1019 1044 g0 g0 g0loss 26604054557711838432 368110182839350752 30843263223341954208 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨300,98⟩ (finish auxSeed2)) 1019 1044 48768 3057 394632) 21 242413043989062328 := ⟨r9,126,371,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4000,1316,224180,4700,16,815,391,689,851,658,1316,5⟩,803,815,692,7,6,0,3275,206289,2377923,149059,2235814,140151,8785,⟨3651,6,667,87,43,71,13,141,30,3004800780071,606,189⟩,⟨58245,6,667,146,605,312,32,855,108,54,1728,398⟩,5799,1810,2232,193⟩
theorem ts10 : SoundFracSemi r10 1044 48768 3057 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 1019 1044 48768 3057 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 1019 1044 g0 g0 g0loss 26604054557711838432 368110182839350752 30843263223341954208 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨300,98⟩ (finish auxSeed2)) 1019 1044 48768 3057 394632) 17 206241339626626972 := ⟨r10,126,424,t10,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨300,98⟩ (finish auxSeed2)) 1044 261797802936695599 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨300,98⟩ (finish auxSeed2)) 1019 1044 48768 3057 394632) := schedule (strip auxSeed2 ⟨300,98⟩ (finish auxSeed2)) 1044 261797802936695599 46378325367450055 [⟨22,4350452,255902538689187846⟩,⟨21,22018607,242413043989062328⟩,⟨17,100000000,206241339626626972⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨300,98⟩ (finish auxSeed2)) 1019 1044 48768 3057 394632) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
theorem f2 : windowSemantic d0 1019 1044 48768 3057 394632 261797802936695599 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨300,98⟩ sched2_0 (WindowCoverSemantic.last ⟨300,98⟩ sched2_1)⟩
def stops : List Stop := [⟨513648,91229364702811536,174509738705364175⟩,⟨410292,24597016747290712,241142086660884999⟩,⟨394632,3941300471480112,261797802936695599⟩]
theorem gate : doorsSemantic d0 1019 1044 48768 3057 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨454632793565956810561,345508082849270161,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1019 1044 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1044 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20292],[37570,35431],[58292,57437,52471]],[(0,394632),(394632,15660),(410292,32089),(442381,15660),(458041,32089),(490130,15660),(505790,7858),(513648,24231),(537879,15660),(553539,7858),(561397,24231),(585628,15660),(601288,7858),(609146,24231),(633377,15660),(649037,7858),(656895,24231),(681126,15660),(696786,7858),(704644,24231),(728875,15660),(744535,7858),(752393,24231),(776624,15660),(792284,7858),(800142,24231),(824373,15660),(840033,7858),(847891,24231),(872122,15660),(887782,7858),(895640,24231),(919871,15660),(935531,7858),(943389,24231),(967620,15660),(983280,7858),(991138,24231),(1015369,15660),(1031029,7858),(1038887,24231),(1063118,15660),(1078778,7858),(1086636,24231),(1110867,15660),(1126527,7858),(1134385,24231),(1158616,15660),(1174276,7858),(1182134,24231),(1206365,15660),(1222025,7858),(1229883,24231),(1254114,15660),(1269774,7858),(1277632,24231),(1301863,15660),(1317523,7858),(1325381,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1019 1044 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1019 1044 48768 3057 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1019to1044

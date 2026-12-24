import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3626to3650
theorem fp : FracPrice 3626 51375 10878 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3910,1288,2874,⟨1359153675,6160739771850,2275975434180,64633225761748032⟩,13456440853920⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 63860522140488000
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1230000,578217,578217⟩
def g1 : Grid := ⟨3910,1134,2848,⟨1078854656,4812684641120,1596173947200,52338623047202496⟩,10700526648360⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,4930,5922726,5958062⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3626 3650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3910 1288 673 1230000 152389471020294026952 := approveClipFast 3910 1288 673 1230000 49 891 3125 152389471020294026952 (by decide +kernel)
theorem e1 : Band.Earn 3910 1288 673 4930 435336660020377656 := approveClipFast 3910 1288 673 4930 50 891 3125 435336660020377656 (by decide +kernel)
theorem e2 : Band.Earn 3910 1134 567 1230000 130778064086805167904 := approveClipFast 3910 1134 567 1230000 94 731 3264 130778064086805167904 (by decide +kernel)
theorem e3 : Band.Earn 3910 1134 567 4930 378019334375192304 := approveClipFast 3910 1134 567 4930 94 731 3264 378019334375192304 (by decide +kernel)
def r0 : Suite := ⟨⟨3910,1288,1230000,4930,5,675,339,610,673,567,1134,6⟩,668,670,611,12,12,1,14900,166175,2701597,572028,5108603,1081681,229032,⟨3009,6,652,55,59,77,11,134,26,4006500510077,437,131⟩,⟨14208,6,652,74,274,166,17,279,58,29,720,204⟩,7859,2356,1140,87⟩
theorem ts0 : SoundFracSemi r0 3650 51375 10878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3626 3650 51375 10878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3626 3650 g0 g1 g0loss 152389471020294026952 435336660020377656 130778064086805167904 378019334375192304 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1732,712⟩) 3626 3650 51375 10878 711750) 44 114665986158340246 := ⟨r0,65,336,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1732,712⟩) 3650 120845520322767675 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1732,712⟩) 3626 3650 51375 10878 711750) := schedule (strip auxSeed0 empty ⟨1732,712⟩) 3650 120845520322767675 1617823084237383 [⟨44,100000000,114665986158340246⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1732,712⟩) 3626 3650 51375 10878 711750) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 711750) 44 114665986158340246 := ⟨r0,65,336,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 120845520322767675 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 711750) := schedule (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 120845520322767675 3237133137623201 [⟨44,100000000,114665986158340246⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 711750) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3626 3650 51375 10878 711750) 44 114665986158340246 := ⟨r0,65,336,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3650 120845520322767675 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3626 3650 51375 10878 711750) := schedule (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3650 120845520322767675 4856443191009020 [⟨44,100000000,114665986158340246⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2821,1030⟩ (finish auxSeed0)) 3626 3650 51375 10878 711750) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3626 3650 51375 10878 711750 120845520322767675 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched0_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched0_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched0_2))⟩
def g2 : Grid := ⟨3910,1146,2850,⟨1099790888,4912270200054,1643929816872,53265096134299056⟩,10905278802336⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,4718,5793378,5827858⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3626 3650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3910 1288 665 1230000 153233545413046378320 := approveClipFast 3910 1288 665 1230000 56 884 3130 153233545413046378320 (by decide +kernel)
theorem e5 : Band.Earn 3910 1288 665 4718 411963425178074784 := approveClipFast 3910 1288 665 4718 56 884 3130 411963425178074784 (by decide +kernel)
theorem e6 : Band.Earn 3910 1146 573 1230000 132734734650922937616 := approveClipFast 3910 1146 573 1230000 95 741 3255 132734734650922937616 (by decide +kernel)
theorem e7 : Band.Earn 3910 1146 573 4718 360607579756874496 := approveClipFast 3910 1146 573 4718 95 741 3255 360607579756874496 (by decide +kernel)
def r1 : Suite := ⟨⟨3910,1288,1230000,4718,5,669,337,610,665,573,1146,6⟩,662,664,611,11,10,1,15010,167397,2371466,502127,4541536,961612,203609,⟨3428,6,652,59,63,87,11,141,29,4007000540084,462,141⟩,⟨16186,6,652,82,268,156,19,297,62,30,786,224⟩,8517,2600,1190,91⟩
theorem ts1 : SoundFracSemi r1 3650 51375 10878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3626 3650 51375 10878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3626 3650 g0 g2 g0loss 153233545413046378320 411963425178074784 132734734650922937616 360607579756874496 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1732,712⟩) 3626 3650 51375 10878 646050) 42 133019052421432701 := ⟨r1,59,332,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1732,712⟩) 3650 139446700242339984 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1732,712⟩) 3626 3650 51375 10878 646050) := schedule (strip auxSeed1 empty ⟨1732,712⟩) 3650 139446700242339984 1854228288718371 [⟨42,100000000,133019052421432701⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1732,712⟩) 3626 3650 51375 10878 646050) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 646050) 42 133019052421432701 := ⟨r1,59,332,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 139446700242339984 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 646050) := schedule (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 139446700242339984 3710160830693074 [⟨42,100000000,133019052421432701⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 646050) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3626 3650 51375 10878 646050) 42 133019052421432701 := ⟨r1,59,332,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3650 139446700242339984 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3626 3650 51375 10878 646050) := schedule (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3650 139446700242339984 5566093372667777 [⟨42,100000000,133019052421432701⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2821,1030⟩ (finish auxSeed1)) 3626 3650 51375 10878 646050) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3626 3650 51375 10878 646050 139446700242339984 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched1_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched1_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4547,5680259,5713990⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3626 3650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3910 1288 663 1230000 153506941584074173080 := approveClipFast 3910 1288 663 1230000 69 870 3144 153506941584074173080 (by decide +kernel)
theorem e9 : Band.Earn 3910 1288 663 4547 391603438594442376 := approveClipFast 3910 1288 663 4547 70 870 3144 391603438594442376 (by decide +kernel)
theorem e10 : Band.Earn 3910 1146 573 4547 342133485034868136 := approveClipFast 3910 1146 573 4547 95 741 3255 342133485034868136 (by decide +kernel)
def r2 : Suite := ⟨⟨3910,1288,1230000,4547,5,664,333,610,663,573,1146,6⟩,660,664,611,11,10,0,15229,169841,2287461,484340,2287461,532648,112781,⟨3553,6,652,60,64,90,11,146,28,4006900560090,479,143⟩,⟨16780,6,652,83,276,176,18,311,61,30,806,225⟩,4636,1384,1190,120⟩
theorem ts2 : SoundFracSemi r2 3650 51375 10878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3626 3650 51375 10878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3626 3650 g0 g2 g0loss 153506941584074173080 391603438594442376 132734734650922937616 342133485034868136 g0ok g2ok g0lossok fp e8 e9 e6 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1732,712⟩) 3626 3650 51375 10878 591300) 40 153292754387905286 := ⟨r2,54,331,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1732,712⟩) 3650 160165457758531084 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1732,712⟩) 3626 3650 51375 10878 591300) := schedule (strip auxSeed2 empty ⟨1732,712⟩) 3650 160165457758531084 2139030608249032 [⟨40,100000000,153292754387905286⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1732,712⟩) 3626 3650 51375 10878 591300) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 591300) 40 153292754387905286 := ⟨r2,54,331,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 160165457758531084 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 591300) := schedule (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 160165457758531084 4280027236486908 [⟨40,100000000,153292754387905286⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 591300) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3626 3650 51375 10878 591300) 40 153292754387905286 := ⟨r2,54,331,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3650 160165457758531084 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3626 3650 51375 10878 591300) := schedule (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3650 160165457758531084 6421023864724785 [⟨40,100000000,153292754387905286⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2821,1030⟩ (finish auxSeed2)) 3626 3650 51375 10878 591300) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3626 3650 51375 10878 591300 160165457758531084 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched2_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched2_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4358,5544906,5577742⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3626 3650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3910 1288 653 1230000 154563703942973546736 := approveClipFast 3910 1288 653 1230000 76 865 3150 154563703942973546736 (by decide +kernel)
theorem e12 : Band.Earn 3910 1288 653 4358 371348415097824096 := approveClipFast 3910 1288 653 4358 76 865 3150 371348415097824096 (by decide +kernel)
theorem e13 : Band.Earn 3910 1146 573 4358 321714748763176896 := approveClipFast 3910 1146 573 4358 95 741 3255 321714748763176896 (by decide +kernel)
def r3 : Suite := ⟨⟨3910,1288,1230000,4358,5,658,332,610,653,573,1146,6⟩,655,658,611,9,9,0,15284,170451,2018395,427369,1848654,391428,82880,⟨4027,6,652,70,61,88,12,153,31,4006800640088,534,163⟩,⟨19017,6,652,89,290,154,21,314,70,34,845,246⟩,4858,1484,1240,138⟩
theorem ts3 : SoundFracSemi r3 3650 51375 10878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3626 3650 51375 10878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3626 3650 g0 g2 g0loss 154563703942973546736 371348415097824096 132734734650922937616 321714748763176896 g0ok g2ok g0lossok fp e11 e12 e6 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1732,712⟩) 3626 3650 51375 10878 525600) 38 190158549714774273 := ⟨r3,48,326,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1732,712⟩) 3650 198100921500074361 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1732,712⟩) 3626 3650 51375 10878 525600) := schedule (strip auxSeed3 empty ⟨1732,712⟩) 3650 198100921500074361 2485276699727432 [⟨38,100000000,190158549714774273⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1732,712⟩) 3626 3650 51375 10878 525600) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 525600) 38 190158549714774273 := ⟨r3,48,326,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 198100921500074361 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 525600) := schedule (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 198100921500074361 4972837660208605 [⟨38,100000000,190158549714774273⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 525600) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3626 3650 51375 10878 525600) 38 190158549714774273 := ⟨r3,48,326,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3650 198100921500074361 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3626 3650 51375 10878 525600) := schedule (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3650 198100921500074361 7460398620689777 [⟨38,100000000,190158549714774273⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2821,1030⟩ (finish auxSeed3)) 3626 3650 51375 10878 525600) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3626 3650 51375 10878 525600 198100921500074361 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched3_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched3_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4240,5454284,5486519⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3626 3650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3910 1288 649 1230000 155007641377896737256 := approveClipFast 3910 1288 649 1230000 83 858 3156 155007641377896737256 (by decide +kernel)
theorem e15 : Band.Earn 3910 1288 649 4240 357908791649957064 := approveClipFast 3910 1288 649 4240 84 858 3156 357908791649957064 (by decide +kernel)
theorem e16 : Band.Earn 3910 1146 573 4240 308966543048576016 := approveClipFast 3910 1146 573 4240 95 741 3255 308966543048576016 (by decide +kernel)
def r4 : Suite := ⟨⟨3910,1288,1230000,4240,5,654,330,610,649,573,1146,7⟩,651,654,611,9,8,0,15393,171673,1816670,384656,1674155,354480,75056,⟨4474,6,652,71,67,97,12,165,31,4007200670097,564,165⟩,⟨21129,6,652,97,286,170,21,338,72,35,917,264⟩,5209,1524,1290,143⟩
theorem ts4 : SoundFracSemi r4 3650 51375 10878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3626 3650 51375 10878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3626 3650 g0 g2 g0loss 155007641377896737256 357908791649957064 132734734650922937616 308966543048576016 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1732,712⟩) 3626 3650 51375 10878 481800) 37 211331871447265580 := ⟨r4,44,324,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1732,712⟩) 3650 219895596917583200 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1732,712⟩) 3626 3650 51375 10878 481800) := schedule (strip auxSeed4 empty ⟨1732,712⟩) 3650 219895596917583200 2686691364468791 [⟨37,100000000,211331871447265580⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1732,712⟩) 3626 3650 51375 10878 481800) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 481800) 37 211331871447265580 := ⟨r4,44,324,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 219895596917583200 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 481800) := schedule (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 219895596917583200 5375852113389601 [⟨37,100000000,211331871447265580⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 481800) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3626 3650 51375 10878 481800) 37 211331871447265580 := ⟨r4,44,324,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3650 219895596917583200 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3626 3650 51375 10878 481800) := schedule (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3650 219895596917583200 8065012862310412 [⟨37,100000000,211331871447265580⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2821,1030⟩ (finish auxSeed4)) 3626 3650 51375 10878 481800) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3626 3650 51375 10878 481800 219895596917583200 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched4_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched4_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched4_2))⟩
def g3 : Grid := ⟨3910,1160,2853,⟨1124415691,5029635270730,1700739744900,54352854655837248⟩,11152378515012⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed5 : Seed := ⟨g0,4173,5400548,5432428⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3626 3650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3910 1288 647 1230000 155227245732160042392 := approveClipFast 3910 1288 647 1230000 86 855 3160 155227245732160042392 (by decide +kernel)
theorem e18 : Band.Earn 3910 1288 647 4173 350131039513926768 := approveClipFast 3910 1288 647 4173 87 855 3160 350131039513926768 (by decide +kernel)
theorem e19 : Band.Earn 3910 1160 580 1230000 135014159473573515768 := approveClipFast 3910 1160 580 1230000 96 750 3247 135014159473573515768 (by decide +kernel)
theorem e20 : Band.Earn 3910 1160 580 4173 306717321255227352 := approveClipFast 3910 1160 580 4173 96 750 3247 306717321255227352 (by decide +kernel)
def r5 : Suite := ⟨⟨3910,1288,1230000,4173,5,651,328,610,647,580,1160,7⟩,648,651,611,8,7,0,15503,172895,1670956,353803,1548213,327814,69410,⟨4864,6,652,78,66,105,12,172,33,4007300720105,601,181⟩,⟨22971,6,652,105,278,170,22,355,74,36,982,282⟩,5690,1714,1334,148⟩
theorem ts5 : SoundFracSemi r5 3650 51375 10878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3626 3650 51375 10878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3626 3650 g0 g3 g0loss 155227245732160042392 350131039513926768 135014159473573515768 306717321255227352 g0ok g3ok g0lossok fp e17 e18 e19 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1732,712⟩) 3626 3650 51375 10878 448950) 36 244096829109588083 := ⟨r5,41,323,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1732,712⟩) 3650 253350252616105250 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1732,712⟩) 3626 3650 51375 10878 448950) := schedule (strip auxSeed5 empty ⟨1732,712⟩) 3650 253350252616105250 2910471809194549 [⟨36,100000000,244096829109588083⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1732,712⟩) 3626 3650 51375 10878 448950) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 448950) 36 244096829109588083 := ⟨r5,41,323,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 253350252616105250 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 448950) := schedule (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 253350252616105250 5823618683314201 [⟨36,100000000,244096829109588083⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 448950) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3626 3650 51375 10878 448950) 36 244096829109588083 := ⟨r5,41,323,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3650 253350252616105250 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3626 3650 51375 10878 448950) := schedule (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3650 253350252616105250 8736765557433852 [⟨36,100000000,244096829109588083⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2821,1030⟩ (finish auxSeed5)) 3626 3650 51375 10878 448950) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3626 3650 51375 10878 448950 253350252616105250 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched5_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched5_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4101,5340845,5372330⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3626 3650 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3910 1288 645 1230000 155460998802614122152 := approveClipFast 3910 1288 645 1230000 93 849 3165 155460998802614122152 (by decide +kernel)
theorem e22 : Band.Earn 3910 1288 645 4101 341745872346954216 := approveClipFast 3910 1288 645 4101 94 849 3165 341745872346954216 (by decide +kernel)
theorem e23 : Band.Earn 3910 1146 573 4101 293949588859342776 := approveClipFast 3910 1146 573 4101 95 741 3255 293949588859342776 (by decide +kernel)
def r6 : Suite := ⟨⟨3910,1288,1230000,4101,5,649,327,610,645,573,1146,7⟩,646,649,611,8,7,0,15558,173506,1573331,333132,1463730,309926,65622,⟨5166,6,652,78,71,98,13,170,35,4007600730098,605,181⟩,⟨24397,6,652,106,298,156,24,349,80,39,982,290⟩,5757,1724,1363,151⟩
theorem ts6 : SoundFracSemi r6 3650 51375 10878 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3626 3650 51375 10878 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3626 3650 g0 g2 g0loss 155460998802614122152 341745872346954216 132734734650922937616 293949588859342776 g0ok g2ok g0lossok fp e21 e22 e6 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1732,712⟩) 3626 3650 51375 10878 427050) 35 255334407648114026 := ⟨r6,39,322,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1732,712⟩) 3650 265355583720345363 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1732,712⟩) 3626 3650 51375 10878 427050) := schedule (strip auxSeed6 empty ⟨1732,712⟩) 3650 265355583720345363 3159810711401138 [⟨35,100000000,255334407648114026⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1732,712⟩) 3626 3650 51375 10878 427050) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 427050) 35 255334407648114026 := ⟨r6,39,322,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 265355583720345363 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 427050) := schedule (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3650 265355583720345363 6322525659420315 [⟨35,100000000,255334407648114026⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1732,712⟩ ⟨2821,1030⟩) 3626 3650 51375 10878 427050) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3626 3650 51375 10878 427050) 35 255334407648114026 := ⟨r6,39,322,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3650 265355583720345363 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3626 3650 51375 10878 427050) := schedule (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3650 265355583720345363 9485240607439491 [⟨35,100000000,255334407648114026⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2821,1030⟩ (finish auxSeed6)) 3626 3650 51375 10878 427050) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3626 3650 51375 10878 427050 265355583720345363 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1732,712⟩ sched6_0 (WindowCoverSemantic.more ⟨1732,712⟩ ⟨2821,1030⟩ sched6_1 (WindowCoverSemantic.last ⟨2821,1030⟩ sched6_2))⟩
def stops : List Stop := [⟨711750,145194191175232036,120845520322767675⟩,⟨646050,126593011255659727,139446700242339984⟩,⟨591300,105874253739468627,160165457758531084⟩,⟨525600,67938789997925350,198100921500074361⟩,⟨481800,46144114580416511,219895596917583200⟩,⟨448950,12689458881894461,253350252616105250⟩,⟨427050,684127777654348,265355583720345363⟩]
theorem gate : doorsSemantic d0 3626 3650 51375 10878 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨442543385726244518017,343630085812063633,1001138,[]⟩
theorem fit : fitAllPlus d0 g0loss 3626 3650 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3650 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[11309],[30350,29790],[46809,46576,42025],[53287,53107,49721,36397],[61821,61687,59234,51037,43835],[65631,65513,63352,56390,50728,35784],[68712,68604,66642,60457,55631,44365,34512]],[(0,427050),(427050,21900),(448950,25849),(474799,21900),(496699,25849),(522548,21900),(544448,25849),(570297,21003),(591300,26746),(618046,21900),(639946,6104),(646050,19745),(665795,21900),(687695,25849),(713544,21900),(735444,25849),(761293,47749),(809042,47749),(856791,47749),(904540,47749),(952289,47749),(1000038,95498),(1095536,2130966181)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3626 3650 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3626 3650 51375 10878 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3626to3650

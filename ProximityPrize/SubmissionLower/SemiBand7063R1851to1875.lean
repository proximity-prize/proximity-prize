import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1851to1875
theorem fp : FracPrice 1851 49600 5553 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,700000,591690,591690⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 785 700000 88103120120006876280 := approveClipFast 4000 1312 785 700000 0 940 3119 88103120120006876280 (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 700000 89332742001894835536 := approveClipFast 4000 1240 620 700000 100 760 3289 89332742001894835536 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,6062,3634433,3673814⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1851 1875 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 785 6062 572974869558052728 := approveClipFast 4000 1312 785 6062 0 940 3119 572974869558052728 (by decide +kernel)
theorem e5 : Band.Earn 4000 1240 620 6062 593565337467417456 := approveClipFast 4000 1240 620 6062 100 760 3289 593565337467417456 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,700000,6062,9,764,372,640,785,620,1240,6⟩,756,764,643,13,12,0,8736,172411,3773944,422514,3773944,465910,52161,⟨2288,6,667,51,48,71,11,111,31,15,414,131⟩,⟨20436,6,667,84,394,237,19,354,81,40,855,247⟩,4000,1312,1503,157⟩
theorem ts1 : SoundFracSemi r1 1875 49600 5553 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1851 1875 49600 5553 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1851 1875 g0 g1 g0loss 88103120120006876280 572974869558052728 89332742001894835536 593565337467417456 g0ok g1ok g0lossok fp e0 e4 e2 e5 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1851 1875 49600 5553 697500) 29 121904305222164077 := ⟨r1,124,392,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1875 139577842659104138 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1851 1875 49600 5553 697500) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1875 139577842659104138 5649078673961889 [⟨29,100000000,121904305222164077⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1851 1875 49600 5553 697500) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 697500) 29 121904305222164077 := ⟨r1,124,392,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1875 139577842659104138 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 697500) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1875 139577842659104138 11303228332200387 [⟨29,100000000,121904305222164077⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 697500) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1851 1875 49600 5553 697500) 29 121904305222164077 := ⟨r1,124,392,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1875 139577842659104138 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1851 1875 49600 5553 697500) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1875 139577842659104138 16957377990438884 [⟨29,100000000,121904305222164077⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1851 1875 49600 5553 697500) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1851 1875 49600 5553 697500 139577842659104138 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4909,3340436,3376005⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1851 1875 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 751 700000 90264165540401245752 := approveClipFast 4000 1312 751 700000 0 940 3153 90264165540401245752 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 751 4909 441022053752177688 := approveClipFast 4000 1312 751 4909 0 940 3153 441022053752177688 (by decide +kernel)
theorem e11 : Band.Earn 4000 1240 620 4909 446122380468254976 := approveClipFast 4000 1240 620 4909 100 760 3289 446122380468254976 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,700000,4909,9,738,363,639,751,620,1240,6⟩,731,738,642,10,9,0,8980,177262,2780436,311285,2754319,308361,34522,⟨3106,6,667,65,50,69,12,116,33,3005700580016,461,149⟩,⟨27738,6,667,101,411,239,20,373,85,42,976,285⟩,4394,1420,1576,175⟩
theorem ts3 : SoundFracSemi r3 1875 49600 5553 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1851 1875 49600 5553 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1851 1875 g0 g1 g0loss 90264165540401245752 441022053752177688 89332742001894835536 446122380468254976 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1851 1875 49600 5553 556875) 25 143618364684109737 := ⟨r3,99,375,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1875 170547117207101890 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1851 1875 49600 5553 556875) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1875 170547117207101890 8678033921083922 [⟨25,100000000,143618364684109737⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1851 1875 49600 5553 556875) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 556875) 25 143618364684109737 := ⟨r3,99,375,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1875 170547117207101890 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 556875) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1875 170547117207101890 17363857815737963 [⟨25,100000000,143618364684109737⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 556875) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1851 1875 49600 5553 556875) 25 143618364684109737 := ⟨r3,99,375,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1875 170547117207101890 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1851 1875 49600 5553 556875) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1875 170547117207101890 26049681710392005 [⟨25,100000000,143618364684109737⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1851 1875 49600 5553 556875) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1851 1875 49600 5553 556875 170547117207101890 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4437,3176016,3209453⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1851 1875 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 735 700000 91228585788040899240 := approveClipFast 4000 1312 735 700000 0 940 3169 91228585788040899240 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 735 4437 385433700690774888 := approveClipFast 4000 1312 735 4437 0 940 3169 385433700690774888 (by decide +kernel)
theorem e14 : Band.Earn 4000 1240 620 4437 385764118799907456 := approveClipFast 4000 1240 620 4437 100 760 3289 385764118799907456 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,700000,4437,9,723,356,638,735,620,1240,6⟩,716,723,641,9,8,0,9159,180818,2264093,253478,2264093,254352,28476,⟨3814,6,667,71,57,83,12,139,33,4006400640017,520,163⟩,⟨34064,6,667,112,456,268,21,438,88,44,1107,310⟩,5117,1604,1660,184⟩
theorem ts4 : SoundFracSemi r4 1875 49600 5553 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1851 1875 49600 5553 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1851 1875 g0 g1 g0loss 91228585788040899240 385433700690774888 89332742001894835536 385764118799907456 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1851 1875 49600 5553 478125) 22 174551967483053900 := ⟨r4,85,367,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1875 213236605590358730 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1851 1875 49600 5553 478125) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1875 213236605590358730 12535968126651681 [⟨22,100000000,174551967483053900⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1851 1875 49600 5553 478125) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 478125) 22 174551967483053900 := ⟨r4,85,367,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1875 213236605590358730 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 478125) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1875 213236605590358730 25083189362160799 [⟨22,100000000,174551967483053900⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 478125) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1851 1875 49600 5553 478125) 22 174551967483053900 := ⟨r4,85,367,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1875 213236605590358730 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1851 1875 49600 5553 478125) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1875 213236605590358730 37630410597669916 [⟨22,100000000,174551967483053900⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1851 1875 49600 5553 478125) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1851 1875 49600 5553 478125 213236605590358730 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4151,3058200,3090110⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1851 1875 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 707 700000 92836184930397921096 := approveClipFast 4000 1312 707 700000 0 940 3197 92836184930397921096 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 707 4151 356493280493684880 := approveClipFast 4000 1312 707 4151 0 940 3197 356493280493684880 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4151 349191104314425696 := approveClipFast 4000 1240 620 4151 100 760 3289 349191104314425696 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,700000,4151,9,712,359,637,707,620,1240,6⟩,705,712,640,8,7,0,9016,177984,1871381,209511,1871381,212904,23835,⟨4614,6,667,79,61,100,12,161,34,4006800720016,590,181⟩,⟨41212,6,667,124,493,322,21,484,96,47,1225,342⟩,5971,1832,1766,195⟩
theorem ts6 : SoundFracSemi r6 1875 49600 5553 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1851 1875 49600 5553 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1851 1875 g0 g1 g0loss 92836184930397921096 356493280493684880 89332742001894835536 349191104314425696 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1851 1875 49600 5553 421875) 22 220553907985057773 := ⟨r6,75,353,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1875 259238546092362603 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1851 1875 49600 5553 421875) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1875 259238546092362603 12535968126651681 [⟨22,100000000,220553907985057773⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1851 1875 49600 5553 421875) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 421875) 22 220553907985057773 := ⟨r6,75,353,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1875 259238546092362603 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 421875) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1875 259238546092362603 25083189362160799 [⟨22,100000000,220553907985057773⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1851 1875 49600 5553 421875) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1851 1875 49600 5553 421875) 22 220553907985057773 := ⟨r6,75,353,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1875 259238546092362603 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1851 1875 49600 5553 421875) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1875 259238546092362603 37630410597669916 [⟨22,100000000,220553907985057773⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1851 1875 49600 5553 421875) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1851 1875 49600 5553 421875 259238546092362603 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨697500,126187023431279573,139577842659104138⟩,⟨556875,95217748883281821,170547117207101890⟩,⟨478125,52528260500024981,213236605590358730⟩,⟨421875,6526319998021108,259238546092362603⟩]
theorem gate : doorsSemantic d0 1851 1875 49600 5553 stops := ⟨f1,f3,f4,f6,trivial⟩
def ticket : Ticket := ⟨457849205688822841345,349012981291341313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1851 1875 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1875 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[23995],[48338,46236],[58993,57608,45092],[64824,63682,54134,40492]],[(0,421875),(421875,47749),(469624,8501),(478125,39248),(517373,8501),(525874,39248),(565122,47749),(612871,47749),(660620,56250),(716870,47749),(764619,47749),(812368,86997),(899365,238745),(1138110,2130889182)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1851 1875 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1851 1875 49600 5553 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1851to1875

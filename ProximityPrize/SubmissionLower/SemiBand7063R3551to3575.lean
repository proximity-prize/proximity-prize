import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3551to3575
theorem fp : FracPrice 3551 51300 10653 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3930,1294,2889,⟨1378964736,6282135105120,2319941895840,66252204972189504⟩,13726909096236⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 65460972221732736
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1200000,581320,581320⟩
def g1 : Grid := ⟨3930,1154,2864,⟨1120517736,5031571471990,1686526501760,54809160135254352⟩,11158539907116⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,4971,5850519,5886092⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3551 3575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3930 1294 683 1200000 150974151986301324336 := approveClipFast 3930 1294 683 1200000 53 892 3143 150974151986301324336 (by decide +kernel)
theorem e1 : Band.Earn 3930 1294 683 4971 445809886611337728 := approveClipFast 3930 1294 683 4971 53 892 3143 445809886611337728 (by decide +kernel)
theorem e2 : Band.Earn 3930 1154 577 1200000 132505096640537956680 := approveClipFast 3930 1154 577 1200000 95 746 3271 132505096640537956680 (by decide +kernel)
theorem e3 : Band.Earn 3930 1154 577 4971 396154617840859176 := approveClipFast 3930 1154 577 4971 97 746 3271 396154617840859176 (by decide +kernel)
def r0 : Suite := ⟨⟨3930,1294,1200000,4971,5,680,339,614,683,577,1154,6⟩,674,675,615,12,12,1,14639,169723,2816719,584922,4502965,935089,194181,⟨2928,6,655,55,57,75,11,127,27,4006400500075,424,131⟩,⟨14098,6,655,74,270,149,18,281,57,28,722,203⟩,6425,1986,1138,94⟩
theorem ts0 : SoundFracSemi r0 3575 51300 10653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3551 3575 51300 10653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3551 3575 g0 g1 g0loss 150974151986301324336 445809886611337728 132505096640537956680 396154617840859176 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1741,716⟩) 3551 3575 51300 10653 707850) 43 113785639317540820 := ⟨r0,66,341,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1741,716⟩) 3575 120173812167893654 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1741,716⟩) 3551 3575 51300 10653 707850) := schedule (strip auxSeed0 empty ⟨1741,716⟩) 3575 120173812167893654 1754495002610483 [⟨43,100000000,113785639317540820⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1741,716⟩) 3551 3575 51300 10653 707850) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 707850) 43 113785639317540820 := ⟨r0,66,341,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 120173812167893654 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 707850) := schedule (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 120173812167893654 3508990004582444 [⟨43,100000000,113785639317540820⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 707850) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3551 3575 51300 10653 707850) 43 113785639317540820 := ⟨r0,66,341,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3575 120173812167893654 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3551 3575 51300 10653 707850) := schedule (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3575 120173812167893654 5265088749700632 [⟨43,100000000,113785639317540820⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2835,1036⟩ (finish auxSeed0)) 3551 3575 51300 10653 707850) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3551 3575 51300 10653 707850 120173812167893654 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched0_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched0_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,4748,5717850,5752526⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3551 3575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3930 1294 671 1200000 152191787431086505080 := approveClipFast 3930 1294 671 1200000 56 888 3146 152191787431086505080 (by decide +kernel)
theorem e5 : Band.Earn 3930 1294 671 4748 422097758913037608 := approveClipFast 3930 1294 671 4748 57 888 3146 422097758913037608 (by decide +kernel)
theorem e6 : Band.Earn 3930 1154 577 4748 371502305257950720 := approveClipFast 3930 1154 577 4748 97 746 3271 371502305257950720 (by decide +kernel)
def r1 : Suite := ⟨⟨3930,1294,1200000,4748,5,674,339,614,671,577,1154,6⟩,668,669,615,11,11,1,14639,169723,2467836,512472,3986563,827853,171912,⟨3342,6,655,59,61,85,11,143,27,4006500560085,476,139⟩,⟨16091,6,655,79,289,169,18,303,60,30,774,216⟩,7417,2166,1188,98⟩
theorem ts1 : SoundFracSemi r1 3575 51300 10653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3551 3575 51300 10653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3551 3575 g0 g1 g0loss 152191787431086505080 422097758913037608 132505096640537956680 371502305257950720 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1741,716⟩) 3551 3575 51300 10653 643500) 41 134146772667390192 := ⟨r1,60,335,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1741,716⟩) 3575 140810324054126113 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1741,716⟩) 3551 3575 51300 10653 643500) := schedule (strip auxSeed1 empty ⟨1741,716⟩) 3575 140810324054126113 2017261935838076 [⟨41,100000000,134146772667390192⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1741,716⟩) 3551 3575 51300 10653 643500) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 643500) 41 134146772667390192 := ⟨r1,60,335,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 140810324054126113 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 643500) := schedule (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 140810324054126113 4034523870942000 [⟨41,100000000,134146772667390192⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 643500) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3551 3575 51300 10653 643500) 41 134146772667390192 := ⟨r1,60,335,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3575 140810324054126113 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3551 3575 51300 10653 643500) := schedule (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3575 140810324054126113 6053629738344923 [⟨41,100000000,134146772667390192⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2835,1036⟩ (finish auxSeed1)) 3551 3575 51300 10653 643500) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3551 3575 51300 10653 643500 140810324054126113 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched1_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched1_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched1_2))⟩
def g2 : Grid := ⟨3930,1168,2867,⟨1145427075,5150938215150,1744391405640,55920454935579936⟩,11409614967780⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,4597,5620709,5654728⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3551 3575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3930 1294 667 1200000 152630785367693162856 := approveClipFast 3930 1294 667 1200000 63 881 3153 152630785367693162856 (by decide +kernel)
theorem e8 : Band.Earn 3930 1294 667 4597 404458012675529856 := approveClipFast 3930 1294 667 4597 64 881 3153 404458012675529856 (by decide +kernel)
theorem e9 : Band.Earn 3930 1168 584 1200000 134762517816625552032 := approveClipFast 3930 1168 584 1200000 97 755 3263 134762517816625552032 (by decide +kernel)
theorem e10 : Band.Earn 3930 1168 584 4597 360657321450450768 := approveClipFast 3930 1168 584 4597 98 755 3263 360657321450450768 (by decide +kernel)
def r2 : Suite := ⟨⟨3930,1294,1200000,4597,5,670,337,615,667,584,1168,6⟩,666,670,616,11,10,0,14822,171846,2323952,482593,2323952,529876,110034,⟨3549,6,655,60,64,78,12,142,30,4006900560078,475,143⟩,⟨17087,6,655,83,285,179,18,316,62,30,811,226⟩,4592,1384,1204,122⟩
theorem ts2 : SoundFracSemi r2 3575 51300 10653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3551 3575 51300 10653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3551 3575 g0 g2 g0loss 152630785367693162856 404458012675529856 134762517816625552032 360657321450450768 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1741,716⟩) 3551 3575 51300 10653 589875) 40 153727998546224766 := ⟨r2,55,333,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1741,716⟩) 3575 160692246445693700 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1741,716⟩) 3551 3575 51300 10653 589875) := schedule (strip auxSeed2 empty ⟨1741,716⟩) 3575 160692246445693700 2168495847453916 [⟨40,100000000,153727998546224766⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1741,716⟩) 3551 3575 51300 10653 589875) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 589875) 40 153727998546224766 := ⟨r2,55,333,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 160692246445693700 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 589875) := schedule (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 160692246445693700 4336991694118642 [⟨40,100000000,153727998546224766⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 589875) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3551 3575 51300 10653 589875) 40 153727998546224766 := ⟨r2,55,333,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3575 160692246445693700 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3551 3575 51300 10653 589875) := schedule (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3575 160692246445693700 6507469712489642 [⟨40,100000000,153727998546224766⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2835,1036⟩ (finish auxSeed2)) 3551 3575 51300 10653 589875) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3551 3575 51300 10653 589875 160692246445693700 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched2_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched2_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4405,5487575,5520695⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3551 3575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3930 1294 659 1200000 153487743205029407928 := approveClipFast 3930 1294 659 1200000 73 871 3162 153487743205029407928 (by decide +kernel)
theorem e12 : Band.Earn 3930 1294 659 4405 382845598448741208 := approveClipFast 3930 1294 659 4405 73 871 3162 382845598448741208 (by decide +kernel)
theorem e13 : Band.Earn 3930 1168 584 4405 339070363608404304 := approveClipFast 3930 1168 584 4405 98 755 3263 339070363608404304 (by decide +kernel)
def r3 : Suite := ⟨⟨3930,1294,1200000,4405,5,663,334,614,659,584,1168,6⟩,660,663,615,9,9,0,14904,172797,2058630,427496,1846435,383432,79623,⟨4006,6,655,70,61,87,12,153,31,4006700640087,534,163⟩,⟨19289,6,655,90,290,144,22,315,70,34,852,248⟩,4756,1452,1253,141⟩
theorem ts3 : SoundFracSemi r3 3575 51300 10653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3551 3575 51300 10653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3551 3575 g0 g2 g0loss 153487743205029407928 382845598448741208 134762517816625552032 339070363608404304 g0ok g2ok g0lossok fp e11 e12 e9 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1741,716⟩) 3551 3575 51300 10653 525525) 38 191307436574167497 := ⟨r3,49,329,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1741,716⟩) 3575 199355676584955265 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1741,716⟩) 3551 3575 51300 10653 525525) := schedule (strip auxSeed3 empty ⟨1741,716⟩) 3575 199355676584955265 2519511493827801 [⟨38,100000000,191307436574167497⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1741,716⟩) 3551 3575 51300 10653 525525) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 525525) 38 191307436574167497 := ⟨r3,49,329,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 199355676584955265 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 525525) := schedule (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 199355676584955265 5039022986738666 [⟨38,100000000,191307436574167497⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 525525) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3551 3575 51300 10653 525525) 38 191307436574167497 := ⟨r3,49,329,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3575 199355676584955265 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3551 3575 51300 10653 525525) := schedule (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3575 199355676584955265 7560837506608315 [⟨38,100000000,191307436574167497⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2835,1036⟩ (finish auxSeed3)) 3551 3575 51300 10653 525525) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3551 3575 51300 10653 525525 199355676584955265 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched3_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched3_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched3_2))⟩
def g3 : Grid := ⟨3930,1150,2864,⟨1113440256,4997702522880,1670212896000,54493024448309760⟩,11095081523052⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4266,5383716,5416134⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3551 3575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3930 1294 655 1200000 153930899424757927392 := approveClipFast 3930 1294 655 1200000 81 863 3170 153930899424757927392 (by decide +kernel)
theorem e15 : Band.Earn 3930 1294 655 4266 366493824921822192 := approveClipFast 3930 1294 655 4266 82 863 3170 366493824921822192 (by decide +kernel)
theorem e16 : Band.Earn 3930 1150 575 1200000 131859437830145776512 := approveClipFast 3930 1150 575 1200000 95 742 3273 131859437830145776512 (by decide +kernel)
theorem e17 : Band.Earn 3930 1150 575 4266 316724719801367952 := approveClipFast 3930 1150 575 4266 95 742 3273 316724719801367952 (by decide +kernel)
def r4 : Suite := ⟨⟨3930,1294,1200000,4266,5,658,331,613,655,575,1150,6⟩,655,658,614,9,8,0,14985,173744,1854233,385051,1672922,347400,72141,⟨4447,6,655,71,67,96,12,164,32,4007200670096,563,165⟩,⟨21415,6,655,97,292,172,21,338,72,35,917,264⟩,5088,1492,1299,146⟩
theorem ts4 : SoundFracSemi r4 3575 51300 10653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3551 3575 51300 10653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3551 3575 g0 g3 g0loss 153930899424757927392 366493824921822192 131859437830145776512 316724719801367952 g0ok g3ok g0lossok fp e14 e15 e16 e17 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1741,716⟩) 3551 3575 51300 10653 482625) 37 211386384842908725 := ⟨r4,45,327,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1741,716⟩) 3575 220064300282011453 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1741,716⟩) 3551 3575 51300 10653 482625) := schedule (strip auxSeed4 empty ⟨1741,716⟩) 3575 220064300282011453 2723700654293106 [⟨37,100000000,211386384842908725⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1741,716⟩) 3551 3575 51300 10653 482625) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 482625) 37 211386384842908725 := ⟨r4,45,327,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 220064300282011453 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 482625) := schedule (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 220064300282011453 5447401307594965 [⟨37,100000000,211386384842908725⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 482625) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3551 3575 51300 10653 482625) 37 211386384842908725 := ⟨r4,45,327,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3575 220064300282011453 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3551 3575 51300 10653 482625) := schedule (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3575 220064300282011453 8173591632426349 [⟨37,100000000,211386384842908725⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2835,1036⟩ (finish auxSeed4)) 3551 3575 51300 10653 482625) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3551 3575 51300 10653 482625 220064300282011453 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched4_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched4_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4156,5296602,5328431⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3551 3575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 3930 1294 649 1200000 154574107560821773584 := approveClipFast 3930 1294 649 1200000 88 858 3175 154574107560821773584 (by decide +kernel)
theorem e19 : Band.Earn 3930 1294 649 4156 354359763591881040 := approveClipFast 3930 1294 649 4156 88 858 3175 354359763591881040 (by decide +kernel)
theorem e20 : Band.Earn 3930 1154 577 4156 306057601001978496 := approveClipFast 3930 1154 577 4156 97 746 3271 306057601001978496 (by decide +kernel)
def r5 : Suite := ⟨⟨3930,1294,1200000,4156,5,654,330,613,649,577,1154,7⟩,651,654,614,8,7,0,15038,174358,1652277,343113,1501307,311762,64740,⟨4991,6,655,78,68,107,12,167,35,4007600710107,593,181⟩,⟨24033,6,655,106,291,165,23,367,75,36,1000,285⟩,5493,1678,1359,152⟩
theorem ts5 : SoundFracSemi r5 3575 51300 10653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3551 3575 51300 10653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3551 3575 g0 g1 g0loss 154574107560821773584 354359763591881040 132505096640537956680 306057601001978496 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1741,716⟩) 3551 3575 51300 10653 439725) 35 247945938576920336 := ⟨r5,41,324,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1741,716⟩) 3575 258100827445550543 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1741,716⟩) 3551 3575 51300 10653 439725) := schedule (strip auxSeed5 empty ⟨1741,716⟩) 3575 258100827445550543 3203337240705833 [⟨35,100000000,247945938576920336⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1741,716⟩) 3551 3575 51300 10653 439725) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 439725) 35 247945938576920336 := ⟨r5,41,324,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 258100827445550543 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 439725) := schedule (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 258100827445550543 6406674480245861 [⟨35,100000000,247945938576920336⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 439725) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3551 3575 51300 10653 439725) 35 247945938576920336 := ⟨r5,41,324,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3575 258100827445550543 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3551 3575 51300 10653 439725) := schedule (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3575 258100827445550543 9612939815982909 [⟨35,100000000,247945938576920336⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2835,1036⟩ (finish auxSeed5)) 3551 3575 51300 10653 439725) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3551 3575 51300 10653 439725 258100827445550543 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched5_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched5_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4127,5272862,5304531⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3551 3575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3930 1294 649 1200000 154581713650949134032 := approveClipFast 3930 1294 649 1200000 90 856 3178 154581713650949134032 (by decide +kernel)
theorem e22 : Band.Earn 3930 1294 649 4127 350660053992545280 := approveClipFast 3930 1294 649 4127 91 856 3178 350660053992545280 (by decide +kernel)
theorem e23 : Band.Earn 3930 1150 575 4127 301433327968119192 := approveClipFast 3930 1150 575 4127 95 742 3273 301433327968119192 (by decide +kernel)
def r6 : Suite := ⟨⟨3930,1294,1200000,4127,5,653,329,613,649,575,1150,7⟩,650,653,614,8,7,0,15091,174972,1606413,333589,1462519,303707,63068,⟨5134,6,655,78,70,110,12,177,34,4007700720110,606,181⟩,⟨24719,6,655,107,298,148,25,353,81,39,992,293⟩,5643,1686,1373,153⟩
theorem ts6 : SoundFracSemi r6 3575 51300 10653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3551 3575 51300 10653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3551 3575 g0 g3 g0loss 154581713650949134032 350660053992545280 131859437830145776512 301433327968119192 g0ok g3ok g0lossok fp e21 e22 e16 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1741,716⟩) 3551 3575 51300 10653 429000) 35 255529070343211827 := ⟨r6,40,324,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1741,716⟩) 3575 265683959211842034 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1741,716⟩) 3551 3575 51300 10653 429000) := schedule (strip auxSeed6 empty ⟨1741,716⟩) 3575 265683959211842034 3203337240705833 [⟨35,100000000,255529070343211827⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1741,716⟩) 3551 3575 51300 10653 429000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 429000) 35 255529070343211827 := ⟨r6,40,324,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 265683959211842034 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 429000) := schedule (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3575 265683959211842034 6406674480245861 [⟨35,100000000,255529070343211827⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1741,716⟩ ⟨2835,1036⟩) 3551 3575 51300 10653 429000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3551 3575 51300 10653 429000) 35 255529070343211827 := ⟨r6,40,324,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3575 265683959211842034 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3551 3575 51300 10653 429000) := schedule (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3575 265683959211842034 9612939815982909 [⟨35,100000000,255529070343211827⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2835,1036⟩ (finish auxSeed6)) 3551 3575 51300 10653 429000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3551 3575 51300 10653 429000 265683959211842034 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1741,716⟩ sched6_0 (WindowCoverSemantic.more ⟨1741,716⟩ ⟨2835,1036⟩ sched6_1 (WindowCoverSemantic.last ⟨2835,1036⟩ sched6_2))⟩
def stops : List Stop := [⟨707850,145801621693214057,120173812167893654⟩,⟨643500,125165109806981598,140810324054126113⟩,⟨589875,105283187415414011,160692246445693700⟩,⟨525525,66619757276152446,199355676584955265⟩,⟨482625,45911133579096258,220064300282011453⟩,⟨439725,7874606415557168,258100827445550543⟩,⟨429000,291474649265677,265683959211842034⟩]
theorem gate : doorsSemantic d0 3551 3575 51300 10653 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨448501320000106850653,346641643713277459,1001132,[]⟩
theorem fit : fitAllPlus d0 g0loss 3551 3575 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3575 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[8411],[25735,25411],[46522,46423,43679],[52703,52626,50528,35619],[61431,61374,59853,50708,43919],[65092,65041,63692,55859,50471,35135],[68502,68457,67242,60359,55842,44614,35577]],[(0,429000),(429000,10725),(439725,37024),(476749,10725),(487474,37024),(524498,10725),(535223,37024),(572247,17628),(589875,30121),(619996,17628),(637624,5876),(643500,24245),(667745,17628),(685373,30121),(715494,48776),(764270,46722),(810992,47749),(858741,58474),(917215,47749),(964964,132522),(1097486,2130962806)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3551 3575 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3551 3575 51300 10653 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3551to3575

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan516to524
theorem fp : FracPrice 516 48265 1548 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,113520,589161,589161⟩
def g1 : Grid := ⟨5252,1728,3860,⟨3283959525,19991389804500,7378536057120,281750681307631584⟩,43666804621032⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 278393878938506880
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5782,1748427,1763004⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 516 524 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5252 1728 1392 113520 30888612721816031448 := approveClipFast 5252 1728 1392 113520 0 2716 3734 30888612721816031448 (by decide +kernel)
theorem e1 : Band.Earn 5252 1728 1392 5782 960506952132286008 := approveClipFast 5252 1728 1392 5782 0 2259 3734 960506952132286008 (by decide +kernel)
theorem e2 : Band.Earn 5252 1728 900 113520 45038446902435150720 := approveClipFast 5252 1728 900 113520 124 1240 4226 45038446902435150720 (by decide +kernel)
theorem e3 : Band.Earn 5252 1728 900 5782 1563487156565622720 := approveClipFast 5252 1728 900 5782 124 1240 4226 1563487156565622720 (by decide +kernel)
def r0 : Suite := ⟨⟨5252,1728,113520,5782,32,1314,623,984,1392,900,1728,4⟩,1291,1314,990,10,9,0,2616,356534,8493197,272401,7398763,237300,7610,⟨2315,6,876,82,28,60,11,113,24,2002900810060,596,184⟩,⟨72151,6,876,156,806,312,32,855,108,54,1788,418⟩,5252,1728,2405,216⟩
theorem ts0 : SoundFracSemi r0 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 516 524 g1 g1 g1loss 30888612721816031448 960506952132286008 45038446902435150720 1563487156565622720 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨626,206⟩) 516 524 48265 1548 518760) 14 134305558732206550 := ⟨r0,330,691,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5252,1728,113520,5782,32,1314,620,984,1392,900,1728,4⟩,1291,1314,990,10,9,0,2637,359489,8531338,273625,7430883,238330,7643,⟨2304,6,876,82,28,60,11,113,24,2002900810060,596,184⟩,⟨71828,6,876,156,792,312,32,855,108,54,1788,418⟩,5252,1728,2399,215⟩
theorem ts1 : SoundFracSemi r1 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 516 524 g1 g1 g1loss 30888612721816031448 960506952132286008 45038446902435150720 1563487156565622720 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨626,206⟩) 516 524 48265 1548 518760) 13 133717934363392056 := ⟨r1,330,694,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨626,206⟩) 524 201791352708062046 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨626,206⟩) 516 524 48265 1548 518760) := schedule (strip auxSeed0 empty ⟨626,206⟩) 524 201791352708062046 5045460392303561 [⟨14,6675925,134305558732206550⟩,⟨13,100000000,133717934363392056⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨626,206⟩) 516 524 48265 1548 518760) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4626,1522,3400,⟨2244769704,12036383249766,4442256420016,149430775531452432⟩,26293516914492⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 147649849225984440
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4626 1522 1243 113520 18215099478084759840 := approveClipFast 4626 1522 1243 113520 0 2443 3272 18215099478084759840 (by decide +kernel)
theorem e5 : Band.Earn 4626 1522 1243 5782 583618335247235952 := approveClipFast 4626 1522 1243 5782 0 2443 3272 583618335247235952 (by decide +kernel)
theorem e6 : Band.Earn 4626 1522 793 113520 27168590859472215432 := approveClipFast 4626 1522 793 113520 109 1093 3722 27168590859472215432 (by decide +kernel)
theorem e7 : Band.Earn 4626 1522 793 5782 996413734141169256 := approveClipFast 4626 1522 793 5782 109 1093 3722 996413734141169256 (by decide +kernel)
def r2 : Suite := ⟨⟨4626,1522,113520,5782,32,1175,576,876,1243,793,1522,4⟩,1152,1175,882,9,8,0,1943,263950,5875308,188438,5196634,166671,5345,⟨2286,6,771,79,29,59,11,112,24,3003300710059,535,169⟩,⟨71270,6,771,155,803,312,32,855,108,54,1782,416⟩,4669,1522,2547,226⟩
theorem ts2 : SoundFracSemi r2 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 516 524 g2 g2 g2loss 18215099478084759840 583618335247235952 27168590859472215432 996413734141169256 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨626,206⟩ ⟨1252,412⟩) 516 524 48265 1548 518760) 17 131505103305736883 := ⟨r2,299,599,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4626,1522,113520,5782,32,1175,555,860,1243,793,1522,4⟩,1152,1175,866,9,9,0,1939,263439,6442417,206627,5666566,181743,5829,⟨2085,6,771,79,26,55,11,107,23,2003000710055,530,167⟩,⟨64996,6,771,147,815,312,32,855,108,54,1734,400⟩,4626,1522,2432,216⟩
theorem ts3 : SoundFracSemi r3 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 516 524 g2 g2 g2loss 18215099478084759840 583618335247235952 27168590859472215432 996413734141169256 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨626,206⟩ ⟨1252,412⟩) 516 524 48265 1548 518760) 16 120309351707664814 := ⟨r3,315,630,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4626,1522,113520,5782,32,1175,555,845,1243,793,1522,4⟩,1152,1175,852,10,9,0,2082,246161,6773279,217238,5936339,190395,6106,⟨1983,6,771,72,28,52,11,105,23,52,534,165⟩,⟨61821,6,771,144,760,312,32,855,108,54,1716,394⟩,4626,1522,2372,211⟩
theorem ts4 : SoundFracSemi r4 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 516 524 g2 g2 g2loss 18215099478084759840 583618335247235952 27168590859472215432 996413734141169256 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨626,206⟩ ⟨1252,412⟩) 516 524 48265 1548 518760) 15 114947075831763596 := ⟨r4,330,660,t4,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨626,206⟩ ⟨1252,412⟩) 524 201791352708062046 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨626,206⟩ ⟨1252,412⟩) 516 524 48265 1548 518760) := schedule (strip auxSeed0 ⟨626,206⟩ ⟨1252,412⟩) 524 201791352708062046 16442502005271092 [⟨17,5560970,131505103305736883⟩,⟨16,11152228,120309351707664814⟩,⟨15,100000000,114947075831763596⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨626,206⟩ ⟨1252,412⟩) 516 524 48265 1548 518760) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,leaf0_1_2,trivial⟩
theorem e8 : Band.Earn 4000 1316 1087 113520 10009271945667939840 := approveClipFast 4000 1316 1087 113520 0 2149 2817 10009271945667939840 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1087 5782 345413842539374304 := approveClipFast 4000 1316 1087 5782 0 2149 2817 345413842539374304 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 685 113520 15232715306757758304 := approveClipFast 4000 1316 685 113520 94 943 3219 15232715306757758304 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 685 5782 588515182611639696 := approveClipFast 4000 1316 685 5782 94 943 3219 588515182611639696 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1316,113520,5782,32,1029,555,792,1087,685,1316,4⟩,1006,1029,799,7,6,0,1604,188715,3115360,99918,2854919,91565,2936,⟨2787,6,667,86,33,62,12,125,26,3003700770062,584,183⟩,⟨86890,6,667,171,895,300,33,860,109,55,1883,449⟩,5387,1688,3024,263⟩
theorem ts5 : SoundFracSemi r5 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 516 524 g0 g0 g0loss 10009271945667939840 345413842539374304 15232715306757758304 588515182611639696 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1252,412⟩ (finish auxSeed0)) 516 524 48265 1548 518760) 21 189746218434386032 := ⟨r5,237,474,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,113520,5782,32,1029,486,699,1087,685,1316,4⟩,1006,1029,707,10,9,0,1446,149785,5152346,165250,4553120,146031,4683,⟨1686,6,667,63,27,59,10,104,22,2002800610059,467,142⟩,⟨52538,6,667,132,739,312,32,855,108,54,1644,370⟩,4000,1316,2351,208⟩
theorem ts6 : SoundFracSemi r6 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 516 524 g0 g0 g0loss 10009271945667939840 345413842539374304 15232715306757758304 588515182611639696 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1252,412⟩ (finish auxSeed0)) 516 524 48265 1548 518760) 15 97786247805348925 := ⟨r6,330,660,t6,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1252,412⟩ (finish auxSeed0)) 524 201791352708062046 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1252,412⟩ (finish auxSeed0)) 516 524 48265 1548 518760) := schedule (strip auxSeed0 ⟨1252,412⟩ (finish auxSeed0)) 524 201791352708062046 95896619357133749 [⟨21,27797190,189746218434386032⟩,⟨15,100000000,97786247805348925⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1252,412⟩ (finish auxSeed0)) 516 524 48265 1548 518760) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
theorem f0 : windowSemantic d0 516 524 48265 1548 518760 201791352708062046 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨626,206⟩ sched0_0 (WindowCoverSemantic.more ⟨626,206⟩ ⟨1252,412⟩ sched0_1 (WindowCoverSemantic.last ⟨1252,412⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,5782,1748427,1763004⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 516 524 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r7 : Suite := ⟨⟨5252,1728,113520,5782,32,1314,623,1079,1392,900,1728,4⟩,1291,1314,1083,7,6,0,2562,493510,5865639,188128,5269291,169001,5420,⟨3351,6,876,112,30,74,12,135,29,3003301010071,738,235⟩,⟨104471,6,876,195,820,322,35,938,121,58,2105,509⟩,7159,2280,2894,256⟩
theorem ts7 : SoundFracSemi r7 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 516 524 g1 g1 g1loss 30888612721816031448 960506952132286008 45038446902435150720 1563487156565622720 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨626,206⟩) 516 524 48265 1548 369420) 14 234745750919376633 := ⟨r7,235,691,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨5252,1728,113520,5782,32,1314,620,1079,1392,900,1728,4⟩,1291,1314,1083,7,6,0,2579,496750,5891980,188973,5292167,169735,5443,⟨3336,6,876,112,30,74,12,134,29,3003301010071,737,235⟩,⟨104003,6,876,194,827,321,35,934,120,58,2095,506⟩,7147,2280,2887,256⟩
theorem ts8 : SoundFracSemi r8 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 516 524 g1 g1 g1loss 30888612721816031448 960506952132286008 45038446902435150720 1563487156565622720 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨626,206⟩) 516 524 48265 1548 369420) 13 233598854516037397 := ⟨r8,235,694,t8,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨626,206⟩) 524 256039252555423662 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨626,206⟩) 516 524 48265 1548 369420) := schedule (strip auxSeed1 empty ⟨626,206⟩) 524 256039252555423662 5045460392303561 [⟨14,6675925,234745750919376633⟩,⟨13,100000000,233598854516037397⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨626,206⟩) 516 524 48265 1548 369420) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r9 : Suite := ⟨⟨4626,1522,113520,5782,32,1175,576,940,1243,793,1522,4⟩,1152,1175,945,7,6,0,2152,343430,4513281,144754,4084585,131004,4201,⟨2976,6,771,99,30,66,12,128,27,3003400890066,659,209⟩,⟨92777,6,771,180,835,319,33,888,113,56,1965,471⟩,6212,1970,2906,255⟩
theorem ts9 : SoundFracSemi r9 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 516 524 g2 g2 g2loss 18215099478084759840 583618335247235952 27168590859472215432 996413734141169256 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨626,206⟩ ⟨1252,412⟩) 516 524 48265 1548 369420) 17 204685083708147714 := ⟨r9,235,599,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4626,1522,113520,5782,32,1175,555,940,1243,793,1522,4⟩,1152,1175,944,7,6,0,1888,363189,4677816,150031,4227774,135597,4348,⟨2871,6,771,99,29,64,12,124,27,3003300890064,655,209⟩,⟨89514,6,771,178,798,309,33,872,111,55,1937,465⟩,6160,1966,2854,251⟩
theorem ts10 : SoundFracSemi r10 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 516 524 g2 g2 g2loss 18215099478084759840 583618335247235952 27168590859472215432 996413734141169256 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨626,206⟩ ⟨1252,412⟩) 516 524 48265 1548 369420) 16 196981584188127865 := ⟨r10,235,620,t10,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨626,206⟩ ⟨1252,412⟩) 524 256039252555423662 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨626,206⟩ ⟨1252,412⟩) 516 524 48265 1548 369420) := schedule (strip auxSeed1 ⟨626,206⟩ ⟨1252,412⟩) 524 256039252555423662 16442502005271092 [⟨17,5560970,204685083708147714⟩,⟨16,100000000,196981584188127865⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨626,206⟩ ⟨1252,412⟩) 516 524 48265 1548 369420) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def r11 : Suite := ⟨⟨4000,1316,113520,5782,32,1029,586,808,1087,685,1316,4⟩,1006,1029,815,6,6,0,1536,180388,2684415,86097,2488156,79802,2559,⟨3235,6,667,98,33,72,12,133,29,3003700880070,658,207⟩,⟨100838,6,667,183,1036,328,34,921,118,58,2016,482⟩,6343,1996,3258,282⟩
theorem ts11 : SoundFracSemi r11 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 516 524 g0 g0 g0loss 10009271945667939840 345413842539374304 15232715306757758304 588515182611639696 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1252,412⟩ (finish auxSeed1)) 516 524 48265 1548 369420) 22 248260025005236636 := ⟨r11,221,443,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨4000,1316,113520,5782,32,1029,486,794,1087,685,1316,4⟩,1006,1029,799,7,6,0,1543,245630,3558354,114126,3242665,104001,3335,⟨2440,6,667,86,28,63,11,117,25,2003200780063,582,181⟩,⟨76073,6,667,162,776,312,32,855,108,54,1824,430⟩,5329,1658,2830,246⟩
theorem ts12 : SoundFracSemi r12 524 48265 1548 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 516 524 48265 1548 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 516 524 g0 g0 g0loss 10009271945667939840 345413842539374304 15232715306757758304 588515182611639696 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1252,412⟩ (finish auxSeed1)) 516 524 48265 1548 369420) 18 164816565210880276 := ⟨r12,235,543,t12,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1252,412⟩ (finish auxSeed1)) 524 256039252555423662 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1252,412⟩ (finish auxSeed1)) 516 524 48265 1548 369420) := schedule (strip auxSeed1 ⟨1252,412⟩ (finish auxSeed1)) 524 256039252555423662 83924320121209843 [⟨22,17540168,248260025005236636⟩,⟨18,100000000,164816565210880276⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1252,412⟩ (finish auxSeed1)) 516 524 48265 1548 369420) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 516 524 48265 1548 369420 256039252555423662 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨626,206⟩ sched1_0 (WindowCoverSemantic.more ⟨626,206⟩ ⟨1252,412⟩ sched1_1 (WindowCoverSemantic.last ⟨1252,412⟩ sched1_2))⟩
def stops : List Stop := [⟨518760,63947750700113665,201791352708062046⟩,⟨369420,9699850852752049,256039252555423662⟩]
theorem gate : doorsSemantic d0 516 524 48265 1548 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨451061197572345958081,342794104130720881,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 516 524 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 524 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[27557],[51890,49108]],[(0,369420),(369420,47749),(417169,47749),(464918,47749),(512667,6093),(518760,41656),(560416,6093),(566509,41656),(608165,6093),(614258,41656),(655914,6093),(662007,41656),(703663,6093),(709756,41656),(751412,6093),(757505,41656),(799161,6093),(805254,41656),(846910,6093),(853003,41656),(894659,6093),(900752,41656),(942408,6093),(948501,41656),(990157,6093),(996250,41656),(1037906,6093),(1043999,41656),(1085655,6093),(1091748,41656),(1133404,6093),(1139497,41656),(1181153,6093),(1187246,41656),(1228902,6093),(1234995,41656),(1276651,6093),(1282744,41656),(1324400,6093),(1330493,41656),(1372149,6093),(1378242,41656),(1419898,6093),(1425991,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 516 524 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 516 524 48265 1548 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan516to524

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan474to487
theorem fp : FracPrice 474 48223 1422 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,104280,589050,589050⟩
def g1 : Grid := ⟨5378,1770,3953,⟨3527772024,21991733197142,8118961401520,317345878217164656⟩,48042588592932⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 313562731715438352
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5908,1712698,1736923⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 474 487 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5378 1770 1466 104280 29624496673515149520 := approveClipFast 5378 1770 1466 104280 0 2902 3783 29624496673515149520 (by decide +kernel)
theorem e1 : Band.Earn 5378 1770 1466 5908 1024041532778035920 := approveClipFast 5378 1770 1466 5908 0 2301 3783 1024041532778035920 (by decide +kernel)
theorem e2 : Band.Earn 5378 1770 969 104280 44274642805653935184 := approveClipFast 5378 1770 969 104280 108 1411 4280 44274642805653935184 (by decide +kernel)
theorem e3 : Band.Earn 5378 1770 969 5908 1694349510370751952 := approveClipFast 5378 1770 969 5908 108 1411 4280 1694349510370751952 (by decide +kernel)
def r0 : Suite := ⟨⟨5378,1770,104280,5908,34,1385,659,1022,1466,969,1770,4⟩,1360,1385,1029,10,9,0,2649,372334,9507534,280358,8254327,243403,7177,⟨2221,6,897,84,26,58,11,113,24,2002700830058,608,188⟩,⟨75312,6,897,159,839,312,32,855,108,54,1806,424⟩,5378,1770,2454,221⟩
theorem ts0 : SoundFracSemi r0 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 474 487 g1 g1 g1loss 29624496673515149520 1024041532778035920 44274642805653935184 1694349510370751952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨689,228⟩) 474 487 48223 1422 559563) 14 132265008233175057 := ⟨r0,363,726,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5378,1770,104280,5908,34,1385,654,1006,1466,969,1770,4⟩,1360,1385,1013,10,10,0,2530,355435,10025847,295642,8675371,255819,7543,⟨2106,6,897,83,25,55,11,108,23,55,603,187⟩,⟨71419,6,897,154,863,312,32,855,108,54,1776,414⟩,5378,1770,2389,215⟩
theorem ts1 : SoundFracSemi r1 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 474 487 g1 g1 g1loss 29624496673515149520 1024041532778035920 44274642805653935184 1694349510370751952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨689,228⟩) 474 487 48223 1422 559563) 13 125906408890228615 := ⟨r1,379,758,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨5378,1770,104280,5908,34,1385,654,1002,1466,969,1770,4⟩,1360,1385,1009,11,10,0,2492,350011,10139095,298981,8766923,258519,7623,⟨2083,6,897,77,27,55,11,107,23,55,566,175⟩,⟨70621,6,897,154,810,312,32,855,108,54,1776,414⟩,5378,1770,2376,214⟩
theorem ts2 : SoundFracSemi r2 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 474 487 g1 g1 g1loss 29624496673515149520 1024041532778035920 44274642805653935184 1694349510370751952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨689,228⟩) 474 487 48223 1422 559563) 12 124611786189628289 := ⟨r2,383,766,t2,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨689,228⟩) 487 206328537735547327 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨689,228⟩) 474 487 48223 1422 559563) := schedule (strip auxSeed0 empty ⟨689,228⟩) 487 206328537735547327 6315166495125331 [⟨14,6675925,132265008233175057⟩,⟨13,13402945,125906408890228615⟩,⟨12,100000000,124611786189628289⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨689,228⟩) 474 487 48223 1422 559563) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,leaf0_0_2,trivial⟩
def g2 : Grid := ⟨4689,1542,3446,⟨2335661296,12693511287448,4682943301876,159755010485482080⟩,27727212672132⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 157853357764944408
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4689 1542 1296 104280 16696910939267363256 := approveClipFast 4689 1542 1296 104280 0 2585 3280 16696910939267363256 (by decide +kernel)
theorem e5 : Band.Earn 4689 1542 1296 5908 592298514009654264 := approveClipFast 4689 1542 1296 5908 0 2585 3280 592298514009654264 (by decide +kernel)
theorem e6 : Band.Earn 4689 1542 845 104280 25620488147721800592 := approveClipFast 4689 1542 845 104280 94 1232 3731 25620488147721800592 (by decide +kernel)
theorem e7 : Band.Earn 4689 1542 845 5908 1041727499747429328 := approveClipFast 4689 1542 845 5908 94 1232 3731 1041727499747429328 (by decide +kernel)
def r3 : Suite := ⟨⟨4689,1542,104280,5908,34,1226,579,896,1296,845,1542,4⟩,1201,1226,903,9,8,0,2036,285217,6722945,198246,5921480,174612,5148,⟨2079,6,782,80,26,55,11,107,23,2002900720055,536,169⟩,⟨70489,6,782,154,804,312,32,855,108,54,1776,414⟩,4689,1542,2543,226⟩
theorem ts3 : SoundFracSemi r3 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 474 487 g2 g2 g2loss 16696910939267363256 592298514009654264 25620488147721800592 1041727499747429328 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 559563) 16 122496833798279755 := ⟨r3,330,660,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4689,1542,104280,5908,34,1226,579,843,1296,845,1542,4⟩,1201,1226,851,11,10,0,1813,223637,7888459,232614,6868752,202545,5972,⟨1772,6,782,67,27,59,10,104,22,59,503,154⟩,⟨60075,6,782,141,810,312,32,855,108,54,1698,388⟩,4689,1542,2348,210⟩
theorem ts4 : SoundFracSemi r4 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 474 487 g2 g2 g2loss 16696910939267363256 592298514009654264 25620488147721800592 1041727499747429328 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 559563) 12 105969524245417088 := ⟨r4,383,766,t4,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨689,228⟩ ⟨1378,454⟩) 487 206328537735547327 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 559563) := schedule (strip auxSeed0 ⟨689,228⟩ ⟨1378,454⟩) 487 206328537735547327 25122743185993151 [⟨16,23878030,122496833798279755⟩,⟨12,100000000,105969524245417088⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 559563) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1119 104280 8671889635619391720 := approveClipFast 4000 1316 1119 104280 0 2245 2785 8671889635619391720 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1119 5908 333892383081443496 := approveClipFast 4000 1316 1119 5908 0 2245 2785 333892383081443496 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 721 104280 13618286433344804472 := approveClipFast 4000 1316 721 104280 80 1051 3183 13618286433344804472 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 721 5908 586199124431475768 := approveClipFast 4000 1316 721 5908 80 1051 3183 586199124431475768 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1316,104280,5908,34,1060,568,814,1119,721,1316,4⟩,1035,1060,821,7,6,0,1447,201284,3156630,93082,2905012,85663,2526,⟨2751,6,667,86,32,62,12,124,26,3003600770062,583,183⟩,⟨93271,6,667,177,935,321,33,889,114,56,1948,466⟩,5398,1696,3168,275⟩
theorem ts5 : SoundFracSemi r5 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 474 487 g0 g0 g0loss 8671889635619391720 333892383081443496 13618286433344804472 586199124431475768 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1378,454⟩ (finish auxSeed0)) 474 487 48223 1422 559563) 21 191369333608833085 := ⟨r5,246,492,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,104280,5908,34,1060,501,700,1119,721,1316,4⟩,1035,1060,710,10,9,0,1422,140185,5463108,161096,4824207,142256,4194,⟨1590,6,667,63,25,59,10,104,22,2002600610059,467,142⟩,⟨53893,6,667,134,729,312,32,855,108,54,1656,374⟩,4000,1316,2407,213⟩
theorem ts6 : SoundFracSemi r6 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 474 487 g0 g0 g0loss 8671889635619391720 333892383081443496 13618286433344804472 586199124431475768 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1378,454⟩ (finish auxSeed0)) 474 487 48223 1422 559563) 14 94663010715480961 := ⟨r6,360,720,t6,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1378,454⟩ (finish auxSeed0)) 487 206328537735547327 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1378,454⟩ (finish auxSeed0)) 474 487 48223 1422 559563) := schedule (strip auxSeed0 ⟨1378,454⟩ (finish auxSeed0)) 487 206328537735547327 102964594931962384 [⟨21,32616055,191369333608833085⟩,⟨14,100000000,94663010715480961⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1378,454⟩ (finish auxSeed0)) 474 487 48223 1422 559563) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
theorem f0 : windowSemantic d0 474 487 48223 1422 559563 206328537735547327 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨689,228⟩ sched0_0 (WindowCoverSemantic.more ⟨689,228⟩ ⟨1378,454⟩ sched0_1 (WindowCoverSemantic.last ⟨1378,454⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,5908,1712698,1736923⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 474 487 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r7 : Suite := ⟨⟨5378,1770,104280,5908,34,1385,659,1106,1466,969,1770,4⟩,1360,1385,1111,8,7,0,2619,495886,7151116,210872,6348867,187215,5520,⟨2953,6,897,102,29,66,12,128,27,2003200920066,677,213⟩,⟨100128,6,897,186,890,326,34,920,118,57,2033,488⟩,6303,1984,2830,252⟩
theorem ts7 : SoundFracSemi r7 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 474 487 g1 g1 g1loss 29624496673515149520 1024041532778035920 44274642805653935184 1694349510370751952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨689,228⟩) 474 487 48223 1422 407619) 14 189454190241092692 := ⟨r7,279,726,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨5378,1770,104280,5908,34,1385,654,1106,1466,969,1770,4⟩,1360,1385,1111,8,7,0,2648,501420,7202120,212376,6392590,188504,5558,⟨2932,6,897,102,29,65,12,127,27,2003200920065,676,213⟩,⟨99419,6,897,186,872,323,34,916,117,57,2029,487⟩,6290,1982,2820,251⟩
theorem ts8 : SoundFracSemi r8 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 474 487 g1 g1 g1loss 29624496673515149520 1024041532778035920 44274642805653935184 1694349510370751952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨689,228⟩) 474 487 48223 1422 407619) 13 187942745968378831 := ⟨r8,279,731,t8,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨689,228⟩) 487 240142361751229178 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨689,228⟩) 474 487 48223 1422 407619) := schedule (strip auxSeed1 empty ⟨689,228⟩) 487 240142361751229178 6315166495125331 [⟨14,6675925,189454190241092692⟩,⟨13,100000000,187942745968378831⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨689,228⟩) 474 487 48223 1422 407619) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r9 : Suite := ⟨⟨4689,1542,104280,5908,34,1226,632,947,1296,845,1542,4⟩,1201,1226,953,8,7,0,1863,299538,5125986,151155,4598240,135592,3998,⟨2727,6,782,89,31,61,12,123,26,3003500800061,600,189⟩,⟨92449,6,782,176,940,318,33,887,113,56,1940,463⟩,5458,1720,2913,257⟩
theorem ts9 : SoundFracSemi r9 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 474 487 g2 g2 g2loss 16696910939267363256 592298514009654264 25620488147721800592 1041727499747429328 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 407619) 18 173145848689417189 := ⟨r9,279,594,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4689,1542,104280,5908,34,1226,579,947,1296,845,1542,4⟩,1201,1226,952,8,7,0,1852,349777,5603423,165233,5008497,147690,4355,⟨2494,6,782,89,28,64,11,117,25,2003100800064,594,187⟩,⟨84573,6,782,170,840,312,32,855,108,54,1872,446⟩,5369,1692,2786,246⟩
theorem ts10 : SoundFracSemi r10 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 474 487 g2 g2 g2loss 16696910939267363256 592298514009654264 25620488147721800592 1041727499747429328 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 407619) 16 156853540366422890 := ⟨r10,279,647,t10,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨689,228⟩ ⟨1378,454⟩) 487 240142361751229178 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 407619) := schedule (strip auxSeed1 ⟨689,228⟩ ⟨1378,454⟩) 487 240142361751229178 17995048443327650 [⟨18,10561466,173145848689417189⟩,⟨16,100000000,156853540366422890⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 407619) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1378,454⟩ (finish auxSeed1)) 474 487 48223 1422 407619) 21 191369333608833085 := ⟨r5,246,492,t5,by decide +kernel⟩
def r11 : Suite := ⟨⟨4000,1316,104280,5908,34,1060,501,781,1119,721,1316,4⟩,1035,1060,787,8,7,0,1371,219720,4145865,122253,3741480,110328,3253,⟨2095,6,667,76,28,55,11,107,23,2003100680055,515,161⟩,⟨71015,6,667,154,833,312,32,855,108,54,1776,414⟩,4542,1420,2764,242⟩
theorem ts11 : SoundFracSemi r11 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 474 487 g0 g0 g0loss 8671889635619391720 333892383081443496 13618286433344804472 586199124431475768 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1378,454⟩ (finish auxSeed1)) 474 487 48223 1422 407619) 19 129934502118042928 := ⟨r11,279,559,t11,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1378,454⟩ (finish auxSeed1)) 487 240142361751229178 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1378,454⟩ (finish auxSeed1)) 474 487 48223 1422 407619) := schedule (strip auxSeed1 ⟨1378,454⟩ (finish auxSeed1)) 487 240142361751229178 102964594931962384 [⟨21,9113855,191369333608833085⟩,⟨19,100000000,129934502118042928⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1378,454⟩ (finish auxSeed1)) 474 487 48223 1422 407619) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 474 487 48223 1422 407619 240142361751229178 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨689,228⟩ sched1_0 (WindowCoverSemantic.more ⟨689,228⟩ ⟨1378,454⟩ sched1_1 (WindowCoverSemantic.last ⟨1378,454⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5908,1712698,1736923⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 474 487 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r12 : Suite := ⟨⟨5378,1770,104280,5908,34,1385,659,1141,1466,969,1770,4⟩,1360,1385,1145,7,6,0,2419,551530,6169687,181931,5555259,163813,4830,⟨3423,6,897,114,30,67,13,137,29,3003301030067,752,239⟩,⟨116056,6,897,203,904,339,36,985,127,60,2200,531⟩,7355,2338,3047,269⟩
theorem ts12 : SoundFracSemi r12 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 474 487 g1 g1 g1loss 29624496673515149520 1024041532778035920 44274642805653935184 1694349510370751952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨689,228⟩) 474 487 48223 1422 356484) 14 245000950965635729 := ⟨r12,244,726,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨5378,1770,104280,5908,34,1385,654,1141,1466,969,1770,4⟩,1360,1385,1145,7,6,0,2444,557240,6213692,183229,5593516,164941,4863,⟨3399,6,897,114,30,67,13,136,29,3003301030067,751,239⟩,⟨115234,6,897,203,889,337,36,979,127,60,2194,531⟩,7342,2338,3036,269⟩
theorem ts13 : SoundFracSemi r13 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 474 487 g1 g1 g1loss 29624496673515149520 1024041532778035920 44274642805653935184 1694349510370751952 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨689,228⟩) 474 487 48223 1422 356484) 13 243175886732439771 := ⟨r13,244,731,t13,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨689,228⟩) 487 264817911128450295 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨689,228⟩) 474 487 48223 1422 356484) := schedule (strip auxSeed2 empty ⟨689,228⟩) 487 264817911128450295 6315166495125331 [⟨14,6675925,245000950965635729⟩,⟨13,100000000,243175886732439771⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨689,228⟩) 474 487 48223 1422 356484) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def r14 : Suite := ⟨⟨4689,1542,104280,5908,34,1226,632,982,1296,845,1542,4⟩,1201,1226,987,7,6,0,1828,344998,4422489,130410,4023460,118643,3498,⟨3160,6,782,100,32,70,12,132,28,3003600900070,669,211⟩,⟨107156,6,782,191,958,330,35,947,122,59,2090,502⟩,6362,2008,3136,275⟩
theorem ts14 : SoundFracSemi r14 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 474 487 g2 g2 g2loss 16696910939267363256 592298514009654264 25620488147721800592 1041727499747429328 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 356484) 18 222624049492461600 := ⟨r14,244,594,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨4689,1542,104280,5908,34,1226,599,982,1296,845,1542,4⟩,1201,1226,987,7,6,0,1998,377434,4678963,137973,4246973,125234,3692,⟨2987,6,782,100,30,66,12,129,28,3003400900066,666,211⟩,⟨101282,6,782,187,896,329,34,924,119,58,2043,491⟩,6314,2002,3049,267⟩
theorem ts15 : SoundFracSemi r15 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 474 487 g2 g2 g2loss 16696910939267363256 592298514009654264 25620488147721800592 1041727499747429328 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 356484) 17 210000138865733642 := ⟨r15,244,627,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4689,1542,104280,5908,34,1226,579,982,1296,845,1542,4⟩,1201,1226,987,7,6,0,2100,397092,4834401,142556,4382435,129229,3810,⟨2891,6,782,100,29,65,12,125,27,2003200900065,665,209⟩,⟨98026,6,782,185,859,319,34,911,116,57,2018,484⟩,6287,1976,3000,263⟩
theorem ts16 : SoundFracSemi r16 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 474 487 g2 g2 g2loss 16696910939267363256 592298514009654264 25620488147721800592 1041727499747429328 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 356484) 16 201953626739128488 := ⟨r16,244,647,t16,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨689,228⟩ ⟨1378,454⟩) 487 264817911128450295 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 356484) := schedule (strip auxSeed2 ⟨689,228⟩ ⟨1378,454⟩) 487 264817911128450295 17995048443327650 [⟨18,5267775,222624049492461600⟩,⟨17,10561466,210000138865733642⟩,⟨16,100000000,201953626739128488⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨689,228⟩ ⟨1378,454⟩) 474 487 48223 1422 356484) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
def r17 : Suite := ⟨⟨4000,1316,104280,5908,34,1060,602,831,1119,721,1316,4⟩,1035,1060,838,6,5,0,1378,191340,2702167,79681,2518649,74269,2190,⟨3213,6,667,98,33,71,12,132,29,3003700880070,657,207⟩,⟨108957,6,667,193,955,336,35,955,123,59,2110,507⟩,6366,2006,3424,295⟩
theorem ts17 : SoundFracSemi r17 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 474 487 g0 g0 g0loss 8671889635619391720 333892383081443496 13618286433344804472 586199124431475768 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1378,454⟩ (finish auxSeed2)) 474 487 48223 1422 356484) 22 251893956675930531 := ⟨r17,229,458,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨4000,1316,104280,5908,34,1060,501,816,1119,721,1316,4⟩,1035,1060,821,7,6,0,1371,258146,3576881,105475,3273795,96537,2846,⟨2428,6,667,86,28,63,11,116,25,2003100780063,581,181⟩,⟨82312,6,667,167,850,312,32,855,108,54,1854,440⟩,5341,1664,2976,259⟩
theorem ts18 : SoundFracSemi r18 487 48223 1422 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 474 487 48223 1422 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 474 487 g0 g0 g0loss 8671889635619391720 333892383081443496 13618286433344804472 586199124431475768 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1378,454⟩ (finish auxSeed2)) 474 487 48223 1422 356484) 19 167464758465071792 := ⟨r18,244,559,t18,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1378,454⟩ (finish auxSeed2)) 487 264817911128450295 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1378,454⟩ (finish auxSeed2)) 474 487 48223 1422 356484) := schedule (strip auxSeed2 ⟨1378,454⟩ (finish auxSeed2)) 487 264817911128450295 90109887962154637 [⟨22,13108822,251893956675930531⟩,⟨19,100000000,167464758465071792⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1378,454⟩ (finish auxSeed2)) 474 487 48223 1422 356484) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem f2 : windowSemantic d0 474 487 48223 1422 356484 264817911128450295 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨689,228⟩ sched2_0 (WindowCoverSemantic.more ⟨689,228⟩ ⟨1378,454⟩ sched2_1 (WindowCoverSemantic.last ⟨1378,454⟩ sched2_2))⟩
def stops : List Stop := [⟨559563,59410565672628384,206328537735547327⟩,⟨407619,25596741656946533,240142361751229178⟩,⟨356484,921192279725416,264817911128450295⟩]
theorem gate : doorsSemantic d0 474 487 48223 1422 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨450807601549778430049,342601401985912729,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 474 487 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 487 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[12441],[38183,37717],[50636,50372,41921]],[(0,356484),(356484,47749),(404233,3386),(407619,44363),(451982,3386),(455368,44363),(499731,3386),(503117,44363),(547480,3386),(550866,8697),(559563,35666),(595229,3386),(598615,8697),(607312,35666),(642978,3386),(646364,8697),(655061,35666),(690727,3386),(694113,8697),(702810,35666),(738476,3386),(741862,8697),(750559,35666),(786225,3386),(789611,8697),(798308,35666),(833974,3386),(837360,8697),(846057,35666),(881723,3386),(885109,8697),(893806,35666),(929472,3386),(932858,8697),(941555,35666),(977221,3386),(980607,8697),(989304,35666),(1024970,3386),(1028356,8697),(1037053,35666),(1072719,3386),(1076105,8697),(1084802,35666),(1120468,3386),(1123854,8697),(1132551,35666),(1168217,3386),(1171603,8697),(1180300,35666),(1215966,3386),(1219352,8697),(1228049,35666),(1263715,3386),(1267101,8697),(1275798,35666),(1311464,3386),(1314850,8697),(1323547,35666),(1359213,3386),(1362599,8697),(1371296,35666),(1406962,3386),(1410348,8697),(1419045,35666),(1454711,3386),(1458097,8697),(1466794,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 474 487 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 474 487 48223 1422 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan474to487

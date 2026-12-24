import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan577to602
theorem fp : FracPrice 577 48326 1731 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,126940,588902,588902⟩
def g1 : Grid := ⟨5150,1694,3785,⟨3095023616,18474671651200,6817226268160,255340081186748544⟩,40356508291320⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 252299317962271056
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5430,1791345,1834689⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 577 602 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5150 1694 1286 126940 34986134836905024168 := approveClipFast 5150 1694 1286 126940 0 2427 3740 34986134836905024168 (by decide +kernel)
theorem e1 : Band.Earn 5150 1694 1286 5430 906136175517520032 := approveClipFast 5150 1694 1286 5430 0 1975 3740 906136175517520032 (by decide +kernel)
theorem e2 : Band.Earn 5150 1694 847 126940 47545457797718831808 := approveClipFast 5150 1694 847 126940 136 1110 4179 47545457797718831808 (by decide +kernel)
theorem e3 : Band.Earn 5150 1694 847 5430 1363338829401157728 := approveClipFast 5150 1694 847 5430 136 1110 4179 1363338829401157728 (by decide +kernel)
def r0 : Suite := ⟨⟨5150,1694,126940,5430,28,1215,574,900,1286,847,1694,5⟩,1194,1215,906,11,10,0,2702,294597,7800062,279392,6926395,248098,8886,⟨2375,6,859,74,33,62,11,116,25,62,557,171⟩,⟨66295,6,859,149,793,312,32,855,108,54,1746,404⟩,5150,1694,2256,201⟩
theorem ts0 : SoundFracSemi r0 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 577 602 g1 g1 g1loss 34986134836905024168 906136175517520032 47545457797718831808 1363338829401157728 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨575,188⟩) 577 602 48326 1731 568890) 14 126996180802242308 := ⟨r0,315,641,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨575,188⟩) 602 194671974193091592 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨575,188⟩) 577 602 48326 1731 568890) := schedule (strip auxSeed0 empty ⟨575,188⟩) 602 194671974193091592 4131244400581627 [⟨14,100000000,126996180802242308⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨575,188⟩) 577 602 48326 1731 568890) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨4575,1506,3363,⟨2173436668,11526202254814,4255800686722,141499614250348224⟩,25183618554852⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 139811542453704240
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4575 1506 1162 126940 21375602081299809144 := approveClipFast 4575 1506 1162 126940 0 2213 3303 21375602081299809144 (by decide +kernel)
theorem e5 : Band.Earn 4575 1506 1162 5430 569802902799223944 := approveClipFast 4575 1506 1162 5430 0 2213 3303 569802902799223944 (by decide +kernel)
theorem e6 : Band.Earn 4575 1506 753 126940 29698983890872941888 := approveClipFast 4575 1506 753 126940 120 986 3712 29698983890872941888 (by decide +kernel)
theorem e7 : Band.Earn 4575 1506 753 5430 898948749184413408 := approveClipFast 4575 1506 753 5430 120 986 3712 898948749184413408 (by decide +kernel)
def r1 : Suite := ⟨⟨4575,1506,126940,5430,28,1097,518,804,1162,753,1506,4⟩,1076,1097,810,10,9,0,2125,231011,5854964,209720,5255918,188262,6743,⟨2221,6,763,72,31,58,11,113,24,3003300680058,518,158⟩,⟨62001,6,763,144,771,312,32,855,108,54,1716,394⟩,4575,1506,2314,204⟩
theorem ts1 : SoundFracSemi r1 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 577 602 g2 g2 g2loss 21375602081299809144 569802902799223944 29698983890872941888 898948749184413408 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 568890) 16 117879739948010277 := ⟨r1,293,586,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4575,1506,126940,5430,28,1097,518,782,1162,753,1506,4⟩,1076,1097,789,11,10,0,2196,207474,6326308,226603,5648848,202337,7247,⟨2056,6,763,66,32,54,11,106,23,54,499,153⟩,⟨57381,6,763,138,771,312,32,855,108,54,1680,382⟩,4575,1506,2226,197⟩
theorem ts2 : SoundFracSemi r2 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 577 602 g2 g2 g2loss 21375602081299809144 569802902799223944 29698983890872941888 898948749184413408 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 568890) 14 109869796210967232 := ⟨r2,315,630,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨575,188⟩ ⟨1150,378⟩) 602 194671974193091592 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 568890) := schedule (strip auxSeed0 ⟨575,188⟩ ⟨1150,378⟩) 602 194671974193091592 15513231429925068 [⟨16,11813220,117879739948010277⟩,⟨14,100000000,109869796210967232⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 568890) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1030 126940 12261634044603162192 := approveClipFast 4000 1316 1030 126940 0 1978 2874 12261634044603162192 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1030 5430 350210923775965872 := approveClipFast 4000 1316 1030 5430 0 1978 2874 350210923775965872 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 658 126940 17378765598774845088 := approveClipFast 4000 1316 658 126940 105 862 3246 17378765598774845088 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 658 5430 553682234303954208 := approveClipFast 4000 1316 658 5430 105 862 3246 553682234303954208 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1316,126940,5430,28,973,525,749,1030,658,1316,4⟩,952,973,756,7,7,0,1795,168733,2961873,106092,2760187,98867,3541,⟨2932,6,667,86,35,65,12,127,27,3003900770065,586,185⟩,⟨81833,6,667,165,916,312,32,855,108,54,1842,436⟩,5508,1740,2844,246⟩
theorem ts3 : SoundFracSemi r3 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 577 602 g0 g0 g0loss 12261634044603162192 350210923775965872 17378765598774845088 553682234303954208 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1150,378⟩ (finish auxSeed0)) 577 602 48326 1731 568890) 21 187987320847499648 := ⟨r3,224,448,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4000,1316,126940,5430,28,973,497,735,1030,658,1316,4⟩,952,973,741,8,7,0,1625,175886,3373293,120828,3115705,111602,3997,⟨2574,6,667,77,34,66,11,119,26,3003800690065,530,167⟩,⟨71853,6,667,155,833,312,32,855,108,54,1782,416⟩,4819,1520,2665,231⟩
theorem ts4 : SoundFracSemi r4 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 577 602 g0 g0 g0loss 12261634044603162192 350210923775965872 17378765598774845088 553682234303954208 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1150,378⟩ (finish auxSeed0)) 577 602 48326 1731 568890) 20 150156104018677589 := ⟨r4,238,476,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,126940,5430,28,973,460,658,1030,658,1316,4⟩,952,973,666,10,10,0,1587,131127,4935241,176776,4439225,159009,5695,⟨1760,6,667,63,28,59,10,104,22,2003000600059,461,140⟩,⟨49112,6,667,128,690,312,32,855,108,54,1620,362⟩,4000,1316,2203,193⟩
theorem ts5 : SoundFracSemi r5 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 577 602 g0 g0 g0loss 12261634044603162192 350210923775965872 17378765598774845088 553682234303954208 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1150,378⟩ (finish auxSeed0)) 577 602 48326 1731 568890) 14 94225578276758922 := ⟨r5,315,630,t5,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1150,378⟩ (finish auxSeed0)) 602 194671974193091592 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1150,378⟩ (finish auxSeed0)) 577 602 48326 1731 568890) := schedule (strip auxSeed0 ⟨1150,378⟩ (finish auxSeed0)) 602 194671974193091592 90481963325009967 [⟨21,4548449,187987320847499648⟩,⟨20,32616055,150156104018677589⟩,⟨14,100000000,94225578276758922⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1150,378⟩ (finish auxSeed0)) 577 602 48326 1731 568890) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,leaf0_2_2,trivial⟩
theorem f0 : windowSemantic d0 577 602 48326 1731 568890 194671974193091592 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨575,188⟩ sched0_0 (WindowCoverSemantic.more ⟨575,188⟩ ⟨1150,378⟩ sched0_1 (WindowCoverSemantic.last ⟨1150,378⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,5430,1791345,1834689⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 577 602 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨5150,1694,126940,5430,28,1215,574,986,1286,847,1694,5⟩,1194,1215,990,8,7,0,2641,407590,5526329,197948,5041375,180578,6468,⟨3352,6,859,98,35,74,12,135,29,3003900880071,660,209⟩,⟨93571,6,859,180,855,322,33,890,114,56,1967,472⟩,6275,1988,2680,236⟩
theorem ts6 : SoundFracSemi r6 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 577 602 g1 g1 g1loss 34986134836905024168 906136175517520032 47545457797718831808 1363338829401157728 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨575,188⟩) 577 602 48326 1731 413574) 14 198468194117984301 := ⟨r6,229,641,t6,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨575,188⟩) 602 229857119561534917 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨575,188⟩) 577 602 48326 1731 413574) := schedule (strip auxSeed1 empty ⟨575,188⟩) 602 229857119561534917 4131244400581627 [⟨14,100000000,198468194117984301⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨575,188⟩) 577 602 48326 1731 413574) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r7 : Suite := ⟨⟨4575,1506,126940,5430,28,1097,537,868,1162,753,1506,4⟩,1076,1097,873,8,7,0,2257,288479,4329563,155081,3976596,142438,5102,⟨3004,6,763,88,35,67,12,130,28,3003900790067,601,189⟩,⟨83845,6,763,168,877,312,32,855,108,54,1860,442⟩,5601,1762,2691,235⟩
theorem ts7 : SoundFracSemi r7 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 577 602 g2 g2 g2loss 21375602081299809144 569802902799223944 29698983890872941888 898948749184413408 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 413574) 17 177162680204143619 := ⟨r7,229,560,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4575,1506,126940,5430,28,1097,518,868,1162,753,1506,4⟩,1076,1097,873,8,7,0,2385,304988,4482178,160548,4111512,147271,5275,⟨2901,6,763,87,34,65,12,126,27,3003700790065,597,185⟩,⟨80990,6,763,166,832,312,32,855,108,54,1848,438⟩,5538,1716,2645,231⟩
theorem ts8 : SoundFracSemi r8 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 577 602 g2 g2 g2loss 21375602081299809144 569802902799223944 29698983890872941888 898948749184413408 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 413574) 16 168679123843429483 := ⟨r8,229,579,t8,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨575,188⟩ ⟨1150,378⟩) 602 229857119561534917 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 413574) := schedule (strip auxSeed1 ⟨575,188⟩ ⟨1150,378⟩) 602 229857119561534917 13068673870922816 [⟨17,5560970,177162680204143619⟩,⟨16,100000000,168679123843429483⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 413574) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def r9 : Suite := ⟨⟨4000,1316,126940,5430,28,973,553,763,1030,658,1316,4⟩,952,973,770,7,6,0,1718,161187,2578302,92352,2427145,86938,3114,⟨3368,6,667,87,39,66,13,135,29,3004400780066,600,189⟩,⟨94008,6,667,177,975,307,34,892,114,56,1951,466⟩,5730,1806,3049,262⟩
theorem ts9 : SoundFracSemi r9 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 577 602 g0 g0 g0loss 12261634044603162192 350210923775965872 17378765598774845088 553682234303954208 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1150,378⟩ (finish auxSeed1)) 577 602 48326 1731 413574) 22 220328915194761660 := ⟨r9,210,420,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4000,1316,126940,5430,28,973,460,744,1030,658,1316,4⟩,952,973,749,8,7,0,1667,212303,3496609,125245,3231089,115735,4145,⟨2483,6,667,77,33,64,11,117,25,3003700690064,528,165⟩,⟨69319,6,667,152,831,312,32,855,108,54,1764,410⟩,4795,1500,2618,227⟩
theorem ts10 : SoundFracSemi r10 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 577 602 g0 g0 g0loss 12261634044603162192 350210923775965872 17378765598774845088 553682234303954208 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1150,378⟩ (finish auxSeed1)) 577 602 48326 1731 413574) 18 143493208684602753 := ⟨r10,229,513,t10,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1150,378⟩ (finish auxSeed1)) 602 229857119561534917 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1150,378⟩ (finish auxSeed1)) 577 602 48326 1731 413574) := schedule (strip auxSeed1 ⟨1150,378⟩ (finish auxSeed1)) 602 229857119561534917 79185661665546653 [⟨22,17540168,220328915194761660⟩,⟨18,100000000,143493208684602753⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1150,378⟩ (finish auxSeed1)) 577 602 48326 1731 413574) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 577 602 48326 1731 413574 229857119561534917 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨575,188⟩ sched1_0 (WindowCoverSemantic.more ⟨575,188⟩ ⟨1150,378⟩ sched1_1 (WindowCoverSemantic.last ⟨1150,378⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5430,1791345,1834689⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 577 602 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r11 : Suite := ⟨⟨5150,1694,126940,5430,28,1215,574,1004,1286,847,1694,5⟩,1194,1215,1008,7,6,0,2806,433111,5051241,180931,4647506,166470,5962,⟨3667,6,859,110,34,71,13,142,30,3003701000071,739,231⟩,⟨102371,6,859,192,827,332,34,928,119,58,2077,501⟩,7328,2292,2804,246⟩
theorem ts11 : SoundFracSemi r11 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 577 602 g1 g1 g1loss 34986134836905024168 906136175517520032 47545457797718831808 1363338829401157728 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨575,188⟩) 577 602 48326 1731 381066) 14 241477349061623128 := ⟨r11,211,641,t11,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨575,188⟩) 602 258480198759066189 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨575,188⟩) 577 602 48326 1731 381066) := schedule (strip auxSeed2 empty ⟨575,188⟩) 602 258480198759066189 4131244400581627 [⟨14,100000000,241477349061623128⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨575,188⟩) 577 602 48326 1731 381066) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r12 : Suite := ⟨⟨4575,1506,126940,5430,28,1097,537,886,1162,753,1506,4⟩,1076,1097,891,7,6,0,2427,310418,3957359,141749,3665916,131310,4703,⟨3286,6,763,98,34,73,12,133,29,3003700890071,664,207⟩,⟨91731,6,763,179,830,316,33,883,112,56,1954,468⟩,6409,1998,2815,245⟩
theorem ts12 : SoundFracSemi r12 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 577 602 g2 g2 g2loss 21375602081299809144 569802902799223944 29698983890872941888 898948749184413408 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 381066) 17 212391479758252759 := ⟨r12,211,560,t12,by decide +kernel⟩
def r13 : Suite := ⟨⟨4575,1506,126940,5430,28,1097,518,886,1162,753,1506,4⟩,1076,1097,890,7,6,0,2123,327270,4096853,146746,3790291,135765,4863,⟨3174,6,763,98,33,70,12,132,28,3003700880070,657,207⟩,⟨88607,6,763,177,795,306,33,868,110,55,1927,462⟩,6322,1992,2767,241⟩
theorem ts13 : SoundFracSemi r13 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 577 602 g2 g2 g2loss 21375602081299809144 569802902799223944 29698983890872941888 898948749184413408 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 381066) 16 204181093799284976 := ⟨r13,211,579,t13,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨575,188⟩ ⟨1150,378⟩) 602 258480198759066189 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 381066) := schedule (strip auxSeed2 ⟨575,188⟩ ⟨1150,378⟩) 602 258480198759066189 13068673870922816 [⟨17,5560970,212391479758252759⟩,⟨16,100000000,204181093799284976⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨575,188⟩ ⟨1150,378⟩) 577 602 48326 1731 381066) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1150,378⟩ (finish auxSeed2)) 577 602 48326 1731 381066) 22 220328915194761660 := ⟨r9,210,420,t9,by decide +kernel⟩
def r14 : Suite := ⟨⟨4000,1316,126940,5430,28,973,460,762,1030,658,1316,4⟩,952,973,767,7,6,0,1813,231165,3196012,114478,2978653,106693,3821,⟨2717,6,667,86,32,61,12,122,26,3003600770061,581,183⟩,⟨75839,6,667,161,794,312,32,855,108,54,1818,428⟩,5448,1716,2738,236⟩
theorem ts14 : SoundFracSemi r14 602 48326 1731 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 577 602 48326 1731 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 577 602 g0 g0 g0loss 12261634044603162192 350210923775965872 17378765598774845088 553682234303954208 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1150,378⟩ (finish auxSeed2)) 577 602 48326 1731 381066) 18 172116287882134025 := ⟨r14,211,513,t14,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1150,378⟩ (finish auxSeed2)) 602 258480198759066189 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1150,378⟩ (finish auxSeed2)) 577 602 48326 1731 381066) := schedule (strip auxSeed2 ⟨1150,378⟩ (finish auxSeed2)) 602 258480198759066189 79185661665546653 [⟨22,17540168,220328915194761660⟩,⟨18,100000000,172116287882134025⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1150,378⟩ (finish auxSeed2)) 577 602 48326 1731 381066) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,trivial⟩
theorem f2 : windowSemantic d0 577 602 48326 1731 381066 258480198759066189 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨575,188⟩ sched2_0 (WindowCoverSemantic.more ⟨575,188⟩ ⟨1150,378⟩ sched2_1 (WindowCoverSemantic.last ⟨1150,378⟩ sched2_2))⟩
def stops : List Stop := [⟨568890,71067129215084119,194671974193091592⟩,⟨413574,35881983846640794,229857119561534917⟩,⟨381066,7258904649109522,258480198759066189⟩]
theorem gate : doorsSemantic d0 577 602 48326 1731 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨451596039030784515169,343200518612817049,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 577 602 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 602 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24986],[42738,39619],[53736,51832,42458]],[(0,381066),(381066,32508),(413574,15241),(428815,32508),(461323,15241),(476564,32508),(509072,15241),(524313,32508),(556821,12069),(568890,3172),(572062,32508),(604570,12069),(616639,3172),(619811,32508),(652319,12069),(664388,3172),(667560,32508),(700068,12069),(712137,3172),(715309,32508),(747817,12069),(759886,3172),(763058,32508),(795566,12069),(807635,3172),(810807,32508),(843315,12069),(855384,3172),(858556,32508),(891064,12069),(903133,3172),(906305,32508),(938813,12069),(950882,3172),(954054,32508),(986562,12069),(998631,3172),(1001803,32508),(1034311,12069),(1046380,3172),(1049552,32508),(1082060,12069),(1094129,3172),(1097301,32508),(1129809,12069),(1141878,3172),(1145050,32508),(1177558,12069),(1189627,3172),(1192799,32508),(1225307,12069),(1237376,3172),(1240548,32508),(1273056,12069),(1285125,3172),(1288297,32508),(1320805,12069),(1332874,3172),(1336046,32508),(1368554,12069),(1380623,3172),(1383795,32508),(1416303,12069),(1428372,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 577 602 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 577 602 48326 1731 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan577to602

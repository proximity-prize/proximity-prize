import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan432to438
theorem fp : FracPrice 432 48181 1296 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,95040,589176,589176⟩
def g1 : Grid := ⟨5644,1856,4148,⟨4070964397,26630238199644,9824644732128,403370995840030752⟩,58172987039520⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 398571123622086192
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,6204,1718397,1730132⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 432 438 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5644 1856 1606 95040 29790175642398390600 := approveClipFast 5644 1856 1606 95040 0 3250 3903 29790175642398390600 (by decide +kernel)
theorem e1 : Band.Earn 5644 1856 1606 6204 1187204186910809880 := approveClipFast 5644 1856 1606 6204 0 2417 3903 1187204186910809880 (by decide +kernel)
theorem e2 : Band.Earn 5644 1856 1067 95040 47427447753718276608 := approveClipFast 5644 1856 1067 95040 93 1633 4442 47427447753718276608 (by decide +kernel)
theorem e3 : Band.Earn 5644 1856 1067 6204 2074699089743998752 := approveClipFast 5644 1856 1067 6204 93 1633 4442 2074699089743998752 (by decide +kernel)
def r0 : Suite := ⟨⟨5644,1856,95040,6204,38,1521,719,1127,1606,1067,1856,4⟩,1493,1521,1133,10,9,0,2375,461305,11377381,306035,10085148,271276,7296,⟨2142,6,941,87,25,56,11,109,23,2002500860056,622,193⟩,⟨79626,6,941,164,844,312,32,855,108,54,1836,434⟩,5644,1856,2525,225⟩
theorem ts0 : SoundFracSemi r0 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 432 438 g1 g1 g1loss 29790175642398390600 1187204186910809880 47427447753718276608 2074699089743998752 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨822,270⟩) 432 438 48181 1296 517716) 14 131223924677585628 := ⟨r0,394,802,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨822,270⟩) 438 221098218447669128 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨822,270⟩) 432 438 48181 1296 517716) := schedule (strip auxSeed0 empty ⟨822,270⟩) 438 221098218447669128 9261385769890445 [⟨14,100000000,131223924677585628⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨822,270⟩) 432 438 48181 1296 517716) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨4822,1586,3544,⟨2540657080,14199548017590,5239314046200,183765929965976592⟩,31020411973632⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 181577555444908008
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4822 1586 1393 95040 15407344071926094816 := approveClipFast 4822 1586 1393 95040 0 2839 3313 15407344071926094816 (by decide +kernel)
theorem e5 : Band.Earn 4822 1586 1393 6204 629728167566941344 := approveClipFast 4822 1586 1393 6204 0 2839 3313 629728167566941344 (by decide +kernel)
theorem e6 : Band.Earn 4822 1586 911 95040 25383737025000946656 := approveClipFast 4822 1586 911 95040 80 1393 3795 25383737025000946656 (by decide +kernel)
theorem e7 : Band.Earn 4822 1586 911 6204 1191769241361354720 := approveClipFast 4822 1586 911 6204 80 1393 3795 1191769241361354720 (by decide +kernel)
def r1 : Suite := ⟨⟨4822,1586,95040,6204,38,1321,628,975,1393,911,1586,4⟩,1293,1321,981,9,8,0,1754,339614,7355616,197855,6646673,178786,4809,⟨2067,6,804,82,25,54,11,107,23,2002900730054,542,173⟩,⟨76834,6,804,161,832,312,32,855,108,54,1818,428⟩,4850,1586,2683,235⟩
theorem ts1 : SoundFracSemi r1 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 432 438 g2 g2 g2loss 15407344071926094816 629728167566941344 25383737025000946656 1191769241361354720 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨822,270⟩ ⟨1644,540⟩) 432 438 48181 1296 517716) 17 124982378799019663 := ⟨r1,346,693,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4822,1586,95040,6204,38,1321,626,927,1393,911,1586,4⟩,1293,1321,935,10,9,0,1881,280227,8491148,228399,7590437,204171,5491,⟨1791,6,804,75,24,59,10,104,22,2002400740059,545,168⟩,⟨66559,6,804,149,810,312,32,855,108,54,1746,404⟩,4822,1586,2497,220⟩
theorem ts2 : SoundFracSemi r2 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 432 438 g2 g2 g2loss 15407344071926094816 629728167566941344 25383737025000946656 1191769241361354720 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨822,270⟩ ⟨1644,540⟩) 432 438 48181 1296 517716) 14 109490627357440726 := ⟨r2,394,788,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨822,270⟩ ⟨1644,540⟩) 438 221098218447669128 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨822,270⟩ ⟨1644,540⟩) 432 438 48181 1296 517716) := schedule (strip auxSeed0 ⟨822,270⟩ ⟨1644,540⟩) 438 221098218447669128 33000304878291968 [⟨17,16798554,124982378799019663⟩,⟨14,100000000,109490627357440726⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨822,270⟩ ⟨1644,540⟩) 432 438 48181 1296 517716) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1169 95040 7132783683025618992 := approveClipFast 4000 1316 1169 95040 0 2395 2735 7132783683025618992 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1169 6204 320988501749591280 := approveClipFast 4000 1316 1169 6204 0 2395 2735 320988501749591280 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 756 95040 12071102536553366952 := approveClipFast 4000 1316 756 95040 66 1156 3148 12071102536553366952 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 756 6204 605054684421678312 := approveClipFast 4000 1316 756 6204 66 1156 3148 605054684421678312 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1316,95040,6204,38,1111,566,839,1169,756,1316,4⟩,1083,1111,845,7,6,0,1194,230136,3675816,98874,3456511,92975,2500,⟨2362,6,667,86,28,61,11,115,25,2003100760061,568,181⟩,⟨87807,6,667,172,895,303,33,867,110,55,1896,452⟩,5348,1704,3149,270⟩
theorem ts3 : SoundFracSemi r3 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 432 438 g0 g0 g0loss 7132783683025618992 320988501749591280 12071102536553366952 605054684421678312 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1644,540⟩ (finish auxSeed0)) 432 438 48181 1296 517716) 21 169101560846509244 := ⟨r3,272,545,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4000,1316,95040,6204,38,1111,527,734,1169,756,1316,4⟩,1083,1111,744,9,9,0,1285,152864,5653766,152078,5133301,138078,3714,⟨1536,6,667,68,23,59,10,104,22,2002600600059,461,143⟩,⟨57088,6,667,138,747,312,32,855,108,54,1680,382⟩,4000,1316,2539,221⟩
theorem ts4 : SoundFracSemi r4 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 432 438 g0 g0 g0loss 7132783683025618992 320988501749591280 12071102536553366952 605054684421678312 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1644,540⟩ (finish auxSeed0)) 432 438 48181 1296 517716) 15 93608152020035518 := ⟨r4,377,754,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1644,540⟩ (finish auxSeed0)) 438 221098218447669128 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1644,540⟩ (finish auxSeed0)) 432 438 48181 1296 517716) := schedule (strip auxSeed0 ⟨1644,540⟩ (finish auxSeed0)) 438 221098218447669128 118743856059546598 [⟨21,27797190,169101560846509244⟩,⟨15,100000000,93608152020035518⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1644,540⟩ (finish auxSeed0)) 432 438 48181 1296 517716) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
theorem f0 : windowSemantic d0 432 438 48181 1296 517716 221098218447669128 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨822,270⟩ sched0_0 (WindowCoverSemantic.more ⟨822,270⟩ ⟨1644,540⟩ sched0_1 (WindowCoverSemantic.last ⟨1644,540⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,6204,1718397,1730132⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 432 438 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r5 : Suite := ⟨⟨5644,1856,95040,6204,38,1521,755,1215,1606,1067,1856,4⟩,1493,1521,1220,8,7,0,2462,560519,8240321,221652,7481368,201238,5413,⟨2958,6,941,107,28,66,12,128,27,2003100960066,701,223⟩,⟨109939,6,941,195,931,338,35,959,124,59,2126,512⟩,6755,2150,2967,261⟩
theorem ts5 : SoundFracSemi r5 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 432 438 g1 g1 g1loss 29790175642398390600 1187204186910809880 47427447753718276608 2074699089743998752 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨822,270⟩) 432 438 48181 1296 402084) 15 199253697134430947 := ⟨r5,306,766,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨5644,1856,95040,6204,38,1521,719,1215,1606,1067,1856,4⟩,1493,1521,1220,8,7,0,2653,604291,8642285,232465,7832971,210695,5667,⟨2820,6,941,107,26,63,12,126,26,2002900970063,705,223⟩,⟨104825,6,941,192,875,324,35,939,121,58,2088,503⟩,6788,2148,2897,255⟩
theorem ts6 : SoundFracSemi r6 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 432 438 g1 g1 g1loss 29790175642398390600 1187204186910809880 47427447753718276608 2074699089743998752 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨822,270⟩) 432 438 48181 1296 402084) 14 190441676173268850 := ⟨r6,306,802,t6,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨822,270⟩) 438 236099693895183431 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨822,270⟩) 432 438 48181 1296 402084) := schedule (strip auxSeed1 empty ⟨822,270⟩) 438 236099693895183431 7631146722016663 [⟨15,6257659,199253697134430947⟩,⟨14,100000000,190441676173268850⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨822,270⟩) 432 438 48181 1296 402084) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r7 : Suite := ⟨⟨4822,1586,95040,6204,38,1321,702,1015,1393,911,1586,4⟩,1293,1321,1022,8,7,0,1893,318992,5715524,153739,5251178,141249,3799,⟨2660,6,804,92,29,60,12,120,26,2003200830060,618,193⟩,⟨98881,6,804,182,975,322,34,912,117,57,2001,479⟩,5795,1810,3044,265⟩
theorem ts7 : SoundFracSemi r7 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 432 438 g2 g2 g2loss 15407344071926094816 629728167566941344 25383737025000946656 1191769241361354720 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨822,270⟩ ⟨1644,540⟩) 432 438 48181 1296 402084) 19 177040995754983845 := ⟨r7,306,619,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4822,1586,95040,6204,38,1321,626,1015,1393,911,1586,4⟩,1293,1321,1020,8,7,0,1744,396200,6449896,173492,5895370,158577,4265,⟨2357,6,804,91,26,61,11,115,25,2002900810061,598,191⟩,⟨87623,6,804,173,856,302,33,866,110,55,1901,454⟩,5546,1772,2866,250⟩
theorem ts8 : SoundFracSemi r8 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 432 438 g2 g2 g2loss 15407344071926094816 629728167566941344 25383737025000946656 1191769241361354720 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨822,270⟩ ⟨1644,540⟩) 432 438 48181 1296 402084) 16 153880509153697092 := ⟨r8,306,695,t8,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨822,270⟩ ⟨1644,540⟩) 438 236099693895183431 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨822,270⟩ ⟨1644,540⟩) 432 438 48181 1296 402084) := schedule (strip auxSeed1 ⟨822,270⟩ ⟨1644,540⟩) 438 236099693895183431 24057222256274844 [⟨19,15097617,177040995754983845⟩,⟨16,100000000,153880509153697092⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨822,270⟩ ⟨1644,540⟩) 432 438 48181 1296 402084) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def r9 : Suite := ⟨⟨4000,1316,95040,6204,38,1111,603,857,1169,756,1316,4⟩,1083,1111,864,6,5,0,1305,218768,3161080,85028,3008709,80929,2176,⟨2747,6,667,97,28,62,12,123,26,2003100880062,648,203⟩,⟨102106,6,667,188,895,332,34,926,119,58,2051,493⟩,6380,2000,3396,289⟩
theorem ts9 : SoundFracSemi r9 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 432 438 g0 g0 g0loss 7132783683025618992 320988501749591280 12071102536553366952 605054684421678312 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1644,540⟩ (finish auxSeed1)) 432 438 48181 1296 402084) 22 221688920922050850 := ⟨r9,254,508,t9,by decide +kernel⟩
def r10 : Suite := ⟨⟨4000,1316,95040,6204,38,1111,527,805,1169,756,1316,4⟩,1083,1111,812,8,7,0,1339,224851,4503771,121145,4166706,112078,3014,⟨1928,6,667,76,25,59,10,104,22,2002900680059,509,161⟩,⟨71665,6,667,155,822,312,32,855,108,54,1782,416⟩,4594,1454,2845,245⟩
theorem ts10 : SoundFracSemi r10 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 432 438 g0 g0 g0loss 7132783683025618992 320988501749591280 12071102536553366952 605054684421678312 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1644,540⟩ (finish auxSeed1)) 432 438 48181 1296 402084) 19 124620905784424758 := ⟨r10,306,612,t10,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1644,540⟩ (finish auxSeed1)) 438 236099693895183431 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1644,540⟩ (finish auxSeed1)) 432 438 48181 1296 402084) := schedule (strip auxSeed1 ⟨1644,540⟩ (finish auxSeed1)) 438 236099693895183431 103919173117617505 [⟨22,13108822,221688920922050850⟩,⟨19,100000000,124620905784424758⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1644,540⟩ (finish auxSeed1)) 432 438 48181 1296 402084) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 432 438 48181 1296 402084 236099693895183431 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨822,270⟩ sched1_0 (WindowCoverSemantic.more ⟨822,270⟩ ⟨1644,540⟩ sched1_1 (WindowCoverSemantic.last ⟨1644,540⟩ sched1_2))⟩
def g3 : Grid := ⟨5504,1810,4045,⟨3775845600,24087099297390,8886526515980,355803011644827408⟩,52614204677532⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 351568494234432888
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
def auxSeed2 : Seed := ⟨g3,6034,1672549,1683973⟩
theorem auxSeed2s : SafePlus auxSeed2 g3loss 432 438 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 5504 1810 1565 95040 27012077329052149704 := approveClipFast 5504 1810 1565 95040 0 3166 3807 27012077329052149704 (by decide +kernel)
theorem e13 : Band.Earn 5504 1810 1565 6034 1044937147398473016 := approveClipFast 5504 1810 1565 6034 0 2341 3807 1044937147398473016 (by decide +kernel)
theorem e14 : Band.Earn 5504 1810 1040 95040 42935578689331496160 := approveClipFast 5504 1810 1040 95040 91 1591 4332 42935578689331496160 (by decide +kernel)
theorem e15 : Band.Earn 5504 1810 1040 6034 1823361035231736720 := approveClipFast 5504 1810 1040 6034 91 1591 4332 1823361035231736720 (by decide +kernel)
def r11 : Suite := ⟨⟨5504,1810,95040,6034,38,1482,714,1214,1565,1040,1810,4⟩,1454,1482,1219,7,6,0,2672,608654,6947130,186867,6401149,172181,4631,⟨3254,6,918,117,28,72,12,133,29,2003101050071,760,243⟩,⟨120943,6,918,208,911,353,36,1003,130,61,2248,544⟩,7640,2444,3108,272⟩
theorem ts11 : SoundFracSemi r11 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 432 438 g3 g3 g3loss 27012077329052149704 1044937147398473016 42935578689331496160 1823361035231736720 g3ok g3ok g3lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨752,246⟩) 432 438 48181 1296 352152) 14 236247521562333771 := ⟨r11,268,768,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨5504,1810,95040,6034,38,1482,701,1214,1565,1040,1810,4⟩,1454,1482,1218,7,6,0,2278,624447,7069173,190150,6509502,175096,4709,⟨3198,6,918,117,27,71,12,133,28,2003001060070,766,243⟩,⟨118855,6,918,206,906,347,36,994,129,61,2227,539⟩,7707,2446,3081,269⟩
theorem ts12 : SoundFracSemi r12 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 432 438 g3 g3 g3loss 27012077329052149704 1044937147398473016 42935578689331496160 1823361035231736720 g3ok g3ok g3lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨752,246⟩) 432 438 48181 1296 352152) 13 233024393729833699 := ⟨r12,268,781,t12,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨752,246⟩) 438 265057395009314604 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨752,246⟩) 432 438 48181 1296 352152) := schedule (strip auxSeed2 empty ⟨752,246⟩) 438 265057395009314604 7509462972594073 [⟨14,6675925,236247521562333771⟩,⟨13,100000000,233024393729833699⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨752,246⟩) 432 438 48181 1296 352152) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def g4 : Grid := ⟨4752,1564,3493,⟨2434576419,13410299651274,4950800367102,171002199015656928⟩,29299229684928⟩
theorem g4ok : Ready g4 := Ready.ok _ (by decide +kernel)
def g4loss : ℤ := 168962690771939592
theorem g4lossok : GoodLoss g4 g4loss := checkLossFull_ok _ _ g4ok (by decide +kernel)
theorem e16 : Band.Earn 4752 1564 1371 95040 14611061567946227544 := approveClipFast 4752 1564 1371 95040 0 2791 3267 14611061567946227544 (by decide +kernel)
theorem e17 : Band.Earn 4752 1564 1371 6034 576010275094775304 := approveClipFast 4752 1564 1371 6034 0 2791 3267 576010275094775304 (by decide +kernel)
theorem e18 : Band.Earn 4752 1564 898 95040 23974268613619261464 := approveClipFast 4752 1564 898 95040 79 1372 3740 23974268613619261464 (by decide +kernel)
theorem e19 : Band.Earn 4752 1564 898 6034 1088438514066317592 := approveClipFast 4752 1564 898 6034 79 1372 3740 1088438514066317592 (by decide +kernel)
def r13 : Suite := ⟨⟨4752,1564,95040,6034,38,1299,678,1031,1371,898,1564,4⟩,1271,1299,1037,7,6,0,1885,365291,4866890,130912,4537215,122044,3282,⟨2993,6,792,101,30,67,12,129,27,3003300910067,672,213⟩,⟨111270,6,792,195,966,342,35,967,124,59,2134,512⟩,6560,2080,3207,277⟩
theorem ts13 : SoundFracSemi r13 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 432 438 g4 g4 g4loss 14611061567946227544 576010275094775304 23974268613619261464 1088438514066317592 g4ok g4ok g4lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨752,246⟩ ⟨1504,494⟩) 432 438 48181 1296 352152) 18 213788862565799417 := ⟨r13,268,621,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4752,1564,95040,6034,38,1299,615,1031,1371,898,1564,4⟩,1271,1299,1036,7,6,0,1893,430300,5383431,144806,4997056,134413,3615,⟨2706,6,792,101,27,61,12,122,26,2003000910061,665,211⟩,⟨100594,6,792,187,879,327,34,922,118,57,2041,490⟩,6444,2046,3049,264⟩
theorem ts14 : SoundFracSemi r14 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 432 438 g4 g4 g4loss 14611061567946227544 576010275094775304 23974268613619261464 1088438514066317592 g4ok g4ok g4lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨752,246⟩ ⟨1504,494⟩) 432 438 48181 1296 352152) 16 191354483148207810 := ⟨r14,268,684,t14,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨752,246⟩ ⟨1504,494⟩) 438 265057395009314604 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨752,246⟩ ⟨1504,494⟩) 432 438 48181 1296 352152) := schedule (strip auxSeed2 ⟨752,246⟩ ⟨1504,494⟩) 438 265057395009314604 22484310687500205 [⟨18,10561466,213788862565799417⟩,⟨16,100000000,191354483148207810⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨752,246⟩ ⟨1504,494⟩) 432 438 48181 1296 352152) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
theorem e20 : Band.Earn 4000 1316 1166 95040 7179233399846002152 := approveClipFast 4000 1316 1166 95040 0 2386 2738 7179233399846002152 (by decide +kernel)
theorem e21 : Band.Earn 4000 1316 1166 6034 310143828116237256 := approveClipFast 4000 1316 1166 6034 0 2386 2738 310143828116237256 (by decide +kernel)
theorem e22 : Band.Earn 4000 1316 756 6034 583112812490677512 := approveClipFast 4000 1316 756 6034 66 1156 3148 583112812490677512 (by decide +kernel)
def r15 : Suite := ⟨⟨4000,1316,95040,6034,38,1107,635,871,1166,756,1316,4⟩,1079,1107,878,6,5,0,1235,206643,2682765,72162,2588106,69616,1872,⟨3237,6,667,98,33,72,12,133,29,3003700880070,658,207⟩,⟨120310,6,667,201,1067,351,36,1002,130,61,2205,530⟩,6599,2076,3636,308⟩
theorem ts15 : SoundFracSemi r15 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 432 438 g0 g0 g0loss 7179233399846002152 310143828116237256 12071102536553366952 583112812490677512 g0ok g0ok g0lossok fp e20 e21 e10 e22 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1504,494⟩ (finish auxSeed2)) 432 438 48181 1296 352152) 22 258174433959314284 := ⟨r15,236,472,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4000,1316,95040,6034,38,1107,598,853,1166,756,1316,4⟩,1079,1107,860,6,5,0,1304,218602,3155965,84890,3003777,80797,2173,⟨2751,6,667,97,28,62,12,124,26,2003200870062,646,203⟩,⟨102272,6,667,188,899,332,34,927,119,58,2052,493⟩,6357,1998,3352,286⟩
theorem ts16 : SoundFracSemi r16 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 432 438 g0 g0 g0loss 7179233399846002152 310143828116237256 12071102536553366952 583112812490677512 g0ok g0ok g0lossok fp e20 e21 e10 e22 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1504,494⟩ (finish auxSeed2)) 432 438 48181 1296 352152) 21 215564943040499427 := ⟨r16,254,509,t16,by decide +kernel⟩
def r17 : Suite := ⟨⟨4000,1316,95040,6034,38,1107,525,839,1166,756,1316,4⟩,1079,1107,845,7,6,0,1369,264573,3859986,103828,3623783,97474,2621,⟨2250,6,667,85,26,59,11,110,24,2003000760059,563,179⟩,⟨83618,6,667,168,868,312,32,855,108,54,1860,442⟩,5279,1680,3031,260⟩
theorem ts17 : SoundFracSemi r17 438 48181 1296 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 432 438 48181 1296 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 432 438 g0 g0 g0loss 7179233399846002152 310143828116237256 12071102536553366952 583112812490677512 g0ok g0ok g0lossok fp e20 e21 e10 e22 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1504,494⟩ (finish auxSeed2)) 432 438 48181 1296 352152) 19 155022103910595739 := ⟨r17,268,582,t17,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1504,494⟩ (finish auxSeed2)) 438 265057395009314604 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1504,494⟩ (finish auxSeed2)) 432 438 48181 1296 352152) := schedule (strip auxSeed2 ⟨1504,494⟩ (finish auxSeed2)) 438 265057395009314604 96379906696396738 [⟨22,4350452,258174433959314284⟩,⟨21,13108822,215564943040499427⟩,⟨19,100000000,155022103910595739⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1504,494⟩ (finish auxSeed2)) 432 438 48181 1296 352152) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,leaf2_2_2,trivial⟩
theorem f2 : windowSemantic d0 432 438 48181 1296 352152 265057395009314604 := ⟨auxSeed2,g3loss,g3ok,g3lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨752,246⟩ sched2_0 (WindowCoverSemantic.more ⟨752,246⟩ ⟨1504,494⟩ sched2_1 (WindowCoverSemantic.last ⟨1504,494⟩ sched2_2))⟩
def stops : List Stop := [⟨517716,44640884960506583,221098218447669128⟩,⟨402084,29639409512992280,236099693895183431⟩,⟨352152,681708398861107,265057395009314604⟩]
theorem gate : doorsSemantic d0 432 438 48181 1296 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨450471867923781718561,342346285248833161,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 432 438 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 438 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[11233],[40119,39807],[46023,45787,31921]],[(0,352152),(352152,47749),(399901,2183),(402084,45566),(447650,2183),(449833,45566),(495399,2183),(497582,20134),(517716,25432),(543148,2183),(545331,20134),(565465,25432),(590897,2183),(593080,20134),(613214,25432),(638646,2183),(640829,20134),(660963,25432),(686395,2183),(688578,20134),(708712,25432),(734144,2183),(736327,20134),(756461,25432),(781893,2183),(784076,20134),(804210,25432),(829642,2183),(831825,20134),(851959,25432),(877391,2183),(879574,20134),(899708,25432),(925140,2183),(927323,20134),(947457,25432),(972889,2183),(975072,20134),(995206,25432),(1020638,2183),(1022821,20134),(1042955,25432),(1068387,2183),(1070570,20134),(1090704,25432),(1116136,2183),(1118319,20134),(1138453,25432),(1163885,2183),(1166068,20134),(1186202,25432),(1211634,2183),(1213817,20134),(1233951,25432),(1259383,2183),(1261566,20134),(1281700,25432),(1307132,2183),(1309315,20134),(1329449,25432),(1354881,2183),(1357064,20134),(1377198,25432),(1402630,2183),(1404813,20134),(1424947,25432),(1450379,2183),(1452562,20134),(1472696,25432),(1498128,2183),(1500311,20134),(1520445,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 432 438 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 432 438 48181 1296 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan432to438

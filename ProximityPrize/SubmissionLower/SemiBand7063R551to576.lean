import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan551to576
theorem fp : FracPrice 551 48300 1653 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,121220,588883,588883⟩
def g1 : Grid := ⟨5200,1710,3822,⟨3184470656,19192486269920,7080565741200,267854632937270208⟩,41934431762064⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 264667043338613136
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5480,1763330,1807075⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 551 576 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5200 1710 1320 121220 33892515607055615424 := approveClipFast 5200 1710 1320 121220 0 2515 3755 33892515607055615424 (by decide +kernel)
theorem e1 : Band.Earn 5200 1710 1320 5480 925832974360788792 := approveClipFast 5200 1710 1320 5480 0 1991 3755 925832974360788792 (by decide +kernel)
theorem e2 : Band.Earn 5200 1710 855 121220 47134754271896169312 := approveClipFast 5200 1710 855 121220 137 1120 4220 47134754271896169312 (by decide +kernel)
theorem e3 : Band.Earn 5200 1710 855 5480 1429241083052687712 := approveClipFast 5200 1710 855 5480 137 1120 4220 1429241083052687712 (by decide +kernel)
def r0 : Suite := ⟨⟨5200,1710,121220,5480,30,1246,592,936,1320,855,1710,4⟩,1224,1246,942,10,9,0,2703,323232,7627346,261035,6807400,232973,7973,⟨2499,6,867,81,31,65,11,118,25,3003300770065,577,177⟩,⟨73009,6,867,157,808,312,32,855,108,54,1794,420⟩,5200,1710,2367,210⟩
theorem ts0 : SoundFracSemi r0 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 551 576 g1 g1 g1loss 33892515607055615424 925832974360788792 47134754271896169312 1429241083052687712 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨600,196⟩) 551 576 48300 1653 535680) 14 134133792867853024 := ⟨r0,310,654,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5200,1710,121220,5480,30,1246,588,936,1320,855,1710,4⟩,1224,1246,942,10,9,0,2734,326980,7675614,262687,6849031,234398,8021,⟨2483,6,867,81,31,64,11,117,25,3003300770064,576,177⟩,⟨72550,6,867,156,826,312,32,855,108,54,1788,418⟩,5200,1710,2360,210⟩
theorem ts1 : SoundFracSemi r1 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 551 576 g1 g1 g1loss 33892515607055615424 925832974360788792 47134754271896169312 1429241083052687712 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨600,196⟩) 551 576 48300 1653 535680) 13 133309299340933851 := ⟨r1,310,658,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨600,196⟩) 576 200037687438152030 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨600,196⟩) 551 576 48300 1653 535680) := schedule (strip auxSeed0 empty ⟨600,196⟩) 576 200037687438152030 4529384643385065 [⟨14,6675925,134133792867853024⟩,⟨13,100000000,133309299340933851⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨600,196⟩) 551 576 48300 1653 535680) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4600,1514,3381,⟨2208624016,11776578317790,4347699371700,145369022951278320⟩,25725032286480⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 143635180693466520
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4600 1514 1186 121220 20385553847661523800 := approveClipFast 4600 1514 1186 121220 0 2279 3303 20385553847661523800 (by decide +kernel)
theorem e5 : Band.Earn 4600 1514 1186 5480 572127414252260760 := approveClipFast 4600 1514 1186 5480 0 2279 3303 572127414252260760 (by decide +kernel)
theorem e6 : Band.Earn 4600 1514 757 121220 28959488511099319008 := approveClipFast 4600 1514 757 121220 121 992 3732 28959488511099319008 (by decide +kernel)
theorem e7 : Band.Earn 4600 1514 757 5480 928508569085770848 := approveClipFast 4600 1514 757 5480 121 992 3732 928508569085770848 (by decide +kernel)
def r2 : Suite := ⟨⟨4600,1514,121220,5480,30,1121,551,836,1186,757,1514,4⟩,1099,1121,842,9,8,0,2009,239358,5423102,185598,4907696,167959,5748,⟨2437,6,767,79,31,63,11,117,25,3003600700063,534,169⟩,⟨71194,6,767,155,799,312,32,855,108,54,1782,416⟩,4767,1514,2484,218⟩
theorem ts2 : SoundFracSemi r2 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 551 576 g2 g2 g2loss 20385553847661523800 572127414252260760 28959488511099319008 928508569085770848 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 535680) 17 130837979583514327 := ⟨r2,285,570,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4600,1514,121220,5480,30,1121,529,822,1186,757,1514,4⟩,1099,1121,828,10,9,0,2030,241937,5940947,203320,5347389,183006,6263,⟨2225,6,767,72,31,58,11,109,24,3003300690058,520,160⟩,⟨64989,6,767,147,814,312,32,855,108,54,1734,400⟩,4600,1514,2374,209⟩
theorem ts3 : SoundFracSemi r3 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 551 576 g2 g2 g2loss 20385553847661523800 572127414252260760 28959488511099319008 928508569085770848 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 535680) 16 118854538169186815 := ⟨r3,299,598,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4600,1514,121220,5480,30,1121,529,811,1186,757,1514,4⟩,1099,1121,818,10,9,0,2215,229773,6176785,211391,5544051,189737,6493,⟨2140,6,767,72,30,56,11,109,23,2003100690056,520,159⟩,⟨62507,6,767,144,810,312,32,855,108,54,1716,394⟩,4600,1514,2328,205⟩
theorem ts4 : SoundFracSemi r4 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 551 576 g2 g2 g2loss 20385553847661523800 572127414252260760 28959488511099319008 928508569085770848 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 535680) 15 114722532533867502 := ⟨r4,310,620,t4,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨600,196⟩ ⟨1200,394⟩) 576 200037687438152030 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 535680) := schedule (strip auxSeed0 ⟨600,196⟩ ⟨1200,394⟩) 576 200037687438152030 14673977971450048 [⟨17,5560970,130837979583514327⟩,⟨16,11152228,118854538169186815⟩,⟨15,100000000,114722532533867502⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 535680) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,leaf0_1_2,trivial⟩
theorem e8 : Band.Earn 4000 1316 1046 121220 11427019262316818280 := approveClipFast 4000 1316 1046 121220 0 2026 2858 11427019262316818280 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1046 5480 344824522833747240 := approveClipFast 4000 1316 1046 5480 0 2026 2858 344824522833747240 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 658 121220 16586736326741485728 := approveClipFast 4000 1316 658 121220 105 862 3246 16586736326741485728 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 658 5480 560605567101448608 := approveClipFast 4000 1316 658 5480 105 862 3246 560605567101448608 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1316,121220,5480,30,988,535,762,1046,658,1316,4⟩,966,988,769,7,6,0,1686,173946,2908457,99537,2726283,93303,3193,⟨2986,6,667,86,35,66,12,129,28,3004000770066,588,185⟩,⟨87222,6,667,171,910,301,33,863,109,55,1886,449⟩,5561,1750,2950,254⟩
theorem ts5 : SoundFracSemi r5 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 551 576 g0 g0 g0loss 11427019262316818280 344824522833747240 16586736326741485728 560605567101448608 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1200,394⟩ (finish auxSeed0)) 551 576 48300 1653 535680) 21 193306267108069007 := ⟨r5,226,453,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4000,1316,121220,5480,30,988,506,747,1046,658,1316,4⟩,966,988,753,8,7,0,1525,180997,3332254,114041,3093231,105861,3622,⟨2606,6,667,77,34,59,12,119,26,3003900690059,530,167⟩,⟨76129,6,667,159,893,312,32,855,108,54,1806,424⟩,4843,1526,2756,238⟩
theorem ts6 : SoundFracSemi r6 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 551 576 g0 g0 g0loss 11427019262316818280 344824522833747240 16586736326741485728 560605567101448608 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1200,394⟩ (finish auxSeed0)) 551 576 48300 1653 535680) 20 153244073739990416 := ⟨r6,241,482,t6,by decide +kernel⟩
def r7 : Suite := ⟨⟨4000,1316,121220,5480,30,988,466,678,1046,658,1316,4⟩,966,988,686,10,9,0,1591,144612,4762626,162994,4308599,147455,5046,⟨1823,6,667,63,29,59,10,104,22,2003100600059,461,140⟩,⟨53265,6,667,133,738,312,32,855,108,54,1650,372⟩,4000,1316,2305,201⟩
theorem ts7 : SoundFracSemi r7 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 551 576 g0 g0 g0loss 11427019262316818280 344824522833747240 16586736326741485728 560605567101448608 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1200,394⟩ (finish auxSeed0)) 551 576 48300 1653 535680) 15 97832355218370398 := ⟨r7,310,620,t7,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1200,394⟩ (finish auxSeed0)) 576 200037687438152030 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1200,394⟩ (finish auxSeed0)) 551 576 48300 1653 535680) := schedule (strip auxSeed0 ⟨1200,394⟩ (finish auxSeed0)) 576 200037687438152030 93062419866159984 [⟨21,4548449,193306267108069007⟩,⟨20,27797190,153244073739990416⟩,⟨15,100000000,97832355218370398⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1200,394⟩ (finish auxSeed0)) 551 576 48300 1653 535680) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,leaf0_2_2,trivial⟩
theorem f0 : windowSemantic d0 551 576 48300 1653 535680 200037687438152030 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨600,196⟩ sched0_0 (WindowCoverSemantic.more ⟨600,196⟩ ⟨1200,394⟩ sched0_1 (WindowCoverSemantic.last ⟨1200,394⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,5480,1763330,1807075⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 551 576 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r8 : Suite := ⟨⟨5200,1710,121220,5480,30,1246,592,1006,1320,855,1710,4⟩,1224,1246,1011,8,7,0,2977,417863,5774107,197610,5270731,180383,6173,⟨3301,6,867,99,34,73,12,134,29,3003700900071,671,209⟩,⟨96442,6,867,182,886,314,34,904,116,57,1993,478⟩,6400,1994,2721,239⟩
theorem ts8 : SoundFracSemi r8 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 551 576 g1 g1 g1loss 33892515607055615424 925832974360788792 47134754271896169312 1429241083052687712 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨600,196⟩) 551 576 48300 1653 414720) 14 197266889075406607 := ⟨r8,240,654,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨5200,1710,121220,5480,30,1246,588,1006,1320,855,1710,4⟩,1224,1246,1011,8,7,0,3005,421890,5810648,198861,5302964,181486,6211,⟨3280,6,867,99,33,72,12,133,29,3003700890071,664,209⟩,⟨95835,6,867,182,869,312,34,899,115,57,1988,477⟩,6321,1990,2712,239⟩
theorem ts9 : SoundFracSemi r9 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 551 576 g1 g1 g1loss 33892515607055615424 925832974360788792 47134754271896169312 1429241083052687712 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨600,196⟩) 551 576 48300 1653 414720) 13 195118931922631189 := ⟨r9,240,658,t9,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨600,196⟩) 576 240020592561360054 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨600,196⟩) 551 576 48300 1653 414720) := schedule (strip auxSeed1 empty ⟨600,196⟩) 576 240020592561360054 4529384643385065 [⟨14,6675925,197266889075406607⟩,⟨13,100000000,195118931922631189⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨600,196⟩) 551 576 48300 1653 414720) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r10 : Suite := ⟨⟨4600,1514,121220,5480,30,1121,551,881,1186,757,1514,4⟩,1099,1121,886,8,7,0,2086,291912,4495540,153853,4133063,141448,4840,⟨2940,6,767,88,34,66,12,127,27,3003700800066,604,187⟩,⟨85884,6,767,170,889,297,33,856,109,55,1873,447⟩,5631,1744,2729,238⟩
theorem ts10 : SoundFracSemi r10 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 551 576 g2 g2 g2loss 20385553847661523800 572127414252260760 28959488511099319008 928508569085770848 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 414720) 17 173705678563098347 := ⟨r10,240,570,t10,by decide +kernel⟩
def r11 : Suite := ⟨⟨4600,1514,121220,5480,30,1121,529,881,1186,757,1514,4⟩,1099,1121,886,8,7,0,2223,311314,4675994,160029,4292564,146907,5027,⟨2826,6,767,88,32,63,12,127,27,3003700780063,592,187⟩,⟨82569,6,767,167,860,312,32,855,108,54,1854,440⟩,5495,1736,2676,234⟩
theorem ts11 : SoundFracSemi r11 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 551 576 g2 g2 g2loss 20385553847661523800 572127414252260760 28959488511099319008 928508569085770848 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 414720) 16 165575301030384331 := ⟨r11,240,592,t11,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨600,196⟩ ⟨1200,394⟩) 576 240020592561360054 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 414720) := schedule (strip auxSeed1 ⟨600,196⟩ ⟨1200,394⟩) 576 240020592561360054 14673977971450048 [⟨17,5560970,173705678563098347⟩,⟨16,100000000,165575301030384331⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 414720) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1200,394⟩ (finish auxSeed1)) 551 576 48300 1653 414720) 21 193306267108069007 := ⟨r5,226,453,t5,by decide +kernel⟩
def r12 : Suite := ⟨⟨4000,1316,121220,5480,30,988,466,748,1046,658,1316,4⟩,966,988,753,8,7,0,1519,211945,3605437,123391,3335997,114169,3907,⟨2408,6,667,77,32,62,11,116,25,3003600680062,521,165⟩,⟨70361,6,667,154,798,312,32,855,108,54,1776,414⟩,4730,1498,2649,229⟩
theorem ts12 : SoundFracSemi r12 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 551 576 g0 g0 g0loss 11427019262316818280 344824522833747240 16586736326741485728 560605567101448608 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1200,394⟩ (finish auxSeed1)) 551 576 48300 1653 414720) 18 139722445091488804 := ⟨r12,240,522,t12,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1200,394⟩ (finish auxSeed1)) 576 240020592561360054 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1200,394⟩ (finish auxSeed1)) 551 576 48300 1653 414720) := schedule (strip auxSeed1 ⟨1200,394⟩ (finish auxSeed1)) 576 240020592561360054 93062419866159984 [⟨21,13710624,193306267108069007⟩,⟨18,100000000,139722445091488804⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1200,394⟩ (finish auxSeed1)) 551 576 48300 1653 414720) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 551 576 48300 1653 414720 240020592561360054 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨600,196⟩ sched1_0 (WindowCoverSemantic.more ⟨600,196⟩ ⟨1200,394⟩ sched1_1 (WindowCoverSemantic.last ⟨1200,394⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5480,1763330,1807075⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 551 576 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r13 : Suite := ⟨⟨5200,1710,121220,5480,30,1246,592,1025,1320,855,1710,4⟩,1224,1246,1029,7,6,0,2633,445239,5271086,180395,4853635,166108,5684,⟨3616,6,867,111,33,71,13,140,30,3003701000071,737,233⟩,⟨105645,6,867,195,841,326,35,942,121,58,2109,509⟩,7319,2314,2848,249⟩
theorem ts13 : SoundFracSemi r13 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 551 576 g1 g1 g1loss 33892515607055615424 925832974360788792 47134754271896169312 1429241083052687712 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨600,196⟩) 551 576 48300 1653 381888) 14 239375605749312792 := ⟨r13,221,654,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨5200,1710,121220,5480,30,1246,588,1025,1320,855,1710,4⟩,1224,1246,1029,7,6,0,2657,449343,5304443,181537,4883317,167124,5719,⟨3593,6,867,111,32,70,13,142,30,3003601000070,739,233⟩,⟨104981,6,867,194,844,324,35,940,121,58,2101,507⟩,7341,2316,2839,249⟩
theorem ts14 : SoundFracSemi r14 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 551 576 g1 g1 g1loss 33892515607055615424 925832974360788792 47134754271896169312 1429241083052687712 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨600,196⟩) 551 576 48300 1653 381888) 13 238238342449228499 := ⟨r14,221,658,t14,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨600,196⟩) 576 259817418418446863 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨600,196⟩) 551 576 48300 1653 381888) := schedule (strip auxSeed2 empty ⟨600,196⟩) 576 259817418418446863 4529384643385065 [⟨14,6675925,239375605749312792⟩,⟨13,100000000,238238342449228499⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨600,196⟩) 551 576 48300 1653 381888) (by decide +kernel) ⟨leaf2_0_0,leaf2_0_1,trivial⟩
def r15 : Suite := ⟨⟨4600,1514,121220,5480,30,1121,551,900,1186,757,1514,4⟩,1099,1121,905,7,6,0,2251,315318,4103903,140450,3805996,130254,4457,⟨3220,6,767,98,33,71,12,133,29,3003700880070,658,207⟩,⟨94079,6,767,181,846,307,34,892,114,56,1975,474⟩,6348,1998,2856,248⟩
theorem ts15 : SoundFracSemi r15 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 551 576 g2 g2 g2loss 20385553847661523800 572127414252260760 28959488511099319008 928508569085770848 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 381888) 17 208403245057117688 := ⟨r15,221,570,t15,by decide +kernel⟩
def r16 : Suite := ⟨⟨4600,1514,121220,5480,30,1121,529,900,1186,757,1514,4⟩,1099,1121,905,7,6,0,2391,335138,4268636,146088,3952875,135281,4629,⟨3096,6,767,98,32,69,12,131,28,3003600880069,656,207⟩,⟨90448,6,767,178,819,312,33,878,111,55,1943,465⟩,6316,1994,2801,243⟩
theorem ts16 : SoundFracSemi r16 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t16 : PreparedSemantic r16 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r16 551 576 g2 g2 g2loss 20385553847661523800 572127414252260760 28959488511099319008 928508569085770848 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts16.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 381888) 16 200086867242984530 := ⟨r16,221,592,t16,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨600,196⟩ ⟨1200,394⟩) 576 259817418418446863 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 381888) := schedule (strip auxSeed2 ⟨600,196⟩ ⟨1200,394⟩) 576 259817418418446863 14673977971450048 [⟨17,5560970,208403245057117688⟩,⟨16,100000000,200086867242984530⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨600,196⟩ ⟨1200,394⟩) 551 576 48300 1653 381888) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def r17 : Suite := ⟨⟨4000,1316,121220,5480,30,988,565,777,1046,658,1316,4⟩,966,988,784,6,6,0,1609,165697,2507316,85809,2376871,81345,2783,⟨3463,6,667,98,36,68,13,139,29,3004000880068,664,209⟩,⟨101176,6,667,184,991,329,34,923,119,58,2024,485⟩,6566,2068,3177,272⟩
theorem ts17 : SoundFracSemi r17 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t17 : PreparedSemantic r17 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r17 551 576 g0 g0 g0loss 11427019262316818280 344824522833747240 16586736326741485728 560605567101448608 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts17.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1200,394⟩ (finish auxSeed2)) 551 576 48300 1653 381888) 22 253220010122870743 := ⟨r17,211,423,t17,by decide +kernel⟩
def r18 : Suite := ⟨⟨4000,1316,121220,5480,30,988,535,767,1046,658,1316,4⟩,966,988,773,7,6,0,1508,178926,2837205,97099,2665993,91239,3122,⟨3060,6,667,86,36,68,12,130,28,3004100770068,589,185⟩,⟨89412,6,667,173,928,308,33,872,111,55,1907,455⟩,5585,1756,2987,257⟩
theorem ts18 : SoundFracSemi r18 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t18 : PreparedSemantic r18 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r18 551 576 g0 g0 g0loss 11427019262316818280 344824522833747240 16586736326741485728 560605567101448608 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts18.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1200,394⟩ (finish auxSeed2)) 551 576 48300 1653 381888) 21 198223411171272434 := ⟨r18,221,453,t18,by decide +kernel⟩
def r19 : Suite := ⟨⟨4000,1316,121220,5480,30,988,466,767,1046,658,1316,4⟩,966,988,772,7,6,0,1660,231912,3291343,112641,3072005,105135,3598,⟨2638,6,667,86,31,59,12,120,26,3003500770059,579,183⟩,⟨77075,6,667,163,783,312,32,855,108,54,1830,432⟩,5434,1718,2773,239⟩
theorem ts19 : SoundFracSemi r19 576 48300 1653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t19 : PreparedSemantic r19 551 576 48300 1653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r19 551 576 g0 g0 g0loss 11427019262316818280 344824522833747240 16586736326741485728 560605567101448608 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts19.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1200,394⟩ (finish auxSeed2)) 551 576 48300 1653 381888) 18 168517214151744461 := ⟨r19,221,522,t19,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1200,394⟩ (finish auxSeed2)) 576 259817418418446863 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1200,394⟩ (finish auxSeed2)) 551 576 48300 1653 381888) := schedule (strip auxSeed2 ⟨1200,394⟩ (finish auxSeed2)) 576 259817418418446863 81443958801255158 [⟨22,4350452,253220010122870743⟩,⟨21,17540168,198223411171272434⟩,⟨18,100000000,168517214151744461⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1200,394⟩ (finish auxSeed2)) 551 576 48300 1653 381888) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,leaf2_2_2,trivial⟩
theorem f2 : windowSemantic d0 551 576 48300 1653 381888 259817418418446863 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨600,196⟩ sched2_0 (WindowCoverSemantic.more ⟨600,196⟩ ⟨1200,394⟩ sched2_1 (WindowCoverSemantic.last ⟨1200,394⟩ sched2_2))⟩
def stops : List Stop := [⟨535680,65701415970023681,200037687438152030⟩,⟨414720,25718510846815657,240020592561360054⟩,⟨381888,5921684989728848,259817418418446863⟩]
theorem gate : doorsSemantic d0 551 576 48300 1653 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨451417723331281346305,343065020360914945,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 551 576 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 576 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[23333],[38227,35013],[52349,50719,44323]],[(0,381888),(381888,32832),(414720,14917),(429637,32832),(462469,14917),(477386,32832),(510218,14917),(525135,10545),(535680,22287),(557967,14917),(572884,10545),(583429,22287),(605716,14917),(620633,10545),(631178,22287),(653465,14917),(668382,10545),(678927,22287),(701214,14917),(716131,10545),(726676,22287),(748963,14917),(763880,10545),(774425,22287),(796712,14917),(811629,10545),(822174,22287),(844461,14917),(859378,10545),(869923,22287),(892210,14917),(907127,10545),(917672,22287),(939959,14917),(954876,10545),(965421,22287),(987708,14917),(1002625,10545),(1013170,22287),(1035457,14917),(1050374,10545),(1060919,22287),(1083206,14917),(1098123,10545),(1108668,22287),(1130955,14917),(1145872,10545),(1156417,22287),(1178704,14917),(1193621,10545),(1204166,22287),(1226453,14917),(1241370,10545),(1251915,22287),(1274202,14917),(1289119,10545),(1299664,22287),(1321951,14917),(1336868,10545),(1347413,22287),(1369700,14917),(1384617,10545),(1395162,22287),(1417449,14917),(1432366,10545),(1442911,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 551 576 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 551 576 48300 1653 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan551to576

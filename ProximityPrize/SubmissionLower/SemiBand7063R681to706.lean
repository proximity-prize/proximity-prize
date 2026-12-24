import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan681to706
theorem fp : FracPrice 681 48430 2043 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,149820,588964,588964⟩
def g1 : Grid := ⟨5020,1652,3690,⟨2869082155,16694694579278,6162757024746,224888715381805632⟩,36476025879780⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 222207839621552400
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5390,1935469,1978275⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 681 706 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5020 1652 1190 149820 39875790401715861288 := approveClipFast 5020 1652 1190 149820 0 2174 3709 39875790401715861288 (by decide +kernel)
theorem e1 : Band.Earn 5020 1652 1190 5390 876957854168080440 := approveClipFast 5020 1652 1190 5390 0 2023 3709 876957854168080440 (by decide +kernel)
theorem e2 : Band.Earn 5020 1652 826 149820 50824379680324494912 := approveClipFast 5020 1652 826 149820 132 1082 4073 50824379680324494912 (by decide +kernel)
theorem e3 : Band.Earn 5020 1652 826 5390 1233846327085147872 := approveClipFast 5020 1652 826 5390 132 1082 4073 1233846327085147872 (by decide +kernel)
def r0 : Suite := ⟨⟨5020,1652,149820,5390,24,1126,536,907,1190,826,1652,5⟩,1108,1126,911,9,8,0,3039,337742,5377086,226830,4921926,207629,8758,⟨3193,6,837,87,37,71,12,133,28,3004200780070,598,187⟩,⟨75691,6,837,161,789,312,32,855,108,54,1818,428⟩,5546,1736,2432,213⟩
theorem ts0 : SoundFracSemi r0 706 48430 2043 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 681 706 48430 2043 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 681 706 g1 g1 g1loss 39875790401715861288 876957854168080440 50824379680324494912 1233846327085147872 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨510,168⟩) 681 706 48430 2043 463842) 15 172580602671944531 := ⟨r0,219,590,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨5020,1652,149820,5390,24,1126,533,907,1190,826,1652,5⟩,1108,1126,911,9,8,0,3064,340465,5405285,228019,4946951,208685,8803,⟨3177,6,837,87,37,70,12,132,28,3004200780070,597,187⟩,⟨75296,6,837,160,803,312,32,855,108,54,1812,426⟩,5534,1734,2426,213⟩
theorem ts1 : SoundFracSemi r1 706 48430 2043 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 681 706 48430 2043 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 681 706 g1 g1 g1loss 39875790401715861288 876957854168080440 50824379680324494912 1233846327085147872 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨510,168⟩) 681 706 48430 2043 463842) 14 171500551570219367 := ⟨r1,219,593,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨510,168⟩) 706 199894425028670749 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨510,168⟩) 681 706 48430 2043 463842) := schedule (strip auxSeed0 empty ⟨510,168⟩) 706 199894425028670749 2657978121125441 [⟨15,6257659,172580602671944531⟩,⟨14,100000000,171500551570219367⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨510,168⟩) 681 706 48430 2043 463842) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
def g2 : Grid := ⟨4510,1484,3315,⟨2080672681,10876899996220,4014679205250,131648095782110976⟩,23764356974340⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 130078760774533800
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4510 1484 1086 149820 25562517042258245664 := approveClipFast 4510 1484 1086 149820 0 2004 3316 25562517042258245664 (by decide +kernel)
theorem e5 : Band.Earn 4510 1484 1086 5390 587610819423368784 := approveClipFast 4510 1484 1086 5390 0 2004 3316 587610819423368784 (by decide +kernel)
theorem e6 : Band.Earn 4510 1484 742 149820 33157288279566453456 := approveClipFast 4510 1484 742 149820 119 972 3660 33157288279566453456 (by decide +kernel)
theorem e7 : Band.Earn 4510 1484 742 5390 844804163919175056 := approveClipFast 4510 1484 742 5390 119 972 3660 844804163919175056 (by decide +kernel)
def r2 : Suite := ⟨⟨4510,1484,149820,5390,24,1027,507,808,1086,742,1484,5⟩,1009,1027,813,9,8,0,2656,244293,4297512,181288,3956662,166910,7041,⟨2897,6,752,78,38,65,12,125,27,3004300700065,545,169⟩,⟨68660,6,752,152,792,312,32,855,108,54,1764,410⟩,4965,1540,2444,213⟩
theorem ts2 : SoundFracSemi r2 706 48430 2043 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 681 706 48430 2043 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 681 706 g2 g2 g2loss 25562517042258245664 587610819423368784 33157288279566453456 844804163919175056 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨510,168⟩ ⟨1020,336⟩) 681 706 48430 2043 463842) 18 155089321341377122 := ⟨r2,219,520,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4510,1484,149820,5390,24,1027,486,808,1086,742,1484,5⟩,1009,1027,813,9,8,0,2838,261280,4477269,188871,4116434,173650,7325,⟨2781,6,752,78,36,62,12,125,26,3004100700062,542,169⟩,⟨65903,6,752,149,773,312,32,855,108,54,1746,404⟩,4927,1538,2394,209⟩
theorem ts3 : SoundFracSemi r3 706 48430 2043 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 681 706 48430 2043 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 681 706 g2 g2 g2loss 25562517042258245664 587610819423368784 33157288279566453456 844804163919175056 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨510,168⟩ ⟨1020,336⟩) 681 706 48430 2043 463842) 17 148578108998420879 := ⟨r3,219,541,t3,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨510,168⟩ ⟨1020,336⟩) 706 199894425028670749 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨510,168⟩ ⟨1020,336⟩) 681 706 48430 2043 463842) := schedule (strip auxSeed0 ⟨510,168⟩ ⟨1020,336⟩) 706 199894425028670749 7949658507816616 [⟨18,5267775,155089321341377122⟩,⟨17,100000000,148578108998420879⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨510,168⟩ ⟨1020,336⟩) 681 706 48430 2043 463842) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 978 149820 15557966194374722448 := approveClipFast 4000 1316 978 149820 0 1822 2926 15557966194374722448 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 978 5390 378680621244072048 := approveClipFast 4000 1316 978 5390 0 1822 2926 378680621244072048 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 658 149820 20546882686908282528 := approveClipFast 4000 1316 658 149820 105 862 3246 20546882686908282528 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 658 5390 548143568065958688 := approveClipFast 4000 1316 658 5390 105 862 3246 548143568065958688 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1316,149820,5390,24,924,522,723,978,658,1316,5⟩,906,924,729,8,7,0,1880,146233,2687680,113378,2526044,106560,4495,⟨3231,6,667,78,43,71,12,133,29,3004800700070,550,171⟩,⟨76574,6,667,160,862,312,32,855,108,54,1812,426⟩,5127,1594,2741,236⟩
theorem ts4 : SoundFracSemi r4 706 48430 2043 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 681 706 48430 2043 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 681 706 g0 g0 g0loss 15557966194374722448 378680621244072048 20546882686908282528 548143568065958688 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1020,336⟩ (finish auxSeed0)) 681 706 48430 2043 463842) 23 191203536993642065 := ⟨r4,201,402,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,149820,5390,24,924,437,705,978,658,1316,5⟩,906,924,710,9,8,0,2069,189895,3605194,152083,3333966,140642,5932,⟨2409,6,667,70,35,62,11,116,25,3004000620062,485,153⟩,⟨57086,6,667,138,747,312,32,855,108,54,1680,382⟩,4335,1368,2366,205⟩
theorem ts5 : SoundFracSemi r5 706 48430 2043 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 681 706 48430 2043 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 681 706 g0 g0 g0loss 15557966194374722448 378680621244072048 20546882686908282528 548143568065958688 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1020,336⟩ (finish auxSeed0)) 681 706 48430 2043 463842) 19 128337225513498565 := ⟨r5,219,487,t5,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1020,336⟩ (finish auxSeed0)) 706 199894425028670749 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1020,336⟩ (finish auxSeed0)) 681 706 48430 2043 463842) := schedule (strip auxSeed0 ⟨1020,336⟩ (finish auxSeed0)) 706 199894425028670749 64704192281793113 [⟨23,16798554,191203536993642065⟩,⟨19,100000000,128337225513498565⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1020,336⟩ (finish auxSeed0)) 681 706 48430 2043 463842) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
theorem f0 : windowSemantic d0 681 706 48430 2043 463842 199894425028670749 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨510,168⟩ sched0_0 (WindowCoverSemantic.more ⟨510,168⟩ ⟨1020,336⟩ sched0_1 (WindowCoverSemantic.last ⟨1020,336⟩ sched0_2))⟩
def g3 : Grid := ⟨4800,1580,3528,⟨2509606491,13963454270010,5155576833750,179846475662479584⟩,30500652311772⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def g3loss : ℤ := 177701167540050024
theorem g3lossok : GoodLoss g3 g3loss := checkLossFull_ok _ _ g3ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g3,5060,1833302,1873704⟩
theorem auxSeed1s : SafePlus auxSeed1 g3loss 681 706 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4800 1580 1132 149820 33564089527693498728 := approveClipFast 4800 1580 1132 149820 0 2061 3553 33564089527693498728 (by decide +kernel)
theorem e13 : Band.Earn 4800 1580 1132 5060 690119207621647416 := approveClipFast 4800 1580 1132 5060 0 1841 3553 690119207621647416 (by decide +kernel)
theorem e14 : Band.Earn 4800 1580 790 149820 42525980125804900872 := approveClipFast 4800 1580 790 149820 126 1035 3895 42525980125804900872 (by decide +kernel)
theorem e15 : Band.Earn 4800 1580 790 5060 959678013367595592 := approveClipFast 4800 1580 790 5060 126 1035 3895 959678013367595592 (by decide +kernel)
def r6 : Suite := ⟨⟨4800,1580,149820,5060,24,1072,508,893,1132,790,1580,5⟩,1054,1072,897,7,6,0,3104,345049,3911462,165003,3661688,154466,6516,⟨3839,6,800,103,38,75,13,145,31,3004300920074,694,219⟩,⟨91004,6,800,180,795,313,33,877,112,56,1954,470⟩,6874,2170,2642,230⟩
theorem ts6 : SoundFracSemi r6 706 48430 2043 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 681 706 48430 2043 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 681 706 g3 g3 g3loss 33564089527693498728 690119207621647416 42525980125804900872 959678013367595592 g3ok g3ok g3lossok fp e12 e13 e14 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨800,264⟩) 681 706 48430 2043 379122) 14 233513710783849570 := ⟨r6,179,564,t6,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨800,264⟩) 706 253860555470417166 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨800,264⟩) 681 706 48430 2043 379122) := schedule (strip auxSeed1 empty ⟨800,264⟩) 706 253860555470417166 7903525563270401 [⟨14,100000000,233513710783849570⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨800,264⟩) 681 706 48430 2043 379122) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
theorem e16 : Band.Earn 4000 1316 968 149820 15751972962206205624 := approveClipFast 4000 1316 968 149820 0 1792 2936 15751972962206205624 (by decide +kernel)
theorem e17 : Band.Earn 4000 1316 968 5060 349706758934935224 := approveClipFast 4000 1316 968 5060 0 1792 2936 349706758934935224 (by decide +kernel)
theorem e18 : Band.Earn 4000 1316 658 5060 502449571602495648 := approveClipFast 4000 1316 658 5060 105 862 3246 502449571602495648 (by decide +kernel)
def r7 : Suite := ⟨⟨4000,1316,149820,5060,24,915,540,736,968,658,1316,5⟩,897,915,742,7,6,0,1868,145174,2176687,91822,2078200,87668,3698,⟨3989,6,667,87,47,77,13,149,31,3005300780075,614,191⟩,⟨94551,6,667,178,951,308,34,894,114,56,1959,468⟩,5977,1860,2951,253⟩
theorem ts7 : SoundFracSemi r7 706 48430 2043 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 681 706 48430 2043 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 681 706 g0 g0 g0loss 15751972962206205624 349706758934935224 20546882686908282528 502449571602495648 g0ok g0ok g0lossok fp e16 e17 e10 e18 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨800,264⟩ (finish auxSeed1)) 681 706 48430 2043 379122) 22 245901766415666463 := ⟨r7,179,375,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,149820,5060,24,915,433,736,968,658,1316,5⟩,897,915,740,7,6,0,2021,224025,2828986,119339,2671095,112679,4753,⟨3069,6,667,86,36,68,12,131,28,3004100770068,590,185⟩,⟨72750,6,667,159,746,312,32,855,108,54,1806,424⟩,5626,1764,2588,222⟩
theorem ts8 : SoundFracSemi r8 706 48430 2043 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 681 706 48430 2043 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 681 706 g0 g0 g0loss 15751972962206205624 349706758934935224 20546882686908282528 502449571602495648 g0ok g0ok g0lossok fp e16 e17 e10 e18 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨800,264⟩ (finish auxSeed1)) 681 706 48430 2043 379122) 17 182581744685302098 := ⟨r8,179,482,t8,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨800,264⟩ (finish auxSeed1)) 706 253860555470417166 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨800,264⟩ (finish auxSeed1)) 681 706 48430 2043 379122) := schedule (strip auxSeed1 ⟨800,264⟩ (finish auxSeed1)) 706 253860555470417166 64297290445307378 [⟨22,22018607,245901766415666463⟩,⟨17,100000000,182581744685302098⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨800,264⟩ (finish auxSeed1)) 681 706 48430 2043 379122) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 681 706 48430 2043 379122 253860555470417166 := ⟨auxSeed1,g3loss,g3ok,g3lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨800,264⟩ sched1_0 (WindowCoverSemantic.last ⟨800,264⟩ sched1_1)⟩
def stops : List Stop := [⟨463842,65844678379504962,199894425028670749⟩,⟨379122,11878547937758545,253860555470417166⟩]
theorem gate : doorsSemantic d0 681 706 48430 2043 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨452309653962367022305,343742779199125945,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 681 706 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 706 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[29472],[52353,48977]],[(0,379122),(379122,47749),(426871,36971),(463842,10778),(474620,36971),(511591,10778),(522369,36971),(559340,10778),(570118,36971),(607089,10778),(617867,36971),(654838,10778),(665616,36971),(702587,10778),(713365,36971),(750336,10778),(761114,36971),(798085,10778),(808863,36971),(845834,10778),(856612,36971),(893583,10778),(904361,36971),(941332,10778),(952110,36971),(989081,10778),(999859,36971),(1036830,10778),(1047608,36971),(1084579,10778),(1095357,36971),(1132328,10778),(1143106,36971),(1180077,10778),(1190855,36971),(1227826,10778),(1238604,36971),(1275575,10778),(1286353,36971),(1323324,10778),(1334102,36971),(1371073,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 681 706 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 681 706 48430 2043 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan681to706

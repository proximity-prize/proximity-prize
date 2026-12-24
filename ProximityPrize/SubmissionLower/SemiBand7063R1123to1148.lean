import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1123to1148
theorem fp : FracPrice 1123 48872 3369 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,247060,589098,589098⟩
def g1 : Grid := ⟨4260,1402,3131,⟨1754382240,8663014411038,3197989476396,99039350367343152⟩,18923120662524⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 97857997407119400
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4800,2327645,2365164⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1123 1148 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4260 1402 878 247060 38603689908547658184 := approveClipFast 4260 1402 878 247060 41 1449 3280 38603689908547658184 (by decide +kernel)
theorem e1 : Band.Earn 4260 1402 878 4800 488929778790252264 := approveClipFast 4260 1402 878 4800 41 1449 3280 488929778790252264 (by decide +kernel)
theorem e2 : Band.Earn 4260 1402 701 247060 43746963790389344136 := approveClipFast 4260 1402 701 247060 112 918 3457 43746963790389344136 (by decide +kernel)
theorem e3 : Band.Earn 4260 1402 701 4800 583603156178861256 := approveClipFast 4260 1402 701 4800 112 918 3457 583603156178861256 (by decide +kernel)
def r0 : Suite := ⟨⟨4260,1402,247060,4800,15,844,407,695,878,701,1402,5⟩,833,844,698,10,9,0,3860,201123,3375911,232719,3133907,216036,14892,⟨3109,6,710,68,48,69,12,131,28,3005400610069,497,153⟩,⟨45091,6,710,124,612,312,32,855,108,54,1596,354⟩,4477,1402,1922,167⟩
theorem ts0 : SoundFracSemi r0 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1123 1148 g1 g1 g1loss 38603689908547658184 488929778790252264 43746963790389344136 583603156178861256 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨260,86⟩) 1123 1148 48872 3369 513156) 17 142123330594765291 := ⟨r0,149,437,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨260,86⟩) 1148 176227968201365886 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨260,86⟩) 1123 1148 48872 3369 513156) := schedule (strip auxSeed0 empty ⟨260,86⟩) 1148 176227968201365886 420735320786615 [⟨17,100000000,142123330594765291⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨260,86⟩) 1123 1148 48872 3369 513156) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 834 247060 29766336837061193064 := approveClipFast 4000 1316 834 247060 35 1390 3070 29766336837061193064 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 834 4800 388011731210868744 := approveClipFast 4000 1316 834 4800 35 1390 3070 388011731210868744 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 247060 34011380311475391648 := approveClipFast 4000 1316 658 247060 105 862 3246 34011380311475391648 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4800 466448241055524768 := approveClipFast 4000 1316 658 4800 105 862 3246 466448241055524768 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,247060,4800,15,801,444,652,834,658,1316,5⟩,790,801,656,9,9,0,3304,136463,2600416,179260,2429776,167497,11546,⟨3339,6,667,71,49,74,12,134,29,3005400650071,521,159⟩,⟨48432,6,667,127,691,312,32,855,108,54,1614,360⟩,4768,1456,2057,178⟩
theorem ts1 : SoundFracSemi r1 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1123 1148 g0 g0 g0loss 29766336837061193064 388011731210868744 34011380311475391648 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1123 1148 48872 3369 513156) 23 165318015250563224 := ⟨r1,149,357,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,247060,4800,15,801,386,652,834,658,1316,5⟩,790,801,655,10,9,0,3349,174333,3036308,209308,2824515,194708,13422,⟨2860,6,667,64,47,64,12,124,27,3005300570064,466,145⟩,⟨41479,6,667,118,616,312,32,855,108,54,1560,342⟩,4157,1316,1903,165⟩
theorem ts2 : SoundFracSemi r2 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1123 1148 g0 g0 g0loss 29766336837061193064 388011731210868744 34011380311475391648 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1123 1148 48872 3369 513156) 19 130260762433477595 := ⟨r2,149,415,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1148 176227968201365886 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1123 1148 48872 3369 513156) := schedule (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1148 176227968201365886 39812208085892517 [⟨23,16798554,165318015250563224⟩,⟨19,100000000,130260762433477595⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨260,86⟩ (finish auxSeed0)) 1123 1148 48872 3369 513156) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 1123 1148 48872 3369 513156 176227968201365886 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨260,86⟩ sched0_0 (WindowCoverSemantic.last ⟨260,86⟩ sched0_1)⟩
def g2 : Grid := ⟨4040,1330,2969,⟨1497445056,7012688741550,2589390339900,76028514086857104⟩,15313291782660⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 75120916214136120
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
def auxSeed1 : Seed := ⟨g2,4550,2203539,2239113⟩
theorem auxSeed1s : SafePlus auxSeed1 g2loss 1123 1148 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 4040 1330 832 247060 31273177939307715456 := approveClipFast 4040 1330 832 247060 40 1372 3111 31273177939307715456 (by decide +kernel)
theorem e9 : Band.Earn 4040 1330 832 4550 375340567968706176 := approveClipFast 4040 1330 832 4550 40 1372 3111 375340567968706176 (by decide +kernel)
theorem e10 : Band.Earn 4040 1330 665 247060 35418313278045701280 := approveClipFast 4040 1330 665 247060 106 871 3278 35418313278045701280 (by decide +kernel)
theorem e11 : Band.Earn 4040 1330 665 4550 447639980449142880 := approveClipFast 4040 1330 665 4550 106 871 3278 447639980449142880 (by decide +kernel)
def r3 : Suite := ⟨⟨4040,1330,247060,4550,15,800,386,675,832,665,1330,5⟩,789,800,678,8,7,0,3763,196020,2498928,172264,2360938,162751,11219,⟨3584,6,674,79,47,70,13,142,30,3005300710070,565,175⟩,⟨51985,6,674,136,599,312,32,855,108,54,1668,378⟩,5335,1654,2063,178⟩
theorem ts3 : SoundFracSemi r3 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1123 1148 g2 g2 g2loss 31273177939307715456 375340567968706176 35418313278045701280 447639980449142880 g2ok g2ok g2lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨40,14⟩) 1123 1148 48872 3369 430500) 16 180546232437177729 := ⟨r3,125,414,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨40,14⟩) 1148 228211063260542227 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨40,14⟩) 1123 1148 48872 3369 430500) := schedule (strip auxSeed1 empty ⟨40,14⟩) 1148 228211063260542227 12657964421937 [⟨16,100000000,180546232437177729⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨40,14⟩) 1123 1148 48872 3369 430500) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
theorem e12 : Band.Earn 4000 1316 825 247060 29995375598555809608 := approveClipFast 4000 1316 825 247060 38 1363 3079 29995375598555809608 (by decide +kernel)
theorem e13 : Band.Earn 4000 1316 825 4550 361706110576697448 := approveClipFast 4000 1316 825 4550 38 1363 3079 361706110576697448 (by decide +kernel)
theorem e14 : Band.Earn 4000 1316 658 4550 431831577068052768 := approveClipFast 4000 1316 658 4550 105 862 3246 431831577068052768 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1316,247060,4550,15,793,444,668,825,658,1316,5⟩,782,793,672,8,7,0,3640,150509,2077293,143198,1972856,135999,9375,⟨4180,6,667,79,55,81,13,151,32,3006000730077,586,177⟩,⟨60628,6,667,144,707,312,32,855,108,54,1716,394⟩,5597,1692,2240,193⟩
theorem ts4 : SoundFracSemi r4 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1123 1148 g0 g0 g0loss 29995375598555809608 361706110576697448 34011380311475391648 431831577068052768 g0ok g0ok g0lossok fp e12 e13 e6 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨40,14⟩ (finish auxSeed1)) 1123 1148 48872 3369 430500) 21 216957329159902379 := ⟨r4,125,349,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,247060,4550,15,793,383,668,825,658,1316,5⟩,782,793,671,8,7,0,3673,191314,2452175,169041,2317669,159768,11013,⟨3541,6,667,78,47,69,13,141,30,3005300700069,558,173⟩,⟨51360,6,667,135,598,312,32,855,108,54,1662,376⟩,5256,1630,2062,178⟩
theorem ts5 : SoundFracSemi r5 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1123 1148 g0 g0 g0loss 29995375598555809608 361706110576697448 34011380311475391648 431831577068052768 g0ok g0ok g0lossok fp e12 e13 e6 e14 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨40,14⟩ (finish auxSeed1)) 1123 1148 48872 3369 430500) 16 177730140029301021 := ⟨r5,125,410,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨40,14⟩ (finish auxSeed1)) 1148 228211063260542227 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨40,14⟩ (finish auxSeed1)) 1123 1148 48872 3369 430500) := schedule (strip auxSeed1 ⟨40,14⟩ (finish auxSeed1)) 1148 228211063260542227 44109790168805558 [⟨21,23043752,216957329159902379⟩,⟨16,100000000,177730140029301021⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨40,14⟩ (finish auxSeed1)) 1123 1148 48872 3369 430500) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1123 1148 48872 3369 430500 228211063260542227 := ⟨auxSeed1,g2loss,g2ok,g2lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨40,14⟩ sched1_0 (WindowCoverSemantic.last ⟨40,14⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g2,4550,2203539,2239113⟩
theorem auxSeed2s : SafePlus auxSeed2 g2loss 1123 1148 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4040,1330,247060,4550,15,800,386,685,832,665,1330,5⟩,789,800,688,7,6,0,3949,205779,2279748,157154,2172082,149732,10321,⟨3929,6,674,88,46,76,13,147,31,3005200790075,618,193⟩,⟨56983,6,674,145,591,312,32,855,108,54,1722,396⟩,6027,1884,2161,186⟩
theorem ts6 : SoundFracSemi r6 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1123 1148 g2 g2 g2loss 31273177939307715456 375340567968706176 35418313278045701280 447639980449142880 g2ok g2ok g2lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨40,14⟩) 1123 1148 48872 3369 396060) 16 216797484981180833 := ⟨r6,115,414,t6,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨40,14⟩) 1148 265279446137605361 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨40,14⟩) 1123 1148 48872 3369 396060) := schedule (strip auxSeed2 empty ⟨40,14⟩) 1148 265279446137605361 12657964421937 [⟨16,100000000,216797484981180833⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨40,14⟩) 1123 1148 48872 3369 396060) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,247060,4550,15,793,444,678,825,658,1316,5⟩,782,793,681,7,6,0,3067,159549,1895095,130638,1815043,125120,8625,⟨4582,6,667,88,54,78,14,158,34,3006000800078,635,195⟩,⟨66457,6,667,153,692,312,32,855,108,54,1770,412⟩,6259,1922,2346,201⟩
theorem ts7 : SoundFracSemi r7 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 1123 1148 g0 g0 g0loss 29995375598555809608 361706110576697448 34011380311475391648 431831577068052768 g0ok g0ok g0lossok fp e12 e13 e6 e14 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨40,14⟩ (finish auxSeed2)) 1123 1148 48872 3369 396060) 21 259473458448484496 := ⟨r7,115,349,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,247060,4550,15,793,430,678,825,658,1316,5⟩,782,793,681,7,6,0,3248,169054,1973587,136049,1887851,130139,8971,⟨4399,6,667,88,52,75,14,156,33,3005800790075,627,195⟩,⟨63814,6,667,151,660,312,32,855,108,54,1758,408⟩,6160,1916,2299,197⟩
theorem ts8 : SoundFracSemi r8 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 1123 1148 g0 g0 g0loss 29995375598555809608 361706110576697448 34011380311475391648 431831577068052768 g0ok g0ok g0lossok fp e12 e13 e6 e14 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨40,14⟩ (finish auxSeed2)) 1123 1148 48872 3369 396060) 20 247733228223408695 := ⟨r8,115,363,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,247060,4550,15,793,383,678,825,658,1316,5⟩,782,793,681,7,6,0,3857,200963,2237096,154214,2132274,146988,10132,⟨3881,6,667,87,46,75,13,145,31,3005200780075,610,191⟩,⟨56298,6,667,144,588,312,32,855,108,54,1716,394⟩,5933,1858,2159,186⟩
theorem ts9 : SoundFracSemi r9 1148 48872 3369 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 1123 1148 48872 3369 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 1123 1148 g0 g0 g0loss 29995375598555809608 361706110576697448 34011380311475391648 431831577068052768 g0ok g0ok g0lossok fp e12 e13 e6 e14 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨40,14⟩ (finish auxSeed2)) 1123 1148 48872 3369 396060) 16 213403354025274860 := ⟨r9,115,410,t9,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨40,14⟩ (finish auxSeed2)) 1148 265279446137605361 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨40,14⟩ (finish auxSeed2)) 1123 1148 48872 3369 396060) := schedule (strip auxSeed2 ⟨40,14⟩ (finish auxSeed2)) 1148 265279446137605361 44109790168805558 [⟨21,4548449,259473458448484496⟩,⟨20,23043752,247733228223408695⟩,⟨16,100000000,213403354025274860⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨40,14⟩ (finish auxSeed2)) 1123 1148 48872 3369 396060) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,leaf2_1_2,trivial⟩
theorem f2 : windowSemantic d0 1123 1148 48872 3369 396060 265279446137605361 := ⟨auxSeed2,g2loss,g2ok,g2lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨40,14⟩ sched2_0 (WindowCoverSemantic.last ⟨40,14⟩ sched2_1)⟩
def stops : List Stop := [⟨513156,89511135206809825,176227968201365886⟩,⟨430500,37528040147633484,228211063260542227⟩,⟨396060,459657270570350,265279446137605361⟩]
theorem gate : doorsSemantic d0 1123 1148 48872 3369 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨455348803005814173121,346052162970742321,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1123 1148 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1148 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[9784],[43266,43087],[57892,57792,48258]],[(0,396060),(396060,34440),(430500,13309),(443809,34440),(478249,13309),(491558,21598),(513156,12842),(525998,13309),(539307,21598),(560905,12842),(573747,13309),(587056,21598),(608654,12842),(621496,13309),(634805,21598),(656403,12842),(669245,13309),(682554,21598),(704152,12842),(716994,13309),(730303,21598),(751901,12842),(764743,13309),(778052,21598),(799650,12842),(812492,13309),(825801,21598),(847399,12842),(860241,13309),(873550,21598),(895148,12842),(907990,13309),(921299,21598),(942897,12842),(955739,13309),(969048,21598),(990646,12842),(1003488,13309),(1016797,21598),(1038395,12842),(1051237,13309),(1064546,21598),(1086144,12842),(1098986,13309),(1112295,21598),(1133893,12842),(1146735,13309),(1160044,21598),(1181642,12842),(1194484,13309),(1207793,21598),(1229391,12842),(1242233,13309),(1255542,21598),(1277140,12842),(1289982,13309),(1303291,21598),(1324889,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1123 1148 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1123 1148 48872 3369 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1123to1148

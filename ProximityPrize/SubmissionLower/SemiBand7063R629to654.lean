import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan629to654
theorem fp : FracPrice 629 48378 1887 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,138380,588935,588935⟩
def g1 : Grid := ⟨5040,1658,3704,⟨2901646800,16950667982350,6255413635220,229268854383329328⟩,37022687791068⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 226537791088509264
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5320,1840756,1883211⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 629 654 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 5040 1658 1222 138380 36389747816145292320 := approveClipFast 5040 1658 1222 138380 0 2265 3697 36389747816145292320 (by decide +kernel)
theorem e1 : Band.Earn 5040 1658 1222 5320 849947111402955336 := approveClipFast 5040 1658 1222 5320 0 1939 3697 849947111402955336 (by decide +kernel)
theorem e2 : Band.Earn 5040 1658 829 138380 47623406974579936152 := approveClipFast 5040 1658 829 138380 133 1086 4090 47623406974579936152 (by decide +kernel)
theorem e3 : Band.Earn 5040 1658 829 5320 1226163205381293432 := approveClipFast 5040 1658 829 5320 133 1086 4090 1226163205381293432 (by decide +kernel)
def r0 : Suite := ⟨⟨5040,1658,138380,5320,26,1155,546,865,1222,829,1658,5⟩,1136,1155,871,11,10,0,3014,277092,7086877,276426,6206756,242096,9443,⟨2451,6,840,73,34,63,11,117,25,63,552,169⟩,⟨62816,6,840,145,773,312,32,855,108,54,1722,396⟩,5040,1658,2197,197⟩
theorem ts0 : SoundFracSemi r0 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 629 654 g1 g1 g1loss 36389747816145292320 849947111402955336 47623406974579936152 1226163205381293432 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨520,170⟩) 629 654 48378 1887 568980) 14 130056379474679569 := ⟨r0,290,609,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨520,170⟩) 654 191137306136147782 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨520,170⟩) 629 654 48378 1887 568980) := schedule (strip auxSeed0 empty ⟨520,170⟩) 654 191137306136147782 3313161153555110 [⟨14,100000000,130056379474679569⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨520,170⟩) 629 654 48378 1887 568980) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
def g2 : Grid := ⟨4520,1488,3322,⟨2096329425,10983736060600,4055735675480,133217620336416192⟩,23988151644408⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def g2loss : ℤ := 131628013033740312
theorem g2lossok : GoodLoss g2 g2loss := checkLossFull_ok _ _ g2ok (by decide +kernel)
theorem e4 : Band.Earn 4520 1488 1114 138380 23154758630730660168 := approveClipFast 4520 1488 1114 138380 0 2085 3297 23154758630730660168 (by decide +kernel)
theorem e5 : Band.Earn 4520 1488 1114 5320 558547714294004808 := approveClipFast 4520 1488 1114 5320 0 2085 3297 558547714294004808 (by decide +kernel)
theorem e6 : Band.Earn 4520 1488 744 138380 30888377553892178304 := approveClipFast 4520 1488 744 138380 119 975 3667 30888377553892178304 (by decide +kernel)
theorem e7 : Band.Earn 4520 1488 744 5320 836203827911197824 := approveClipFast 4520 1488 744 5320 119 975 3667 836203827911197824 (by decide +kernel)
def r1 : Suite := ⟨⟨4520,1488,138380,5320,26,1052,497,770,1114,744,1488,5⟩,1033,1052,776,10,10,0,2306,211232,5681754,221618,5009878,195411,7622,⟨2208,6,754,71,32,58,11,112,23,3003300690058,523,159⟩,⟨56588,6,754,137,769,312,32,855,108,54,1674,380⟩,4520,1488,2201,196⟩
theorem ts1 : SoundFracSemi r1 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 629 654 g2 g2 g2loss 23154758630730660168 558547714294004808 30888377553892178304 836203827911197824 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 568980) 16 116802424990598127 := ⟨r1,282,564,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4520,1488,138380,5320,26,1052,497,762,1114,744,1488,5⟩,1033,1052,768,11,10,0,2217,202937,5854517,228357,5151996,200955,7838,⟨2143,6,754,66,33,56,11,109,23,56,502,153⟩,⟨54919,6,754,135,754,312,32,855,108,54,1662,376⟩,4520,1488,2168,193⟩
theorem ts2 : SoundFracSemi r2 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 629 654 g2 g2 g2loss 23154758630730660168 558547714294004808 30888377553892178304 836203827911197824 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 568980) 15 113657522856794399 := ⟨r2,290,580,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨520,170⟩ ⟨1040,342⟩) 654 191137306136147782 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 568980) := schedule (strip auxSeed0 ⟨520,170⟩ ⟨1040,342⟩) 654 191137306136147782 11719844098459751 [⟨16,5888760,116802424990598127⟩,⟨15,100000000,113657522856794399⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 568980) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem e8 : Band.Earn 4000 1316 1000 138380 13952556948520486944 := approveClipFast 4000 1316 1000 138380 0 1888 2904 13952556948520486944 (by decide +kernel)
theorem e9 : Band.Earn 4000 1316 1000 5320 357911308211982624 := approveClipFast 4000 1316 1000 5320 0 1888 2904 357911308211982624 (by decide +kernel)
theorem e10 : Band.Earn 4000 1316 658 138380 18962824142841563808 := approveClipFast 4000 1316 658 138380 105 862 3246 18962824142841563808 (by decide +kernel)
theorem e11 : Band.Earn 4000 1316 658 5320 538450902149466528 := approveClipFast 4000 1316 658 5320 105 862 3246 538450902149466528 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1316,138380,5320,26,944,507,726,1000,658,1316,4⟩,925,944,732,8,7,0,1754,159924,3003862,117166,2737552,106779,4164,⟨2891,6,667,77,38,65,12,125,27,3004300690065,539,167⟩,⟨74099,6,667,157,870,312,32,855,108,54,1794,420⟩,4847,1502,2679,234⟩
theorem ts3 : SoundFracSemi r3 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 629 654 g0 g0 g0loss 13952556948520486944 357911308211982624 18962824142841563808 538450902149466528 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1040,342⟩ (finish auxSeed0)) 629 654 48378 1887 568980) 21 166623767019942525 := ⟨r3,218,437,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4000,1316,138380,5320,26,944,446,654,1000,658,1316,4⟩,925,944,661,11,10,0,1730,136881,4684951,182738,4148297,161805,6311,⟨1854,6,667,58,33,59,10,104,22,59,449,136⟩,⟨47510,6,667,126,673,312,32,855,108,54,1608,358⟩,4000,1316,2144,190⟩
theorem ts4 : SoundFracSemi r4 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 629 654 g0 g0 g0loss 13952556948520486944 357911308211982624 18962824142841563808 538450902149466528 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_2_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1040,342⟩ (finish auxSeed0)) 629 654 48378 1887 568980) 15 98454153022855422 := ⟨r4,290,580,t4,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨1040,342⟩ (finish auxSeed0)) 654 191137306136147782 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1040,342⟩ (finish auxSeed0)) 629 654 48378 1887 568980) := schedule (strip auxSeed0 ⟨1040,342⟩ (finish auxSeed0)) 654 191137306136147782 84890889778685151 [⟨21,27797190,166623767019942525⟩,⟨15,100000000,98454153022855422⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1040,342⟩ (finish auxSeed0)) 629 654 48378 1887 568980) (by decide +kernel) ⟨leaf0_2_0,leaf0_2_1,trivial⟩
theorem f0 : windowSemantic d0 629 654 48378 1887 568980 191137306136147782 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨520,170⟩ sched0_0 (WindowCoverSemantic.more ⟨520,170⟩ ⟨1040,342⟩ sched0_1 (WindowCoverSemantic.last ⟨1040,342⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g1,5320,1840756,1883211⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 629 654 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r5 : Suite := ⟨⟨5040,1658,138380,5320,26,1155,546,944,1222,829,1658,5⟩,1136,1155,948,8,7,0,2898,377017,5024009,195963,4517896,176222,6873,⟨3457,6,840,96,36,68,13,138,29,3004100860068,651,205⟩,⟨88608,6,840,175,835,306,33,868,110,55,1915,458⟩,6074,1914,2610,231⟩
theorem ts5 : SoundFracSemi r5 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 629 654 g1 g1 g1loss 36389747816145292320 849947111402955336 47623406974579936152 1226163205381293432 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨520,170⟩) 629 654 48378 1887 413982) 14 201046101771982046 := ⟨r5,211,609,t5,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨520,170⟩) 654 230831603307233538 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨520,170⟩) 629 654 48378 1887 413982) := schedule (strip auxSeed1 empty ⟨520,170⟩) 654 230831603307233538 3313161153555110 [⟨14,100000000,201046101771982046⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨520,170⟩) 629 654 48378 1887 413982) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r6 : Suite := ⟨⟨4520,1488,138380,5320,26,1052,513,841,1114,744,1488,5⟩,1033,1052,846,8,7,0,2571,276990,4026480,157054,3642026,142058,5541,⟨3115,6,754,87,36,69,12,131,28,3004100780069,596,187⟩,⟨79851,6,754,165,821,312,32,855,108,54,1842,436⟩,5458,1714,2615,230⟩
theorem ts6 : SoundFracSemi r6 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 629 654 g2 g2 g2loss 23154758630730660168 558547714294004808 30888377553892178304 836203827911197824 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 413982) 17 180508480131109694 := ⟨r6,211,539,t6,by decide +kernel⟩
def r7 : Suite := ⟨⟨4520,1488,138380,5320,26,1052,497,841,1114,744,1488,5⟩,1033,1052,845,8,7,0,2236,290460,4150368,161886,3750136,146275,5705,⟨3022,6,754,87,35,67,12,130,28,3004000780067,595,187⟩,⟨77468,6,754,163,795,312,32,855,108,54,1830,432⟩,5442,1712,2576,227⟩
theorem ts7 : SoundFracSemi r7 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 629 654 g2 g2 g2loss 23154758630730660168 558547714294004808 30888377553892178304 836203827911197824 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 413982) 16 175010157992968620 := ⟨r7,211,555,t7,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨520,170⟩ ⟨1040,342⟩) 654 230831603307233538 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 413982) := schedule (strip auxSeed1 ⟨520,170⟩ ⟨1040,342⟩) 654 230831603307233538 9873044248239499 [⟨17,5560970,180508480131109694⟩,⟨16,100000000,175010157992968620⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 413982) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
def r8 : Suite := ⟨⟨4000,1316,138380,5320,26,944,533,739,1000,658,1316,4⟩,925,944,746,7,6,0,1934,153164,2633171,102707,2421216,94440,3683,⟨3298,6,667,86,39,73,12,133,29,3004300780071,598,185⟩,⟨84530,6,667,169,869,312,32,855,108,54,1866,444⟩,5563,1722,2861,249⟩
theorem ts8 : SoundFracSemi r8 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 629 654 g0 g0 g0loss 13952556948520486944 357911308211982624 18962824142841563808 538450902149466528 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1040,342⟩ (finish auxSeed1)) 629 654 48378 1887 413982) 22 209366026035536071 := ⟨r8,205,411,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,138380,5320,26,944,446,733,1000,658,1316,4⟩,925,944,738,8,7,0,1967,211370,3321243,129546,3019544,117778,4593,⟨2615,6,667,77,34,59,12,119,26,3003900690059,530,167⟩,⟨67018,6,667,150,790,312,32,855,108,54,1752,406⟩,4745,1496,2547,223⟩
theorem ts9 : SoundFracSemi r9 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 629 654 g0 g0 g0loss 13952556948520486944 357911308211982624 18962824142841563808 538450902149466528 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_2_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1040,342⟩ (finish auxSeed1)) 629 654 48378 1887 413982) 18 149485804353776884 := ⟨r9,211,498,t9,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨1040,342⟩ (finish auxSeed1)) 654 230831603307233538 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1040,342⟩ (finish auxSeed1)) 629 654 48378 1887 413982) := schedule (strip auxSeed1 ⟨1040,342⟩ (finish auxSeed1)) 654 230831603307233538 74292610698071791 [⟨22,17540168,209366026035536071⟩,⟨18,100000000,149485804353776884⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1040,342⟩ (finish auxSeed1)) 629 654 48378 1887 413982) (by decide +kernel) ⟨leaf1_2_0,leaf1_2_1,trivial⟩
theorem f1 : windowSemantic d0 629 654 48378 1887 413982 230831603307233538 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨520,170⟩ sched1_0 (WindowCoverSemantic.more ⟨520,170⟩ ⟨1040,342⟩ sched1_1 (WindowCoverSemantic.last ⟨1040,342⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g1,5320,1840756,1883211⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 629 654 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r10 : Suite := ⟨⟨5040,1658,138380,5320,26,1155,546,961,1222,829,1658,5⟩,1136,1155,965,7,6,0,3075,400151,4579609,178629,4155939,162103,6322,⟨3792,6,840,108,35,74,13,144,31,3004000970074,723,229⟩,⟨97207,6,840,187,807,317,34,906,116,57,2025,488⟩,7036,2230,2733,241⟩
theorem ts10 : SoundFracSemi r10 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t10 : PreparedSemantic r10 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r10 629 654 g1 g1 g1loss 36389747816145292320 849947111402955336 47623406974579936152 1226163205381293432 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts10.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨520,170⟩) 629 654 48378 1887 380628) 14 245625374254916686 := ⟨r10,194,609,t10,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨520,170⟩) 654 258625393799161753 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨520,170⟩) 629 654 48378 1887 380628) := schedule (strip auxSeed2 empty ⟨520,170⟩) 654 258625393799161753 3313161153555110 [⟨14,100000000,245625374254916686⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨520,170⟩) 629 654 48378 1887 380628) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r11 : Suite := ⟨⟨4520,1488,138380,5320,26,1052,513,858,1114,744,1488,5⟩,1033,1052,862,7,6,0,2288,297184,3670316,143161,3350240,130677,5097,⟨3417,6,754,97,36,67,13,137,29,3004000870067,656,207⟩,⟨87601,6,754,175,809,302,33,866,110,55,1913,458⟩,6228,1966,2739,240⟩
theorem ts11 : SoundFracSemi r11 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t11 : PreparedSemantic r11 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r11 629 654 g2 g2 g2loss 23154758630730660168 558547714294004808 30888377553892178304 836203827911197824 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts11.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 380628) 17 217777399437558023 := ⟨r11,194,539,t11,by decide +kernel⟩
def r12 : Suite := ⟨⟨4520,1488,138380,5320,26,1052,497,858,1114,744,1488,5⟩,1033,1052,862,7,6,0,2393,310926,3783246,147566,3449689,134556,5248,⟨3315,6,754,97,34,73,12,134,29,3003900870071,653,207⟩,⟨84986,6,754,173,785,312,32,855,108,54,1890,452⟩,6189,1962,2698,237⟩
theorem ts12 : SoundFracSemi r12 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t12 : PreparedSemantic r12 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r12 629 654 g2 g2 g2loss 23154758630730660168 558547714294004808 30888377553892178304 836203827911197824 g2ok g2ok g2lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts12.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 380628) 16 210830700236234170 := ⟨r12,194,555,t12,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨520,170⟩ ⟨1040,342⟩) 654 258625393799161753 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 380628) := schedule (strip auxSeed2 ⟨520,170⟩ ⟨1040,342⟩) 654 258625393799161753 9873044248239499 [⟨17,5560970,217777399437558023⟩,⟨16,100000000,210830700236234170⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨520,170⟩ ⟨1040,342⟩) 629 654 48378 1887 380628) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
def r13 : Suite := ⟨⟨4000,1316,138380,5320,26,944,559,752,1000,658,1316,4⟩,925,944,759,7,6,0,1849,146067,2286868,89200,2125263,82896,3233,⟨3797,6,667,87,45,74,13,144,31,3005100780074,609,191⟩,⟨97330,6,667,180,999,317,34,907,116,57,1984,474⟩,5762,1808,3070,266⟩
theorem ts13 : SoundFracSemi r13 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t13 : PreparedSemantic r13 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r13 629 654 g0 g0 g0loss 13952556948520486944 357911308211982624 18962824142841563808 538450902149466528 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts13.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1040,342⟩ (finish auxSeed2)) 629 654 48378 1887 380628) 23 246786888562081122 := ⟨r13,192,385,t13,by decide +kernel⟩
def r14 : Suite := ⟨⟨4000,1316,138380,5320,26,944,533,750,1000,658,1316,4⟩,925,944,756,7,6,0,1796,163701,2477603,96639,2292393,89415,3487,⟨3505,6,667,87,41,69,13,140,29,3004600780069,605,189⟩,⟨89838,6,667,174,905,310,33,873,111,55,1914,457⟩,5687,1778,2950,256⟩
theorem ts14 : SoundFracSemi r14 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t14 : PreparedSemantic r14 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r14 629 654 g0 g0 g0loss 13952556948520486944 357911308211982624 18962824142841563808 538450902149466528 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts14.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1040,342⟩ (finish auxSeed2)) 629 654 48378 1887 380628) 22 225903475266317899 := ⟨r14,194,411,t14,by decide +kernel⟩
def r15 : Suite := ⟨⟨4000,1316,138380,5320,26,944,446,750,1000,658,1316,4⟩,925,944,754,7,6,0,1766,229032,3027461,118087,2777629,108342,4225,⟨2868,6,667,86,34,64,12,124,27,3003700780064,589,183⟩,⟨73521,6,667,159,769,312,32,855,108,54,1806,424⟩,5449,1694,2668,232⟩
theorem ts15 : SoundFracSemi r15 654 48378 1887 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t15 : PreparedSemantic r15 629 654 48378 1887 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r15 629 654 g0 g0 g0loss 13952556948520486944 357911308211982624 18962824142841563808 538450902149466528 g0ok g0ok g0lossok fp e8 e9 e10 e11 (by decide +kernel) P hm
  exact ts15.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1040,342⟩ (finish auxSeed2)) 629 654 48378 1887 380628) 18 179475334276539019 := ⟨r15,194,498,t15,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨1040,342⟩ (finish auxSeed2)) 654 258625393799161753 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1040,342⟩ (finish auxSeed2)) 629 654 48378 1887 380628) := schedule (strip auxSeed2 ⟨1040,342⟩ (finish auxSeed2)) 654 258625393799161753 65387600865410842 [⟨23,4168982,246786888562081122⟩,⟨22,21081349,225903475266317899⟩,⟨18,100000000,179475334276539019⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1040,342⟩ (finish auxSeed2)) 629 654 48378 1887 380628) (by decide +kernel) ⟨leaf2_2_0,leaf2_2_1,leaf2_2_2,trivial⟩
theorem f2 : windowSemantic d0 629 654 48378 1887 380628 258625393799161753 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨520,170⟩ sched2_0 (WindowCoverSemantic.more ⟨520,170⟩ ⟨1040,342⟩ sched2_1 (WindowCoverSemantic.last ⟨1040,342⟩ sched2_2))⟩
def stops : List Stop := [⟨568980,74601797272027929,191137306136147782⟩,⟨413982,34907500100942173,230831603307233538⟩,⟨380628,7113709609013958,258625393799161753⟩]
theorem gate : doorsSemantic d0 629 654 48378 1887 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨451952776069861802401,343471595390231401,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 629 654 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 654 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24810],[42334,39219],[54603,52801,44198]],[(0,380628),(380628,33354),(413982,14395),(428377,33354),(461731,14395),(476126,33354),(509480,14395),(523875,33354),(557229,11751),(568980,2644),(571624,33354),(604978,11751),(616729,2644),(619373,33354),(652727,11751),(664478,2644),(667122,33354),(700476,11751),(712227,2644),(714871,33354),(748225,11751),(759976,2644),(762620,33354),(795974,11751),(807725,2644),(810369,33354),(843723,11751),(855474,2644),(858118,33354),(891472,11751),(903223,2644),(905867,33354),(939221,11751),(950972,2644),(953616,33354),(986970,11751),(998721,2644),(1001365,33354),(1034719,11751),(1046470,2644),(1049114,33354),(1082468,11751),(1094219,2644),(1096863,33354),(1130217,11751),(1141968,2644),(1144612,33354),(1177966,11751),(1189717,2644),(1192361,33354),(1225715,11751),(1237466,2644),(1240110,33354),(1273464,11751),(1285215,2644),(1287859,33354),(1321213,11751),(1332964,2644),(1335608,33354),(1368962,11751),(1380713,2644),(1383357,33354),(1416711,11751),(1428462,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 629 654 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 629 654 48378 1887 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan629to654

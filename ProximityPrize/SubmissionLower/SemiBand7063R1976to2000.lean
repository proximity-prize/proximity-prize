import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1976to2000
theorem fp : FracPrice 1976 49725 5928 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,780000,591925,591925⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 780000 99562955843987635536 := approveClipFast 4000 1240 620 780000 100 760 3289 99562955843987635536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5520,3708335,3746122⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1976 2000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 759 780000 100050793536248010000 := approveClipFast 4000 1312 759 780000 0 940 3145 100050793536248010000 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 759 5520 516448885244363280 := approveClipFast 4000 1312 759 5520 0 940 3145 516448885244363280 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5520 524255638687238736 := approveClipFast 4000 1240 620 5520 100 760 3289 524255638687238736 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,780000,5520,9,747,368,639,759,620,1240,6⟩,740,747,642,12,11,0,10000,174062,3318032,395561,3318032,414853,49457,⟨2603,6,667,55,50,77,10,116,28,3005500510014,419,129⟩,⟨21828,6,667,88,386,227,18,337,74,37,862,248⟩,4000,1312,1482,163⟩
theorem ts2 : SoundFracSemi r2 2000 49725 5928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1976 2000 49725 5928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1976 2000 g0 g1 g0loss 100050793536248010000 516448885244363280 99562955843987635536 524255638687238736 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1976 2000 49725 5928 648000) 29 126176092743661432 := ⟨r2,108,379,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2000 143882179532071400 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1976 2000 49725 5928 648000) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2000 143882179532071400 5659705966795707 [⟨29,100000000,126176092743661432⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1976 2000 49725 5928 648000) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 648000) 29 126176092743661432 := ⟨r2,108,379,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2000 143882179532071400 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 648000) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2000 143882179532071400 11324492457624498 [⟨29,100000000,126176092743661432⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 648000) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1976 2000 49725 5928 648000) 29 126176092743661432 := ⟨r2,108,379,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2000 143882179532071400 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1976 2000 49725 5928 648000) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2000 143882179532071400 16989278948453288 [⟨29,100000000,126176092743661432⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1976 2000 49725 5928 648000) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1976 2000 49725 5928 648000 143882179532071400 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4892,3519957,3555456⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1976 2000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 747 780000 100861458351564415464 := approveClipFast 4000 1312 747 780000 30 940 3157 100861458351564415464 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 747 4892 440308772264161512 := approveClipFast 4000 1312 747 4892 30 940 3157 440308772264161512 (by decide +kernel)
theorem e11 : Band.Earn 4000 1240 620 4892 443948460026810256 := approveClipFast 4000 1240 620 4892 100 760 3289 443948460026810256 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,780000,4892,9,731,358,638,747,620,1240,6⟩,724,731,641,10,9,0,10312,179541,2720083,324276,2720083,344103,41022,⟨3175,6,667,65,51,81,11,134,29,3005900580015,479,149⟩,⟨26627,6,667,100,391,230,20,366,84,41,963,282⟩,4630,1442,1541,169⟩
theorem ts3 : SoundFracSemi r3 2000 49725 5928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1976 2000 49725 5928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1976 2000 g0 g1 g0loss 100861458351564415464 440308772264161512 99562955843987635536 443948460026810256 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1976 2000 49725 5928 558000) 26 148184472911486145 := ⟨r3,93,373,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2000 172322363907453374 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1976 2000 49725 5928 558000) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2000 172322363907453374 7763657018924152 [⟨26,100000000,148184472911486145⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1976 2000 49725 5928 558000) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 558000) 26 148184472911486145 := ⟨r3,93,373,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2000 172322363907453374 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 558000) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2000 172322363907453374 15534283206617966 [⟨26,100000000,148184472911486145⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 558000) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1976 2000 49725 5928 558000) 26 148184472911486145 := ⟨r3,93,373,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2000 172322363907453374 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1976 2000 49725 5928 558000) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2000 172322363907453374 23304909394311781 [⟨26,100000000,148184472911486145⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1976 2000 49725 5928 558000) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1976 2000 49725 5928 558000 172322363907453374 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4423,3344389,3377756⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1976 2000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 729 780000 102149798246255244312 := approveClipFast 4000 1312 729 780000 30 940 3175 102149798246255244312 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 729 4423 385962251202072504 := approveClipFast 4000 1312 729 4423 30 940 3175 385962251202072504 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4423 383973831377541216 := approveClipFast 4000 1240 620 4423 100 760 3289 383973831377541216 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,780000,4423,9,716,352,637,729,620,1240,6⟩,710,716,640,9,8,0,10478,182449,2215256,264093,2051088,244521,29150,⟨3898,6,667,71,58,100,11,149,31,4006500640015,533,163⟩,⟨32695,6,667,111,432,258,21,424,87,44,1087,307⟩,4873,1492,1624,192⟩
theorem ts5 : SoundFracSemi r5 2000 49725 5928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1976 2000 49725 5928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1976 2000 g0 g1 g0loss 102149798246255244312 385962251202072504 99562955843987635536 383973831377541216 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1976 2000 49725 5928 474000) 23 182989055330027161 := ⟨r5,79,364,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2000 217161429288338969 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1976 2000 49725 5928 474000) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2000 217161429288338969 11054113216397864 [⟨23,100000000,182989055330027161⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1976 2000 49725 5928 474000) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 474000) 23 182989055330027161 := ⟨r5,79,364,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2000 217161429288338969 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 474000) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2000 217161429288338969 22118149331297846 [⟨23,100000000,182989055330027161⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 474000) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1976 2000 49725 5928 474000) 23 182989055330027161 := ⟨r5,79,364,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2000 217161429288338969 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1976 2000 49725 5928 474000) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2000 217161429288338969 33182185446197829 [⟨23,100000000,182989055330027161⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1976 2000 49725 5928 474000) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1976 2000 49725 5928 474000 217161429288338969 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4193,3243940,3276087⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1976 2000 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 719 780000 102844744655260529664 := approveClipFast 4000 1312 719 780000 30 940 3185 102844744655260529664 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 719 4193 359054172746596656 := approveClipFast 4000 1312 719 4193 30 940 3185 359054172746596656 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4193 354561966581524416 := approveClipFast 4000 1240 620 4193 100 760 3289 354561966581524416 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,780000,4193,9,708,349,637,719,620,1240,6⟩,702,708,640,8,7,0,10587,184363,1925117,229504,1798020,214352,25554,⟨4486,6,667,79,60,97,12,157,33,4006500730016,592,179⟩,⟨37622,6,667,121,444,272,22,456,93,46,1179,333⟩,5594,1692,1696,200⟩
theorem ts6 : SoundFracSemi r6 2000 49725 5928 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1976 2000 49725 5928 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1976 2000 g0 g1 g0loss 102844744655260529664 359054172746596656 99562955843987635536 354561966581524416 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1976 2000 49725 5928 426000) 22 218783858299233244 := ⟨r6,71,359,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2000 257540391500720519 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1976 2000 49725 5928 426000) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2000 257540391500720519 12559551335866201 [⟨22,100000000,218783858299233244⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1976 2000 49725 5928 426000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 426000) 22 218783858299233244 := ⟨r6,71,359,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2000 257540391500720519 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 426000) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2000 257540391500720519 25130376950428325 [⟨22,100000000,218783858299233244⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1976 2000 49725 5928 426000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1976 2000 49725 5928 426000) 22 218783858299233244 := ⟨r6,71,359,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2000 257540391500720519 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1976 2000 49725 5928 426000) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2000 257540391500720519 37701202564990448 [⟨22,100000000,218783858299233244⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1976 2000 49725 5928 426000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1976 2000 49725 5928 426000 257540391500720519 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨648000,121882686558312311,143882179532071400⟩,⟨558000,93442502182930337,172322363907453374⟩,⟨474000,48603436802044742,217161429288338969⟩,⟨426000,8224474589663192,257540391500720519⟩]
theorem gate : doorsSemantic d0 1976 2000 49725 5928 stops := ⟨f2,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨458710531555111993345,349669479665037313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1976 2000 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2000 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[25921],[47067,44231],[58586,56806,45812],[64035,62555,54007,39326]],[(0,426000),(426000,48000),(474000,47749),(521749,47749),(569498,47749),(617247,47749),(664996,47749),(712745,47749),(760494,47749),(808243,47749),(855992,47749),(903741,47749),(951490,190745),(1142235,2130928433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1976 2000 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1976 2000 49725 5928 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1976to2000

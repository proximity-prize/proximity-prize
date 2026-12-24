import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2076to2100
theorem fp : FracPrice 2076 49825 6228 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,780000,591662,591662⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 780000 99562955843987635536 := approveClipFast 4000 1240 620 780000 100 760 3289 99562955843987635536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5820,3945253,3983959⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2076 2100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 771 780000 99206145401743233288 := approveClipFast 4000 1312 771 780000 0 940 3133 99206145401743233288 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 771 5820 549284611761379368 := approveClipFast 4000 1312 771 5820 0 940 3133 549284611761379368 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 5820 562618940595086736 := approveClipFast 4000 1240 620 5820 100 760 3289 562618940595086736 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,780000,5820,9,748,363,638,771,620,1240,6⟩,741,748,641,13,12,0,11135,176346,3605836,450720,3605836,494887,61859,⟨2395,6,667,52,49,76,10,114,28,14,423,130⟩,⟨19157,6,667,82,369,237,17,323,73,36,812,235⟩,4000,1312,1426,149⟩
theorem ts2 : SoundFracSemi r2 2100 49825 6228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2076 2100 49825 6228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2076 2100 g0 g1 g0loss 99206145401743233288 549284611761379368 99562955843987635536 562618940595086736 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2076 2100 49825 6228 693000) 31 122351693577043845 := ⟨r2,110,385,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2100 137027137481833300 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2076 2100 49825 6228 693000) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2100 137027137481833300 4670465233868034 [⟨31,100000000,122351693577043845⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2076 2100 49825 6228 693000) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 693000) 31 122351693577043845 := ⟨r2,110,385,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 137027137481833300 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 693000) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 137027137481833300 9345122984274128 [⟨31,100000000,122351693577043845⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 693000) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2076 2100 49825 6228 693000) 31 122351693577043845 := ⟨r2,110,385,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2100 137027137481833300 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2076 2100 49825 6228 693000) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2100 137027137481833300 14019780734680222 [⟨31,100000000,122351693577043845⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2076 2100 49825 6228 693000) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2076 2100 49825 6228 693000 137027137481833300 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,5167,3760455,3797025⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2076 2100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 751 780000 100602166577577565752 := approveClipFast 4000 1312 751 780000 0 940 3153 100602166577577565752 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 751 5167 474362107097071320 := approveClipFast 4000 1312 751 5167 0 940 3153 474362107097071320 (by decide +kernel)
theorem e12 : Band.Earn 4000 1240 620 5167 479114820109004256 := approveClipFast 4000 1240 620 5167 100 760 3289 479114820109004256 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,780000,5167,9,734,359,638,751,620,1240,6⟩,727,734,641,11,10,0,11296,178902,2975987,371991,2975987,412809,51600,⟨2902,6,667,60,51,89,10,130,28,3005800540014,451,139⟩,⟨23211,6,667,92,381,231,19,347,81,40,896,263⟩,4306,1328,1479,154⟩
theorem ts3 : SoundFracSemi r3 2100 49825 6228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2076 2100 49825 6228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2076 2100 g0 g1 g0loss 100602166577577565752 474362107097071320 99562955843987635536 479114820109004256 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2076 2100 49825 6228 604800) 28 134895506752026155 := ⟨r3,96,375,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2100 154484379511573903 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2076 2100 49825 6228 604800) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2100 154484379511573903 6275034022854062 [⟨28,100000000,134895506752026155⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2076 2100 49825 6228 604800) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 604800) 28 134895506752026155 := ⟨r3,96,375,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 154484379511573903 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 604800) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 154484379511573903 12555700928643840 [⟨28,100000000,134895506752026155⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 604800) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2076 2100 49825 6228 604800) 28 134895506752026155 := ⟨r3,96,375,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2100 154484379511573903 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2076 2100 49825 6228 604800) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2100 154484379511573903 18836367834433618 [⟨28,100000000,134895506752026155⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2076 2100 49825 6228 604800) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2076 2100 49825 6228 604800 154484379511573903 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4646,3575764,3610199⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2076 2100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 723 780000 102458517752159464824 := approveClipFast 4000 1312 723 780000 0 940 3181 102458517752159464824 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 723 4646 416887408939269384 := approveClipFast 4000 1312 723 4646 0 940 3181 416887408939269384 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4646 412490552462374896 := approveClipFast 4000 1240 620 4646 100 760 3289 412490552462374896 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,780000,4646,9,719,358,637,723,620,1240,6⟩,713,719,640,9,9,0,11278,178622,2404310,300532,2327599,290944,36367,⟨3592,6,667,71,53,91,11,139,30,3005900650015,526,161⟩,⟨28730,6,667,102,429,228,21,376,88,43,985,290⟩,5015,1536,1560,175⟩
theorem ts4 : SoundFracSemi r4 2100 49825 6228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2076 2100 49825 6228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2076 2100 g0 g1 g0loss 102458517752159464824 416887408939269384 99562955843987635536 412490552462374896 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2076 2100 49825 6228 516600) 26 173221685466345856 := ⟨r4,82,361,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2100 197395254912536360 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2076 2100 49825 6228 516600) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2100 197395254912536360 7775329207101952 [⟨26,100000000,173221685466345856⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2076 2100 49825 6228 516600) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 516600) 26 173221685466345856 := ⟨r4,82,361,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 197395254912536360 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 516600) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 197395254912536360 15557638060696774 [⟨26,100000000,173221685466345856⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 516600) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2076 2100 49825 6228 516600) 26 173221685466345856 := ⟨r4,82,361,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2100 197395254912536360 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2076 2100 49825 6228 516600) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2100 197395254912536360 23339946914291597 [⟨26,100000000,173221685466345856⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2076 2100 49825 6228 516600) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2076 2100 49825 6228 516600 197395254912536360 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4454,3496809,3530330⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2076 2100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 705 780000 103591981219737963816 := approveClipFast 4000 1312 705 780000 0 940 3199 103591981219737963816 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 705 4454 397394010939621672 := approveClipFast 4000 1312 705 4454 0 940 3199 397394010939621672 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4454 387938039241352176 := approveClipFast 4000 1240 620 4454 100 760 3289 387938039241352176 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,780000,4454,9,712,360,636,705,620,1240,6⟩,706,712,639,9,8,0,11141,176431,2137164,267140,2083025,260373,32545,⟨4041,6,667,72,59,88,12,140,34,4006700650017,527,167⟩,⟨32322,6,667,110,433,277,20,416,88,44,1073,306⟩,5079,1610,1620,182⟩
theorem ts5 : SoundFracSemi r5 2100 49825 6228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2076 2100 49825 6228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2076 2100 g0 g1 g0loss 103591981219737963816 397394010939621672 99562955843987635536 387938039241352176 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2076 2100 49825 6228 478800) 26 190197789138651100 := ⟨r5,76,352,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2100 214371358584841604 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2076 2100 49825 6228 478800) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2100 214371358584841604 7775329207101952 [⟨26,100000000,190197789138651100⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2076 2100 49825 6228 478800) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 478800) 26 190197789138651100 := ⟨r5,76,352,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 214371358584841604 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 478800) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 214371358584841604 15557638060696774 [⟨26,100000000,190197789138651100⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 478800) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2076 2100 49825 6228 478800) 26 190197789138651100 := ⟨r5,76,352,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2100 214371358584841604 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2076 2100 49825 6228 478800) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2100 214371358584841604 23339946914291597 [⟨26,100000000,190197789138651100⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2076 2100 49825 6228 478800) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2076 2100 49825 6228 478800 214371358584841604 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4221,3391347,3423650⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2076 2100 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 705 780000 103792836200843380032 := approveClipFast 4000 1312 705 780000 30 940 3199 103792836200843380032 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 705 4221 367265606483529936 := approveClipFast 4000 1312 705 4221 30 940 3199 367265606483529936 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4221 358142541426256896 := approveClipFast 4000 1240 620 4221 100 760 3289 358142541426256896 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,780000,4221,9,704,352,636,705,620,1240,6⟩,698,704,639,8,7,0,11460,181526,1871468,233928,1842819,230347,28792,⟨4614,6,667,79,61,100,12,161,33,4006800720017,590,181⟩,⟨36910,6,667,120,438,290,21,459,91,45,1176,329⟩,5884,1806,1686,189⟩
theorem ts6 : SoundFracSemi r6 2100 49825 6228 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2076 2100 49825 6228 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2076 2100 g0 g1 g0loss 103792836200843380032 367265606483529936 99562955843987635536 358142541426256896 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2076 2100 49825 6228 428400) 24 225070779407422352 := ⟨r6,68,352,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2100 255405197537436438 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2076 2100 49825 6228 428400) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2100 255405197537436438 9794675506136814 [⟨24,100000000,225070779407422352⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2076 2100 49825 6228 428400) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 428400) 24 225070779407422352 := ⟨r6,68,352,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 255405197537436438 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 428400) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2100 255405197537436438 19598143356716455 [⟨24,100000000,225070779407422352⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2076 2100 49825 6228 428400) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2076 2100 49825 6228 428400) 24 225070779407422352 := ⟨r6,68,352,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2100 255405197537436438 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2076 2100 49825 6228 428400) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2100 255405197537436438 29401611207296096 [⟨24,100000000,225070779407422352⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2076 2100 49825 6228 428400) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2076 2100 49825 6228 428400 255405197537436438 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨693000,128737728608550411,137027137481833300⟩,⟨604800,111280486578809808,154484379511573903⟩,⟨516600,68369611177847351,197395254912536360⟩,⟨478800,51393507505542107,214371358584841604⟩,⟨428400,10359668552947273,255405197537436438⟩]
theorem gate : doorsSemantic d0 2076 2100 49825 6228 stops := ⟨f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨459400175060794834945,350195122580954113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2076 2100 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2100 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[28000],[47931,44448],[52740,49916,33055],[62083,60085,50451,45119],[65186,63381,54964,50587,33367]],[(0,428400),(428400,47749),(476149,2651),(478800,45098),(523898,47749),(571647,47749),(619396,50400),(669796,47749),(717545,47749),(765294,47749),(813043,47749),(860792,92847),(953639,190996),(1144635,2130930582)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2076 2100 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2076 2100 49825 6228 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2076to2100

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1676to1700
theorem fp : FracPrice 1676 49425 5028 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,620000,591560,591560⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 620000 79102528159802035536 := approveClipFast 4000 1240 620 620000 100 760 3289 79102528159802035536 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,6169,3366940,3406602⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1676 1700 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 805 620000 76823216810798305896 := approveClipFast 4000 1312 805 620000 0 940 3099 76823216810798305896 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 805 6169 575736624100520712 := approveClipFast 4000 1312 805 6169 0 940 3099 575736624100520712 (by decide +kernel)
theorem e6 : Band.Earn 4000 1240 620 6169 607248248481216576 := approveClipFast 4000 1240 620 6169 100 760 3289 607248248481216576 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,620000,6169,10,777,375,642,805,620,1240,6⟩,769,777,646,13,12,0,9060,172306,3918606,398639,3918606,399943,40686,⟨2204,6,667,51,46,72,10,110,28,14,413,128⟩,⟨21660,6,667,86,417,230,19,344,81,40,857,251⟩,4000,1312,1561,169⟩
theorem ts1 : SoundFracSemi r1 1700 49425 5028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1676 1700 49425 5028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1676 1700 g0 g1 g0loss 76823216810798305896 575736624100520712 79102528159802035536 607248248481216576 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1676 1700 49425 5028 688500) 27 119680443836564616 := ⟨r1,135,402,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1700 141271134646371372 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1676 1700 49425 5028 688500) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1700 141271134646371372 6929840814298021 [⟨27,100000000,119680443836564616⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1676 1700 49425 5028 688500) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 688500) 27 119680443836564616 := ⟨r1,135,402,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1700 141271134646371372 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 688500) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1700 141271134646371372 13865902309141823 [⟨27,100000000,119680443836564616⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 688500) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1676 1700 49425 5028 688500) 27 119680443836564616 := ⟨r1,135,402,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1700 141271134646371372 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1676 1700 49425 5028 688500) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1700 141271134646371372 20801963803985625 [⟨27,100000000,119680443836564616⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1676 1700 49425 5028 688500) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1676 1700 49425 5028 688500 141271134646371372 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4941,3090143,3125842⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1676 1700 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 771 620000 78816704023256193288 := approveClipFast 4000 1312 771 620000 0 940 3133 78816704023256193288 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 771 4941 437270118188316192 := approveClipFast 4000 1312 771 4941 0 940 3133 437270118188316192 (by decide +kernel)
theorem e12 : Band.Earn 4000 1240 620 4941 450214466005092096 := approveClipFast 4000 1240 620 4941 100 760 3289 450214466005092096 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,620000,4941,10,750,365,641,771,620,1240,6⟩,742,750,645,10,9,0,9347,177816,2878561,292835,2878561,298584,30375,⟨3000,6,667,65,48,76,11,128,29,3005400590015,479,147⟩,⟨29486,6,667,103,440,254,20,396,85,42,1011,289⟩,4620,1418,1630,176⟩
theorem ts3 : SoundFracSemi r3 1700 49425 5028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1676 1700 49425 5028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1676 1700 g0 g1 g0loss 78816704023256193288 437270118188316192 79102528159802035536 450214466005092096 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1676 1700 49425 5028 555900) 23 140374852801461070 := ⟨r3,109,385,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1700 174395359515288903 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1676 1700 49425 5028 555900) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1700 174395359515288903 11004330552334357 [⟨23,100000000,140374852801461070⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1676 1700 49425 5028 555900) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 555900) 23 140374852801461070 := ⟨r3,109,385,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1700 174395359515288903 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 555900) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1700 174395359515288903 22018539314979839 [⟨23,100000000,140374852801461070⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 555900) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1676 1700 49425 5028 555900) 23 140374852801461070 := ⟨r3,109,385,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1700 174395359515288903 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1676 1700 49425 5028 555900) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1700 174395359515288903 33032748077625321 [⟨23,100000000,140374852801461070⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1676 1700 49425 5028 555900) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1676 1700 49425 5028 555900 174395359515288903 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4402,2919893,2953154⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1676 1700 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 741 620000 80463460971564143784 := approveClipFast 4000 1312 741 620000 0 940 3163 80463460971564143784 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 741 4402 378872254668120552 := approveClipFast 4000 1312 741 4402 0 940 3163 378872254668120552 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4402 381288400243991856 := approveClipFast 4000 1240 620 4402 100 760 3289 381288400243991856 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,620000,4402,10,733,363,640,741,620,1240,6⟩,725,733,644,9,8,0,9366,178180,2273514,231284,2273514,239383,24352,⟨3798,6,667,71,56,101,11,151,31,4006400640015,532,163⟩,⟨37332,6,667,116,495,316,21,494,91,45,1187,321⟩,5247,1608,1731,187⟩
theorem ts5 : SoundFracSemi r5 1700 49425 5028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1676 1700 49425 5028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1676 1700 g0 g1 g0loss 80463460971564143784 378872254668120552 79102528159802035536 381288400243991856 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1676 1700 49425 5028 474300) 21 173990642993983312 := ⟨r5,93,370,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1700 218001963556698874 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1676 1700 49425 5028 474300) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1700 218001963556698874 14286613970273304 [⟨21,100000000,173990642993983312⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1676 1700 49425 5028 474300) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 474300) 21 173990642993983312 := ⟨r5,93,370,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1700 218001963556698874 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 474300) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1700 218001963556698874 28586052544166162 [⟨21,100000000,173990642993983312⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 474300) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1676 1700 49425 5028 474300) 21 173990642993983312 := ⟨r5,93,370,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1700 218001963556698874 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1676 1700 49425 5028 474300) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1700 218001963556698874 42885491118059019 [⟨21,100000000,173990642993983312⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1676 1700 49425 5028 474300) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1676 1700 49425 5028 474300 218001963556698874 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4121,2813479,2845216⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1676 1700 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 719 620000 81604862580409901208 := approveClipFast 4000 1312 719 620000 0 940 3185 81604862580409901208 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 719 4121 348985912986307512 := approveClipFast 4000 1312 719 4121 0 940 3185 348985912986307512 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4121 345354774123640896 := approveClipFast 4000 1240 620 4121 100 760 3289 345354774123640896 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,620000,4121,10,722,363,639,719,620,1240,6⟩,715,722,643,8,7,0,9318,177262,1949785,198351,1784430,181529,18467,⟨4429,6,667,79,59,96,12,159,32,4006500720016,588,179⟩,⟨43531,6,667,127,512,313,22,511,95,47,1270,347⟩,5433,1654,1809,208⟩
theorem ts6 : SoundFracSemi r6 1700 49425 5028 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1676 1700 49425 5028 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1676 1700 g0 g1 g0loss 81604862580409901208 348985912986307512 79102528159802035536 345354774123640896 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1676 1700 49425 5028 423300) 20 212321516153103147 := ⟨r6,83,359,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1700 262838587800831348 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1676 1700 49425 5028 423300) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1700 262838587800831348 16426289337595308 [⟨20,100000000,212321516153103147⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1676 1700 49425 5028 423300) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 423300) 20 212321516153103147 := ⟨r6,83,359,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1700 262838587800831348 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 423300) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1700 262838587800831348 32867323992039876 [⟨20,100000000,212321516153103147⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1676 1700 49425 5028 423300) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1676 1700 49425 5028 423300) 20 212321516153103147 := ⟨r6,83,359,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1700 262838587800831348 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1676 1700 49425 5028 423300) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1700 262838587800831348 49308358646484444 [⟨20,100000000,212321516153103147⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1676 1700 49425 5028 423300) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1676 1700 49425 5028 423300 262838587800831348 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨688500,124493731444012339,141271134646371372⟩,⟨555900,91369506575094808,174395359515288903⟩,⟨474300,47762902533684837,218001963556698874⟩,⟨423300,2926278289552363,262838587800831348⟩]
theorem gate : doorsSemantic d0 1676 1700 49425 5028 stops := ⟨f1,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨456644709372204908545,348094920074406913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1676 1700 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1700 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[18323],[46863,45880],[58236,57604,45455],[64588,64076,54929,41452]],[(0,423300),(423300,47749),(471049,3251),(474300,44498),(518798,3251),(522049,44498),(566547,3251),(569798,44498),(614296,51000),(665296,23204),(688500,24545),(713045,23204),(736249,24545),(760794,47749),(808543,95498),(904041,235494),(1139535,2130934531)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1676 1700 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1676 1700 49425 5028 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1676to1700

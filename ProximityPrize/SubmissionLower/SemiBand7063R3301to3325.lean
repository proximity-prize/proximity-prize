import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3301to3325
theorem fp : FracPrice 3301 51050 9903 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1318,2940,⟨1455775200,6750832169400,2494548786840,72447234824449056⟩,14742146325672⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71580693871866792
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1120000,593107,593107⟩
def g1 : Grid := ⟨4000,1172,2915,⟨1176703135,5376572668578,1798827382386,59645843971559328⟩,11931321281592⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5600,5838108,5876198⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3301 3325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1318 721 1120000 148734399633809409216 := approveClipFast 4000 1318 721 1120000 30 940 3183 148734399633809409216 (by decide +kernel)
theorem e1 : Band.Earn 4000 1318 721 5600 548503903029537216 := approveClipFast 4000 1318 721 5600 30 940 3183 548503903029537216 (by decide +kernel)
theorem e2 : Band.Earn 4000 1172 586 1120000 132290621717038152696 := approveClipFast 4000 1172 586 1120000 100 760 3328 132290621717038152696 (by decide +kernel)
theorem e3 : Band.Earn 4000 1172 586 5600 495308012436629496 := approveClipFast 4000 1172 586 5600 100 760 3328 495308012436629496 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1318,1120000,5600,6,710,350,628,721,586,1172,6⟩,702,704,630,14,13,1,19913,175473,3547718,688208,6432777,1247870,242069,⟨2454,6,667,49,54,63,11,110,29,3006200440015,371,119⟩,⟨12650,6,667,70,256,149,17,236,70,35,653,208⟩,6247,2004,1133,88⟩
theorem ts0 : SoundFracSemi r0 3325 51050 9903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3301 3325 51050 9903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3301 3325 g0 g1 g0loss 148734399633809409216 548503903029537216 132290621717038152696 495308012436629496 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1772,728⟩) 3301 3325 51050 9903 817950) 44 93338976820945407 := ⟨r0,82,360,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1772,728⟩) 3325 99947155326837859 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1772,728⟩) 3301 3325 51050 9903 817950) := schedule (strip auxSeed0 empty ⟨1772,728⟩) 3325 99947155326837859 1724640555114959 [⟨44,100000000,93338976820945407⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1772,728⟩) 3301 3325 51050 9903 817950) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 817950) 44 93338976820945407 := ⟨r0,82,360,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 99947155326837859 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 817950) := schedule (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 99947155326837859 3450830651912438 [⟨44,100000000,93338976820945407⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 817950) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3301 3325 51050 9903 817950) 44 93338976820945407 := ⟨r0,82,360,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3325 99947155326837859 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3301 3325 51050 9903 817950) := schedule (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3325 99947155326837859 5177020748709916 [⟨44,100000000,93338976820945407⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3301 3325 51050 9903 817950) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3301 3325 51050 9903 817950 99947155326837859 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched0_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched0_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched0_2))⟩
def g2 : Grid := ⟨4000,1192,2919,⟨1213572645,5556408706608,1886025270876,61349748929736384⟩,12306904394172⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5139,5621518,5658033⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3301 3325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1318 707 1120000 150153194564225201880 := approveClipFast 4000 1318 707 1120000 75 940 3197 150153194564225201880 (by decide +kernel)
theorem e5 : Band.Earn 4000 1318 707 5139 493088401167587712 := approveClipFast 4000 1318 707 5139 75 940 3197 493088401167587712 (by decide +kernel)
theorem e6 : Band.Earn 4000 1192 596 1120000 135464511104318291760 := approveClipFast 4000 1192 596 1120000 100 760 3317 135464511104318291760 (by decide +kernel)
theorem e7 : Band.Earn 4000 1192 596 5139 451083907486312272 := approveClipFast 4000 1192 596 5139 100 760 3317 451083907486312272 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1318,1120000,5139,6,699,346,628,707,596,1192,6⟩,691,693,630,12,11,1,20197,177989,2917247,565905,5377083,1043080,202343,⟨2985,6,667,56,57,76,11,128,29,4006400510015,431,133⟩,⟨15384,6,667,78,276,162,18,257,73,37,722,227⟩,7547,2330,1197,92⟩
theorem ts1 : SoundFracSemi r1 3325 51050 9903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3301 3325 51050 9903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3301 3325 g0 g2 g0loss 150153194564225201880 493088401167587712 135464511104318291760 451083907486312272 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1772,728⟩) 3301 3325 51050 9903 708225) 41 116962690859360190 := ⟨r1,71,353,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1772,728⟩) 3325 123986482526791660 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1772,728⟩) 3301 3325 51050 9903 708225) := schedule (strip auxSeed1 empty ⟨1772,728⟩) 3325 123986482526791660 2121232461192780 [⟨41,100000000,116962690859360190⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1772,728⟩) 3301 3325 51050 9903 708225) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 708225) 41 116962690859360190 := ⟨r1,71,353,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 123986482526791660 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 708225) := schedule (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 123986482526791660 4244370790890844 [⟨41,100000000,116962690859360190⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 708225) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3301 3325 51050 9903 708225) 41 116962690859360190 := ⟨r1,71,353,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3325 123986482526791660 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3301 3325 51050 9903 708225) := schedule (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3325 123986482526791660 6367509120588909 [⟨41,100000000,116962690859360190⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3301 3325 51050 9903 708225) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3301 3325 51050 9903 708225 123986482526791660 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched1_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched1_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4856,5468190,5503590⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3301 3325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 4000 1318 683 1120000 152669351411436814128 := approveClipFast 4000 1318 683 1120000 75 940 3221 152669351411436814128 (by decide +kernel)
theorem e9 : Band.Earn 4000 1318 683 4856 464815251101059056 := approveClipFast 4000 1318 683 4856 75 940 3221 464815251101059056 (by decide +kernel)
theorem e10 : Band.Earn 4000 1172 586 4856 407318319870025464 := approveClipFast 4000 1172 586 4856 100 760 3328 407318319870025464 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1318,1120000,4856,6,691,350,627,683,586,1172,6⟩,687,691,629,12,11,0,19810,174566,2698380,523448,2698380,551126,106910,⟨3227,6,667,56,62,83,11,125,31,4007000510015,428,137⟩,⟨16632,6,667,80,297,193,17,291,69,35,768,227⟩,4073,1318,1210,125⟩
theorem ts2 : SoundFracSemi r2 3325 51050 9903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3301 3325 51050 9903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3301 3325 g0 g1 g0loss 152669351411436814128 464815251101059056 132290621717038152696 407318319870025464 g0ok g1ok g0lossok fp e8 e9 e2 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1772,728⟩) 3301 3325 51050 9903 638400) 40 137665295657648175 := ⟨r2,64,341,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1772,728⟩) 3325 144988650222714733 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1772,728⟩) 3301 3325 51050 9903 638400) := schedule (strip auxSeed2 empty ⟨1772,728⟩) 3325 144988650222714733 2280261031976475 [⟨40,100000000,137665295657648175⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1772,728⟩) 3301 3325 51050 9903 638400) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 638400) 40 137665295657648175 := ⟨r2,64,341,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 144988650222714733 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 638400) := schedule (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 144988650222714733 4562570815216275 [⟨40,100000000,137665295657648175⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 638400) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3301 3325 51050 9903 638400) 40 137665295657648175 := ⟨r2,64,341,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3325 144988650222714733 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3301 3325 51050 9903 638400) := schedule (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3325 144988650222714733 6844880598456074 [⟨40,100000000,137665295657648175⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3301 3325 51050 9903 638400) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3301 3325 51050 9903 638400 144988650222714733 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched2_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched2_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4683,5365335,5399987⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3301 3325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 4000 1318 677 1120000 153278795088396272736 := approveClipFast 4000 1318 677 1120000 75 940 3227 153278795088396272736 (by decide +kernel)
theorem e12 : Band.Earn 4000 1318 677 4683 443471637983814720 := approveClipFast 4000 1318 677 4683 75 940 3227 443471637983814720 (by decide +kernel)
theorem e13 : Band.Earn 4000 1172 586 4683 386858351033973720 := approveClipFast 4000 1172 586 4683 100 760 3328 386858351033973720 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1318,1120000,4683,6,686,348,627,677,586,1172,6⟩,682,686,629,11,10,0,19952,175822,2433968,472156,2433968,500012,96995,⟨3577,6,667,61,63,93,11,137,32,4007000560016,473,145⟩,⟨18438,6,667,86,298,213,17,299,76,38,812,246⟩,4572,1402,1251,129⟩
theorem ts3 : SoundFracSemi r3 3325 51050 9903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3301 3325 51050 9903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3301 3325 g0 g1 g0loss 153278795088396272736 443471637983814720 132290621717038152696 386858351033973720 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1772,728⟩) 3301 3325 51050 9903 588525) 39 156448631611459084 := ⟨r3,59,338,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1772,728⟩) 3325 164313714047776449 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1772,728⟩) 3301 3325 51050 9903 588525) := schedule (strip auxSeed3 empty ⟨1772,728⟩) 3325 164313714047776449 2455591727888291 [⟨39,100000000,156448631611459084⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1772,728⟩) 3301 3325 51050 9903 588525) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 588525) 39 156448631611459084 := ⟨r3,59,338,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 164313714047776449 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 588525) := schedule (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 164313714047776449 4913389736805014 [⟨39,100000000,156448631611459084⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 588525) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3301 3325 51050 9903 588525) 39 156448631611459084 := ⟨r3,59,338,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3325 164313714047776449 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3301 3325 51050 9903 588525) := schedule (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3325 164313714047776449 7371187745721736 [⟨39,100000000,156448631611459084⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3301 3325 51050 9903 588525) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3301 3325 51050 9903 588525 164313714047776449 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched3_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched3_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4502,5249263,5283072⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3301 3325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1318 683 1120000 152641791184623719832 := approveClipFast 4000 1318 683 1120000 100 940 3221 152641791184623719832 (by decide +kernel)
theorem e15 : Band.Earn 4000 1318 683 4502 416430750386231064 := approveClipFast 4000 1318 683 4502 100 940 3221 416430750386231064 (by decide +kernel)
theorem e16 : Band.Earn 4000 1192 596 4502 373941059073476976 := approveClipFast 4000 1192 596 4502 100 760 3317 373941059073476976 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1318,1120000,4502,6,680,339,627,683,596,1192,6⟩,676,680,629,9,9,0,20591,181473,2169082,420772,2169082,449259,87150,⟨4014,6,667,72,59,106,11,158,31,4006500660015,551,165⟩,⟨20690,6,667,92,309,244,17,333,73,36,882,255⟩,5497,1648,1300,133⟩
theorem ts4 : SoundFracSemi r4 3325 51050 9903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3301 3325 51050 9903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3301 3325 g0 g2 g0loss 152641791184623719832 416430750386231064 135464511104318291760 373941059073476976 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1772,728⟩) 3301 3325 51050 9903 528675) 36 192170353980683784 := ⟨r4,53,341,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1772,728⟩) 3325 202030698837073149 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1772,728⟩) 3301 3325 51050 9903 528675) := schedule (strip auxSeed4 empty ⟨1772,728⟩) 3325 202030698837073149 3102636972831829 [⟨36,100000000,192170353980683784⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1772,728⟩) 3301 3325 51050 9903 528675) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 528675) 36 192170353980683784 := ⟨r4,53,341,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 202030698837073149 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 528675) := schedule (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 202030698837073149 6208061578890112 [⟨36,100000000,192170353980683784⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 528675) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3301 3325 51050 9903 528675) 36 192170353980683784 := ⟨r4,53,341,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3325 202030698837073149 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3301 3325 51050 9903 528675) := schedule (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3325 202030698837073149 9313486184948396 [⟨36,100000000,192170353980683784⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3301 3325 51050 9903 528675) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3301 3325 51050 9903 528675 202030698837073149 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched4_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched4_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4324,5125641,5158550⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3301 3325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 4000 1318 675 1120000 153503578775416061808 := approveClipFast 4000 1318 675 1120000 100 940 3229 153503578775416061808 (by decide +kernel)
theorem e18 : Band.Earn 4000 1318 675 4324 395052917878913328 := approveClipFast 4000 1318 675 4324 100 940 3229 395052917878913328 (by decide +kernel)
theorem e19 : Band.Earn 4000 1192 596 4324 352384658732056752 := approveClipFast 4000 1192 596 4324 100 760 3317 352384658732056752 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1318,1120000,4324,6,674,337,627,675,596,1192,7⟩,670,674,629,8,7,0,20733,182729,1864644,361715,1864644,390332,75719,⟨4669,6,667,79,62,102,12,160,34,4006900720017,589,181⟩,⟨24068,6,667,107,287,228,19,342,81,41,981,293⟩,5992,1842,1374,141⟩
theorem ts5 : SoundFracSemi r5 3325 51050 9903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3301 3325 51050 9903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3301 3325 g0 g2 g0loss 153503578775416061808 395052917878913328 135464511104318291760 352384658732056752 g0ok g2ok g0lossok fp e17 e18 e6 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1772,728⟩) 3301 3325 51050 9903 468825) 35 232271397012782445 := ⟨r5,47,337,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1772,728⟩) 3325 242949904112931879 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1772,728⟩) 3301 3325 51050 9903 468825) := schedule (strip auxSeed5 empty ⟨1772,728⟩) 3325 242949904112931879 3368438584208904 [⟨35,100000000,232271397012782445⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1772,728⟩) 3301 3325 51050 9903 468825) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 468825) 35 232271397012782445 := ⟨r5,47,337,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 242949904112931879 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 468825) := schedule (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 242949904112931879 6739903617016479 [⟨35,100000000,232271397012782445⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 468825) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3301 3325 51050 9903 468825) 35 232271397012782445 := ⟨r5,47,337,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3325 242949904112931879 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3301 3325 51050 9903 468825) := schedule (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3325 242949904112931879 10111368649824054 [⟨35,100000000,232271397012782445⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3301 3325 51050 9903 468825) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3301 3325 51050 9903 468825 242949904112931879 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched5_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched5_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4239,5062946,5095400⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3301 3325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 4000 1318 671 1120000 153929168853060437856 := approveClipFast 4000 1318 671 1120000 100 940 3233 153929168853060437856 (by decide +kernel)
theorem e21 : Band.Earn 4000 1318 671 4239 384796824079174056 := approveClipFast 4000 1318 671 4239 100 940 3233 384796824079174056 (by decide +kernel)
theorem e22 : Band.Earn 4000 1192 596 4239 342090872052165072 := approveClipFast 4000 1192 596 4239 100 760 3317 342090872052165072 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1318,1120000,4239,6,671,336,627,671,596,1192,7⟩,667,671,629,8,7,0,20804,183357,1716669,333010,1716669,361677,70160,⟨5072,6,667,80,67,97,13,167,35,4007500730018,602,185⟩,⟨26143,6,667,109,312,247,19,357,84,42,1008,300⟩,6161,1894,1418,145⟩
theorem ts6 : SoundFracSemi r6 3325 51050 9903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3301 3325 51050 9903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3301 3325 g0 g2 g0loss 153929168853060437856 384796824079174056 135464511104318291760 342090872052165072 g0ok g2ok g0lossok fp e20 e21 e6 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1772,728⟩) 3301 3325 51050 9903 438900) 34 252791927039001691 := ⟨r6,44,335,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1772,728⟩) 3325 264383949842542798 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1772,728⟩) 3301 3325 51050 9903 438900) := schedule (strip auxSeed6 empty ⟨1772,728⟩) 3325 264383949842542798 3665489692941123 [⟨34,100000000,252791927039001691⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1772,728⟩) 3301 3325 51050 9903 438900) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 438900) 34 252791927039001691 := ⟨r6,44,335,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 264383949842542798 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 438900) := schedule (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3325 264383949842542798 7334272726659379 [⟨34,100000000,252791927039001691⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3301 3325 51050 9903 438900) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3301 3325 51050 9903 438900) 34 252791927039001691 := ⟨r6,44,335,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3325 264383949842542798 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3301 3325 51050 9903 438900) := schedule (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3325 264383949842542798 11003055760377634 [⟨34,100000000,252791927039001691⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3301 3325 51050 9903 438900) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3301 3325 51050 9903 438900 264383949842542798 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched6_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched6_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched6_2))⟩
def stops : List Stop := [⟨817950,165779046964821852,99947155326837859⟩,⟨708225,141739719764868051,123986482526791660⟩,⟨638400,120737552068944978,144988650222714733⟩,⟨588525,101412488243883262,164313714047776449⟩,⟨528675,63695503454586562,202030698837073149⟩,⟨468825,22776298178727832,242949904112931879⟩,⟨438900,1342252449116913,264383949842542798⟩]
theorem gate : doorsSemantic d0 3301 3325 51050 9903 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨471756015672001086937,357975620402628853,1001112,[]⟩
theorem fit : fitAllPlus d0 g0loss 3301 3325 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3325 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[13921],[36161,35431],[51049,50686,44014],[59652,59386,54782,42828],[63238,63002,58965,49197,34221],[66724,66512,62925,54644,43799,35190],[70315,70124,66923,59784,51229,45453,36822]],[(0,438900),(438900,29925),(468825,17824),(486649,29925),(516574,17824),(534398,29925),(564323,17824),(582147,6378),(588525,41371),(629896,8504),(638400,39245),(677645,30580),(708225,17169),(725394,30580),(755974,17169),(773143,47749),(820892,47749),(868641,47749),(916390,190996),(1107386,2130951556)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3301 3325 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3301 3325 51050 9903 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3301to3325

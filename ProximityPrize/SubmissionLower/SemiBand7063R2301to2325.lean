import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2301to2325
theorem fp : FracPrice 2301 50050 6903 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,900000,591885,591885⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6401,4455236,4495477⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 2301 2325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 755 900000 115729725309879213072 := approveClipFast 4000 1312 755 900000 30 940 3149 115729725309879213072 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 755 6401 631401324883107696 := approveClipFast 4000 1312 755 6401 30 940 3149 631401324883107696 (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 900000 110348072346683194272 := approveClipFast 4000 1204 602 900000 100 760 3310 110348072346683194272 (by decide +kernel)
theorem e3 : Band.Earn 4000 1204 602 6401 612209227121716032 := approveClipFast 4000 1204 602 6401 100 760 3310 612209227121716032 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,900000,6401,8,750,373,637,755,602,1204,6⟩,742,742,640,14,14,1,13001,169053,3964797,546833,5014116,691557,95381,⟨2178,6,667,48,48,69,11,109,31,3005700420015,358,115⟩,⟨15790,6,667,74,342,217,17,304,76,38,745,222⟩,4173,1342,1357,135⟩
theorem ts0 : SoundFracSemi r0 2325 50050 6903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 2301 2325 50050 6903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 2301 2325 g0 g1 g0loss 115729725309879213072 631401324883107696 110348072346683194272 612209227121716032 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2301 2325 50050 6903 788175) 37 99782472518508769 := ⟨r0,113,377,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 2325 108704123645983156 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2301 2325 50050 6903 788175) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 2325 108704123645983156 2798501222224883 [⟨37,100000000,99782472518508769⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2301 2325 50050 6903 788175) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 788175) 37 99782472518508769 := ⟨r0,113,377,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 108704123645983156 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 788175) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 108704123645983156 5599514563065034 [⟨37,100000000,99782472518508769⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 788175) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2301 2325 50050 6903 788175) 37 99782472518508769 := ⟨r0,113,377,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2325 108704123645983156 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2301 2325 50050 6903 788175) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2325 108704123645983156 8400527903905185 [⟨37,100000000,99782472518508769⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2301 2325 50050 6903 788175) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 2301 2325 50050 6903 788175 108704123645983156 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed2 : Seed := ⟨g0,5627,4252532,4290658⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2301 2325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 753 900000 115900422387803841744 := approveClipFast 4000 1312 753 900000 30 940 3151 115900422387803841744 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 753 5627 532669376660017824 := approveClipFast 4000 1312 753 5627 30 940 3151 532669376660017824 (by decide +kernel)
theorem e8 : Band.Earn 4000 1204 602 5627 517160376289809792 := approveClipFast 4000 1204 602 5627 100 760 3310 517160376289809792 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,900000,5627,8,735,359,636,753,602,1204,6⟩,727,727,639,12,12,1,13612,177068,3357579,463084,4293631,592186,81675,⟨2572,6,667,55,49,69,11,109,31,3005700490015,400,129⟩,⟨18646,6,667,81,362,217,17,304,76,38,787,236⟩,4800,1548,1383,137⟩
theorem ts2 : SoundFracSemi r2 2325 50050 6903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2301 2325 50050 6903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2301 2325 g0 g1 g0loss 115900422387803841744 532669376660017824 110348072346683194272 517160376289809792 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2301 2325 50050 6903 690525) 33 113437379322898807 := ⟨r2,99,376,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2325 125769697233032125 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2301 2325 50050 6903 690525) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2325 125769697233032125 3906965170616827 [⟨33,100000000,113437379322898807⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2301 2325 50050 6903 690525) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 690525) 33 113437379322898807 := ⟨r2,99,376,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 125769697233032125 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 690525) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 125769697233032125 7817437489937526 [⟨33,100000000,113437379322898807⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 690525) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2301 2325 50050 6903 690525) 33 113437379322898807 := ⟨r2,99,376,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2325 125769697233032125 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2301 2325 50050 6903 690525) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2325 125769697233032125 11727909809258225 [⟨33,100000000,113437379322898807⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2301 2325 50050 6903 690525) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2301 2325 50050 6903 690525 125769697233032125 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,5306,4151119,4188187⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2301 2325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 727 900000 118056811778532892728 := approveClipFast 4000 1312 727 900000 30 940 3177 118056811778532892728 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 727 5306 502680081672919512 := approveClipFast 4000 1312 727 5306 30 940 3177 502680081672919512 (by decide +kernel)
theorem e11 : Band.Earn 4000 1204 602 5306 477740891642468832 := approveClipFast 4000 1204 602 5306 100 760 3310 477740891642468832 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,900000,5306,8,728,365,636,727,602,1204,6⟩,720,720,639,11,11,1,13321,173246,2961035,408392,3815408,526228,72578,⟨2916,6,667,60,51,87,10,127,28,3005800540014,448,139⟩,⟨21143,6,667,87,374,220,18,328,74,37,847,246⟩,5511,1710,1430,141⟩
theorem ts3 : SoundFracSemi r3 2325 50050 6903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2301 2325 50050 6903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2301 2325 g0 g1 g0loss 118056811778532892728 502680081672919512 110348072346683194272 477740891642468832 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2301 2325 50050 6903 641700) 32 131357970337544865 := ⟨r3,92,363,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2325 144814182246953373 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2301 2325 50050 6903 641700) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2325 144814182246953373 4273015529006978 [⟨32,100000000,131357970337544865⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2301 2325 50050 6903 641700) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 641700) 32 131357970337544865 := ⟨r3,92,363,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 144814182246953373 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 641700) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 144814182246953373 8549866797576440 [⟨32,100000000,131357970337544865⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 641700) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2301 2325 50050 6903 641700) 32 131357970337544865 := ⟨r3,92,363,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2325 144814182246953373 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2301 2325 50050 6903 641700) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2325 144814182246953373 12826718066145902 [⟨32,100000000,131357970337544865⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2301 2325 50050 6903 641700) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2301 2325 50050 6903 641700 144814182246953373 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,5020,4049840,4085852⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2301 2325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 727 5020 465102449918038008 := approveClipFast 4000 1312 727 5020 30 940 3177 465102449918038008 (by decide +kernel)
theorem e13 : Band.Earn 4000 1204 602 5020 442619481645149472 := approveClipFast 4000 1204 602 5020 100 760 3310 442619481645149472 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,900000,5020,8,721,358,636,727,602,1204,6⟩,715,721,639,11,10,0,13661,177705,2781028,383565,2781028,408535,56346,⟨3105,6,667,60,55,79,11,129,29,3006200540015,450,141⟩,⟨22511,6,667,91,370,234,18,339,76,37,882,256⟩,4303,1350,1435,157⟩
theorem ts4 : SoundFracSemi r4 2325 50050 6903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2301 2325 50050 6903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2301 2325 g0 g1 g0loss 118056811778532892728 465102449918038008 110348072346683194272 442619481645149472 g0ok g1ok g0lossok fp e9 e12 e2 e13 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2301 2325 50050 6903 592875) 30 141272975364719630 := ⟨r4,85,363,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2325 157432154037017675 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2301 2325 50050 6903 592875) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2325 157432154037017675 5154555371284072 [⟨30,100000000,141272975364719630⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2301 2325 50050 6903 592875) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 592875) 30 141272975364719630 := ⟨r4,85,363,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 157432154037017675 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 592875) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 157432154037017675 10313737810228073 [⟨30,100000000,141272975364719630⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 592875) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2301 2325 50050 6903 592875) 30 141272975364719630 := ⟨r4,85,363,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2325 157432154037017675 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2301 2325 50050 6903 592875) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2325 157432154037017675 15472920249172075 [⟨30,100000000,141272975364719630⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2301 2325 50050 6903 592875) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2301 2325 50050 6903 592875 157432154037017675 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def g2 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed5 : Seed := ⟨g0,4602,3879177,3913409⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2301 2325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 711 900000 119326244691353294376 := approveClipFast 4000 1312 711 900000 30 940 3193 119326244691353294376 (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 711 4602 415943491090424904 := approveClipFast 4000 1312 711 4602 30 940 3193 415943491090424904 (by decide +kernel)
theorem e16 : Band.Earn 4000 1240 620 900000 114908276607126835536 := approveClipFast 4000 1240 620 900000 100 760 3289 114908276607126835536 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4602 406863934849223856 := approveClipFast 4000 1240 620 4602 100 760 3289 406863934849223856 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,900000,4602,8,708,353,635,711,620,1240,6⟩,702,708,638,9,8,0,13834,179970,2263827,312231,2263827,336941,46471,⟨3815,6,667,71,57,83,12,136,33,4006400640016,520,163⟩,⟨27654,6,667,105,369,260,19,372,86,42,999,294⟩,5124,1608,1523,166⟩
theorem ts5 : SoundFracSemi r5 2325 50050 6903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2301 2325 50050 6903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2301 2325 g0 g2 g0loss 119326244691353294376 415943491090424904 114908276607126835536 406863934849223856 g0ok g2ok g0lossok fp e14 e15 e16 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2301 2325 50050 6903 509175) 28 181213167354735745 := ⟨r5,73,355,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2325 200866992204722490 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2301 2325 50050 6903 509175) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2325 200866992204722490 6296254830699241 [⟨28,100000000,181213167354735745⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2301 2325 50050 6903 509175) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 509175) 28 181213167354735745 := ⟨r5,73,355,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 200866992204722490 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 509175) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 200866992204722490 12598161593525955 [⟨28,100000000,181213167354735745⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 509175) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2301 2325 50050 6903 509175) 28 181213167354735745 := ⟨r5,73,355,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2325 200866992204722490 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2301 2325 50050 6903 509175) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2325 200866992204722490 18900068356352670 [⟨28,100000000,181213167354735745⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2301 2325 50050 6903 509175) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2301 2325 50050 6903 509175 200866992204722490 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4296,3733192,3765902⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2301 2325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 705 900000 119818796022339897888 := approveClipFast 4000 1312 705 900000 75 940 3199 119818796022339897888 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 705 4296 377403746224806432 := approveClipFast 4000 1312 705 4296 75 940 3199 377403746224806432 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4296 367733366903218896 := approveClipFast 4000 1240 620 4296 100 760 3289 367733366903218896 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,900000,4296,8,698,346,635,705,620,1240,6⟩,693,698,638,8,7,0,14173,184421,1923528,265297,1766568,243648,33604,⟨4489,6,667,79,60,97,12,159,33,4006500730017,594,179⟩,⟨32546,6,667,116,384,257,21,419,88,43,1112,318⟩,5529,1666,1597,189⟩
theorem ts6 : SoundFracSemi r6 2325 50050 6903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2301 2325 50050 6903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2301 2325 g0 g2 g0loss 119818796022339897888 377403746224806432 114908276607126835536 367733366903218896 g0ok g2ok g0lossok fp e18 e19 e16 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2301 2325 50050 6903 439425) 26 225579857454481807 := ⟨r6,63,352,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2325 249833801406360781 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2301 2325 50050 6903 439425) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2325 249833801406360781 7801623688763084 [⟨26,100000000,225579857454481807⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2301 2325 50050 6903 439425) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 439425) 26 225579857454481807 := ⟨r6,63,352,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 249833801406360781 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 439425) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2325 249833801406360781 15610250627673857 [⟨26,100000000,225579857454481807⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2301 2325 50050 6903 439425) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2301 2325 50050 6903 439425) 26 225579857454481807 := ⟨r6,63,352,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2325 249833801406360781 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2301 2325 50050 6903 439425) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2325 249833801406360781 23418877566584630 [⟨26,100000000,225579857454481807⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2301 2325 50050 6903 439425) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2301 2325 50050 6903 439425 249833801406360781 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨788175,157060742444400555,108704123645983156⟩,⟨690525,139995168857351586,125769697233032125⟩,⟨641700,120950683843430338,144814182246953373⟩,⟨592875,108332712053366036,157432154037017675⟩,⟨509175,64897873885661221,200866992204722490⟩,⟨439425,15931064684022930,249833801406360781⟩]
theorem gate : doorsSemantic d0 2301 2325 50050 6903 stops := ⟨f0,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨460953767089698668545,351379262846886913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2301 2325 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2325 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[32321],[51769,47107],[61458,58271,45252],[63767,60823,49289,29885],[66964,64311,54363,40701,34318],[69592,67145,58221,47030,42535,33076]],[(0,439425),(439425,47749),(487174,22001),(509175,25748),(534923,47749),(582672,10203),(592875,37546),(630421,11279),(641700,36470),(678170,22001),(700171,25748),(725919,47749),(773668,14507),(788175,33242),(821417,14507),(835924,33242),(869166,47749),(916915,190996),(1107911,2130955381)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2301 2325 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2301 2325 50050 6903 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2301to2325

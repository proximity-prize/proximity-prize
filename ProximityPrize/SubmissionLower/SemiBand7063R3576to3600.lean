import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3576to3600
theorem fp : FracPrice 3576 51325 10728 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3976,1310,2923,⟨1429576192,6589502571392,2434787735520,70293384313137792⟩,14397679607040⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69452765014477368
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1210000,589128,589128⟩
def g1 : Grid := ⟨3976,1182,2900,⟨1186671104,5399056154496,1828857216096,59294985022984320⟩,11952734015052⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5033,5960799,5996810⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3576 3600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3976 1310 695 1210000 159249014040536143056 := approveClipFast 3976 1310 695 1210000 62 894 3188 159249014040536143056 (by decide +kernel)
theorem e1 : Band.Earn 3976 1310 695 5033 472049541380936952 := approveClipFast 3976 1310 695 5033 63 894 3188 472049541380936952 (by decide +kernel)
theorem e2 : Band.Earn 3976 1182 591 1210000 142408278613273044240 := approveClipFast 3976 1182 591 1210000 98 764 3301 142408278613273044240 (by decide +kernel)
theorem e3 : Band.Earn 3976 1182 591 5033 427423290043167936 := approveClipFast 3976 1182 591 5033 99 764 3301 427423290043167936 (by decide +kernel)
def r0 : Suite := ⟨⟨3976,1310,1210000,5033,5,688,341,622,695,591,1182,6⟩,681,683,623,12,12,1,15350,175668,2858075,597397,5363104,1121001,234312,⟨2992,6,663,56,57,76,11,134,26,3006300520076,443,133⟩,⟨14311,6,663,74,277,152,18,285,57,29,726,203⟩,7926,2380,1146,88⟩
theorem ts0 : SoundFracSemi r0 3600 51325 10728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3576 3600 51325 10728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3576 3600 g0 g1 g0loss 159249014040536143056 472049541380936952 142408278613273044240 427423290043167936 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1762,724⟩) 3576 3600 51325 10728 712800) 43 116509973215110442 := ⟨r0,66,347,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1762,724⟩) 3600 123132681563236120 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1762,724⟩) 3576 3600 51325 10728 712800) := schedule (strip auxSeed0 empty ⟨1762,724⟩) 3600 123132681563236120 1820194183202658 [⟨43,100000000,116509973215110442⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1762,724⟩) 3576 3600 51325 10728 712800) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 712800) 43 116509973215110442 := ⟨r0,66,347,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 123132681563236120 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 712800) := schedule (strip auxSeed0 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 123132681563236120 3640388365766558 [⟨43,100000000,116509973215110442⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 712800) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2869,1048⟩ (finish auxSeed0)) 3576 3600 51325 10728 712800) 43 116509973215110442 := ⟨r0,66,347,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2869,1048⟩ (finish auxSeed0)) 3600 123132681563236120 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2869,1048⟩ (finish auxSeed0)) 3576 3600 51325 10728 712800) := schedule (strip auxSeed0 ⟨2869,1048⟩ (finish auxSeed0)) 3600 123132681563236120 5460582548330458 [⟨43,100000000,116509973215110442⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2869,1048⟩ (finish auxSeed0)) 3576 3600 51325 10728 712800) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3576 3600 51325 10728 712800 123132681563236120 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched0_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched0_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,4809,5826866,5861978⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3576 3600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3976 1310 683 1210000 160538307462115504344 := approveClipFast 3976 1310 683 1210000 62 894 3188 160538307462115504344 (by decide +kernel)
theorem e5 : Band.Earn 3976 1310 683 4809 447159494725655184 := approveClipFast 3976 1310 683 4809 63 894 3188 447159494725655184 (by decide +kernel)
theorem e6 : Band.Earn 3976 1182 591 4809 401029482121410240 := approveClipFast 3976 1182 591 4809 99 764 3301 401029482121410240 (by decide +kernel)
def r1 : Suite := ⟨⟨3976,1310,1210000,4809,5,682,341,622,683,591,1182,6⟩,676,677,623,11,11,1,15350,175668,2558707,534823,4139687,865281,180861,⟨3342,6,663,60,60,85,11,143,27,4006500560085,476,141⟩,⟨15985,6,663,79,286,168,18,301,60,30,772,216⟩,7438,2204,1184,98⟩
theorem ts1 : SoundFracSemi r1 3600 51325 10728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3576 3600 51325 10728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3576 3600 g0 g1 g0loss 160538307462115504344 447159494725655184 142408278613273044240 401029482121410240 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1762,724⟩) 3576 3600 51325 10728 648000) 42 135535902466593421 := ⟨r1,60,341,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1762,724⟩) 3600 142294842897895617 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1762,724⟩) 3576 3600 51325 10728 648000) := schedule (strip auxSeed1 empty ⟨1762,724⟩) 3600 142294842897895617 1950160631163737 [⟨42,100000000,135535902466593421⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1762,724⟩) 3576 3600 51325 10728 648000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 648000) 42 135535902466593421 := ⟨r1,60,341,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 142294842897895617 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 648000) := schedule (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 142294842897895617 3900321261643107 [⟨42,100000000,135535902466593421⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 648000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3576 3600 51325 10728 648000) 42 135535902466593421 := ⟨r1,60,341,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3600 142294842897895617 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3576 3600 51325 10728 648000) := schedule (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3600 142294842897895617 5850481892122477 [⟨42,100000000,135535902466593421⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2869,1048⟩ (finish auxSeed1)) 3576 3600 51325 10728 648000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3576 3600 51325 10728 648000 142294842897895617 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched1_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched1_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4636,5714570,5748929⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3576 3600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3976 1310 671 1210000 161794483256312071992 := approveClipFast 3976 1310 671 1210000 62 894 3188 161794483256312071992 (by decide +kernel)
theorem e8 : Band.Earn 3976 1310 671 4636 428518975986922680 := approveClipFast 3976 1310 671 4636 63 894 3188 428518975986922680 (by decide +kernel)
theorem e9 : Band.Earn 3976 1182 591 4636 380644978681838448 := approveClipFast 3976 1182 591 4636 99 764 3301 380644978681838448 (by decide +kernel)
def r2 : Suite := ⟨⟨3976,1310,1210000,4636,5,677,342,622,671,591,1182,6⟩,673,677,623,11,10,0,15296,175045,2377257,496896,2377257,545522,114025,⟨3597,6,663,61,63,91,11,148,28,4006900570088,487,145⟩,⟨17205,6,663,84,280,165,19,310,63,31,811,229⟩,4728,1408,1206,122⟩
theorem ts2 : SoundFracSemi r2 3600 51325 10728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3576 3600 51325 10728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3576 3600 g0 g1 g0loss 161794483256312071992 428518975986922680 142408278613273044240 380644978681838448 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1762,724⟩) 3576 3600 51325 10728 594000) 41 158318185919652062 := ⟨r2,55,335,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1762,724⟩) 3600 165226444214516958 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1762,724⟩) 3576 3600 51325 10728 594000) := schedule (strip auxSeed2 empty ⟨1762,724⟩) 3600 165226444214516958 2092800741036811 [⟨41,100000000,158318185919652062⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1762,724⟩) 3576 3600 51325 10728 594000) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 594000) 41 158318185919652062 := ⟨r2,55,335,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 165226444214516958 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 594000) := schedule (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 165226444214516958 4185601481339198 [⟨41,100000000,158318185919652062⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 594000) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3576 3600 51325 10728 594000) 41 158318185919652062 := ⟨r2,55,335,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3600 165226444214516958 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3576 3600 51325 10728 594000) := schedule (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3600 165226444214516958 6278402221641585 [⟨41,100000000,158318185919652062⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2869,1048⟩ (finish auxSeed2)) 3576 3600 51325 10728 594000) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3576 3600 51325 10728 594000 165226444214516958 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched2_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched2_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched2_2))⟩
def g2 : Grid := ⟨3976,1154,2896,⟨1135885600,5153085172638,1710167408076,56973887539613136⟩,11454057180852⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4418,5560544,5593869⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3576 3600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3976 1310 665 1210000 162514009256401499832 := approveClipFast 3976 1310 665 1210000 77 880 3201 162514009256401499832 (by decide +kernel)
theorem e11 : Band.Earn 3976 1310 665 4418 401729736110416920 := approveClipFast 3976 1310 665 4418 78 880 3201 401729736110416920 (by decide +kernel)
theorem e12 : Band.Earn 3976 1154 577 1210000 137690627945726882016 := approveClipFast 3976 1154 577 1210000 95 745 3318 137690627945726882016 (by decide +kernel)
theorem e13 : Band.Earn 3976 1154 577 4418 343597818482610696 := approveClipFast 3976 1154 577 4418 97 745 3318 343597818482610696 (by decide +kernel)
def r3 : Suite := ⟨⟨3976,1310,1210000,4418,5,670,338,621,665,577,1154,6⟩,667,670,622,10,9,0,15434,176630,2112497,441556,1906961,398594,83314,⟨4047,6,663,66,66,88,12,153,31,4007100620088,522,155⟩,⟨19361,6,663,90,291,157,21,318,70,34,855,248⟩,4643,1380,1249,140⟩
theorem ts3 : SoundFracSemi r3 3600 51325 10728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3576 3600 51325 10728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3576 3600 g0 g2 g0loss 162514009256401499832 401729736110416920 137690627945726882016 343597818482610696 g0ok g2ok g0lossok fp e10 e11 e12 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1762,724⟩) 3576 3600 51325 10728 529200) 38 185229898475991852 := ⟨r3,49,332,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1762,724⟩) 3600 193574566496145402 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1762,724⟩) 3576 3600 51325 10728 529200) := schedule (strip auxSeed3 empty ⟨1762,724⟩) 3600 193574566496145402 2613857639237601 [⟨38,100000000,185229898475991852⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1762,724⟩) 3576 3600 51325 10728 529200) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 529200) 38 185229898475991852 := ⟨r3,49,332,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 193574566496145402 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 529200) := schedule (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 193574566496145402 5227715277557924 [⟨38,100000000,185229898475991852⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 529200) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3576 3600 51325 10728 529200) 38 185229898475991852 := ⟨r3,49,332,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3600 193574566496145402 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3576 3600 51325 10728 529200) := schedule (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3600 193574566496145402 7841572915878247 [⟨38,100000000,185229898475991852⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2869,1048⟩ (finish auxSeed3)) 3576 3600 51325 10728 529200) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3576 3600 51325 10728 529200 193574566496145402 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched3_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched3_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched3_2))⟩
def g3 : Grid := ⟨3976,1168,2898,⟨1161169425,5275412976600,1768902253560,58130548639839936⟩,11702305125540⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4307,5476129,5508887⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3576 3600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3976 1310 661 1210000 162963417989536210080 := approveClipFast 3976 1310 661 1210000 82 874 3206 162963417989536210080 (by decide +kernel)
theorem e15 : Band.Earn 3976 1310 661 4307 388256430176632800 := approveClipFast 3976 1310 661 4307 83 874 3206 388256430176632800 (by decide +kernel)
theorem e16 : Band.Earn 3976 1168 584 1210000 140051325668117598576 := approveClipFast 3976 1168 584 1210000 97 754 3310 140051325668117598576 (by decide +kernel)
theorem e17 : Band.Earn 3976 1168 584 4307 336425888943481752 := approveClipFast 3976 1168 584 4307 98 754 3310 336425888943481752 (by decide +kernel)
def r4 : Suite := ⟨⟨3976,1310,1210000,4307,5,666,336,621,661,584,1168,7⟩,663,666,622,9,8,0,15543,177874,1909401,399105,1730530,361717,75606,⟨4478,6,663,72,66,97,12,165,31,4007100680097,570,167⟩,⟨21420,6,663,98,286,159,22,335,73,36,920,267⟩,5190,1522,1298,145⟩
theorem ts4 : SoundFracSemi r4 3600 51325 10728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3576 3600 51325 10728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3576 3600 g0 g3 g0loss 162963417989536210080 388256430176632800 140051325668117598576 336425888943481752 g0ok g3ok g0lossok fp e14 e15 e16 e17 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1762,724⟩) 3576 3600 51325 10728 486000) 37 215184391840288489 := ⟨r4,45,330,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1762,724⟩) 3600 224181976088496175 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1762,724⟩) 3576 3600 51325 10728 486000) := schedule (strip auxSeed4 empty ⟨1762,724⟩) 3600 224181976088496175 2825692908987010 [⟨37,100000000,215184391840288489⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1762,724⟩) 3576 3600 51325 10728 486000) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 486000) 37 215184391840288489 := ⟨r4,45,330,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 224181976088496175 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 486000) := schedule (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 224181976088496175 5651385816982404 [⟨37,100000000,215184391840288489⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 486000) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3576 3600 51325 10728 486000) 37 215184391840288489 := ⟨r4,45,330,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3600 224181976088496175 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3576 3600 51325 10728 486000) := schedule (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3600 224181976088496175 8477078724977798 [⟨37,100000000,215184391840288489⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2869,1048⟩ (finish auxSeed4)) 3576 3600 51325 10728 486000) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3576 3600 51325 10728 486000 224181976088496175 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched4_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched4_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4269,5446221,5478779⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3576 3600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 3976 1310 657 1210000 163392709849691021280 := approveClipFast 3976 1310 657 1210000 83 873 3207 163392709849691021280 (by decide +kernel)
theorem e19 : Band.Earn 3976 1310 657 4269 384494080496142960 := approveClipFast 3976 1310 657 4269 84 873 3207 384494080496142960 (by decide +kernel)
theorem e20 : Band.Earn 3976 1182 591 4269 337401552310030080 := approveClipFast 3976 1182 591 4269 99 764 3301 337401552310030080 (by decide +kernel)
def r5 : Suite := ⟨⟨3976,1310,1210000,4269,5,664,336,621,657,591,1182,7⟩,661,664,622,8,8,0,15543,177874,1802197,376696,1638771,342537,71597,⟨4744,6,663,79,63,102,12,171,32,4006900730102,606,181⟩,⟨22695,6,663,99,306,168,22,352,74,35,943,270⟩,5637,1684,1330,149⟩
theorem ts5 : SoundFracSemi r5 3600 51325 10728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3576 3600 51325 10728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3576 3600 g0 g1 g0loss 163392709849691021280 384494080496142960 142408278613273044240 337401552310030080 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1762,724⟩) 3576 3600 51325 10728 464400) 37 242125884060239765 := ⟨r5,43,328,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1762,724⟩) 3600 251123468308447451 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1762,724⟩) 3576 3600 51325 10728 464400) := schedule (strip auxSeed5 empty ⟨1762,724⟩) 3600 251123468308447451 2825692908987010 [⟨37,100000000,242125884060239765⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1762,724⟩) 3576 3600 51325 10728 464400) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 464400) 37 242125884060239765 := ⟨r5,43,328,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 251123468308447451 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 464400) := schedule (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 251123468308447451 5651385816982404 [⟨37,100000000,242125884060239765⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 464400) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3576 3600 51325 10728 464400) 37 242125884060239765 := ⟨r5,43,328,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3600 251123468308447451 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3576 3600 51325 10728 464400) := schedule (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3600 251123468308447451 8477078724977798 [⟨37,100000000,242125884060239765⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2869,1048⟩ (finish auxSeed5)) 3576 3600 51325 10728 464400) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3576 3600 51325 10728 464400 251123468308447451 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched5_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched5_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4186,5379010,5411116⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3576 3600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3976 1310 655 1210000 163641395012099329656 := approveClipFast 3976 1310 655 1210000 90 868 3213 163641395012099329656 (by decide +kernel)
theorem e22 : Band.Earn 3976 1310 655 4186 374053457615438664 := approveClipFast 3976 1310 655 4186 91 868 3213 374053457615438664 (by decide +kernel)
theorem e23 : Band.Earn 3976 1182 591 4186 327621703839021648 := approveClipFast 3976 1182 591 4186 99 764 3301 327621703839021648 (by decide +kernel)
def r6 : Suite := ⟨⟨3976,1310,1210000,4186,5,661,334,621,655,591,1182,7⟩,658,661,622,8,7,0,15652,179118,1654817,345891,1516059,316888,66236,⟨5166,6,663,79,69,79,15,136,47,4007900710079,559,187⟩,⟨24716,6,663,108,293,169,23,371,76,36,1016,290⟩,5195,1738,1374,153⟩
theorem ts6 : SoundFracSemi r6 3600 51325 10728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3576 3600 51325 10728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3576 3600 g0 g1 g0loss 163641395012099329656 374053457615438664 142408278613273044240 327621703839021648 g0ok g1ok g0lossok fp e21 e22 e2 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1762,724⟩) 3576 3600 51325 10728 432000) 36 253580723680708735 := ⟨r6,40,327,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1762,724⟩) 3600 263303045151303836 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1762,724⟩) 3576 3600 51325 10728 432000) := schedule (strip auxSeed6 empty ⟨1762,724⟩) 3600 263303045151303836 3061051098689816 [⟨36,100000000,253580723680708735⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1762,724⟩) 3576 3600 51325 10728 432000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 432000) 36 253580723680708735 := ⟨r6,40,327,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 263303045151303836 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 432000) := schedule (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3600 263303045151303836 6122102196305421 [⟨36,100000000,253580723680708735⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1762,724⟩ ⟨2869,1048⟩) 3576 3600 51325 10728 432000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3576 3600 51325 10728 432000) 36 253580723680708735 := ⟨r6,40,327,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3600 263303045151303836 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3576 3600 51325 10728 432000) := schedule (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3600 263303045151303836 9183153293921027 [⟨36,100000000,253580723680708735⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2869,1048⟩ (finish auxSeed6)) 3576 3600 51325 10728 432000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3576 3600 51325 10728 432000 263303045151303836 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1762,724⟩ sched6_0 (WindowCoverSemantic.more ⟨1762,724⟩ ⟨2869,1048⟩ sched6_1 (WindowCoverSemantic.last ⟨2869,1048⟩ sched6_2))⟩
def stops : List Stop := [⟨712800,142678530597015591,123132681563236120⟩,⟨648000,123516369262356094,142294842897895617⟩,⟨594000,100584767945734753,165226444214516958⟩,⟨529200,72236645664106309,193574566496145402⟩,⟨486000,41629236071755536,224181976088496175⟩,⟨464400,14687743851804260,251123468308447451⟩,⟨432000,2508167008947875,263303045151303836⟩]
theorem gate : doorsSemantic d0 3576 3600 51325 10728 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨465154263742569782401,355121462641433041,1001119,[]⟩
theorem fit : fitAllPlus d0 g0loss 3576 3600 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3600 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17284],[31354,29442],[44477,43560,38438],[53497,52868,49575,40118],[59768,59265,56692,49978,39099],[64021,63583,61365,55792,47696,36414],[67186,66789,64788,59861,53048,44642,34284]],[(0,432000),(432000,32400),(464400,15349),(479749,6251),(486000,41498),(527498,47749),(575247,18753),(594000,28996),(622996,47749),(670745,49451),(720196,46047),(766243,47749),(813992,47749),(861741,47749),(909490,190996),(1100486,2130963931)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3576 3600 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3576 3600 51325 10728 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3576to3600

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2426to2450
theorem fp : FracPrice 2426 50175 7278 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,900000,591601,591601⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 737 900000 117241179956124427296 := approveClipFast 4000 1312 737 900000 30 940 3167 117241179956124427296 (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 900000 110348072346683194272 := approveClipFast 4000 1204 602 900000 100 760 3310 110348072346683194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5533,4421079,4458909⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2426 2450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 737 5533 527972804686524528 := approveClipFast 4000 1312 737 5533 30 940 3167 527972804686524528 (by decide +kernel)
theorem e5 : Band.Earn 4000 1204 602 5533 505616975801180352 := approveClipFast 4000 1204 602 5533 100 760 3310 505616975801180352 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,900000,5533,7,729,361,635,737,602,1204,6⟩,721,722,638,12,12,1,14873,174882,3239536,469902,4721220,684823,99335,⟨2666,6,667,55,51,74,11,114,31,3006100480015,399,131⟩,⟨18375,6,667,81,350,235,17,324,72,36,807,232⟩,5463,1794,1361,123⟩
theorem ts1 : SoundFracSemi r1 2450 50175 7278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2426 2450 50175 7278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2426 2450 g0 g1 g0loss 117241179956124427296 527972804686524528 110348072346683194272 505616975801180352 g0ok g1ok g0lossok fp e0 e4 e2 e5 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2426 2450 50175 7278 690900) 34 113124255237804332 := ⟨r1,94,368,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2450 124477208946946071 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2426 2450 50175 7278 690900) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2450 124477208946946071 3588274443053126 [⟨34,100000000,113124255237804332⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2426 2450 50175 7278 690900) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 690900) 34 113124255237804332 := ⟨r1,94,368,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 124477208946946071 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 690900) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 124477208946946071 7179769957068629 [⟨34,100000000,113124255237804332⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 690900) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2426 2450 50175 7278 690900) 34 113124255237804332 := ⟨r1,94,368,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2450 124477208946946071 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2426 2450 50175 7278 690900) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2450 124477208946946071 10771265471084131 [⟨34,100000000,113124255237804332⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2426 2450 50175 7278 690900) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2426 2450 50175 7278 690900 124477208946946071 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4983,4222693,4258559⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2426 2450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 723 900000 118378268307041212080 := approveClipFast 4000 1312 723 900000 30 940 3181 118378268307041212080 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 723 4983 461833851310779600 := approveClipFast 4000 1312 723 4983 30 940 3181 461833851310779600 (by decide +kernel)
theorem e11 : Band.Earn 4000 1204 602 4983 438075802729412352 := approveClipFast 4000 1204 602 4983 100 760 3310 438075802729412352 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,900000,4983,7,715,354,634,723,602,1204,6⟩,709,715,636,11,10,0,11321,178417,2739791,397413,2739791,440133,63842,⟨3152,6,667,60,56,70,12,118,32,3006300540016,442,141⟩,⟨21727,6,667,90,356,226,18,335,75,37,872,253⟩,4220,1348,1405,147⟩
theorem ts3 : SoundFracSemi r3 2450 50175 7278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2426 2450 50175 7278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2426 2450 g0 g1 g0loss 118378268307041212080 461833851310779600 110348072346683194272 438075802729412352 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2426 2450 50175 7278 595350) 31 141208179422051788 := ⟨r3,81,361,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2450 155959009407156826 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2426 2450 50175 7278 595350) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2450 155959009407156826 4695045982235803 [⟨31,100000000,141208179422051788⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2426 2450 50175 7278 595350) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 595350) 31 141208179422051788 := ⟨r3,81,361,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 155959009407156826 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 595350) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 155959009407156826 9394306546304854 [⟨31,100000000,141208179422051788⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 595350) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2426 2450 50175 7278 595350) 31 141208179422051788 := ⟨r3,81,361,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2450 155959009407156826 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2426 2450 50175 7278 595350) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2450 155959009407156826 14093567110373905 [⟨31,100000000,141208179422051788⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2426 2450 50175 7278 595350) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2426 2450 50175 7278 595350 155959009407156826 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4596,4054648,4088852⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2426 2450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 713 900000 119169953274174945192 := approveClipFast 4000 1312 713 900000 30 940 3191 119169953274174945192 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 713 4596 414436866586616232 := approveClipFast 4000 1312 713 4596 30 940 3191 414436866586616232 (by decide +kernel)
theorem e14 : Band.Earn 4000 1204 602 4596 390551377313459232 := approveClipFast 4000 1204 602 4596 100 760 3310 390551377313459232 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,900000,4596,7,704,348,634,713,602,1204,6⟩,699,704,636,9,9,0,11562,182226,2314840,335773,2216141,321456,46628,⟨3730,6,667,71,55,101,11,150,31,3006200640015,531,163⟩,⟨25715,6,667,99,376,265,19,382,84,42,973,280⟩,5025,1544,1468,165⟩
theorem ts4 : SoundFracSemi r4 2450 50175 7278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2426 2450 50175 7278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2426 2450 g0 g1 g0loss 119169953274174945192 414436866586616232 110348072346683194272 390551377313459232 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2426 2450 50175 7278 514500) 29 180356510074234258 := ⟨r4,70,356,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2450 198180027808381358 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2426 2450 50175 7278 514500) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2450 198180027808381358 5698046916514918 [⟨29,100000000,180356510074234258⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2426 2450 50175 7278 514500) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 514500) 29 180356510074234258 := ⟨r4,70,356,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 198180027808381358 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 514500) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 198180027808381358 11401208774419165 [⟨29,100000000,180356510074234258⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 514500) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2426 2450 50175 7278 514500) 29 180356510074234258 := ⟨r4,70,356,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2450 198180027808381358 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2426 2450 50175 7278 514500) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2450 198180027808381358 17104370632323412 [⟨29,100000000,180356510074234258⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2426 2450 50175 7278 514500) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2426 2450 50175 7278 514500 198180027808381358 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4410,3963391,3996692⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2426 2450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 701 900000 120097503227601055008 := approveClipFast 4000 1312 701 900000 30 940 3203 120097503227601055008 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 701 4410 393794810104488048 := approveClipFast 4000 1312 701 4410 30 940 3203 393794810104488048 (by decide +kernel)
theorem e17 : Band.Earn 4000 1204 602 4410 367710180601915872 := approveClipFast 4000 1204 602 4410 100 760 3310 367710180601915872 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,900000,4410,7,697,347,633,701,602,1204,6⟩,692,697,635,8,8,0,11543,181939,2048383,297122,1972355,286094,41498,⟨4216,6,667,79,56,92,12,153,32,3006200720016,582,179⟩,⟨29060,6,667,107,384,250,20,389,85,43,1028,297⟩,5665,1744,1529,172⟩
theorem ts5 : SoundFracSemi r5 2450 50175 7278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2426 2450 50175 7278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2426 2450 g0 g1 g0loss 120097503227601055008 393794810104488048 110348072346683194272 367710180601915872 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2426 2450 50175 7278 470400) 28 213494391375888274 := ⟨r5,64,350,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2450 233184348098992648 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2426 2450 50175 7278 470400) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2450 233184348098992648 6308059647624043 [⟨28,100000000,213494391375888274⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2426 2450 50175 7278 470400) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 470400) 28 213494391375888274 := ⟨r5,64,350,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 233184348098992648 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 470400) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 233184348098992648 12621781824155047 [⟨28,100000000,213494391375888274⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 470400) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2426 2450 50175 7278 470400) 28 213494391375888274 := ⟨r5,64,350,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2450 233184348098992648 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2426 2450 50175 7278 470400) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2450 233184348098992648 18935504000686052 [⟨28,100000000,213494391375888274⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2426 2450 50175 7278 470400) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2426 2450 50175 7278 470400 233184348098992648 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4238,3871875,3904271⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2426 2450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 689 900000 121000650983871221520 := approveClipFast 4000 1312 689 900000 30 940 3215 121000650983871221520 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 689 4238 374567540326715952 := approveClipFast 4000 1312 689 4238 30 940 3215 374567540326715952 (by decide +kernel)
theorem e20 : Band.Earn 4000 1204 602 4238 346588213750381152 := approveClipFast 4000 1204 602 4238 100 760 3310 346588213750381152 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,900000,4238,7,691,347,633,689,602,1204,6⟩,686,691,635,8,7,0,11543,181939,1796493,260585,1744993,253115,36714,⟨4807,6,667,79,64,104,12,164,34,4007000730016,599,181⟩,⟨33135,6,667,116,396,261,21,414,91,45,1107,321⟩,5914,1788,1600,180⟩
theorem ts6 : SoundFracSemi r6 2450 50175 7278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2426 2450 50175 7278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2426 2450 g0 g1 g0loss 121000650983871221520 374567540326715952 110348072346683194272 346588213750381152 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2426 2450 50175 7278 426300) 27 237791523999762197 := ⟨r6,58,344,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2450 259622349470893134 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2426 2450 50175 7278 426300) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2450 259622349470893134 7008348521588137 [⟨27,100000000,237791523999762197⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2426 2450 50175 7278 426300) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 426300) 27 237791523999762197 := ⟨r6,58,344,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 259622349470893134 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 426300) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2450 259622349470893134 14022988197399665 [⟨27,100000000,237791523999762197⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2426 2450 50175 7278 426300) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2426 2450 50175 7278 426300) 27 237791523999762197 := ⟨r6,58,344,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2450 259622349470893134 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2426 2450 50175 7278 426300) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2450 259622349470893134 21037627873211193 [⟨27,100000000,237791523999762197⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2426 2450 50175 7278 426300) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2426 2450 50175 7278 426300 259622349470893134 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨690900,141287657143437640,124477208946946071⟩,⟨595350,109805856683226885,155959009407156826⟩,⟨514500,67584838282002353,198180027808381358⟩,⟨470400,32580517991391063,233184348098992648⟩,⟨426300,6142516619490577,259622349470893134⟩]
theorem gate : doorsSemantic d0 2426 2450 50175 7278 stops := ⟨f1,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨461818007019245420545,352037982305382913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2426 2450 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2450 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[23441],[41067,38288],[52444,50797,42067],[61698,60521,54840,44796],[67128,66137,61491,53989,40597]],[(0,426300),(426300,47749),(474049,47749),(521798,47749),(569547,47749),(617296,47749),(665045,47749),(712794,47749),(760543,95498),(856041,238745),(1094786,2130970981)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2426 2450 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2426 2450 50175 7278 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2426to2450

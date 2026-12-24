import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2351to2375
theorem fp : FracPrice 2351 50100 7053 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,900000,591772,591772⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 900000 110348072346683194272 := approveClipFast 4000 1204 602 900000 100 760 3310 110348072346683194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5591,4320933,4358947⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2351 2375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 747 900000 116423248134193228368 := approveClipFast 4000 1312 747 900000 0 940 3157 116423248134193228368 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 747 5591 530923107624998472 := approveClipFast 4000 1312 747 5591 0 940 3157 530923107624998472 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5591 512739499506930432 := approveClipFast 4000 1204 602 5591 100 760 3310 512739499506930432 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,900000,5591,8,733,360,636,747,602,1204,6⟩,725,725,639,12,12,1,14133,176431,3316882,466945,4260695,599814,84440,⟨2604,6,667,55,50,67,11,114,29,3005800490015,408,129⟩,⟨18491,6,667,81,355,213,17,311,72,36,794,232⟩,4928,1558,1373,134⟩
theorem ts1 : SoundFracSemi r1 2375 50100 7053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2351 2375 50100 7053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2351 2375 g0 g1 g0loss 116423248134193228368 530923107624998472 110348072346683194272 512739499506930432 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2351 2375 50100 7053 691125) 33 114795903585872975 := ⟨r1,97,373,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2375 127137217012626032 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2351 2375 50100 7053 691125) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2375 127137217012626032 3909894407154484 [⟨33,100000000,114795903585872975⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2351 2375 50100 7053 691125) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 691125) 33 114795903585872975 := ⟨r1,97,373,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2375 127137217012626032 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 691125) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2375 127137217012626032 7823298592488067 [⟨33,100000000,114795903585872975⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 691125) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2351 2375 50100 7053 691125) 33 114795903585872975 := ⟨r1,97,373,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2375 127137217012626032 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2351 2375 50100 7053 691125) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2375 127137217012626032 11736702777821649 [⟨33,100000000,114795903585872975⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2351 2375 50100 7053 691125) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2351 2375 50100 7053 691125 127137217012626032 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
theorem e7 : Band.Earn 4000 1312 725 900000 118217882151216303048 := approveClipFast 4000 1312 725 900000 30 940 3179 118217882151216303048 (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4807,4039799,4074943⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2351 2375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 725 4807 437882704389650736 := approveClipFast 4000 1312 725 4807 30 940 3179 437882704389650736 (by decide +kernel)
theorem e13 : Band.Earn 4000 1204 602 4807 416462627346446592 := approveClipFast 4000 1204 602 4807 100 760 3310 416462627346446592 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,900000,4807,8,713,351,635,725,602,1204,6⟩,707,713,638,10,9,0,14516,181241,2552413,359324,2552413,393365,55377,⟨3383,6,667,65,55,86,11,137,29,3006200590015,488,151⟩,⟨24030,6,667,97,351,249,18,355,78,39,934,270⟩,4738,1466,1451,155⟩
theorem ts4 : SoundFracSemi r4 2375 50100 7053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2351 2375 50100 7053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2351 2375 g0 g1 g0loss 118217882151216303048 437882704389650736 110348072346683194272 416462627346446592 g0ok g1ok g0lossok fp e7 e12 e2 e13 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2351 2375 50100 7053 555750) 29 157180618193348506 := ⟨r4,78,362,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2375 174984536572722880 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2351 2375 50100 7053 555750) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2375 174984536572722880 5691647769585180 [⟨29,100000000,157180618193348506⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2351 2375 50100 7053 555750) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 555750) 29 157180618193348506 := ⟨r4,78,362,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2375 174984536572722880 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 555750) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2375 174984536572722880 11388404736264851 [⟨29,100000000,157180618193348506⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 555750) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2351 2375 50100 7053 555750) 29 157180618193348506 := ⟨r4,78,362,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2375 174984536572722880 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2351 2375 50100 7053 555750) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2375 174984536572722880 17085161702944521 [⟨29,100000000,157180618193348506⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2351 2375 50100 7053 555750) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2351 2375 50100 7053 555750 174984536572722880 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def g2 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed5 : Seed := ⟨g0,4460,3883822,3917373⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2351 2375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 707 900000 119636786173885699392 := approveClipFast 4000 1312 707 900000 30 940 3197 119636786173885699392 (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 707 4460 398450269143076032 := approveClipFast 4000 1312 707 4460 30 940 3197 398450269143076032 (by decide +kernel)
theorem e16 : Band.Earn 4000 1240 620 900000 114908276607126835536 := approveClipFast 4000 1240 620 900000 100 760 3289 114908276607126835536 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4460 388705305279509136 := approveClipFast 4000 1240 620 4460 100 760 3289 388705305279509136 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,900000,4460,8,702,349,635,707,620,1240,6⟩,697,702,638,9,8,0,14617,182513,2120678,298545,1977381,278372,39188,⟨4072,6,667,72,60,89,12,146,33,4006700650017,533,167⟩,⟨28922,6,667,106,389,249,20,387,85,42,1020,295⟩,4926,1544,1534,178⟩
theorem ts5 : SoundFracSemi r5 2375 50100 7053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2351 2375 50100 7053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2351 2375 g0 g2 g0loss 119636786173885699392 398450269143076032 114908276607126835536 388705305279509136 g0ok g2ok g0lossok fp e14 e15 e16 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2351 2375 50100 7053 477375) 27 194859626260110135 := ⟨r5,67,353,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2375 216666377395729289 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2351 2375 50100 7053 477375) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2375 216666377395729289 7000477850710634 [⟨27,100000000,194859626260110135⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2351 2375 50100 7053 477375) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 477375) 27 194859626260110135 := ⟨r5,67,353,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2375 216666377395729289 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 477375) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2375 216666377395729289 14007239790413218 [⟨27,100000000,194859626260110135⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 477375) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2351 2375 50100 7053 477375) 27 194859626260110135 := ⟨r5,67,353,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2375 216666377395729289 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2351 2375 50100 7053 477375) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2375 216666377395729289 21014001730115802 [⟨27,100000000,194859626260110135⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2351 2375 50100 7053 477375) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2351 2375 50100 7053 477375 216666377395729289 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4254,3779190,3811673⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2351 2375 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 697 900000 120401257698471165624 := approveClipFast 4000 1312 697 900000 30 940 3207 120401257698471165624 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 697 4254 374616640882405512 := approveClipFast 4000 1312 697 4254 75 940 3207 374616640882405512 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4254 362362504636120176 := approveClipFast 4000 1240 620 4254 100 760 3289 362362504636120176 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,900000,4254,8,694,346,634,697,620,1240,6⟩,689,694,637,8,7,0,14695,183496,1833326,258092,1726126,243001,34209,⟨4710,6,667,79,63,102,12,164,33,4007000720017,593,181⟩,⟨33455,6,667,117,394,263,21,425,89,44,1124,321⟩,5665,1730,1611,187⟩
theorem ts6 : SoundFracSemi r6 2375 50100 7053 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2351 2375 50100 7053 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2351 2375 g0 g2 g0loss 120401257698471165624 374616640882405512 114908276607126835536 362362504636120176 g0ok g2ok g0lossok fp e18 e19 e16 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2351 2375 50100 7053 427500) 26 234366536034927791 := ⟨r6,60,348,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2375 258638359414046034 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2351 2375 50100 7053 427500) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2375 258638359414046034 7807472934959094 [⟨26,100000000,234366536034927791⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2351 2375 50100 7053 427500) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 427500) 26 234366536034927791 := ⟨r6,60,348,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2375 258638359414046034 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 427500) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2375 258638359414046034 15621954370733677 [⟨26,100000000,234366536034927791⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2351 2375 50100 7053 427500) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2351 2375 50100 7053 427500) 26 234366536034927791 := ⟨r6,60,348,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2375 258638359414046034 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2351 2375 50100 7053 427500) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2375 258638359414046034 23436435806508260 [⟨26,100000000,234366536034927791⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2351 2375 50100 7053 427500) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2351 2375 50100 7053 427500 258638359414046034 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨691125,138627649077757679,127137217012626032⟩,⟨555750,90780329517660831,174984536572722880⟩,⟨477375,49098488694654422,216666377395729289⟩,⟨427500,7126506676337677,258638359414046034⟩]
theorem gate : doorsSemantic d0 2351 2375 50100 7053 stops := ⟨f1,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨461299365926075449345,351642676594125313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2351 2375 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2375 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24654],[47138,44724],[57913,56349,44620],[66728,65560,57644,46732]],[(0,427500),(427500,47749),(475249,2126),(477375,45623),(522998,2126),(525124,45623),(570747,47749),(618496,47749),(666245,24880),(691125,22869),(713994,24880),(738874,24995),(763869,22754),(786623,24995),(811618,22754),(834372,24995),(859367,47749),(907116,188870),(1095986,2130977930)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2351 2375 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2351 2375 50100 7053 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2351to2375

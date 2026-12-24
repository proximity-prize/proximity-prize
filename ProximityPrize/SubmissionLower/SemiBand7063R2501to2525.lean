import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2501to2525
theorem fp : FracPrice 2501 50250 7503 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,950000,591733,591733⟩
def g1 : Grid := ⟨4000,1212,2922,⟨1250884355,5738947622938,1975761410766,63069677522559840⟩,12677433863040⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5515,4533248,4571019⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 2501 2525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 741 950000 123393935528946863784 := approveClipFast 4000 1312 741 950000 0 940 3163 123393935528946863784 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 741 5515 523665037038929544 := approveClipFast 4000 1312 741 5515 0 940 3163 523665037038929544 (by decide +kernel)
theorem e2 : Band.Earn 4000 1212 606 950000 117560637031702739544 := approveClipFast 4000 1212 606 950000 100 760 3306 117560637031702739544 (by decide +kernel)
theorem e3 : Band.Earn 4000 1212 606 5515 507918106600479864 := approveClipFast 4000 1212 606 5515 100 760 3306 507918106600479864 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,950000,5515,7,726,356,634,741,606,1212,6⟩,718,719,636,12,12,1,11910,177147,3263351,487262,4795060,715966,106903,⟨2646,6,667,55,51,68,11,107,31,3006000480015,395,131⟩,⟨17720,6,667,80,336,237,16,320,71,35,797,229⟩,5449,1808,1335,122⟩
theorem ts0 : SoundFracSemi r0 2525 50250 7503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 2501 2525 50250 7503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 2501 2525 g0 g1 g0loss 123393935528946863784 523665037038929544 117560637031702739544 507918106600479864 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2501 2525 50250 7503 696900) 34 111377368195694400 := ⟨r0,92,370,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 2525 122742712291063620 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2501 2525 50250 7503 696900) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 2525 122742712291063620 3592306490737080 [⟨34,100000000,111377368195694400⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2501 2525 50250 7503 696900) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 696900) 34 111377368195694400 := ⟨r0,92,370,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 122742712291063620 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 696900) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 122742712291063620 7187837671867525 [⟨34,100000000,111377368195694400⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 696900) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2501 2525 50250 7503 696900) 34 111377368195694400 := ⟨r0,92,370,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2525 122742712291063620 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2501 2525 50250 7503 696900) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2525 122742712291063620 10783368852997970 [⟨34,100000000,111377368195694400⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2501 2525 50250 7503 696900) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 2501 2525 50250 7503 696900 122742712291063620 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed2 : Seed := ⟨g0,5006,4344229,4380186⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2501 2525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 725 950000 124796351791105503048 := approveClipFast 4000 1312 725 950000 30 940 3179 124796351791105503048 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 725 5006 464065013556409752 := approveClipFast 4000 1312 725 5006 30 940 3179 464065013556409752 (by decide +kernel)
theorem e9 : Band.Earn 4000 1212 606 5006 444836285361522072 := approveClipFast 4000 1212 606 5006 100 760 3306 444836285361522072 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,950000,5006,7,714,352,634,725,606,1212,6⟩,709,714,636,11,10,0,12080,179687,2837818,423724,2768995,413448,61733,⟨3043,6,667,60,54,91,10,132,28,3006000550014,459,141⟩,⟨20378,6,667,88,335,251,17,339,74,37,864,248⟩,4294,1320,1364,154⟩
theorem ts2 : SoundFracSemi r2 2525 50250 7503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2501 2525 50250 7503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2501 2525 g0 g1 g0loss 124796351791105503048 464065013556409752 117560637031702739544 444836285361522072 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2501 2525 50250 7503 606000) 32 140053059841144143 := ⟨r2,80,362,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2525 153548621084554678 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2501 2525 50250 7503 606000) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2525 153548621084554678 4285837459730982 [⟨32,100000000,140053059841144143⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2501 2525 50250 7503 606000) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 606000) 32 140053059841144143 := ⟨r2,80,362,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 153548621084554678 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 606000) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 153548621084554678 8575522168832127 [⟨32,100000000,140053059841144143⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 606000) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2501 2525 50250 7503 606000) 32 140053059841144143 := ⟨r2,80,362,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2525 153548621084554678 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2501 2525 50250 7503 606000) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2525 153548621084554678 12865206877933271 [⟨32,100000000,140053059841144143⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2501 2525 50250 7503 606000) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2501 2525 50250 7503 606000 153548621084554678 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4582,4154720,4188859⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2501 2525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 707 950000 126294129000824899392 := approveClipFast 4000 1312 707 950000 30 940 3197 126294129000824899392 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 707 4582 414694185640807680 := approveClipFast 4000 1312 707 4582 30 940 3197 414694185640807680 (by decide +kernel)
theorem e15 : Band.Earn 4000 1212 606 4582 392288756470916760 := approveClipFast 4000 1212 606 4582 100 760 3306 392288756470916760 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,950000,4582,7,701,348,633,707,606,1212,6⟩,696,701,635,9,9,0,12188,181305,2281600,340673,2253801,336522,50247,⟨3785,6,667,71,56,98,11,142,32,3006300640016,523,163⟩,⟨25345,6,667,98,376,257,19,374,83,41,959,277⟩,5098,1590,1455,163⟩
theorem ts4 : SoundFracSemi r4 2525 50250 7503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2501 2525 50250 7503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2501 2525 g0 g1 g0loss 126294129000824899392 414694185640807680 117560637031702739544 392288756470916760 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2501 2525 50250 7503 515100) 29 180075689942011160 := ⟨r4,68,353,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2525 197918818043124265 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2501 2525 50250 7503 515100) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2525 197918818043124265 5704449658901938 [⟨29,100000000,180075689942011160⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2501 2525 50250 7503 515100) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 515100) 29 180075689942011160 := ⟨r4,68,353,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 197918818043124265 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 515100) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 197918818043124265 11414020006715560 [⟨29,100000000,180075689942011160⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 515100) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2501 2525 50250 7503 515100) 29 180075689942011160 := ⟨r4,68,353,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2525 197918818043124265 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2501 2525 50250 7503 515100) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2525 197918818043124265 17123590354529183 [⟨29,100000000,180075689942011160⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2501 2525 50250 7503 515100) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2501 2525 50250 7503 515100 197918818043124265 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4309,4012970,4045748⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2501 2525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 697 950000 127206483705157223304 := approveClipFast 4000 1312 697 950000 75 940 3207 127206483705157223304 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 697 4309 381992567070340872 := approveClipFast 4000 1312 697 4309 75 940 3207 381992567070340872 (by decide +kernel)
theorem e18 : Band.Earn 4000 1212 606 4309 358455088105031736 := approveClipFast 4000 1212 606 4309 100 760 3306 358455088105031736 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,950000,4309,7,691,343,632,697,606,1212,6⟩,686,691,634,8,7,0,12339,183551,1900327,283744,1900327,283799,42375,⟨4544,6,667,79,60,116,11,166,32,4006600730016,604,179⟩,⟨30430,6,667,114,359,278,20,426,86,43,1107,312⟩,6141,1820,1546,173⟩
theorem ts5 : SoundFracSemi r5 2525 50250 7503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2501 2525 50250 7503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2501 2525 g0 g1 g0loss 127206483705157223304 381992567070340872 117560637031702739544 358455088105031736 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2501 2525 50250 7503 446925) 27 226831055022649326 := ⟨r5,59,348,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2525 248685968355820794 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2501 2525 50250 7503 446925) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2525 248685968355820794 7016223614720860 [⟨27,100000000,226831055022649326⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2501 2525 50250 7503 446925) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 446925) 27 226831055022649326 := ⟨r5,59,348,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 248685968355820794 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 446925) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 248685968355820794 14038745452866260 [⟨27,100000000,226831055022649326⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 446925) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2501 2525 50250 7503 446925) 27 226831055022649326 := ⟨r5,59,348,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2525 248685968355820794 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2501 2525 50250 7503 446925) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2525 248685968355820794 21061267291011659 [⟨27,100000000,226831055022649326⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2501 2525 50250 7503 446925) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2501 2525 50250 7503 446925 248685968355820794 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4225,3965670,3997994⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2501 2525 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 691 950000 127738876897379731392 := approveClipFast 4000 1312 691 950000 75 940 3213 127738876897379731392 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 691 4225 372795586052919192 := approveClipFast 4000 1312 691 4225 75 940 3213 372795586052919192 (by decide +kernel)
theorem e21 : Band.Earn 4000 1212 606 4225 348044728607836344 := approveClipFast 4000 1212 606 4225 100 760 3306 348044728607836344 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,950000,4225,7,688,343,632,691,606,1212,6⟩,683,688,634,8,7,0,12339,183551,1771453,264501,1771453,265909,39703,⟨4875,6,667,79,65,105,12,169,33,4007000740017,610,181⟩,⟨32644,6,667,116,386,257,21,427,87,44,1120,317⟩,6220,1846,1586,177⟩
theorem ts6 : SoundFracSemi r6 2525 50250 7503 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2501 2525 50250 7503 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2501 2525 g0 g1 g0loss 127738876897379731392 372795586052919192 117560637031702739544 348044728607836344 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2501 2525 50250 7503 424200) 27 241101330531595484 := ⟨r6,56,345,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2525 262956243864766952 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2501 2525 50250 7503 424200) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2525 262956243864766952 7016223614720860 [⟨27,100000000,241101330531595484⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2501 2525 50250 7503 424200) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 424200) 27 241101330531595484 := ⟨r6,56,345,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 262956243864766952 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 424200) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2525 262956243864766952 14038745452866260 [⟨27,100000000,241101330531595484⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2501 2525 50250 7503 424200) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2501 2525 50250 7503 424200) 27 241101330531595484 := ⟨r6,56,345,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2525 262956243864766952 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2501 2525 50250 7503 424200) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2525 262956243864766952 21061267291011659 [⟨27,100000000,241101330531595484⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2501 2525 50250 7503 424200) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2501 2525 50250 7503 424200 262956243864766952 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨696900,143022153799320091,122742712291063620⟩,⟨606000,112216245005829033,153548621084554678⟩,⟨515100,67846048047259446,197918818043124265⟩,⟨446925,17078897734562917,248685968355820794⟩,⟨424200,2808622225616759,262956243864766952⟩]
theorem gate : doorsSemantic d0 2501 2525 50250 7503 stops := ⟨f0,f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨462336939518741151745,352433510125120513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2501 2525 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2525 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17995],[33052,31116],[52493,51754,47633],[62125,61600,58784,45531],[67378,66932,64571,54327,40288]],[(0,424200),(424200,47749),(471949,47749),(519698,47749),(567447,47749),(615196,47749),(662945,47749),(710694,47749),(758443,47749),(806192,286494),(1092686,2130979133)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2501 2525 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2501 2525 50250 7503 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2501to2525

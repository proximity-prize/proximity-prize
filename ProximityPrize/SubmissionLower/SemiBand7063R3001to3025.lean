import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3001to3025
theorem fp : FracPrice 3001 50750 9003 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1010000,588091,588091⟩
def g1 : Grid := ⟨3970,1180,2896,⟨1180919061,5364658106880,1816920726450,58831395280518624⟩,11880886930992⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5782,5405485,5443963⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3001 3025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3970 1308 725 1010000 129261514385758187304 := approveClipFast 3970 1308 725 1010000 18 936 3141 129261514385758187304 (by decide +kernel)
theorem e1 : Band.Earn 3970 1308 725 5782 552613273055936280 := approveClipFast 3970 1308 725 5782 18 936 3141 552613273055936280 (by decide +kernel)
theorem e2 : Band.Earn 3970 1180 590 1010000 118097336376140215104 := approveClipFast 3970 1180 590 1010000 98 762 3296 118097336376140215104 (by decide +kernel)
theorem e3 : Band.Earn 3970 1180 590 5782 512696812833817488 := approveClipFast 3970 1180 590 5782 99 762 3296 512696812833817488 (by decide +kernel)
def r0 : Suite := ⟨⟨3970,1308,1010000,5782,6,715,353,626,725,590,1180,6⟩,707,709,628,14,14,1,16303,171780,3596389,637995,6261444,1110774,197050,⟨2367,6,662,48,53,70,10,124,22,3005700450070,391,115⟩,⟨13339,6,662,69,296,157,17,277,55,27,688,191⟩,6333,1864,1187,93⟩
theorem ts0 : SoundFracSemi r0 3025 50750 9003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3001 3025 50750 9003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3001 3025 g0 g1 g0loss 129261514385758187304 552613273055936280 118097336376140215104 512696812833817488 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3001 3025 50750 9003 807675) 42 94565323816132630 := ⟨r0,89,362,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1759,722⟩) 3025 101275376352041615 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3001 3025 50750 9003 807675) := schedule (strip auxSeed0 empty ⟨1759,722⟩) 3025 101275376352041615 1924161917939223 [⟨42,100000000,94565323816132630⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3001 3025 50750 9003 807675) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 807675) 42 94565323816132630 := ⟨r0,89,362,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 101275376352041615 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 807675) := schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 101275376352041615 3848323835199911 [⟨42,100000000,94565323816132630⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 807675) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3001 3025 50750 9003 807675) 42 94565323816132630 := ⟨r0,89,362,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3025 101275376352041615 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3001 3025 50750 9003 807675) := schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3025 101275376352041615 5774227075462644 [⟨42,100000000,94565323816132630⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3001 3025 50750 9003 807675) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3001 3025 50750 9003 807675 101275376352041615 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched0_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched0_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5220,5180016,5216691⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3001 3025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 699 1010000 131450589045540579816 := approveClipFast 3970 1308 699 1010000 18 936 3141 131450589045540579816 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 699 5220 490815616187971656 := approveClipFast 3970 1308 699 5220 18 936 3141 490815616187971656 (by decide +kernel)
theorem e6 : Band.Earn 3970 1180 590 5220 446891920348756608 := approveClipFast 3970 1180 590 5220 99 762 3296 446891920348756608 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1010000,5220,6,703,354,626,699,590,1180,6⟩,696,697,628,12,12,1,16244,171153,2955961,524384,4540536,805486,142892,⟨2879,6,662,55,56,74,11,137,25,3006000520074,446,129⟩,⟨16229,6,662,77,316,157,19,304,61,29,763,213⟩,6511,1884,1244,105⟩
theorem ts1 : SoundFracSemi r1 3025 50750 9003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3001 3025 50750 9003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3001 3025 g0 g1 g0loss 131450589045540579816 490815616187971656 118097336376140215104 446891920348756608 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3001 3025 50750 9003 698775) 40 118815663785123230 := ⟨r1,77,349,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3025 125945108412844859 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3001 3025 50750 9003 698775) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3025 125945108412844859 2219705773415850 [⟨40,100000000,118815663785123230⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3001 3025 50750 9003 698775) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 698775) 40 118815663785123230 := ⟨r1,77,349,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 125945108412844859 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 698775) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 125945108412844859 4439411546048944 [⟨40,100000000,118815663785123230⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 698775) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3001 3025 50750 9003 698775) 40 118815663785123230 := ⟨r1,77,349,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3025 125945108412844859 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3001 3025 50750 9003 698775) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3025 125945108412844859 6661126102186684 [⟨40,100000000,118815663785123230⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3001 3025 50750 9003 698775) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3001 3025 50750 9003 698775 125945108412844859 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4940,5048540,5084163⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3001 3025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3970 1308 699 1010000 131596554061031057712 := approveClipFast 3970 1308 699 1010000 41 912 3164 131596554061031057712 (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 699 4940 455062143005924400 := approveClipFast 3970 1308 699 4940 42 912 3164 455062143005924400 (by decide +kernel)
theorem e9 : Band.Earn 3970 1180 590 4940 414106564662249408 := approveClipFast 3970 1180 590 4940 99 762 3296 414106564662249408 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1010000,4940,6,695,346,625,699,590,1180,6⟩,690,695,627,12,11,0,16632,175262,2737093,485557,2737093,534348,94792,⟨3110,6,662,56,60,79,11,130,28,4006500520079,439,135⟩,⟨17526,6,662,81,317,184,18,319,62,31,802,222⟩,4180,1308,1258,126⟩
theorem ts2 : SoundFracSemi r2 3025 50750 9003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3001 3025 50750 9003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3001 3025 g0 g1 g0loss 131596554061031057712 455062143005924400 118097336376140215104 414106564662249408 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3001 3025 50750 9003 635250) 37 136261893168791159 := ⟨r2,70,349,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3025 145145286362265287 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3001 3025 50750 9003 635250) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3025 145145286362265287 2788021971307658 [⟨37,100000000,136261893168791159⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3001 3025 50750 9003 635250) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 635250) 37 136261893168791159 := ⟨r2,70,349,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 145145286362265287 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 635250) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 145145286362265287 5576043941632149 [⟨37,100000000,136261893168791159⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 635250) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3001 3025 50750 9003 635250) 37 136261893168791159 := ⟨r2,70,349,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3025 145145286362265287 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3001 3025 50750 9003 635250) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3025 145145286362265287 8366589008762364 [⟨37,100000000,136261893168791159⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3001 3025 50750 9003 635250) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3001 3025 50750 9003 635250 145145286362265287 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def g2 : Grid := ⟨3970,1198,2899,⟨1213920000,5524800540000,1895431034400,60330645158400960⟩,12208920415488⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4741,4945659,4980460⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3001 3025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 691 1010000 132319266569200119888 := approveClipFast 3970 1308 691 1010000 48 905 3170 132319266569200119888 (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 691 4741 432168161079012408 := approveClipFast 3970 1308 691 4741 49 905 3170 432168161079012408 (by decide +kernel)
theorem e12 : Band.Earn 3970 1198 599 1010000 120609453991646848104 := approveClipFast 3970 1198 599 1010000 99 775 3286 120609453991646848104 (by decide +kernel)
theorem e13 : Band.Earn 3970 1198 599 4741 398842177466014128 := approveClipFast 3970 1198 599 4741 100 775 3286 398842177466014128 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1010000,4741,6,690,345,626,691,599,1198,6⟩,686,690,628,10,10,0,16778,176796,2493710,442381,2397390,425294,75446,⟨3413,6,662,65,55,86,11,145,27,3006000610086,508,149⟩,⟨19237,6,662,87,311,156,21,322,69,34,841,241⟩,4769,1400,1291,139⟩
theorem ts3 : SoundFracSemi r3 3025 50750 9003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3001 3025 50750 9003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3001 3025 g0 g2 g0loss 132319266569200119888 432168161079012408 120609453991646848104 398842177466014128 g0ok g2ok g0lossok fp e10 e11 e12 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3001 3025 50750 9003 580800) 36 160181127416248998 := ⟨r3,64,345,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3025 169779886449639638 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3001 3025 50750 9003 580800) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3025 169779886449639638 3020242465591255 [⟨36,100000000,160181127416248998⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3001 3025 50750 9003 580800) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 580800) 36 160181127416248998 := ⟨r3,64,345,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 169779886449639638 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 580800) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 169779886449639638 6040484930117452 [⟨36,100000000,160181127416248998⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 580800) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3001 3025 50750 9003 580800) 36 160181127416248998 := ⟨r3,64,345,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3025 169779886449639638 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3001 3025 50750 9003 580800) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3025 169779886449639638 9063460645742768 [⟨36,100000000,160181127416248998⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3001 3025 50750 9003 580800) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3001 3025 50750 9003 580800 169779886449639638 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4540,4832591,4866487⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3001 3025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 683 1010000 133048627661390192136 := approveClipFast 3970 1308 683 1010000 56 898 3177 133048627661390192136 (by decide +kernel)
theorem e15 : Band.Earn 3970 1308 683 4540 408755968561662912 := approveClipFast 3970 1308 683 4540 57 898 3177 408755968561662912 (by decide +kernel)
theorem e16 : Band.Earn 3970 1198 599 4540 374806269288208728 := approveClipFast 3970 1198 599 4540 100 775 3286 374806269288208728 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1010000,4540,6,683,342,625,683,599,1198,6⟩,679,683,627,9,9,0,16869,177766,2195770,389527,2128945,377672,66998,⟨3876,6,662,71,58,85,12,158,29,4006400650085,545,163⟩,⟨21847,6,662,94,322,176,21,345,72,36,906,258⟩,5252,1572,1347,144⟩
theorem ts4 : SoundFracSemi r4 3025 50750 9003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3001 3025 50750 9003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3001 3025 g0 g2 g0loss 133048627661390192136 408755968561662912 120609453991646848104 374806269288208728 g0ok g2ok g0lossok fp e14 e15 e12 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3001 3025 50750 9003 526350) 34 187368532327658829 := ⟨r4,58,341,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3025 198652749200686642 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3001 3025 50750 9003 526350) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3025 198652749200686642 3568147909261663 [⟨34,100000000,187368532327658829⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3001 3025 50750 9003 526350) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 526350) 34 187368532327658829 := ⟨r4,58,341,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 198652749200686642 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 526350) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 198652749200686642 7136295817265056 [⟨34,100000000,187368532327658829⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 526350) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3001 3025 50750 9003 526350) 34 187368532327658829 := ⟨r4,58,341,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3025 198652749200686642 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3001 3025 50750 9003 526350) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3025 198652749200686642 10707672818397864 [⟨34,100000000,187368532327658829⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3001 3025 50750 9003 526350) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3001 3025 50750 9003 526350 198652749200686642 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4385,4738322,4771464⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3001 3025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 675 1010000 133766479965763493352 := approveClipFast 3970 1308 675 1010000 61 893 3183 133766479965763493352 (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 675 4385 391112550732731328 := approveClipFast 3970 1308 675 4385 62 893 3183 391112550732731328 (by decide +kernel)
theorem e19 : Band.Earn 3970 1198 599 4385 356271116215771728 := approveClipFast 3970 1198 599 4385 100 775 3286 356271116215771728 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1010000,4385,6,678,341,625,675,599,1198,6⟩,674,678,627,9,8,0,16928,178392,1954666,346755,1908818,338622,60071,⟨4354,6,662,71,65,94,12,165,31,4007100660094,558,165⟩,⟨24542,6,662,101,331,168,23,374,75,36,977,275⟩,5440,1610,1403,150⟩
theorem ts5 : SoundFracSemi r5 3025 50750 9003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3001 3025 50750 9003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3001 3025 g0 g2 g0loss 133766479965763493352 391112550732731328 120609453991646848104 356271116215771728 g0ok g2ok g0lossok fp e17 e18 e12 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3001 3025 50750 9003 480975) 33 206244451563265276 := ⟨r5,53,337,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3025 218524591309580569 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3001 3025 50750 9003 480975) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3025 218524591309580569 3892335172236765 [⟨33,100000000,206244451563265276⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3001 3025 50750 9003 480975) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 480975) 33 206244451563265276 := ⟨r5,53,337,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 218524591309580569 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 480975) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 218524591309580569 7784670343100938 [⟨33,100000000,206244451563265276⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 480975) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3001 3025 50750 9003 480975) 33 206244451563265276 := ⟨r5,53,337,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3025 218524591309580569 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3001 3025 50750 9003 480975) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3025 218524591309580569 11680527989232862 [⟨33,100000000,206244451563265276⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3001 3025 50750 9003 480975) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3001 3025 50750 9003 480975 218524591309580569 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4227,4635114,4667432⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3001 3025 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 669 1010000 134326977766075797480 := approveClipFast 3970 1308 669 1010000 69 885 3191 134326977766075797480 (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 669 4227 372272755233473064 := approveClipFast 3970 1308 669 4227 70 885 3191 372272755233473064 (by decide +kernel)
theorem e22 : Band.Earn 3970 1180 590 4227 330620998217679288 := approveClipFast 3970 1180 590 4227 99 762 3296 330620998217679288 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1010000,4227,6,672,338,624,669,590,1180,6⟩,668,672,626,8,7,0,17020,179357,1727776,306505,1698510,301314,53452,⟨4926,6,662,79,66,106,12,171,34,4007100740106,612,181⟩,⟨27765,6,662,111,329,165,25,381,84,41,1044,304⟩,6150,1820,1465,156⟩
theorem ts6 : SoundFracSemi r6 3025 50750 9003 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3001 3025 50750 9003 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3001 3025 g0 g1 g0loss 134326977766075797480 372272755233473064 118097336376140215104 330620998217679288 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3001 3025 50750 9003 435600) 32 246010188746130702 := ⟨r6,48,334,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3025 259409644697268745 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3001 3025 50750 9003 435600) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3025 259409644697268745 4257014820647072 [⟨32,100000000,246010188746130702⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3001 3025 50750 9003 435600) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 435600) 32 246010188746130702 := ⟨r6,48,334,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 259409644697268745 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 435600) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3025 259409644697268745 8514029639792951 [⟨32,100000000,246010188746130702⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3001 3025 50750 9003 435600) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3001 3025 50750 9003 435600) 32 246010188746130702 := ⟨r6,48,334,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3025 259409644697268745 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3001 3025 50750 9003 435600) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3025 259409644697268745 12774896961037605 [⟨32,100000000,246010188746130702⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3001 3025 50750 9003 435600) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3001 3025 50750 9003 435600 259409644697268745 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨807675,164556927528998096,101275376352041615⟩,⟨698775,139887195468194852,125945108412844859⟩,⟨635250,120687017518774424,145145286362265287⟩,⟨580800,96052417431400073,169779886449639638⟩,⟨526350,67179554680353069,198652749200686642⟩,⟨480975,47307712571459142,218524591309580569⟩,⟨435600,6422659183770966,259409644697268745⟩]
theorem gate : doorsSemantic d0 3001 3025 50750 9003 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨459091472034860061697,351029110325104513,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3001 3025 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3025 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[23843],[46629,44403],[52442,50706,34858],[59112,57758,47098,39514],[63806,62649,54016,48593,37464],[67037,65991,58387,53850,45452,34458],[70781,69844,63192,59383,52786,45464,37482]],[(0,435600),(435600,47749),(483349,47749),(531098,47749),(578847,1953),(580800,45796),(626596,8654),(635250,39095),(674345,24430),(698775,23319),(722094,24430),(746524,23319),(769843,37832),(807675,9917),(817592,37832),(855424,9917),(865341,47749),(913090,143247),(1056337,2130994880)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3001 3025 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3001 3025 50750 9003 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3001to3025

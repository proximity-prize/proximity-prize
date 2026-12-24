import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3251to3275
theorem fp : FracPrice 3251 51000 9753 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1100000,588127,588127⟩
def g1 : Grid := ⟨3970,1194,2899,⟨1206555896,5489027399830,1877808719280,59996385921239664⟩,12142280062848⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5296,5598107,5635048⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3251 3275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3970 1308 707 1100000 142529184668415159288 := approveClipFast 3970 1308 707 1100000 74 933 3168 142529184668415159288 (by decide +kernel)
theorem e1 : Band.Earn 3970 1308 707 5296 497908989283326840 := approveClipFast 3970 1308 707 5296 74 933 3168 497908989283326840 (by decide +kernel)
theorem e2 : Band.Earn 3970 1194 597 1100000 130764386243764472040 := approveClipFast 3970 1194 597 1100000 99 754 3286 130764386243764472040 (by decide +kernel)
theorem e3 : Band.Earn 3970 1194 597 5296 463149399737687400 := approveClipFast 3970 1194 597 5296 99 754 3286 463149399737687400 (by decide +kernel)
def r0 : Suite := ⟨⟨3970,1308,1100000,5296,6,699,346,624,707,597,1194,6⟩,691,693,626,12,12,1,19230,174357,3057311,584665,5573917,1065929,203843,⟨2784,6,662,55,54,72,11,112,31,3006200490015,406,131⟩,⟨14556,6,662,75,276,187,16,283,67,34,730,215⟩,6980,2252,1187,92⟩
theorem ts0 : SoundFracSemi r0 3275 51000 9753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3251 3275 51000 9753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3251 3275 g0 g1 g0loss 142529184668415159288 497908989283326840 130764386243764472040 463149399737687400 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3251 3275 51000 9753 736875) 42 109680773851093779 := ⟨r0,75,353,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1759,722⟩) 3275 116398385558563311 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3251 3275 51000 9753 736875) := schedule (strip auxSeed0 empty ⟨1759,722⟩) 3275 116398385558563311 1931342786964229 [⟨42,100000000,109680773851093779⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3251 3275 51000 9753 736875) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 736875) 42 109680773851093779 := ⟨r0,75,353,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 116398385558563311 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 736875) := schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 116398385558563311 3862685573247391 [⟨42,100000000,109680773851093779⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 736875) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3251 3275 51000 9753 736875) 42 109680773851093779 := ⟨r0,75,353,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3275 116398385558563311 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3251 3275 51000 9753 736875) := schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3275 116398385558563311 5795776181056600 [⟨42,100000000,109680773851093779⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3251 3275 51000 9753 736875) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3251 3275 51000 9753 736875 116398385558563311 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched0_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched0_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched0_2))⟩
def g2 : Grid := ⟨3970,1160,2893,⟨1144669351,5189254365190,1732058666100,57180471531052128⟩,11524004042712⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
theorem e6 : Band.Earn 3970 1160 580 1100000 125586548032091103144 := approveClipFast 3970 1160 580 1100000 99 754 3305 125586548032091103144 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,4859,5375354,5410650⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3251 3275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 695 1100000 143764352929309845168 := approveClipFast 3970 1308 695 1100000 74 933 3180 143764352929309845168 (by decide +kernel)
theorem e9 : Band.Earn 3970 1308 695 4859 446061397638035448 := approveClipFast 3970 1308 695 4859 74 933 3180 446061397638035448 (by decide +kernel)
theorem e10 : Band.Earn 3970 1160 580 4859 395307709206105744 := approveClipFast 3970 1160 580 4859 99 754 3305 395307709206105744 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1100000,4859,6,688,341,623,695,580,1160,6⟩,684,688,625,12,11,0,19474,176574,2739605,523909,2739605,543147,103868,⟨3107,6,662,56,60,91,10,132,28,4006500520014,441,135⟩,⟨16243,6,662,80,285,188,17,283,69,35,760,227⟩,4204,1308,1201,124⟩
theorem ts2 : SoundFracSemi r2 3275 51000 9753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3251 3275 51000 9753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3251 3275 g0 g2 g0loss 143764352929309845168 446061397638035448 125586548032091103144 395307709206105744 g0ok g2ok g0lossok fp e8 e9 e6 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3251 3275 51000 9753 638625) 39 134241316543367074 := ⟨r2,65,347,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3275 141925540895312649 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3251 3275 51000 9753 638625) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3275 141925540895312649 2399301108799453 [⟨39,100000000,134241316543367074⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3251 3275 51000 9753 638625) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 638625) 39 134241316543367074 := ⟨r2,65,347,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 141925540895312649 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 638625) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 141925540895312649 4798602216752817 [⟨39,100000000,134241316543367074⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 638625) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3251 3275 51000 9753 638625) 39 134241316543367074 := ⟨r2,65,347,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3275 141925540895312649 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3251 3275 51000 9753 638625) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3275 141925540895312649 7200074637926048 [⟨39,100000000,134241316543367074⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3251 3275 51000 9753 638625) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3251 3275 51000 9753 638625 141925540895312649 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4678,5270906,5305432⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3251 3275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 687 1100000 144570880710297514872 := approveClipFast 3970 1308 687 1100000 74 933 3188 144570880710297514872 (by decide +kernel)
theorem e12 : Band.Earn 3970 1308 687 4678 425161391086408680 := approveClipFast 3970 1308 687 4678 99 933 3188 425161391086408680 (by decide +kernel)
theorem e13 : Band.Earn 3970 1194 597 4678 389589638953394520 := approveClipFast 3970 1194 597 4678 99 754 3286 389589638953394520 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1100000,4678,6,683,340,624,687,597,1194,6⟩,679,683,626,10,10,0,19642,178107,2423756,463507,2423756,483833,92526,⟨3512,6,662,65,57,89,11,134,31,4006400590015,485,151⟩,⟨18360,6,662,85,304,212,17,312,71,36,819,239⟩,4719,1470,1253,130⟩
theorem ts3 : SoundFracSemi r3 3275 51000 9753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3251 3275 51000 9753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3251 3275 g0 g1 g0loss 144570880710297514872 425161391086408680 130764386243764472040 389589638953394520 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3251 3275 51000 9753 579675) 37 159136629110083875 := ⟨r3,59,343,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3275 168052052284265653 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3251 3275 51000 9753 579675) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3275 168052052284265653 2798426719696111 [⟨37,100000000,159136629110083875⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3251 3275 51000 9753 579675) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 579675) 37 159136629110083875 := ⟨r3,59,343,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 168052052284265653 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 579675) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 168052052284265653 5596853438405385 [⟨37,100000000,159136629110083875⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 579675) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3251 3275 51000 9753 579675) 37 159136629110083875 := ⟨r3,59,343,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3275 168052052284265653 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3251 3275 51000 9753 579675) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3275 168052052284265653 8397812669982269 [⟨37,100000000,159136629110083875⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3251 3275 51000 9753 579675) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3251 3275 51000 9753 579675 168052052284265653 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4482,5148291,5181912⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3251 3275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 679 1100000 145332108293123754864 := approveClipFast 3970 1308 679 1100000 99 933 3196 145332108293123754864 (by decide +kernel)
theorem e15 : Band.Earn 3970 1308 679 4482 402398010192012336 := approveClipFast 3970 1308 679 4482 99 933 3196 402398010192012336 (by decide +kernel)
theorem e16 : Band.Earn 3970 1194 597 4482 366260006083295160 := approveClipFast 3970 1194 597 4482 99 754 3286 366260006083295160 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1100000,4482,6,676,337,623,679,597,1194,6⟩,672,676,625,9,8,0,19748,179070,2112164,403920,2112164,425210,81315,⟨4029,6,662,71,60,101,11,151,31,4006500660015,544,163⟩,⟨21069,6,662,97,285,219,18,326,74,37,905,266⟩,5410,1622,1314,136⟩
theorem ts4 : SoundFracSemi r4 3275 51000 9753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3251 3275 51000 9753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3251 3275 g0 g1 g0loss 145332108293123754864 402398010192012336 130764386243764472040 366260006083295160 g0ok g1ok g0lossok fp e14 e15 e2 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3251 3275 51000 9753 520725) 36 190831139448278779 := ⟨r4,53,339,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3275 200464573323752807 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3251 3275 51000 9753 520725) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3275 200464573323752807 3031513848403154 [⟨36,100000000,190831139448278779⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3251 3275 51000 9753 520725) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 520725) 36 190831139448278779 := ⟨r4,53,339,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 200464573323752807 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 520725) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 200464573323752807 6063027695737277 [⟨36,100000000,190831139448278779⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 520725) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3251 3275 51000 9753 520725) 36 190831139448278779 := ⟨r4,53,339,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3275 200464573323752807 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3251 3275 51000 9753 520725) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3275 200464573323752807 9097284994516950 [⟨36,100000000,190831139448278779⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3251 3275 51000 9753 520725) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3251 3275 51000 9753 520725 200464573323752807 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4302,5025846,5058563⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3251 3275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 671 1100000 146160982920631891536 := approveClipFast 3970 1308 671 1100000 99 933 3204 146160982920631891536 (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 671 4302 381423297717322416 := approveClipFast 3970 1308 671 4302 99 933 3204 381423297717322416 (by decide +kernel)
theorem e19 : Band.Earn 3970 1194 597 4302 344834833039326360 := approveClipFast 3970 1194 597 4302 99 754 3286 344834833039326360 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1100000,4302,6,670,335,623,671,597,1194,6⟩,666,670,625,8,7,0,19885,180317,1818886,347835,1818886,369372,70637,⟨4679,6,662,79,62,101,12,163,34,4007000720016,592,181⟩,⟨24466,6,662,107,294,231,19,354,79,39,993,291⟩,6026,1844,1387,143⟩
theorem ts5 : SoundFracSemi r5 3275 51000 9753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3251 3275 51000 9753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3251 3275 g0 g1 g0loss 146160982920631891536 381423297717322416 130764386243764472040 344834833039326360 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3251 3275 51000 9753 461775) 34 233573837163100716 := ⟨r5,47,335,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3275 244898964966166298 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3251 3275 51000 9753 461775) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3275 244898964966166298 3581464045788104 [⟨34,100000000,233573837163100716⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3251 3275 51000 9753 461775) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 461775) 34 233573837163100716 := ⟨r5,47,335,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 244898964966166298 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 461775) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 244898964966166298 7162928090313242 [⟨34,100000000,233573837163100716⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 461775) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3251 3275 51000 9753 461775) 34 233573837163100716 := ⟨r5,47,335,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3275 244898964966166298 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3251 3275 51000 9753 461775) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3275 244898964966166298 10747633278770078 [⟨34,100000000,233573837163100716⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3251 3275 51000 9753 461775) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3251 3275 51000 9753 461775 244898964966166298 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4217,4964392,4996655⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3251 3275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 667 1100000 146570288235698838672 := approveClipFast 3970 1308 667 1100000 99 933 3208 146570288235698838672 (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 667 4217 371486698978966056 := approveClipFast 3970 1308 667 4217 99 933 3208 371486698978966056 (by decide +kernel)
theorem e22 : Band.Earn 3970 1194 597 4217 334717390213007760 := approveClipFast 3970 1194 597 4217 99 754 3286 334717390213007760 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1100000,4217,6,667,334,623,667,597,1194,6⟩,663,667,625,8,7,0,19954,180941,1674613,320245,1674613,342870,65568,⟨5082,6,662,79,68,109,12,168,35,4007600720017,597,183⟩,⟨26573,6,662,109,320,251,19,370,82,40,1021,298⟩,6093,1868,1431,147⟩
theorem ts6 : SoundFracSemi r6 3275 51000 9753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3251 3275 51000 9753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3251 3275 g0 g1 g0loss 146570288235698838672 371486698978966056 130764386243764472040 334717390213007760 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3251 3275 51000 9753 432300) 33 250997407946264331 := ⟨r6,44,333,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3275 263322145998096340 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3251 3275 51000 9753 432300) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3275 263322145998096340 3906861158232368 [⟨33,100000000,250997407946264331⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3251 3275 51000 9753 432300) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 432300) 33 250997407946264331 := ⟨r6,44,333,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 263322145998096340 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 432300) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3275 263322145998096340 7813722315087021 [⟨33,100000000,250997407946264331⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3251 3275 51000 9753 432300) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3251 3275 51000 9753 432300) 33 250997407946264331 := ⟨r6,44,333,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3275 263322145998096340 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3251 3275 51000 9753 432300) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3275 263322145998096340 11724119092898104 [⟨33,100000000,250997407946264331⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3251 3275 51000 9753 432300) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3251 3275 51000 9753 432300 263322145998096340 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨736875,149433918322476400,116398385558563311⟩,⟨638625,123906762985727062,141925540895312649⟩,⟨579675,97780251596774058,168052052284265653⟩,⟨520725,65367730557286904,200464573323752807⟩,⟨461775,20933338914873413,244898964966166298⟩,⟨432300,2510157882943371,263322145998096340⟩]
theorem gate : doorsSemantic d0 3251 3275 51000 9753 stops := ⟨f0,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨460804776773117397697,352338976332946513,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3251 3275 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3275 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[17344],[35428,33940],[51899,51223,45603],[59391,58876,54789,41025],[64290,63851,60429,50016,38163],[68449,68062,65078,56461,47962,37867]],[(0,432300),(432300,29475),(461775,18274),(480049,47749),(527798,47749),(575547,4128),(579675,43621),(623296,47749),(671045,51877),(722922,13953),(736875,29668),(766543,18081),(784624,29668),(814292,47749),(862041,47749),(909790,190996),(1100786,2130949306)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3251 3275 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3251 3275 51000 9753 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3251to3275

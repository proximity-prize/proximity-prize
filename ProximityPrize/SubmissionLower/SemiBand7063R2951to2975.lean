import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2951to2975
theorem fp : FracPrice 2951 50700 8853 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1020000,588249,588249⟩
def g1 : Grid := ⟨3970,1196,2898,⟨1210235773,5506900711264,1886607307962,60163437692384736⟩,12165680658600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3970 1196 598 1020000 121523711897852080848 := approveClipFast 3970 1196 598 1020000 99 773 3285 121523711897852080848 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5250,5116645,5153425⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2951 2975 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 707 1020000 132137259750708938640 := approveClipFast 3970 1308 707 1020000 26 931 3168 132137259750708938640 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 707 5250 491883741695608992 := approveClipFast 3970 1308 707 5250 27 931 3168 491883741695608992 (by decide +kernel)
theorem e6 : Band.Earn 3970 1196 598 5250 458678749026945240 := approveClipFast 3970 1196 598 5250 100 773 3285 458678749026945240 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1020000,5250,6,704,351,626,707,598,1196,6⟩,696,698,628,12,11,1,15915,173034,2939191,513228,5164476,901797,157467,⟨2896,6,662,55,56,74,11,129,26,3006000520074,438,129⟩,⟨16582,6,662,80,296,174,18,312,60,29,789,218⟩,7299,2150,1261,100⟩
theorem ts1 : SoundFracSemi r1 2975 50700 8853 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2951 2975 50700 8853 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2951 2975 g0 g1 g0loss 132137259750708938640 491883741695608992 121523711897852080848 458678749026945240 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2951 2975 50700 8853 696150) 39 116434445614235851 := ⟨r1,78,353,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 2975 124085678404459416 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2951 2975 50700 8853 696150) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 2975 124085678404459416 2388598177311691 [⟨39,100000000,116434445614235851⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2951 2975 50700 8853 696150) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 696150) 39 116434445614235851 := ⟨r1,78,353,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 124085678404459416 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 696150) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 124085678404459416 4777196353781068 [⟨39,100000000,116434445614235851⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 696150) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2951 2975 50700 8853 696150) 39 116434445614235851 := ⟨r1,78,353,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2975 124085678404459416 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2951 2975 50700 8853 696150) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2975 124085678404459416 7167956157559466 [⟨39,100000000,116434445614235851⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2951 2975 50700 8853 696150) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2951 2975 50700 8853 696150 124085678404459416 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def g2 : Grid := ⟨3970,1204,2901,⟨1224998721,5578658962200,1922053243950,60833200292017632⟩,12329140863492⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4761,4883708,4918594⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2951 2975 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 693 1020000 133459289438848442424 := approveClipFast 3970 1308 693 1020000 49 909 3182 133459289438848442424 (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 693 4761 434063280075677568 := approveClipFast 3970 1308 693 4761 51 909 3182 434063280075677568 (by decide +kernel)
theorem e12 : Band.Earn 3970 1204 602 1020000 122649386797461399696 := approveClipFast 3970 1204 602 1020000 100 780 3280 122649386797461399696 (by decide +kernel)
theorem e13 : Band.Earn 3970 1204 602 4761 403919134876301256 := approveClipFast 3970 1204 602 4761 100 780 3280 403919134876301256 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1020000,4761,6,691,345,626,693,602,1204,6⟩,687,691,628,11,10,0,16260,176796,2506662,437701,2372813,414329,72348,⟨3395,6,662,60,61,75,12,140,28,4006600560075,473,143⟩,⟨19443,6,662,87,317,157,21,325,68,34,844,240⟩,4319,1308,1301,143⟩
theorem ts3 : SoundFracSemi r3 2975 50700 8853 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2951 2975 50700 8853 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2951 2975 g0 g2 g0loss 133459289438848442424 434063280075677568 122649386797461399696 403919134876301256 g0ok g2ok g0lossok fp e10 e11 e12 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2951 2975 50700 8853 580125) 35 153011825916844212 := ⟨r3,65,346,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 2975 163399396234428160 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2951 2975 50700 8853 580125) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 2975 163399396234428160 3276540709618232 [⟨35,100000000,153011825916844212⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2951 2975 50700 8853 580125) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 580125) 35 153011825916844212 := ⟨r3,65,346,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 163399396234428160 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 580125) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 163399396234428160 6553081418081026 [⟨35,100000000,153011825916844212⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 580125) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2951 2975 50700 8853 580125) 35 153011825916844212 := ⟨r3,65,346,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2975 163399396234428160 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2951 2975 50700 8853 580125) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2975 163399396234428160 9832587321755098 [⟨35,100000000,153011825916844212⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2951 2975 50700 8853 580125) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2951 2975 50700 8853 580125 163399396234428160 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4525,4753280,4787106⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2951 2975 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 683 1020000 134367806124030339720 := approveClipFast 3970 1308 683 1020000 56 902 3192 134367806124030339720 (by decide +kernel)
theorem e15 : Band.Earn 3970 1308 683 4525 406759491803090592 := approveClipFast 3970 1308 683 4525 57 902 3192 406759491803090592 (by decide +kernel)
theorem e16 : Band.Earn 3970 1204 602 4525 375502249425318696 := approveClipFast 3970 1204 602 4525 100 780 3280 375502249425318696 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1020000,4525,6,684,343,626,683,602,1204,6⟩,680,684,628,9,9,0,16375,178050,2164704,377990,2065889,360736,62990,⟨3932,6,662,71,58,86,12,151,31,4006500650086,538,163⟩,⟨22514,6,662,94,338,181,21,355,72,36,916,258⟩,5093,1544,1365,149⟩
theorem ts4 : SoundFracSemi r4 2975 50700 8853 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2951 2975 50700 8853 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2951 2975 g0 g2 g0loss 134367806124030339720 406759491803090592 122649386797461399696 375502249425318696 g0ok g2ok g0lossok fp e14 e15 e12 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2951 2975 50700 8853 517650) 34 189029704504487414 := ⟨r4,58,341,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 2975 200305748335556140 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2951 2975 50700 8853 517650) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 2975 200305748335556140 3565487658261183 [⟨34,100000000,189029704504487414⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2951 2975 50700 8853 517650) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 517650) 34 189029704504487414 := ⟨r4,58,341,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 200305748335556140 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 517650) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 200305748335556140 7130975315265034 [⟨34,100000000,189029704504487414⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 517650) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2951 2975 50700 8853 517650) 34 189029704504487414 := ⟨r4,58,341,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2975 200305748335556140 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2951 2975 50700 8853 517650) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2975 200305748335556140 10699689657931332 [⟨34,100000000,189029704504487414⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2951 2975 50700 8853 517650) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2951 2975 50700 8853 517650 200305748335556140 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def g3 : Grid := ⟨3970,1186,2897,⟨1191880008,5417799661494,1842865331472,59329738698733008⟩,11989807919640⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed5 : Seed := ⟨g0,4351,4648058,4681028⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2951 2975 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 677 1020000 134941653309070108008 := approveClipFast 3970 1308 677 1020000 67 891 3198 134941653309070108008 (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 677 4351 386012803372747128 := approveClipFast 3970 1308 677 4351 67 891 3198 386012803372747128 (by decide +kernel)
theorem e19 : Band.Earn 3970 1186 593 1020000 120114659122699854096 := approveClipFast 3970 1186 593 1020000 98 767 3290 120114659122699854096 (by decide +kernel)
theorem e20 : Band.Earn 3970 1186 593 4351 347497958903537304 := approveClipFast 3970 1186 593 4351 99 767 3290 347497958903537304 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1020000,4351,6,678,340,625,677,593,1186,6⟩,674,678,627,8,8,0,16464,179018,1929930,336995,1855043,323919,56561,⟨4410,6,662,78,59,96,12,159,32,4006500720096,588,177⟩,⟨25253,6,662,102,339,161,24,361,80,39,970,282⟩,5727,1724,1417,155⟩
theorem ts5 : SoundFracSemi r5 2975 50700 8853 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2951 2975 50700 8853 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2951 2975 g0 g3 g0loss 134941653309070108008 386012803372747128 120114659122699854096 347497958903537304 g0ok g3ok g0lossok fp e17 e18 e19 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2951 2975 50700 8853 473025) 32 220963122628620069 := ⟨r5,53,338,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 2975 234352840594830624 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2951 2975 50700 8853 473025) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 2975 234352840594830624 4253840981382648 [⟨32,100000000,220963122628620069⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2951 2975 50700 8853 473025) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 473025) 32 220963122628620069 := ⟨r5,53,338,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 234352840594830624 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 473025) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 234352840594830624 8507681961265223 [⟨32,100000000,220963122628620069⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 473025) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2951 2975 50700 8853 473025) 32 220963122628620069 := ⟨r5,53,338,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2975 234352840594830624 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2951 2975 50700 8853 473025) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2975 234352840594830624 12765372570993846 [⟨32,100000000,220963122628620069⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2951 2975 50700 8853 473025) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2951 2975 50700 8853 473025 234352840594830624 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4227,4567787,4600104⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2951 2975 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 671 1020000 135504469404839890368 := approveClipFast 3970 1308 671 1020000 75 883 3204 135504469404839890368 (by decide +kernel)
theorem e22 : Band.Earn 3970 1308 671 4227 371700637571843280 := approveClipFast 3970 1308 671 4227 76 883 3204 371700637571843280 (by decide +kernel)
theorem e23 : Band.Earn 3970 1204 602 4227 339619911016874616 := approveClipFast 3970 1204 602 4227 100 780 3280 339619911016874616 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1020000,4227,6,673,338,625,671,602,1204,6⟩,669,673,627,8,7,0,16578,180269,1705055,297728,1653137,288663,50405,⟨4991,6,662,79,67,95,13,165,35,4007500720095,594,183⟩,⟨28583,6,662,111,344,169,25,398,81,41,1061,301⟩,5866,1808,1486,162⟩
theorem ts6 : SoundFracSemi r6 2975 50700 8853 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2951 2975 50700 8853 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2951 2975 g0 g2 g0loss 135504469404839890368 371700637571843280 122649386797461399696 339619911016874616 g0ok g2ok g0lossok fp e21 e22 e12 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2951 2975 50700 8853 428400) 31 248055997457711445 := ⟨r6,48,335,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 2975 262707293184575213 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2951 2975 50700 8853 428400) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 2975 262707293184575213 4665230815061896 [⟨31,100000000,248055997457711445⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2951 2975 50700 8853 428400) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 428400) 31 248055997457711445 := ⟨r6,48,335,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 262707293184575213 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 428400) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2975 262707293184575213 9330461628478647 [⟨31,100000000,248055997457711445⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2951 2975 50700 8853 428400) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2951 2975 50700 8853 428400) 31 248055997457711445 := ⟨r6,48,335,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2975 262707293184575213 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2951 2975 50700 8853 428400) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2975 262707293184575213 13999914370233332 [⟨31,100000000,248055997457711445⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2951 2975 50700 8853 428400) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2951 2975 50700 8853 428400 262707293184575213 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨696150,141746625476580295,124085678404459416⟩,⟨580125,102432907646611551,163399396234428160⟩,⟨517650,65526555545483571,200305748335556140⟩,⟨473025,31479463286209087,234352840594830624⟩,⟨428400,3125010696464498,262707293184575213⟩]
theorem gate : doorsSemantic d0 2951 2975 50700 8853 stops := ⟨f1,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨458749194029897714497,350767429893176113,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 2951 2975 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2975 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[18705],[40686,39284],[52019,51175,41771],[60413,59790,53424,42915],[67351,66850,61922,54721,43834]],[(0,428400),(428400,47749),(476149,47749),(523898,47749),(571647,47749),(619396,47749),(667145,29005),(696150,18744),(714894,29005),(743899,18744),(762643,29005),(791648,18744),(810392,47749),(858141,47749),(905890,190996),(1096886,2130953656)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2951 2975 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2951 2975 50700 8853 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2951to2975

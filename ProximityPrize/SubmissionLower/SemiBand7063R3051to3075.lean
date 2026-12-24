import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3051to3075
theorem fp : FracPrice 3051 50800 9153 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1030000,588111,588111⟩
def g1 : Grid := ⟨3970,1188,2898,⟨1195542425,5435566736600,1851563574630,59496166231145952⟩,12032734213800⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5776,5483436,5521897⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3051 3075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3970 1308 727 1030000 131662764260341552008 := approveClipFast 3970 1308 727 1030000 26 927 3149 131662764260341552008 (by decide +kernel)
theorem e1 : Band.Earn 3970 1308 727 5776 551046875968687752 := approveClipFast 3970 1308 727 5776 26 927 3149 551046875968687752 (by decide +kernel)
theorem e2 : Band.Earn 3970 1188 594 1030000 121578548802496801704 := approveClipFast 3970 1188 594 1030000 99 769 3291 121578548802496801704 (by decide +kernel)
theorem e3 : Band.Earn 3970 1188 594 5776 516715068349427112 := approveClipFast 3970 1188 594 5776 99 769 3291 516715068349427112 (by decide +kernel)
def r0 : Suite := ⟨⟨3970,1308,1030000,5776,6,714,351,626,727,594,1188,6⟩,706,708,628,14,14,1,16940,173034,3614595,651267,6333875,1141219,205621,⟨2355,6,662,48,53,72,10,117,24,3005900440069,378,115⟩,⟨13067,6,662,69,284,157,17,276,55,27,687,191⟩,6144,1870,1174,92⟩
theorem ts0 : SoundFracSemi r0 3075 50800 9153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3051 3075 50800 9153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3051 3075 g0 g1 g0loss 131662764260341552008 551046875968687752 121578548802496801704 516715068349427112 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3051 3075 50800 9153 811800) 42 92594582599326142 := ⟨r0,88,363,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1759,722⟩) 3075 99306145843174553 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3051 3075 50800 9153 811800) := schedule (strip auxSeed0 empty ⟨1759,722⟩) 3075 99306145843174553 1925597021741427 [⟨42,100000000,92594582599326142⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3051 3075 50800 9153 811800) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 811800) 42 92594582599326142 := ⟨r0,88,363,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 99306145843174553 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 811800) := schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 99306145843174553 3851194042803812 [⟨42,100000000,92594582599326142⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 811800) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3051 3075 50800 9153 811800) 42 92594582599326142 := ⟨r0,88,363,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3075 99306145843174553 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3051 3075 50800 9153 811800) := schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3075 99306145843174553 5778533685604715 [⟨42,100000000,92594582599326142⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3051 3075 50800 9153 811800) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3051 3075 50800 9153 811800 99306145843174553 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched0_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched0_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5214,5253708,5290362⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3051 3075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 701 1030000 133951192000491674592 := approveClipFast 3970 1308 701 1030000 26 927 3149 133951192000491674592 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 701 5214 489577892128358544 := approveClipFast 3970 1308 701 5214 26 927 3149 489577892128358544 (by decide +kernel)
theorem e6 : Band.Earn 3970 1188 594 5214 450287460171342216 := approveClipFast 3970 1188 594 5214 99 769 3291 450287460171342216 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1030000,5214,6,701,351,625,701,594,1188,6⟩,694,695,627,12,12,1,16852,172132,2961307,533560,4573018,823953,148457,⟨2874,6,662,55,56,73,11,128,26,3006000520073,437,129⟩,⟨15950,6,662,77,305,154,19,301,60,29,760,212⟩,6400,1890,1233,104⟩
theorem ts1 : SoundFracSemi r1 3075 50800 9153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3051 3075 50800 9153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3051 3075 g0 g1 g0loss 133951192000491674592 489577892128358544 121578548802496801704 450287460171342216 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3051 3075 50800 9153 701100) 40 117323288962342894 := ⟨r1,76,350,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3075 124457840103422399 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3051 3075 50800 9153 701100) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3075 124457840103422399 2221361303631631 [⟨40,100000000,117323288962342894⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3051 3075 50800 9153 701100) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 701100) 40 117323288962342894 := ⟨r1,76,350,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 124457840103422399 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 701100) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 124457840103422399 4442722606479921 [⟨40,100000000,117323288962342894⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 701100) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3051 3075 50800 9153 701100) 40 117323288962342894 := ⟨r1,76,350,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3075 124457840103422399 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3051 3075 50800 9153 701100) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3075 124457840103422399 6666094191050247 [⟨40,100000000,117323288962342894⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3051 3075 50800 9153 701100) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3051 3075 50800 9153 701100 124457840103422399 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4934,5119725,5155325⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3051 3075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3970 1308 697 1030000 134382739205227730760 := approveClipFast 3970 1308 697 1030000 41 912 3164 134382739205227730760 (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 697 4934 455043779584193376 := approveClipFast 3970 1308 697 4934 42 912 3164 455043779584193376 (by decide +kernel)
theorem e9 : Band.Earn 3970 1188 594 4934 417191854673363976 := approveClipFast 3970 1188 594 4934 99 769 3291 417191854673363976 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1030000,4934,6,694,346,625,697,594,1188,6⟩,690,694,627,12,11,0,17157,175262,2781771,501211,2706689,487683,87869,⟨3060,6,662,56,59,78,11,141,26,4006400520078,450,133⟩,⟨16979,6,662,81,299,178,18,315,61,30,798,221⟩,4176,1308,1237,132⟩
theorem ts2 : SoundFracSemi r2 3075 50800 9153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3051 3075 50800 9153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3051 3075 g0 g1 g0loss 134382739205227730760 455043779584193376 121578548802496801704 417191854673363976 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3051 3075 50800 9153 636525) 38 137732569857411670 := ⟨r2,69,348,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3075 145977411638227892 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3051 3075 50800 9153 636525) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3075 145977411638227892 2580934311225672 [⟨38,100000000,137732569857411670⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3051 3075 50800 9153 636525) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 636525) 38 137732569857411670 := ⟨r2,69,348,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 145977411638227892 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 636525) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 145977411638227892 5161868621541204 [⟨38,100000000,137732569857411670⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 636525) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3051 3075 50800 9153 636525) 38 137732569857411670 := ⟨r2,69,348,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3075 145977411638227892 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3051 3075 50800 9153 636525) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3075 145977411638227892 7745138619015392 [⟨38,100000000,137732569857411670⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3051 3075 50800 9153 636525) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3051 3075 50800 9153 636525 145977411638227892 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def g2 : Grid := ⟨3970,1198,2899,⟨1213920000,5524800540000,1895431034400,60330645158400960⟩,12208920415488⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4732,5013222,5047984⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3051 3075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 687 1030000 135295634217462503904 := approveClipFast 3970 1308 687 1030000 48 905 3170 135295634217462503904 (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 687 4732 432447198798481344 := approveClipFast 3970 1308 687 4732 49 905 3170 432447198798481344 (by decide +kernel)
theorem e12 : Band.Earn 3970 1198 599 1030000 123001088625539968104 := approveClipFast 3970 1198 599 1030000 99 775 3286 123001088625539968104 (by decide +kernel)
theorem e13 : Band.Earn 3970 1198 599 4732 397765942771485528 := approveClipFast 3970 1198 599 4732 100 775 3286 397765942771485528 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1030000,4732,6,688,345,625,687,599,1198,6⟩,684,688,627,10,10,0,17218,175888,2468905,444840,2414928,435114,78397,⟨3447,6,662,65,56,87,11,142,28,3006200600087,499,151⟩,⟨19131,6,662,86,317,155,21,316,69,34,829,239⟩,4762,1442,1286,137⟩
theorem ts3 : SoundFracSemi r3 3075 50800 9153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3051 3075 50800 9153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3051 3075 g0 g2 g0loss 135295634217462503904 432447198798481344 123001088625539968104 397765942771485528 g0ok g2ok g0lossok fp e10 e11 e12 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3051 3075 50800 9153 581175) 36 160725506459820987 := ⟨r3,63,343,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3075 170331195294819398 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3051 3075 50800 9153 581175) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3075 170331195294819398 3022495062633913 [⟨36,100000000,160725506459820987⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3051 3075 50800 9153 581175) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 581175) 36 160725506459820987 := ⟨r3,63,343,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 170331195294819398 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 581175) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 170331195294819398 6044990124201975 [⟨36,100000000,160725506459820987⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 581175) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3051 3075 50800 9153 581175) 36 160725506459820987 := ⟨r3,63,343,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3075 170331195294819398 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3051 3075 50800 9153 581175) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3075 170331195294819398 9070220475418515 [⟨36,100000000,160725506459820987⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3051 3075 50800 9153 581175) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3051 3075 50800 9153 581175 170331195294819398 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def g3 : Grid := ⟨3970,1180,2896,⟨1180919061,5364658106880,1816920726450,58831395280518624⟩,11880886930992⟩
theorem g3ok : Ready g3 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4513,4886987,4920756⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3051 3075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 679 1030000 136045617078505131216 := approveClipFast 3970 1308 679 1030000 57 897 3178 136045617078505131216 (by decide +kernel)
theorem e15 : Band.Earn 3970 1308 679 4513 406608018522776568 := approveClipFast 3970 1308 679 4513 58 897 3178 406608018522776568 (by decide +kernel)
theorem e16 : Band.Earn 3970 1180 590 1030000 120439151383761175104 := approveClipFast 3970 1180 590 1030000 98 762 3296 120439151383761175104 (by decide +kernel)
theorem e17 : Band.Earn 3970 1180 590 4513 364108897240325928 := approveClipFast 3970 1180 590 4513 99 762 3296 364108897240325928 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1030000,4513,6,681,342,624,679,590,1180,6⟩,677,681,626,9,9,0,17313,176857,2169648,390921,2139508,385490,69456,⟨3923,6,662,71,58,86,12,151,31,4006500650086,538,163⟩,⟨21769,6,662,93,328,162,22,343,73,35,898,257⟩,5265,1596,1340,143⟩
theorem ts4 : SoundFracSemi r4 3075 50800 9153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3051 3075 50800 9153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3051 3075 g0 g3 g0loss 136045617078505131216 406608018522776568 120439151383761175104 364108897240325928 g0ok g3ok g0lossok fp e14 e15 e16 e17 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3051 3075 50800 9153 525825) 35 186773966717396717 := ⟨r4,57,339,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3075 197176571206964713 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3051 3075 50800 9153 525825) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3075 197176571206964713 3281430950094213 [⟨35,100000000,186773966717396717⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3051 3075 50800 9153 525825) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 525825) 35 186773966717396717 := ⟨r4,57,339,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 197176571206964713 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 525825) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 197176571206964713 6562861899031264 [⟨35,100000000,186773966717396717⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 525825) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3051 3075 50800 9153 525825) 35 186773966717396717 := ⟨r4,57,339,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3075 197176571206964713 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3051 3075 50800 9153 525825) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3075 197176571206964713 9847262468736583 [⟨35,100000000,186773966717396717⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3051 3075 50800 9153 525825) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3051 3075 50800 9153 525825 197176571206964713 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4360,4791273,4824288⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3051 3075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 669 1030000 136917770780603352456 := approveClipFast 3970 1308 669 1030000 57 897 3178 136917770780603352456 (by decide +kernel)
theorem e19 : Band.Earn 3970 1308 669 4360 389679215995939032 := approveClipFast 3970 1308 669 4360 58 897 3178 389679215995939032 (by decide +kernel)
theorem e20 : Band.Earn 3970 1180 590 4360 346194042168770208 := approveClipFast 3970 1180 590 4360 99 762 3296 346194042168770208 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1030000,4360,6,676,342,624,669,590,1180,6⟩,672,676,626,9,8,0,17313,176857,1921719,346249,1909247,344002,61981,⟨4429,6,662,72,65,85,13,159,32,4007100670085,558,167⟩,⟨24578,6,662,101,332,181,22,362,77,37,965,277⟩,5543,1660,1400,149⟩
theorem ts5 : SoundFracSemi r5 3075 50800 9153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3051 3075 50800 9153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3051 3075 g0 g3 g0loss 136917770780603352456 389679215995939032 120439151383761175104 346194042168770208 g0ok g3ok g0lossok fp e18 e19 e16 e20 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3051 3075 50800 9153 479700) 34 209185182101926608 := ⟨r5,52,334,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3075 220477575064929665 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3051 3075 50800 9153 479700) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3075 220477575064929665 3570809152363746 [⟨34,100000000,209185182101926608⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3051 3075 50800 9153 479700) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 479700) 34 209185182101926608 := ⟨r5,52,334,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 220477575064929665 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 479700) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 220477575064929665 7141618303468283 [⟨34,100000000,209185182101926608⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 479700) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3051 3075 50800 9153 479700) 34 209185182101926608 := ⟨r5,52,334,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3075 220477575064929665 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3051 3075 50800 9153 479700) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3075 220477575064929665 10715658956067033 [⟨34,100000000,209185182101926608⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3051 3075 50800 9153 479700) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3051 3075 50800 9153 479700 220477575064929665 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4221,4698302,4730587⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3051 3075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 669 1030000 137015815768514802360 := approveClipFast 3970 1308 669 1030000 75 879 3195 137015815768514802360 (by decide +kernel)
theorem e22 : Band.Earn 3970 1308 669 4221 371581304343001488 := approveClipFast 3970 1308 669 4221 76 879 3195 371581304343001488 (by decide +kernel)
theorem e23 : Band.Earn 3970 1188 594 4221 332916259244583672 := approveClipFast 3970 1188 594 4221 99 769 3291 332916259244583672 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1030000,4221,6,671,337,624,669,594,1188,6⟩,667,671,626,8,7,0,17617,179982,1709144,307948,1709144,308688,55618,⟨4980,6,662,79,67,107,12,168,34,4007300730107,603,183⟩,⟨27635,6,662,110,333,164,25,379,83,41,1036,301⟩,6158,1870,1460,155⟩
theorem ts6 : SoundFracSemi r6 3075 50800 9153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3051 3075 50800 9153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3051 3075 g0 g1 g0loss 137015815768514802360 371581304343001488 121578548802496801704 332916259244583672 g0ok g1ok g0lossok fp e21 e22 e2 e23 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3051 3075 50800 9153 433575) 32 247337698822039893 := ⟨r6,47,334,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3075 260746896389744111 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3051 3075 50800 9153 433575) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3075 260746896389744111 4260189843548310 [⟨32,100000000,247337698822039893⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3051 3075 50800 9153 433575) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 433575) 32 247337698822039893 := ⟨r6,47,334,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 260746896389744111 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 433575) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3075 260746896389744111 8520379685594308 [⟨32,100000000,247337698822039893⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3051 3075 50800 9153 433575) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3051 3075 50800 9153 433575) 32 247337698822039893 := ⟨r6,47,334,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3075 260746896389744111 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3051 3075 50800 9153 433575) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3075 260746896389744111 12784424903062972 [⟨32,100000000,247337698822039893⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3051 3075 50800 9153 433575) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3051 3075 50800 9153 433575 260746896389744111 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨811800,166526158037865158,99306145843174553⟩,⟨701100,141374463777617312,124457840103422399⟩,⟨636525,119854892242811819,145977411638227892⟩,⟨581175,95501108586220313,170331195294819398⟩,⟨525825,68655732674074998,197176571206964713⟩,⟨479700,45354728816110046,220477575064929665⟩,⟨433575,5085407491295600,260746896389744111⟩]
theorem gate : doorsSemantic d0 3051 3075 50800 9153 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨459433877687385448897,351290888346912913,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3051 3075 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3075 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22034],[45963,44167],[52812,51468,36762],[58983,57912,47536,38551],[63642,62725,54277,47868,37311],[67258,66438,59090,53839,46138,35794],[71045,70312,63875,59469,53416,46406,37717]],[(0,433575),(433575,47749),(481324,47749),(529073,47749),(576822,4353),(581175,43396),(624571,11954),(636525,35795),(672320,11954),(684274,35795),(720069,47749),(767818,47749),(815567,47749),(863316,190996),(1054312,2130997280)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3051 3075 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3051 3075 50800 9153 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3051to3075

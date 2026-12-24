import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3201to3225
theorem fp : FracPrice 3201 50950 9603 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1100000,588219,588219⟩
def g1 : Grid := ⟨3970,1160,2893,⟨1144669351,5189254365190,1732058666100,57180471531052128⟩,11524004042712⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5643,5671111,5709177⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3201 3225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3970 1308 709 1100000 142320355871778512640 := approveClipFast 3970 1308 709 1100000 74 933 3166 142320355871778512640 (by decide +kernel)
theorem e1 : Band.Earn 3970 1308 709 5643 541962703157801544 := approveClipFast 3970 1308 709 5643 74 933 3166 541962703157801544 (by decide +kernel)
theorem e2 : Band.Earn 3970 1160 580 1100000 125586548032091103144 := approveClipFast 3970 1160 580 1100000 99 754 3305 125586548032091103144 (by decide +kernel)
theorem e3 : Band.Earn 3970 1160 580 5643 484930810170403344 := approveClipFast 3970 1160 580 5643 99 754 3305 484930810170403344 (by decide +kernel)
def r0 : Suite := ⟨⟨3970,1308,1100000,5643,6,708,354,624,709,580,1160,6⟩,701,702,626,14,14,1,18144,169358,3532485,665799,5467038,1030421,194212,⟨2410,6,662,48,54,70,11,110,31,3006200430015,365,117⟩,⟨12782,6,662,68,284,196,15,272,66,33,677,200⟩,5231,1678,1148,97⟩
theorem ts0 : SoundFracSemi r0 3225 50950 9603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3201 3225 50950 9603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3201 3225 g0 g1 g0loss 142320355871778512640 541962703157801544 125586548032091103144 484930810170403344 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3201 3225 50950 9603 812700) 44 94468601821011829 := ⟨r0,84,354,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1759,722⟩) 3225 100926601817226089 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3201 3225 50950 9603 812700) := schedule (strip auxSeed0 empty ⟨1759,722⟩) 3225 100926601817226089 1683851852068459 [⟨44,100000000,94468601821011829⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1759,722⟩) 3201 3225 50950 9603 812700) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 812700) 44 94468601821011829 := ⟨r0,84,354,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 100926601817226089 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 812700) := schedule (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 100926601817226089 3367703703543125 [⟨44,100000000,94468601821011829⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 812700) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3201 3225 50950 9603 812700) 44 94468601821011829 := ⟨r0,84,354,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3225 100926601817226089 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3201 3225 50950 9603 812700) := schedule (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3225 100926601817226089 5053079402847180 [⟨44,100000000,94468601821011829⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2864,1046⟩ (finish auxSeed0)) 3201 3225 50950 9603 812700) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3201 3225 50950 9603 812700 100926601817226089 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched0_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched0_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5150,5452010,5488432⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3201 3225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 705 1100000 142737164777470161456 := approveClipFast 3970 1308 705 1100000 74 933 3170 142737164777470161456 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 705 5150 479837066024505456 := approveClipFast 3970 1308 705 5150 74 933 3170 479837066024505456 (by decide +kernel)
theorem e6 : Band.Earn 3970 1160 580 5150 428573426528313144 := approveClipFast 3970 1160 580 5150 99 754 3305 428573426528313144 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1100000,5150,6,697,345,624,705,580,1160,6⟩,690,691,626,12,12,1,18745,174982,2963516,558560,4651344,876680,165235,⟨2872,6,662,55,56,74,11,114,31,4006400490015,405,133⟩,⟨15236,6,662,76,290,196,16,290,68,34,743,218⟩,5999,1970,1197,101⟩
theorem ts1 : SoundFracSemi r1 3225 50950 9603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3201 3225 50950 9603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3201 3225 g0 g1 g0loss 142737164777470161456 479837066024505456 125586548032091103144 428573426528313144 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3201 3225 50950 9603 706275) 40 113747917947470138 := ⟨r1,73,352,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3225 120897800050759225 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3201 3225 50950 9603 706275) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3225 120897800050759225 2226331597332284 [⟨40,100000000,113747917947470138⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3201 3225 50950 9603 706275) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 706275) 40 113747917947470138 := ⟨r1,73,352,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 120897800050759225 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 706275) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 120897800050759225 4452663193879474 [⟨40,100000000,113747917947470138⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 706275) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3201 3225 50950 9603 706275) 40 113747917947470138 := ⟨r1,73,352,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3225 120897800050759225 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3201 3225 50950 9603 706275) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3225 120897800050759225 6681009570152047 [⟨40,100000000,113747917947470138⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3201 3225 50950 9603 706275) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3201 3225 50950 9603 706275 120897800050759225 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4879,5312715,5348093⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3201 3225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3970 1308 697 1100000 143560608535277547480 := approveClipFast 3970 1308 697 1100000 74 933 3178 143560608535277547480 (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 697 4879 447873852726078408 := approveClipFast 3970 1308 697 4879 74 933 3178 447873852726078408 (by decide +kernel)
theorem e9 : Band.Earn 3970 1160 580 4879 397594012802133744 := approveClipFast 3970 1160 580 4879 99 754 3305 397594012802133744 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,1100000,4879,6,690,342,624,697,580,1160,6⟩,686,690,626,12,11,0,18945,176857,2759899,520182,2759899,530961,100075,⟨3084,6,662,56,59,84,11,126,31,4006800500015,423,135⟩,⟨16360,6,662,80,289,211,16,291,69,34,768,227⟩,4014,1308,1208,127⟩
theorem ts2 : SoundFracSemi r2 3225 50950 9603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3201 3225 50950 9603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3201 3225 g0 g1 g0loss 143560608535277547480 447873852726078408 125586548032091103144 397594012802133744 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3201 3225 50950 9603 638550) 38 132029117025266556 := ⟨r2,66,348,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 3225 140291747845952605 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3201 3225 50950 9603 638550) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 3225 140291747845952605 2586709149172075 [⟨38,100000000,132029117025266556⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 3201 3225 50950 9603 638550) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 638550) 38 132029117025266556 := ⟨r2,66,348,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 140291747845952605 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 638550) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 140291747845952605 5173418297431974 [⟨38,100000000,132029117025266556⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 638550) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3201 3225 50950 9603 638550) 38 132029117025266556 := ⟨r2,66,348,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3225 140291747845952605 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3201 3225 50950 9603 638550) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3225 140291747845952605 7762468358948216 [⟨38,100000000,132029117025266556⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 3201 3225 50950 9603 638550) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3201 3225 50950 9603 638550 140291747845952605 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4668,5193064,5227545⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3201 3225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 689 1100000 144370515107675641824 := approveClipFast 3970 1308 689 1100000 74 933 3186 144370515107675641824 (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 689 4668 423346586864748768 := approveClipFast 3970 1308 689 4668 74 933 3186 423346586864748768 (by decide +kernel)
theorem e12 : Band.Earn 3970 1160 580 4668 373473509864038344 := approveClipFast 3970 1160 580 4668 99 754 3305 373473509864038344 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1100000,4668,6,683,339,623,689,580,1160,6⟩,679,683,625,10,10,0,19048,177822,2438923,459685,2438923,472343,89026,⟨3490,6,662,65,57,77,12,129,32,4006400590016,480,151⟩,⟨18513,6,662,86,300,214,17,303,72,36,816,242⟩,4664,1468,1257,132⟩
theorem ts3 : SoundFracSemi r3 3225 50950 9603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3201 3225 50950 9603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3201 3225 g0 g1 g0loss 144370515107675641824 423346586864748768 125586548032091103144 373473509864038344 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3201 3225 50950 9603 580500) 37 157207175295311946 := ⟨r3,60,344,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3225 166116187700647269 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3201 3225 50950 9603 580500) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3225 166116187700647269 2796344219633662 [⟨37,100000000,157207175295311946⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3201 3225 50950 9603 580500) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 580500) 37 157207175295311946 := ⟨r3,60,344,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 166116187700647269 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 580500) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 166116187700647269 5592688438281223 [⟨37,100000000,157207175295311946⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 580500) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3201 3225 50950 9603 580500) 37 157207175295311946 := ⟨r3,60,344,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3225 166116187700647269 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3201 3225 50950 9603 580500) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3225 166116187700647269 8391563285180953 [⟨37,100000000,157207175295311946⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3201 3225 50950 9603 580500) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3201 3225 50950 9603 580500 166116187700647269 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def g2 : Grid := ⟨3970,1194,2899,⟨1206555896,5489027399830,1877808719280,59996385921239664⟩,12142280062848⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4493,5085303,5118977⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3201 3225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 3970 1308 681 1100000 145166920273664094024 := approveClipFast 3970 1308 681 1100000 74 933 3194 145166920273664094024 (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 681 4493 403224129013399416 := approveClipFast 3970 1308 681 4493 74 933 3194 403224129013399416 (by decide +kernel)
theorem e15 : Band.Earn 3970 1194 597 1100000 130764386243764472040 := approveClipFast 3970 1194 597 1100000 99 754 3286 130764386243764472040 (by decide +kernel)
theorem e16 : Band.Earn 3970 1194 597 4493 367569322213759920 := approveClipFast 3970 1194 597 4493 99 754 3286 367569322213759920 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1100000,4493,6,678,338,624,681,597,1194,6⟩,674,678,626,9,9,0,19212,179357,2139948,403335,2139948,417133,78620,⟨3977,6,662,71,59,87,12,141,33,4006700640017,522,165⟩,⟨21099,6,662,93,311,242,17,335,74,37,890,258⟩,5168,1634,1316,138⟩
theorem ts4 : SoundFracSemi r4 3225 50950 9603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3201 3225 50950 9603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3201 3225 g0 g2 g0loss 145166920273664094024 403224129013399416 130764386243764472040 367569322213759920 g0ok g2ok g0lossok fp e13 e14 e15 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3201 3225 50950 9603 522450) 35 186750264788424747 := ⟨r4,54,340,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3225 197175441557451457 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3201 3225 50950 9603 522450) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3225 197175441557451457 3288773148571209 [⟨35,100000000,186750264788424747⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3201 3225 50950 9603 522450) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 522450) 35 186750264788424747 := ⟨r4,54,340,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 197175441557451457 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 522450) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 197175441557451457 6577546295982666 [⟨35,100000000,186750264788424747⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 522450) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3201 3225 50950 9603 522450) 35 186750264788424747 := ⟨r4,54,340,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3225 197175441557451457 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3201 3225 50950 9603 522450) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3225 197175441557451457 9869295708685897 [⟨35,100000000,186750264788424747⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3201 3225 50950 9603 522450) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3201 3225 50950 9603 522450 197175441557451457 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4354,4993540,5026525⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3201 3225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 665 1100000 146773659895827632064 := approveClipFast 3970 1308 665 1100000 99 933 3210 146773659895827632064 (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 665 4354 390473063488691712 := approveClipFast 3970 1308 665 4354 99 933 3210 390473063488691712 (by decide +kernel)
theorem e19 : Band.Earn 3970 1160 580 4354 337578543406398744 := approveClipFast 3970 1160 580 4354 99 754 3305 337578543406398744 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1100000,4354,6,673,341,623,665,580,1160,6⟩,669,673,625,9,8,0,18915,176574,1908082,359633,1908082,375018,70683,⟨4460,6,662,72,66,97,12,160,32,4007200670016,559,169⟩,⟨23663,6,662,100,319,245,18,350,77,38,947,275⟩,5600,1694,1372,144⟩
theorem ts5 : SoundFracSemi r5 3225 50950 9603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3201 3225 50950 9603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3201 3225 g0 g1 g0loss 146773659895827632064 390473063488691712 125586548032091103144 337578543406398744 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3201 3225 50950 9603 483750) 35 211632799798262964 := ⟨r5,50,332,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3225 222057976567289674 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3201 3225 50950 9603 483750) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3225 222057976567289674 3288773148571209 [⟨35,100000000,211632799798262964⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3201 3225 50950 9603 483750) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 483750) 35 211632799798262964 := ⟨r5,50,332,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 222057976567289674 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 483750) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 222057976567289674 6577546295982666 [⟨35,100000000,211632799798262964⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 483750) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3201 3225 50950 9603 483750) 35 211632799798262964 := ⟨r5,50,332,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3225 222057976567289674 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3201 3225 50950 9603 483750) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3225 222057976567289674 9869295708685897 [⟨35,100000000,211632799798262964⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3201 3225 50950 9603 483750) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3201 3225 50950 9603 483750 222057976567289674 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4227,4904423,4936740⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3201 3225 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 669 1100000 146366062771555992384 := approveClipFast 3970 1308 669 1100000 99 933 3206 146366062771555992384 (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 669 4227 372134046418009776 := approveClipFast 3970 1308 669 4227 99 933 3206 372134046418009776 (by decide +kernel)
theorem e22 : Band.Earn 3970 1194 597 4227 335907677604339360 := approveClipFast 3970 1194 597 4227 99 754 3286 335907677604339360 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1100000,4227,6,668,334,623,669,597,1194,7⟩,664,668,625,8,7,0,19381,180941,1698889,320204,1698889,337131,63542,⟨5010,6,662,79,67,108,12,170,34,4007400730017,605,183⟩,⟨26577,6,662,109,320,251,19,363,84,42,1014,300⟩,6186,1872,1433,150⟩
theorem ts6 : SoundFracSemi r6 3225 50950 9603 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3201 3225 50950 9603 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3201 3225 g0 g2 g0loss 146366062771555992384 372134046418009776 130764386243764472040 335907677604339360 g0ok g2ok g0lossok fp e20 e21 e15 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3201 3225 50950 9603 435375) 33 249606872629994820 := ⟨r6,45,334,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3225 261922684375244853 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3201 3225 50950 9603 435375) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3225 261922684375244853 3903953796553488 [⟨33,100000000,249606872629994820⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3201 3225 50950 9603 435375) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 435375) 33 249606872629994820 := ⟨r6,45,334,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 261922684375244853 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 435375) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3225 261922684375244853 7807907591730288 [⟨33,100000000,249606872629994820⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3201 3225 50950 9603 435375) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3201 3225 50950 9603 435375) 33 249606872629994820 := ⟨r6,45,334,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3225 261922684375244853 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3201 3225 50950 9603 435375) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3225 261922684375244853 11715394376766976 [⟨33,100000000,249606872629994820⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3201 3225 50950 9603 435375) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3201 3225 50950 9603 435375 261922684375244853 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨812700,164905702063813622,100926601817226089⟩,⟨706275,144934503830280486,120897800050759225⟩,⟨638550,125540556035087106,140291747845952605⟩,⟨580500,99716116180392442,166116187700647269⟩,⟨522450,68656862323588254,197175441557451457⟩,⟨483750,43774327313750037,222057976567289674⟩,⟨435375,3909619505794858,261922684375244853⟩]
theorem gate : doorsSemantic d0 3201 3225 50950 9603 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨460461860530339850497,352076807951618113,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3201 3225 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3225 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20149],[45386,43984],[52773,51747,37553],[59797,59002,49274,40453],[64589,63908,55953,49550,38024],[67769,67152,60086,54666,45882,34539],[70760,70194,63820,59093,51865,43799,34881]],[(0,435375),(435375,47749),(483124,626),(483750,47123),(530873,626),(531499,47123),(578622,1878),(580500,45871),(626371,1878),(628249,10301),(638550,35570),(674120,1878),(675998,45871),(721869,12179),(734048,35570),(769618,12179),(781797,30903),(812700,4667),(817367,43082),(860449,4667),(865116,190996),(1056112,2130994805)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3201 3225 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3201 3225 50950 9603 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3201to3225

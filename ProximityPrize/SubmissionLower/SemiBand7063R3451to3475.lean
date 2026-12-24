import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3451to3475
theorem fp : FracPrice 3451 51200 10353 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1170000,588141,588141⟩
def g1 : Grid := ⟨3970,1164,2893,⟨1151883821,5224121121120,1748832323370,57509393722107360⟩,11589361759740⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3970 1164 582 1170000 134237872285975493640 := approveClipFast 3970 1164 582 1170000 99 754 3303 134237872285975493640 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5038,5771306,5807311⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3451 3475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 695 1170000 152925073244974245168 := approveClipFast 3970 1308 695 1170000 74 933 3180 152925073244974245168 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 695 5038 469486668159520128 := approveClipFast 3970 1308 695 5038 74 933 3180 469486668159520128 (by decide +kernel)
theorem e6 : Band.Earn 3970 1164 582 5038 417739639556214360 := approveClipFast 3970 1164 582 5038 99 754 3303 417739639556214360 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1170000,5038,5,689,342,621,695,582,1164,6⟩,683,684,623,12,12,1,21473,174142,2936041,593688,4636482,937529,189575,⟨2899,6,662,55,56,88,10,128,28,3006300500014,425,131⟩,⟨14334,6,662,74,278,176,17,257,72,36,698,218⟩,6361,1962,1149,96⟩
theorem ts1 : SoundFracSemi r1 3475 51200 10353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3451 3475 51200 10353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3451 3475 g0 g1 g0loss 152925073244974245168 469486668159520128 134237872285975493640 417739639556214360 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3451 3475 51200 10353 708900) 42 113556258760952217 := ⟨r1,68,347,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3475 120279927943024343 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3451 3475 51200 10353 708900) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3475 120279927943024343 1937097112209413 [⟨42,100000000,113556258760952217⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3451 3475 51200 10353 708900) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 708900) 42 113556258760952217 := ⟨r1,68,347,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 120279927943024343 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 708900) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 120279927943024343 3874194223735728 [⟨42,100000000,113556258760952217⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 708900) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3451 3475 51200 10353 708900) 42 113556258760952217 := ⟨r1,68,347,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3475 120279927943024343 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3451 3475 51200 10353 708900) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3475 120279927943024343 5813044364322249 [⟨42,100000000,113556258760952217⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3451 3475 51200 10353 708900) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3451 3475 51200 10353 708900 120279927943024343 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4607,5512749,5546955⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3451 3475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 681 1170000 154416937599090174024 := approveClipFast 3970 1308 681 1170000 74 933 3194 154416937599090174024 (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 681 4607 418288442943379032 := approveClipFast 3970 1308 681 4607 74 933 3194 418288442943379032 (by decide +kernel)
theorem e12 : Band.Earn 3970 1164 582 4607 368230318934076720 := approveClipFast 3970 1164 582 4607 99 754 3303 368230318934076720 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1170000,4607,5,677,337,621,681,582,1164,6⟩,673,677,622,11,10,0,14496,177252,2398392,484971,2398392,530793,107330,⟨3549,6,662,60,64,78,12,133,32,4006900560016,466,143⟩,⟨17548,6,662,84,290,203,17,305,71,36,806,237⟩,4494,1380,1215,123⟩
theorem ts3 : SoundFracSemi r3 3475 51200 10353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3451 3475 51200 10353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3451 3475 g0 g1 g0loss 154416937599090174024 418288442943379032 134237872285975493640 368230318934076720 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3451 3475 51200 10353 583800) 38 151611516784244366 := ⟨r3,56,340,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3475 159903840183030323 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3451 3475 51200 10353 583800) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3475 159903840183030323 2596348220644882 [⟨38,100000000,151611516784244366⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3451 3475 51200 10353 583800) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 583800) 38 151611516784244366 := ⟨r3,56,340,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 159903840183030323 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 583800) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 159903840183030323 5192696440374189 [⟨38,100000000,151611516784244366⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 583800) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3451 3475 51200 10353 583800) 38 151611516784244366 := ⟨r3,56,340,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3475 159903840183030323 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3451 3475 51200 10353 583800) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3475 159903840183030323 7791394296501441 [⟨38,100000000,151611516784244366⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3451 3475 51200 10353 583800) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3451 3475 51200 10353 583800 159903840183030323 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4419,5384173,5417485⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3451 3475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 3970 1308 673 1170000 155249726160042613008 := approveClipFast 3970 1308 673 1170000 74 933 3202 155249726160042613008 (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 673 4419 396226653286803696 := approveClipFast 3970 1308 673 4419 74 933 3202 396226653286803696 (by decide +kernel)
theorem e15 : Band.Earn 3970 1164 582 4419 346634605994490000 := approveClipFast 3970 1164 582 4419 99 754 3303 346634605994490000 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1170000,4419,5,671,335,621,673,582,1164,6⟩,667,671,622,9,9,0,14597,178496,2082499,421095,2082499,465094,94045,⟨4087,6,662,71,61,89,12,151,32,4006800650016,538,165⟩,⟨20209,6,662,91,305,211,18,320,73,37,863,253⟩,5353,1642,1278,129⟩
theorem ts4 : SoundFracSemi r4 3475 51200 10353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3451 3475 51200 10353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3451 3475 g0 g1 g0loss 155249726160042613008 396226653286803696 134237872285975493640 346634605994490000 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3451 3475 51200 10353 521250) 37 191133095682954882 := ⟨r4,50,336,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3475 200074185796047111 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3451 3475 51200 10353 521250) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3475 200074185796047111 2806764471869693 [⟨37,100000000,191133095682954882⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3451 3475 51200 10353 521250) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 521250) 37 191133095682954882 := ⟨r4,50,336,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 200074185796047111 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 521250) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 200074185796047111 5613528942749609 [⟨37,100000000,191133095682954882⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 521250) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3451 3475 51200 10353 521250) 37 191133095682954882 := ⟨r4,50,336,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3475 200074185796047111 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3451 3475 51200 10353 521250) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3475 200074185796047111 8422833471974213 [⟨37,100000000,191133095682954882⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3451 3475 51200 10353 521250) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3451 3475 51200 10353 521250 200074185796047111 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4245,5255026,5287440⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3451 3475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 3970 1308 665 1170000 156125971754095472064 := approveClipFast 3970 1308 665 1170000 99 933 3210 156125971754095472064 (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 665 4245 375910177880817504 := approveClipFast 3970 1308 665 4245 99 933 3210 375910177880817504 (by decide +kernel)
theorem e18 : Band.Earn 3970 1164 582 4245 326647084444021440 := approveClipFast 3970 1164 582 4245 99 754 3303 326647084444021440 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1170000,4245,5,665,333,621,665,582,1164,6⟩,662,665,622,8,8,0,14699,179740,1830420,370123,1607117,324970,65711,⟨4650,6,662,79,62,89,13,157,35,4007000710018,580,181⟩,⟨22992,6,662,99,312,238,18,351,75,38,942,271⟩,5172,1614,1336,152⟩
theorem ts5 : SoundFracSemi r5 3475 51200 10353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3451 3475 51200 10353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3451 3475 g0 g1 g0loss 156125971754095472064 375910177880817504 134237872285975493640 326647084444021440 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3451 3475 51200 10353 458700) 35 233303528065476902 := ⟨r5,44,332,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3475 243766381357555180 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3451 3475 51200 10353 458700) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3475 243766381357555180 3301028380067596 [⟨35,100000000,233303528065476902⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3451 3475 51200 10353 458700) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 458700) 35 233303528065476902 := ⟨r5,44,332,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 243766381357555180 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 458700) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 243766381357555180 6602056758971119 [⟨35,100000000,233303528065476902⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 458700) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3451 3475 51200 10353 458700) 35 233303528065476902 := ⟨r5,44,332,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3475 243766381357555180 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3451 3475 51200 10353 458700) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3475 243766381357555180 9906072493873650 [⟨35,100000000,233303528065476902⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3451 3475 51200 10353 458700) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3451 3475 51200 10353 458700 243766381357555180 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4163,5190422,5222387⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3451 3475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 3970 1308 659 1170000 156769488036107314704 := approveClipFast 3970 1308 659 1170000 99 933 3216 156769488036107314704 (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 659 4163 366957930846379752 := approveClipFast 3970 1308 659 4163 99 933 3216 366957930846379752 (by decide +kernel)
theorem e21 : Band.Earn 3970 1164 582 4163 317227677736329360 := approveClipFast 3970 1164 582 4163 99 754 3303 317227677736329360 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1170000,4163,5,661,332,620,659,582,1164,7⟩,658,661,621,8,7,0,14675,179451,1675016,338700,1478258,298914,60442,⟨5081,6,662,79,68,97,13,164,36,4007600720018,593,183⟩,⟨25126,6,662,108,300,260,18,366,78,39,1011,292⟩,5340,1648,1383,157⟩
theorem ts6 : SoundFracSemi r6 3475 51200 10353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3451 3475 51200 10353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3451 3475 g0 g1 g0loss 156769488036107314704 366957930846379752 134237872285975493640 317227677736329360 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3451 3475 51200 10353 427425) 34 253626617995815455 := ⟨r6,41,329,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3475 264984529407202045 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3451 3475 51200 10353 427425) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3475 264984529407202045 3592134812838106 [⟨34,100000000,253626617995815455⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3451 3475 51200 10353 427425) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 427425) 34 253626617995815455 := ⟨r6,41,329,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 264984529407202045 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 427425) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3475 264984529407202045 7184269624409482 [⟨34,100000000,253626617995815455⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3451 3475 51200 10353 427425) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3451 3475 51200 10353 427425) 34 253626617995815455 := ⟨r6,41,329,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3475 264984529407202045 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3451 3475 51200 10353 427425) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3475 264984529407202045 10779655236715312 [⟨34,100000000,253626617995815455⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3451 3475 51200 10353 427425) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3451 3475 51200 10353 427425 264984529407202045 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨708900,145552375938015368,120279927943024343⟩,⟨583800,105928463698009388,159903840183030323⟩,⟨521250,65758118084992600,200074185796047111⟩,⟨458700,22065922523484531,243766381357555180⟩,⟨427425,847774473837666,264984529407202045⟩]
theorem gate : doorsSemantic d0 3451 3475 51200 10353 stops := ⟨f1,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨462177718219857986497,353388625757060113,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3451 3475 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3475 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[11991],[36024,35553],[51951,51726,45301],[60943,60780,56359,44042],[67781,67649,64153,55429,43840]],[(0,427425),(427425,31275),(458700,16474),(475174,31275),(506449,16474),(522923,31275),(554198,16474),(570672,31275),(601947,16474),(618421,31275),(649696,16474),(666170,31275),(697445,16474),(713919,47749),(761668,47749),(809417,47749),(857166,47749),(904915,190996),(1095911,2130958306)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3451 3475 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3451 3475 51200 10353 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3451to3475

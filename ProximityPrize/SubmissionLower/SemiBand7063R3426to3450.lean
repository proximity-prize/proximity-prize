import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3426to3450
theorem fp : FracPrice 3426 51175 10278 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1160000,588133,588133⟩
def g1 : Grid := ⟨3970,1164,2893,⟨1151883821,5224121121120,1748832323370,57509393722107360⟩,11589361759740⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3970 1164 582 1160000 133089164150891093640 := approveClipFast 3970 1164 582 1160000 99 754 3303 133089164150891093640 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5030,5729437,5765412⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3426 3450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 695 1160000 151616398914165045168 := approveClipFast 3970 1308 695 1160000 74 933 3180 151616398914165045168 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 695 5030 468439728694872768 := approveClipFast 3970 1308 695 5030 74 933 3180 468439728694872768 (by decide +kernel)
theorem e6 : Band.Earn 3970 1164 582 5030 416820673048146840 := approveClipFast 3970 1164 582 5030 99 754 3303 416820673048146840 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,1160000,5030,5,690,343,622,695,582,1164,6⟩,684,685,624,12,12,1,21218,174422,2939368,590343,4632315,930355,186852,⟨2896,6,662,55,56,88,10,128,28,3006300500014,425,131⟩,⟨14416,6,662,74,281,176,17,257,72,36,698,218⟩,6348,1958,1151,96⟩
theorem ts1 : SoundFracSemi r1 3450 51175 10278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3426 3450 51175 10278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3426 3450 g0 g1 g0loss 151616398914165045168 468439728694872768 133089164150891093640 416820673048146840 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3426 3450 51175 10278 703800) 42 113285903519192736 := ⟨r1,68,347,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 3450 120008815024151488 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3426 3450 51175 10278 703800) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 3450 120008815024151488 1936377353427541 [⟨42,100000000,113285903519192736⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 3426 3450 51175 10278 703800) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 703800) 42 113285903519192736 := ⟨r1,68,347,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 120008815024151488 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 703800) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 120008815024151488 3872754706172238 [⟨42,100000000,113285903519192736⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 703800) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3426 3450 51175 10278 703800) 42 113285903519192736 := ⟨r1,68,347,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3450 120008815024151488 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3426 3450 51175 10278 703800) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3450 120008815024151488 5810884436611727 [⟨42,100000000,113285903519192736⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 3426 3450 51175 10278 703800) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3426 3450 51175 10278 703800 120008815024151488 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def g2 : Grid := ⟨3970,1184,2897,⟨1188221971,5400059187110,1834192122960,59163467595955296⟩,11956696197264⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
theorem e9 : Band.Earn 3970 1184 592 1160000 136302754118691330144 := approveClipFast 3970 1184 592 1160000 99 754 3292 136302754118691330144 (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4601,5473204,5507383⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3426 3450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 681 1160000 153095506552600734024 := approveClipFast 3970 1308 681 1160000 74 933 3194 153095506552600734024 (by decide +kernel)
theorem e12 : Band.Earn 3970 1308 681 4601 417495584315485368 := approveClipFast 3970 1308 681 4601 74 933 3194 417495584315485368 (by decide +kernel)
theorem e13 : Band.Earn 3970 1164 582 4601 367541094053026080 := approveClipFast 3970 1164 582 4601 99 754 3303 367541094053026080 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,1160000,4601,5,677,337,621,681,582,1164,6⟩,673,677,622,11,10,0,14300,177252,2397452,481504,2397452,527076,105858,⟨3550,6,662,60,64,78,12,133,32,4006900560016,466,143⟩,⟨17674,6,662,84,293,204,17,306,71,36,807,237⟩,4493,1380,1219,123⟩
theorem ts3 : SoundFracSemi r3 3450 51175 10278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3426 3450 51175 10278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3426 3450 g0 g1 g0loss 153095506552600734024 417495584315485368 133089164150891093640 367541094053026080 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3426 3450 51175 10278 579600) 38 151458943411773372 := ⟨r3,56,340,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 3450 159748295067719015 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3426 3450 51175 10278 579600) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 3450 159748295067719015 2595383506784732 [⟨38,100000000,151458943411773372⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 3426 3450 51175 10278 579600) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 579600) 38 151458943411773372 := ⟨r3,56,340,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 159748295067719015 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 579600) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 159748295067719015 5190767012654228 [⟨38,100000000,151458943411773372⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 579600) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3426 3450 51175 10278 579600) 38 151458943411773372 := ⟨r3,56,340,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3450 159748295067719015 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3426 3450 51175 10278 579600) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3450 159748295067719015 7788499281877452 [⟨38,100000000,151458943411773372⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 3426 3450 51175 10278 579600) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3426 3450 51175 10278 579600 159748295067719015 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4433,5359351,5392732⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3426 3450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 673 1160000 153921174137431093008 := approveClipFast 3970 1308 673 1160000 74 933 3202 153921174137431093008 (by decide +kernel)
theorem e15 : Band.Earn 3970 1308 673 4433 398086626118459824 := approveClipFast 3970 1308 673 4433 74 933 3202 398086626118459824 (by decide +kernel)
theorem e16 : Band.Earn 3970 1184 592 4433 356379368684959944 := approveClipFast 3970 1184 592 4433 99 754 3292 356379368684959944 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,1160000,4433,5,672,336,622,673,592,1184,6⟩,668,672,623,9,9,0,14424,178783,2085004,418752,2085004,462574,92903,⟨4082,6,662,71,61,89,12,151,32,4006800650016,538,165⟩,⟨20322,6,662,92,300,212,18,320,73,37,869,255⟩,5352,1642,1283,130⟩
theorem ts4 : SoundFracSemi r4 3450 51175 10278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3426 3450 51175 10278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3426 3450 g0 g2 g0loss 153921174137431093008 398086626118459824 136302754118691330144 356379368684959944 g0ok g2ok g0lossok fp e14 e15 e9 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3426 3450 51175 10278 517500) 37 191487671817845377 := ⟨r4,50,336,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 3450 200425551475515395 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3426 3450 51175 10278 517500) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 3450 200425551475515395 2805721574554663 [⟨37,100000000,191487671817845377⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 3426 3450 51175 10278 517500) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 517500) 37 191487671817845377 := ⟨r4,50,336,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 200425551475515395 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 517500) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 200425551475515395 5611443148119918 [⟨37,100000000,191487671817845377⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 517500) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3426 3450 51175 10278 517500) 37 191487671817845377 := ⟨r4,50,336,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3450 200425551475515395 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3426 3450 51175 10278 517500) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3450 200425551475515395 8419703836231386 [⟨37,100000000,191487671817845377⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 3426 3450 51175 10278 517500) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3426 3450 51175 10278 517500 200425551475515395 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4257,5230440,5262918⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3426 3450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 665 1160000 154789927202914352064 := approveClipFast 3970 1308 665 1160000 99 933 3210 154789927202914352064 (by decide +kernel)
theorem e18 : Band.Earn 3970 1308 665 4257 377513431342234848 := approveClipFast 3970 1308 665 4257 99 933 3210 377513431342234848 (by decide +kernel)
theorem e19 : Band.Earn 3970 1184 592 4257 335673895133014344 := approveClipFast 3970 1184 592 4257 99 754 3292 335673895133014344 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,1160000,4257,5,665,333,621,665,592,1184,6⟩,662,665,622,8,8,0,14501,179740,1829815,367500,1596246,320590,64387,⟨4651,6,662,79,62,89,13,157,35,4007000710018,580,181⟩,⟨23157,6,662,100,309,240,18,351,75,38,948,273⟩,5138,1604,1342,153⟩
theorem ts5 : SoundFracSemi r5 3450 51175 10278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3426 3450 51175 10278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3426 3450 g0 g2 g0loss 154789927202914352064 377513431342234848 136302754118691330144 335673895133014344 g0ok g2ok g0lossok fp e17 e18 e9 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3426 3450 51175 10278 455400) 35 234379513980955779 := ⟨r5,44,332,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 3450 244838596467506504 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3426 3450 51175 10278 455400) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 3450 244838596467506504 3299801831253504 [⟨35,100000000,234379513980955779⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 3426 3450 51175 10278 455400) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 455400) 35 234379513980955779 := ⟨r5,44,332,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 244838596467506504 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 455400) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 244838596467506504 6599603661343367 [⟨35,100000000,234379513980955779⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 455400) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3426 3450 51175 10278 455400) 35 234379513980955779 := ⟨r5,44,332,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3450 244838596467506504 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3426 3450 51175 10278 455400) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3450 244838596467506504 9902391737433312 [⟨35,100000000,234379513980955779⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 3426 3450 51175 10278 455400) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3426 3450 51175 10278 455400 244838596467506504 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4174,5165875,5197901⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3426 3450 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 661 1160000 155216168396994486744 := approveClipFast 3970 1308 661 1160000 99 933 3214 155216168396994486744 (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 661 4174 367766248882090104 := approveClipFast 3970 1308 661 4174 99 933 3214 367766248882090104 (by decide +kernel)
theorem e22 : Band.Earn 3970 1184 592 4174 325909382037494544 := approveClipFast 3970 1184 592 4174 99 754 3292 325909382037494544 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,1160000,4174,5,662,332,621,661,592,1184,6⟩,659,662,622,8,7,0,14551,180361,1681520,337717,1474469,296132,59475,⟨5061,6,662,79,68,96,13,163,36,4007600720018,592,183⟩,⟨25199,6,662,108,301,260,18,367,78,39,1012,292⟩,5295,1638,1387,158⟩
theorem ts6 : SoundFracSemi r6 3450 51175 10278 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3426 3450 51175 10278 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3426 3450 g0 g2 g0loss 155216168396994486744 367766248882090104 136302754118691330144 325909382037494544 g0ok g2ok g0lossok fp e20 e21 e9 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3426 3450 51175 10278 424350) 34 253530547468605851 := ⟨r6,41,330,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 3450 264884358261938178 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3426 3450 51175 10278 424350) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 3450 264884358261938178 3590800098867953 [⟨34,100000000,253530547468605851⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 3426 3450 51175 10278 424350) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 424350) 34 253530547468605851 := ⟨r6,41,330,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 264884358261938178 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 424350) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3450 264884358261938178 7181600196469648 [⟨34,100000000,253530547468605851⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 3426 3450 51175 10278 424350) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3426 3450 51175 10278 424350) 34 253530547468605851 := ⟨r6,41,330,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3450 264884358261938178 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3426 3450 51175 10278 424350) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3450 264884358261938178 10775649886919850 [⟨34,100000000,253530547468605851⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 3426 3450 51175 10278 424350) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3426 3450 51175 10278 424350 264884358261938178 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨703800,145823488856888223,120008815024151488⟩,⟨579600,106084008813320696,159748295067719015⟩,⟨517500,65406752405524316,200425551475515395⟩,⟨455400,20993707413533207,244838596467506504⟩,⟨424350,947945619101533,264884358261938178⟩]
theorem gate : doorsSemantic d0 3426 3450 51175 10278 stops := ⟨f1,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨462005988847397752897,353257334187900913,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 3426 3450 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3450 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[12457],[35431,34886],[51864,51611,45555],[60981,60798,56641,44233],[67832,67684,64394,55580,43889]],[(0,424350),(424350,31050),(455400,16699),(472099,31050),(503149,16699),(519848,31050),(550898,16699),(567597,31050),(598647,16699),(615346,47749),(663095,40705),(703800,7044),(710844,47749),(758593,95498),(854091,238745),(1092836,2130957181)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3426 3450 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3426 3450 51175 10278 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3426to3450

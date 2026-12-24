import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2926to2950
theorem fp : FracPrice 2926 50675 8778 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3970,1308,2918,⟨1423075925,6549626073600,2420016771570,69763010411118048⟩,14303777682300⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 68928842572289280
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,990000,588122,588122⟩
def g1 : Grid := ⟨3970,1188,2898,⟨1195542425,5435566736600,1851563574630,59496166231145952⟩,12032734213800⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 3970 1188 594 990000 116833602848205866040 := approveClipFast 3970 1188 594 990000 85 862 3289 116833602848205866040 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5288,5094491,5131404⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2926 2950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3970 1308 711 990000 127939198308958991664 := approveClipFast 3970 1308 711 990000 34 862 3164 127939198308958991664 (by decide +kernel)
theorem e5 : Band.Earn 3970 1308 711 5288 495444312078658416 := approveClipFast 3970 1308 711 5288 34 862 3164 495444312078658416 (by decide +kernel)
theorem e6 : Band.Earn 3970 1188 594 5288 458451529449043320 := approveClipFast 3970 1188 594 5288 85 862 3289 458451529449043320 (by decide +kernel)
def r1 : Suite := ⟨⟨3970,1308,990000,5288,6,706,351,627,711,594,1188,6⟩,698,700,629,12,11,1,15739,173938,2982444,516623,5214846,903323,156475,⟨2854,6,662,55,55,73,11,114,30,3006200500015,411,131⟩,⟨16473,6,662,80,292,211,16,296,70,35,773,228⟩,6779,2162,1262,100⟩
theorem ts1 : SoundFracSemi r1 2950 50675 8778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2926 2950 50675 8778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2926 2950 g0 g1 g0loss 127939198308958991664 495444312078658416 116833602848205866040 458451529449043320 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2926 2950 50675 8778 699150) 39 113546464503626473 := ⟨r1,79,355,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1759,722⟩) 2950 121194951326193252 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2926 2950 50675 8778 699150) := schedule (strip auxSeed1 empty ⟨1759,722⟩) 2950 121194951326193252 2387707346379047 [⟨39,100000000,113546464503626473⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1759,722⟩) 2926 2950 50675 8778 699150) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 699150) 39 113546464503626473 := ⟨r1,79,355,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 121194951326193252 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 699150) := schedule (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 121194951326193252 4775414691916094 [⟨39,100000000,113546464503626473⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 699150) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2926 2950 50675 8778 699150) 39 113546464503626473 := ⟨r1,79,355,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2950 121194951326193252 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2926 2950 50675 8778 699150) := schedule (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2950 121194951326193252 7165282858580324 [⟨39,100000000,113546464503626473⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2864,1046⟩ (finish auxSeed1)) 2926 2950 50675 8778 699150) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2926 2950 50675 8778 699150 121194951326193252 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched1_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched1_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,5001,4966367,5002229⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2926 2950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 3970 1308 699 990000 128954991596766404688 := approveClipFast 3970 1308 699 990000 34 862 3176 128954991596766404688 (by decide +kernel)
theorem e8 : Band.Earn 3970 1308 699 5001 462978783203333256 := approveClipFast 3970 1308 699 5001 34 862 3176 462978783203333256 (by decide +kernel)
theorem e9 : Band.Earn 3970 1188 594 5001 424533319425723600 := approveClipFast 3970 1188 594 5001 85 862 3289 424533319425723600 (by decide +kernel)
def r2 : Suite := ⟨⟨3970,1308,990000,5001,6,699,350,627,699,594,1188,6⟩,691,693,629,11,10,1,15796,174566,2615790,453111,4629179,801873,138901,⟨3254,6,662,60,58,82,11,141,27,4006400550082,468,141⟩,⟨18781,6,662,86,307,217,17,317,68,215,830,238⟩,7968,2402,1310,103⟩
theorem ts2 : SoundFracSemi r2 2950 50675 8778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2926 2950 50675 8778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2926 2950 g0 g1 g0loss 128954991596766404688 462978783203333256 116833602848205866040 424533319425723600 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 2926 2950 50675 8778 637200) 37 134288404507347992 := ⟨r2,72,349,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1759,722⟩) 2950 143162200340078080 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 2926 2950 50675 8778 637200) := schedule (strip auxSeed2 empty ⟨1759,722⟩) 2950 143162200340078080 2784904325853970 [⟨37,100000000,134288404507347992⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1759,722⟩) 2926 2950 50675 8778 637200) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 637200) 37 134288404507347992 := ⟨r2,72,349,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 143162200340078080 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 637200) := schedule (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 143162200340078080 5569808650725871 [⟨37,100000000,134288404507347992⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 637200) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2926 2950 50675 8778 637200) 37 134288404507347992 := ⟨r2,72,349,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2950 143162200340078080 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2926 2950 50675 8778 637200) := schedule (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2950 143162200340078080 8357233251004897 [⟨37,100000000,134288404507347992⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2864,1046⟩ (finish auxSeed2)) 2926 2950 50675 8778 637200) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2926 2950 50675 8778 637200 143162200340078080 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched2_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched2_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4779,4856707,4891670⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2926 2950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 3970 1308 691 990000 129617414563758666408 := approveClipFast 3970 1308 691 990000 34 862 3184 129617414563758666408 (by decide +kernel)
theorem e11 : Band.Earn 3970 1308 691 4779 436929423107760144 := approveClipFast 3970 1308 691 4779 34 862 3184 436929423107760144 (by decide +kernel)
theorem e12 : Band.Earn 3970 1188 594 4779 398296933972145280 := approveClipFast 3970 1188 594 4779 85 862 3289 398296933972145280 (by decide +kernel)
def r3 : Suite := ⟨⟨3970,1308,990000,4779,6,692,347,626,691,594,1188,6⟩,687,692,628,11,10,0,15883,175542,2471648,428142,2471648,473415,82005,⟨3443,6,662,60,62,87,11,145,28,4006600570087,484,141⟩,⟨19877,6,662,88,321,229,17,327,69,229,852,243⟩,4675,1362,1318,132⟩
theorem ts3 : SoundFracSemi r3 2950 50675 8778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2926 2950 50675 8778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2926 2950 g0 g1 g0loss 129617414563758666408 436929423107760144 116833602848205866040 398296933972145280 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2926 2950 50675 8778 584100) 36 153675748022903472 := ⟨r3,66,345,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1759,722⟩) 2950 163264117197765804 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2926 2950 50675 8778 584100) := schedule (strip auxSeed3 empty ⟨1759,722⟩) 2950 163264117197765804 3016865144577005 [⟨36,100000000,153675748022903472⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1759,722⟩) 2926 2950 50675 8778 584100) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 584100) 36 153675748022903472 := ⟨r3,66,345,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 163264117197765804 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 584100) := schedule (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 163264117197765804 6033730288090143 [⟨36,100000000,153675748022903472⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 584100) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2926 2950 50675 8778 584100) 36 153675748022903472 := ⟨r3,66,345,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2950 163264117197765804 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2926 2950 50675 8778 584100) := schedule (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2950 163264117197765804 9053325626303293 [⟨36,100000000,153675748022903472⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2864,1046⟩ (finish auxSeed3)) 2926 2950 50675 8778 584100) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2926 2950 50675 8778 584100 163264117197765804 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched3_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched3_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4543,4728382,4762292⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2926 2950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 3970 1308 685 990000 130106503910269686600 := approveClipFast 3970 1308 685 990000 34 862 3190 130106503910269686600 (by decide +kernel)
theorem e14 : Band.Earn 3970 1308 685 4543 408021670367810640 := approveClipFast 3970 1308 685 4543 34 862 3190 408021670367810640 (by decide +kernel)
theorem e15 : Band.Earn 3970 1188 594 4543 370406001688161120 := approveClipFast 3970 1188 594 4543 85 862 3289 370406001688161120 (by decide +kernel)
def r4 : Suite := ⟨⟨3970,1308,990000,4543,6,685,343,626,685,594,1188,6⟩,681,685,628,9,9,0,16110,178050,2196438,380470,2076748,359737,62314,⟨3875,6,662,71,57,85,12,149,30,4006400650085,536,163⟩,⟨22367,6,662,94,335,232,18,347,74,232,908,260⟩,5024,1528,1363,148⟩
theorem ts4 : SoundFracSemi r4 2950 50675 8778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2926 2950 50675 8778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2926 2950 g0 g1 g0loss 130106503910269686600 408021670367810640 116833602848205866040 370406001688161120 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2926 2950 50675 8778 522150) 34 187042907660610540 := ⟨r4,59,342,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1759,722⟩) 2950 198314866113705779 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2926 2950 50675 8778 522150) := schedule (strip auxSeed4 empty ⟨1759,722⟩) 2950 198314866113705779 3564157904799044 [⟨34,100000000,187042907660610540⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1759,722⟩) 2926 2950 50675 8778 522150) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 522150) 34 187042907660610540 := ⟨r4,59,342,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 198314866113705779 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 522150) := schedule (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 198314866113705779 7128315808341225 [⟨34,100000000,187042907660610540⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 522150) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2926 2950 50675 8778 522150) 34 187042907660610540 := ⟨r4,59,342,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2950 198314866113705779 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2926 2950 50675 8778 522150) := schedule (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2950 198314866113705779 10695699194149054 [⟨34,100000000,187042907660610540⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2864,1046⟩ (finish auxSeed4)) 2926 2950 50675 8778 522150) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2926 2950 50675 8778 522150 198314866113705779 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched4_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched4_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched4_2))⟩
def g2 : Grid := ⟨3970,1212,2902,⟨1239830885,5650840413568,1957902681666,61505444919660000⟩,12473456724192⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed5 : Seed := ⟨g0,4419,4655465,4688778⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2926 2950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 3970 1308 679 990000 130812080822261686728 := approveClipFast 3970 1308 679 990000 85 862 3196 130812080822261686728 (by decide +kernel)
theorem e17 : Band.Earn 3970 1308 679 4419 394496663243022432 := approveClipFast 3970 1308 679 4419 85 862 3196 394496663243022432 (by decide +kernel)
theorem e18 : Band.Earn 3970 1212 606 990000 120111789660560729496 := approveClipFast 3970 1212 606 990000 113 862 3276 120111789660560729496 (by decide +kernel)
theorem e19 : Band.Earn 3970 1212 606 4419 365499413907698448 := approveClipFast 3970 1212 606 4419 113 862 3276 365499413907698448 (by decide +kernel)
def r5 : Suite := ⟨⟨3970,1308,990000,4419,6,681,342,627,679,606,1212,6⟩,677,681,629,9,8,0,16248,179590,1967743,340855,1873347,324504,56211,⟨4325,6,662,71,65,94,12,160,31,4007100660094,556,165⟩,⟨24967,6,662,102,333,258,18,364,78,258,973,280⟩,5281,1568,1420,154⟩
theorem ts5 : SoundFracSemi r5 2950 50675 8778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2926 2950 50675 8778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2926 2950 g0 g2 g0loss 130812080822261686728 394496663243022432 120111789660560729496 365499413907698448 g0ok g2ok g0lossok fp e16 e17 e18 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2926 2950 50675 8778 477900) 33 207226992350316217 := ⟨r5,54,339,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1759,722⟩) 2950 219493768803330664 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2926 2950 50675 8778 477900) := schedule (strip auxSeed5 empty ⟨1759,722⟩) 2950 219493768803330664 3887982652357496 [⟨33,100000000,207226992350316217⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1759,722⟩) 2926 2950 50675 8778 477900) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 477900) 33 207226992350316217 := ⟨r5,54,339,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 219493768803330664 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 477900) := schedule (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 219493768803330664 7775965303343935 [⟨33,100000000,207226992350316217⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 477900) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2926 2950 50675 8778 477900) 33 207226992350316217 := ⟨r5,54,339,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2950 219493768803330664 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2926 2950 50675 8778 477900) := schedule (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2950 219493768803330664 11667466490666108 [⟨33,100000000,207226992350316217⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2864,1046⟩ (finish auxSeed5)) 2926 2950 50675 8778 477900) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2926 2950 50675 8778 477900 219493768803330664 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched5_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched5_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4244,4545310,4577719⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2926 2950 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3970 1308 673 990000 131353981124140239552 := approveClipFast 3970 1308 673 990000 85 862 3202 131353981124140239552 (by decide +kernel)
theorem e21 : Band.Earn 3970 1308 673 4244 373411209957945984 := approveClipFast 3970 1308 673 4244 85 862 3202 373411209957945984 (by decide +kernel)
theorem e22 : Band.Earn 3970 1188 594 4244 335069608667350680 := approveClipFast 3970 1188 594 4244 85 862 3289 335069608667350680 (by decide +kernel)
def r6 : Suite := ⟨⟨3970,1308,990000,4244,6,675,339,626,673,594,1188,6⟩,671,675,628,8,7,0,16336,180557,1739909,301389,1670290,289330,50118,⟨4891,6,662,79,65,105,12,174,33,4007200730105,612,181⟩,⟨28236,6,662,111,338,266,19,394,81,266,1057,301⟩,6003,1776,1480,160⟩
theorem ts6 : SoundFracSemi r6 2950 50675 8778 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2926 2950 50675 8778 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2926 2950 g0 g1 g0loss 131353981124140239552 373411209957945984 116833602848205866040 335069608667350680 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2926 2950 50675 8778 433650) 31 246316301219260557 := ⟨r6,49,336,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1759,722⟩) 2950 260962262114246868 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2926 2950 50675 8778 433650) := schedule (strip auxSeed6 empty ⟨1759,722⟩) 2950 260962262114246868 4663490910896576 [⟨31,100000000,246316301219260557⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1759,722⟩) 2926 2950 50675 8778 433650) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 433650) 31 246316301219260557 := ⟨r6,49,336,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 260962262114246868 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 433650) := schedule (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2950 260962262114246868 9326981820148621 [⟨31,100000000,246316301219260557⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1759,722⟩ ⟨2864,1046⟩) 2926 2950 50675 8778 433650) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2926 2950 50675 8778 433650) 31 246316301219260557 := ⟨r6,49,336,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2950 260962262114246868 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2926 2950 50675 8778 433650) := schedule (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2950 260962262114246868 13994693083164694 [⟨31,100000000,246316301219260557⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2864,1046⟩ (finish auxSeed6)) 2926 2950 50675 8778 433650) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2926 2950 50675 8778 433650 260962262114246868 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1759,722⟩ sched6_0 (WindowCoverSemantic.more ⟨1759,722⟩ ⟨2864,1046⟩ sched6_1 (WindowCoverSemantic.last ⟨2864,1046⟩ sched6_2))⟩
def stops : List Stop := [⟨699150,144637352554846459,121194951326193252⟩,⟨637200,122670103540961631,143162200340078080⟩,⟨584100,102568186683273907,163264117197765804⟩,⟨522150,67517437767333932,198314866113705779⟩,⟨477900,46338535077709047,219493768803330664⟩,⟨433650,4870041766792843,260962262114246868⟩]
theorem gate : doorsSemantic d0 2926 2950 50675 8778 stops := ⟨f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨458578102895252680897,350636626273416913,1001120,[]⟩
theorem fit : fitAllPlus d0 g0loss 2926 2950 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2950 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[21728],[46324,44631],[52550,51249,35625],[60447,59471,49426,42185],[64179,63314,54754,49107,35006],[67816,67043,59593,54943,44847,36064]],[(0,433650),(433650,47749),(481399,47749),(529148,47749),(576897,7203),(584100,40546),(624646,12554),(637200,35195),(672395,47749),(720144,47749),(767893,47749),(815642,47749),(863391,47749),(911140,47749),(958889,143247),(1102136,2130952381)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2926 2950 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2926 2950 50675 8778 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2926to2950

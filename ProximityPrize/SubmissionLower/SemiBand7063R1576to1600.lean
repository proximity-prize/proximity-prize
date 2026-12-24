import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1576to1600
theorem fp : FracPrice 1576 49325 4728 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,520000,590873,590873⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 520000 66314760857186035536 := approveClipFast 4000 1240 620 520000 100 760 3289 66314760857186035536 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5700,3115507,3153857⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1576 1600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 803 520000 64503128131397463528 := approveClipFast 4000 1312 803 520000 0 940 3101 64503128131397463528 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 803 5700 518478375599715528 := approveClipFast 4000 1312 803 5700 0 940 3101 518478375599715528 (by decide +kernel)
theorem e6 : Band.Earn 4000 1240 620 5700 547273619831947536 := approveClipFast 4000 1240 620 5700 100 760 3289 547273619831947536 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,520000,5700,11,775,377,645,803,620,1240,6⟩,766,775,648,12,11,0,6453,173756,3456496,331319,3456496,353194,33855,⟨2498,6,667,55,48,64,11,113,29,3005100520015,422,131⟩,⟨26061,6,667,94,468,225,20,360,83,41,921,269⟩,4000,1312,1646,163⟩
theorem ts1 : SoundFracSemi r1 1600 49325 4728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1576 1600 49325 4728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1576 1600 g0 g1 g0loss 64503128131397463528 518478375599715528 66314760857186035536 547273619831947536 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1576 1600 49325 4728 624000) 25 124871733930095443 := ⟨r1,130,398,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1600 151690939530931480 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1576 1600 49325 4728 624000) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1600 151690939530931480 8642171836786783 [⟨25,100000000,124871733930095443⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1576 1600 49325 4728 624000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 624000) 25 124871733930095443 := ⟨r1,130,398,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1600 151690939530931480 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 624000) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1600 151690939530931480 17292101454979957 [⟨25,100000000,124871733930095443⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 624000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1576 1600 49325 4728 624000) 25 124871733930095443 := ⟨r1,130,398,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1600 151690939530931480 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1576 1600 49325 4728 624000) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1600 151690939530931480 25942031073173130 [⟨25,100000000,124871733930095443⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1576 1600 49325 4728 624000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1576 1600 49325 4728 624000 151690939530931480 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,5250,3018355,3055226⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1576 1600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 791 520000 65103756507055320624 := approveClipFast 4000 1312 791 520000 0 940 3113 65103756507055320624 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 791 5250 467894359378356624 := approveClipFast 4000 1312 791 5250 0 940 3113 467894359378356624 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 5250 489728666970175536 := approveClipFast 4000 1240 620 5250 100 760 3289 489728666970175536 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,520000,5250,11,765,377,656,791,620,1240,6⟩,756,765,659,10,9,0,6829,183941,2747148,263325,2747148,284986,27317,⟨3143,6,667,65,51,80,11,121,31,3005800580016,466,149⟩,⟨32790,6,667,107,491,258,21,406,93,44,1045,305⟩,4485,1434,1772,175⟩
theorem ts2 : SoundFracSemi r2 1600 49325 4728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1576 1600 49325 4728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1576 1600 g0 g1 g0loss 65103756507055320624 467894359378356624 66314760857186035536 489728666970175536 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1576 1600 49325 4728 523200) 24 155250099731269149 := ⟨r2,109,388,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1600 185360431205680945 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1576 1600 49325 4728 523200) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1600 185360431205680945 9721267981015328 [⟨24,100000000,155250099731269149⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1576 1600 49325 4728 523200) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 523200) 24 155250099731269149 := ⟨r2,109,388,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1600 185360431205680945 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 523200) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1600 185360431205680945 19451262411054574 [⟨24,100000000,155250099731269149⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 523200) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1576 1600 49325 4728 523200) 24 155250099731269149 := ⟨r2,109,388,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1600 185360431205680945 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1576 1600 49325 4728 523200) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1600 185360431205680945 29181256841093819 [⟨24,100000000,155250099731269149⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1576 1600 49325 4728 523200) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1576 1600 49325 4728 523200 185360431205680945 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4850,2916866,2952192⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1576 1600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 777 520000 65786564289386935872 := approveClipFast 4000 1312 777 520000 0 940 3127 65786564289386935872 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 777 4850 423301295343886272 := approveClipFast 4000 1312 777 4850 0 940 3127 423301295343886272 (by decide +kernel)
theorem e12 : Band.Earn 4000 1240 620 4850 438577597759711536 := approveClipFast 4000 1240 620 4850 100 760 3289 438577597759711536 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,520000,4850,11,754,367,654,777,620,1240,6⟩,745,754,657,9,8,0,7002,188621,2457098,235522,2457098,257037,24638,⟨3515,6,667,71,52,89,11,137,30,3005800640015,518,161⟩,⟨36661,6,667,115,489,265,22,443,94,45,1130,322⟩,5084,1580,1801,178⟩
theorem ts3 : SoundFracSemi r3 1600 49325 4728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1576 1600 49325 4728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1576 1600 g0 g1 g0loss 65786564289386935872 423301295343886272 66314760857186035536 438577597759711536 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1576 1600 49325 4728 480000) 22 173953584955523792 := ⟨r3,100,387,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1600 212480291687965208 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1576 1600 49325 4728 480000) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1600 212480291687965208 12484163080740076 [⟨22,100000000,173953584955523792⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1576 1600 49325 4728 480000) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 480000) 22 173953584955523792 := ⟨r3,100,387,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1600 212480291687965208 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 480000) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1600 212480291687965208 24979532766723737 [⟨22,100000000,173953584955523792⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 480000) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1576 1600 49325 4728 480000) 22 173953584955523792 := ⟨r3,100,387,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1600 212480291687965208 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1576 1600 49325 4728 480000) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1600 212480291687965208 37474902452707399 [⟨22,100000000,173953584955523792⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1576 1600 49325 4728 480000) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1576 1600 49325 4728 480000 212480291687965208 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed6 : Seed := ⟨g0,4650,2859576,2894028⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1576 1600 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 769 520000 66168098678345465448 := approveClipFast 4000 1312 769 520000 0 940 3135 66168098678345465448 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 769 4650 400935458887827048 := approveClipFast 4000 1312 769 4650 0 940 3135 400935458887827048 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4650 413002063154479536 := approveClipFast 4000 1240 620 4650 100 760 3289 413002063154479536 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,520000,4650,11,748,364,661,769,620,1240,6⟩,739,748,664,8,7,0,7320,197256,2072648,198671,2072648,220146,21101,⟨4166,6,667,79,55,91,12,147,33,3006200710017,570,179⟩,⟨43461,6,667,127,510,312,22,506,96,47,1265,348⟩,5727,1800,1920,188⟩
theorem ts6 : SoundFracSemi r6 1600 49325 4728 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1576 1600 49325 4728 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1576 1600 g0 g1 g0loss 66168098678345465448 400935458887827048 66314760857186035536 413002063154479536 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1576 1600 49325 4728 417600) 21 217865756052404068 := ⟨r6,87,384,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1600 261811541337559808 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1576 1600 49325 4728 417600) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1600 261811541337559808 14265102573569168 [⟨21,100000000,217865756052404068⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1576 1600 49325 4728 417600) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 417600) 21 217865756052404068 := ⟨r6,87,384,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1600 261811541337559808 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 417600) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1600 261811541337559808 28543010440714473 [⟨21,100000000,217865756052404068⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1576 1600 49325 4728 417600) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1576 1600 49325 4728 417600) 21 217865756052404068 := ⟨r6,87,384,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1600 261811541337559808 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1576 1600 49325 4728 417600) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1600 261811541337559808 42820918307859779 [⟨21,100000000,217865756052404068⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1576 1600 49325 4728 417600) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1576 1600 49325 4728 417600 261811541337559808 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨624000,114073926559452231,151690939530931480⟩,⟨523200,80404434884702766,185360431205680945⟩,⟨480000,53284574402418503,212480291687965208⟩,⟨417600,3953324752823903,261811541337559808⟩]
theorem gate : doorsSemantic d0 1576 1600 49325 4728 stops := ⟨f1,f2,f3,f6,trivial⟩
def ticket : Ticket := ⟨455957138089283026945,347570856596570113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1576 1600 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1600 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20292],[48637,47397],[55824,54889,38782],[62758,62022,50833,41701]],[(0,417600),(417600,47749),(465349,14651),(480000,33098),(513098,14651),(527749,33098),(560847,14651),(575498,33098),(608596,15404),(624000,32345),(656345,15404),(671749,47749),(719498,32345),(751843,47749),(799592,47749),(847341,47749),(895090,238745),(1133835,2130907531)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1576 1600 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1576 1600 49325 4728 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1576to1600

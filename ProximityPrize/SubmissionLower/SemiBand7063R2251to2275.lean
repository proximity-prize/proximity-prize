import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2251to2275
theorem fp : FracPrice 2251 50000 6753 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,840000,591629,591629⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 743 840000 108963273330403540344 := approveClipFast 4000 1312 743 840000 20 890 3161 108963273330403540344 (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 840000 107231281340424751080 := approveClipFast 4000 1240 620 840000 110 720 3289 107231281340424751080 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5727,4201737,4240168⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2251 2275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 743 5727 550549876078139904 := approveClipFast 4000 1312 743 5727 20 890 3161 550549876078139904 (by decide +kernel)
theorem e5 : Band.Earn 4000 1240 620 5727 550624102855268760 := approveClipFast 4000 1240 620 5727 110 720 3289 550624102855268760 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,840000,5727,8,739,368,637,743,620,1240,6⟩,731,731,640,12,12,1,12701,172242,3369482,455082,4287822,579113,78215,⟨2563,6,667,55,49,66,11,113,29,3005700490015,404,129⟩,⟨18973,6,667,82,360,166,20,357,59,29,846,221⟩,4828,1542,1407,136⟩
theorem ts1 : SoundFracSemi r1 2275 50000 6753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2251 2275 50000 6753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2251 2275 g0 g1 g0loss 108963273330403540344 550549876078139904 107231281340424751080 550624102855268760 g0ok g1ok g0lossok fp e0 e4 e2 e5 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2251 2275 50000 6753 696150) 33 115578062904285378 := ⟨r1,102,371,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2275 127901388668888556 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2251 2275 50000 6753 696150) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2275 127901388668888556 3904037031816993 [⟨33,100000000,115578062904285378⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2251 2275 50000 6753 696150) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 696150) 33 115578062904285378 := ⟨r1,102,371,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 127901388668888556 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 696150) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 127901388668888556 7811578583848032 [⟨33,100000000,115578062904285378⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 696150) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2251 2275 50000 6753 696150) 33 115578062904285378 := ⟨r1,102,371,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2275 127901388668888556 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2251 2275 50000 6753 696150) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2275 127901388668888556 11719120135879072 [⟨33,100000000,115578062904285378⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2251 2275 50000 6753 696150) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2251 2275 50000 6753 696150 127901388668888556 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,5392,4101630,4138995⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2251 2275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 727 840000 110173856952390878160 := approveClipFast 4000 1312 727 840000 35 890 3177 110173856952390878160 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 727 5392 514098282444863184 := approveClipFast 4000 1312 727 5392 35 890 3177 514098282444863184 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5392 507786782008752360 := approveClipFast 4000 1240 620 5392 110 720 3289 507786782008752360 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,840000,5392,8,732,369,637,727,620,1240,6⟩,724,724,640,11,11,1,12654,171604,3020687,407974,3870530,522753,70603,⟨2859,6,667,60,50,74,11,114,31,3005700540015,435,139⟩,⟨21164,6,667,87,375,170,21,389,61,30,908,233⟩,5304,1696,1442,140⟩
theorem ts2 : SoundFracSemi r2 2275 50000 6753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2251 2275 50000 6753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2251 2275 g0 g1 g0loss 110173856952390878160 514098282444863184 107231281340424751080 507786782008752360 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2251 2275 50000 6753 648375) 33 129464037326600465 := ⟨r2,95,363,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2275 141787363091203643 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2251 2275 50000 6753 648375) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2275 141787363091203643 3904037031816993 [⟨33,100000000,129464037326600465⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2251 2275 50000 6753 648375) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 648375) 33 129464037326600465 := ⟨r2,95,363,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 141787363091203643 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 648375) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 141787363091203643 7811578583848032 [⟨33,100000000,129464037326600465⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 648375) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2251 2275 50000 6753 648375) 33 129464037326600465 := ⟨r2,95,363,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2275 141787363091203643 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2251 2275 50000 6753 648375) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2275 141787363091203643 11719120135879072 [⟨33,100000000,129464037326600465⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2251 2275 50000 6753 648375) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2251 2275 50000 6753 648375 141787363091203643 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def g2 : Grid := ⟨4000,1220,2923,⟨1265931511,5812716233090,2012371239450,63762102039975456⟩,12824852143932⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 719 840000 110778793250542624008 := approveClipFast 4000 1312 719 840000 35 890 3185 110778793250542624008 (by decide +kernel)
theorem e11 : Band.Earn 4000 1220 610 840000 104867761900684811904 := approveClipFast 4000 1220 610 840000 110 720 3301 104867761900684811904 (by decide +kernel)
def auxSeed4 : Seed := ⟨g0,4843,3907636,3942932⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2251 2275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 719 4843 445104708783235848 := approveClipFast 4000 1312 719 4843 35 890 3185 445104708783235848 (by decide +kernel)
theorem e14 : Band.Earn 4000 1220 610 4843 428303059417902384 := approveClipFast 4000 1220 610 4843 110 720 3301 428303059417902384 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,840000,4843,8,718,359,636,719,610,1220,6⟩,712,718,639,10,9,0,13054,177068,2580495,348521,2580495,364594,49242,⟨3346,6,667,65,54,85,11,136,29,3006100590015,487,151⟩,⟨24775,6,667,97,371,183,22,420,65,32,999,257⟩,4726,1466,1479,159⟩
theorem ts4 : SoundFracSemi r4 2275 50000 6753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2251 2275 50000 6753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2251 2275 g0 g2 g0loss 110778793250542624008 445104708783235848 104867761900684811904 428303059417902384 g0ok g2ok g0lossok fp e9 e13 e11 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2251 2275 50000 6753 559650) 29 156596226413363331 := ⟨r4,82,359,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2275 174374029449785843 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2251 2275 50000 6753 559650) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2275 174374029449785843 5683121166612410 [⟨29,100000000,156596226413363331⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2251 2275 50000 6753 559650) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 559650) 29 156596226413363331 := ⟨r4,82,359,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 174374029449785843 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 559650) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 174374029449785843 11371343876280113 [⟨29,100000000,156596226413363331⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 559650) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2251 2275 50000 6753 559650) 29 156596226413363331 := ⟨r4,82,359,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2275 174374029449785843 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2251 2275 50000 6753 559650) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2275 174374029449785843 17059566585947816 [⟨29,100000000,156596226413363331⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2251 2275 50000 6753 559650) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2251 2275 50000 6753 559650 174374029449785843 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4461,3744488,3778045⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2251 2275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 703 840000 111999019303547208648 := approveClipFast 4000 1312 703 840000 50 890 3201 111999019303547208648 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 703 4461 400427945849184408 := approveClipFast 4000 1312 703 4461 50 890 3201 400427945849184408 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4461 388737391835299320 := approveClipFast 4000 1240 620 4461 110 720 3289 388737391835299320 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,840000,4461,8,705,354,635,703,620,1240,6⟩,699,705,638,9,8,0,13220,179334,2085133,281618,2085133,298807,40356,⟨4141,6,667,72,61,90,12,143,34,4006900650017,533,167⟩,⟨30660,6,667,108,412,193,24,482,70,34,1127,284⟩,5281,1656,1579,169⟩
theorem ts5 : SoundFracSemi r5 2275 50000 6753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2251 2275 50000 6753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2251 2275 g0 g1 g0loss 111999019303547208648 400427945849184408 107231281340424751080 388737391835299320 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2251 2275 50000 6753 477750) 27 194993558972863658 := ⟨r5,70,351,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2275 216768232035734041 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2251 2275 50000 6753 477750) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2275 216768232035734041 6989990501937640 [⟨27,100000000,194993558972863658⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2251 2275 50000 6753 477750) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 477750) 27 194993558972863658 := ⟨r5,70,351,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 216768232035734041 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 477750) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 216768232035734041 13986255678733740 [⟨27,100000000,194993558972863658⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 477750) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2251 2275 50000 6753 477750) 27 194993558972863658 := ⟨r5,70,351,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2275 216768232035734041 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2251 2275 50000 6753 477750) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2275 216768232035734041 20982520855529839 [⟨27,100000000,194993558972863658⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2251 2275 50000 6753 477750) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2251 2275 50000 6753 477750 216768232035734041 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4255,3644353,3676842⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2251 2275 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 703 4255 372913599038699448 := approveClipFast 4000 1312 703 4255 50 890 3201 372913599038699448 (by decide +kernel)
theorem e19 : Band.Earn 4000 1240 620 4255 362395636329680280 := approveClipFast 4000 1240 620 4255 110 720 3289 362395636329680280 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,840000,4255,8,698,347,635,703,620,1240,6⟩,693,698,638,8,7,0,13546,183785,1878924,253767,1689820,228227,30824,⟨4596,6,667,79,61,99,12,152,36,4006900710018,575,181⟩,⟨34025,6,667,117,405,199,25,509,74,35,1208,306⟩,5222,1644,1625,190⟩
theorem ts6 : SoundFracSemi r6 2275 50000 6753 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2251 2275 50000 6753 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2251 2275 g0 g1 g0loss 111999019303547208648 372913599038699448 107231281340424751080 362395636329680280 g0ok g1ok g0lossok fp e15 e18 e2 e19 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2251 2275 50000 6753 429975) 25 227730882440308360 := ⟨r6,63,351,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2275 254819380865196364 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2251 2275 50000 6753 429975) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2275 254819380865196364 8730329511750972 [⟨25,100000000,227730882440308360⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2251 2275 50000 6753 429975) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 429975) 25 227730882440308360 := ⟨r6,63,351,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 254819380865196364 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 429975) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2275 254819380865196364 17468495941031125 [⟨25,100000000,227730882440308360⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2251 2275 50000 6753 429975) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2251 2275 50000 6753 429975) 25 227730882440308360 := ⟨r6,63,351,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2275 254819380865196364 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2251 2275 50000 6753 429975) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2275 254819380865196364 26206662370311279 [⟨25,100000000,227730882440308360⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2251 2275 50000 6753 429975) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2251 2275 50000 6753 429975 254819380865196364 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨696150,137863477421495155,127901388668888556⟩,⟨648375,123977502999180068,141787363091203643⟩,⟨559650,91390836640597868,174374029449785843⟩,⟨477750,48996634054649670,216768232035734041⟩,⟨429975,10945485225187347,254819380865196364⟩]
theorem gate : doorsSemantic d0 2251 2275 50000 6753 stops := ⟨f1,f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨460608297767244447745,351115947814528513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2251 2275 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2275 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[28497],[47129,43299],[58072,55644,44897],[64312,62353,54348,41106],[66638,64819,57530,46301,30870]],[(0,429975),(429975,47775),(477750,47749),(525499,47749),(573248,47749),(620997,47749),(668746,47749),(716495,47749),(764244,47749),(811993,95498),(907491,190970),(1098461,2130972582)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2251 2275 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2251 2275 50000 6753 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2251to2275

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2376to2400
theorem fp : FracPrice 2376 50125 7128 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,900000,591715,591715⟩
def g2 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5300,4264879,4301927⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2376 2400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 741 900000 116910121296937990680 := approveClipFast 4000 1312 741 900000 30 940 3163 116910121296937990680 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 741 5300 495819022335797880 := approveClipFast 4000 1312 741 5300 30 940 3163 495819022335797880 (by decide +kernel)
theorem e9 : Band.Earn 4000 1204 602 900000 110348072346683194272 := approveClipFast 4000 1204 602 900000 100 760 3310 110348072346683194272 (by decide +kernel)
theorem e10 : Band.Earn 4000 1204 602 5300 477004078845322272 := approveClipFast 4000 1204 602 5300 100 760 3310 477004078845322272 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,900000,5300,8,725,355,635,741,602,1204,6⟩,717,717,638,11,11,1,14605,178698,3027800,430566,3922797,557839,79327,⟨2852,6,667,60,50,89,10,130,28,3005700540014,451,139⟩,⟨20054,6,667,85,360,245,17,333,73,36,840,241⟩,5583,1722,1392,135⟩
theorem ts2 : SoundFracSemi r2 2400 50125 7128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2376 2400 50125 7128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2376 2400 g0 g2 g0loss 116910121296937990680 495819022335797880 110348072346683194272 477004078845322272 g0ok g2ok g0lossok fp e7 e8 e9 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2376 2400 50125 7128 648000) 32 128503571689591341 := ⟨r2,90,370,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2400 141974532690829672 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2376 2400 50125 7128 648000) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2400 141974532690829672 4277821501928254 [⟨32,100000000,128503571689591341⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2376 2400 50125 7128 648000) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 648000) 32 128503571689591341 := ⟨r2,90,370,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 141974532690829672 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 648000) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 141974532690829672 8559483057576135 [⟨32,100000000,128503571689591341⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 648000) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2376 2400 50125 7128 648000) 32 128503571689591341 := ⟨r2,90,370,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2400 141974532690829672 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2376 2400 50125 7128 648000) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2400 141974532690829672 12841144613224016 [⟨32,100000000,128503571689591341⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2376 2400 50125 7128 648000) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2376 2400 50125 7128 648000 141974532690829672 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4829,4085638,4120875⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2376 2400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 721 900000 118537970737320712944 := approveClipFast 4000 1312 721 900000 30 940 3183 118537970737320712944 (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 721 4829 442309319237933280 := approveClipFast 4000 1312 721 4829 30 940 3183 442309319237933280 (by decide +kernel)
theorem e13 : Band.Earn 4000 1204 602 4829 419164274269317312 := approveClipFast 4000 1204 602 4829 100 760 3310 419164274269317312 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,900000,4829,8,713,353,635,721,602,1204,6⟩,708,713,638,10,9,0,14708,179970,2610309,371197,2430221,345588,49144,⟨3308,6,667,65,54,84,11,134,29,3005900600015,491,149⟩,⟨23261,6,667,96,340,241,18,347,77,38,920,267⟩,4437,1348,1431,165⟩
theorem ts3 : SoundFracSemi r3 2400 50125 7128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2376 2400 50125 7128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2376 2400 g0 g2 g0loss 118537970737320712944 442309319237933280 110348072346683194272 419164274269317312 g0ok g2ok g0lossok fp e11 e12 e9 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2376 2400 50125 7128 561600) 30 156699285338580496 := ⟨r3,78,360,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2400 172876232317099181 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2376 2400 50125 7128 561600) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2400 172876232317099181 5160352835245398 [⟨30,100000000,156699285338580496⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2376 2400 50125 7128 561600) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 561600) 30 156699285338580496 := ⟨r3,78,360,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 172876232317099181 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 561600) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 172876232317099181 10325337942335388 [⟨30,100000000,156699285338580496⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 561600) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2376 2400 50125 7128 561600) 30 156699285338580496 := ⟨r3,78,360,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2400 172876232317099181 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2376 2400 50125 7128 561600) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2400 172876232317099181 15490323049425378 [⟨30,100000000,156699285338580496⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2376 2400 50125 7128 561600) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2376 2400 50125 7128 561600 172876232317099181 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4623,3995766,4030095⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2376 2400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 717 900000 118855326421485491760 := approveClipFast 4000 1312 717 900000 30 940 3187 118855326421485491760 (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 717 4623 416580681019141512 := approveClipFast 4000 1312 717 4623 30 940 3187 416580681019141512 (by decide +kernel)
theorem e16 : Band.Earn 4000 1204 602 4623 393867034900618752 := approveClipFast 4000 1204 602 4623 100 760 3310 393867034900618752 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,900000,4623,8,706,348,634,717,602,1204,6⟩,701,706,637,9,9,0,14891,182226,2358807,335432,2208994,314128,44670,⟨3661,6,667,71,54,100,11,149,31,3006000650015,536,161⟩,⟨25741,6,667,99,377,263,19,383,83,41,974,279⟩,4961,1492,1473,170⟩
theorem ts4 : SoundFracSemi r4 2400 50125 7128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2376 2400 50125 7128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2376 2400 g0 g2 g0loss 118855326421485491760 416580681019141512 110348072346683194272 393867034900618752 g0ok g2ok g0lossok fp e14 e15 e9 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2376 2400 50125 7128 518400) 28 178554537868148121 := ⟨r4,72,358,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2400 198230037780997218 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2376 2400 50125 7128 518400) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2400 198230037780997218 6303336394062719 [⟨28,100000000,178554537868148121⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2376 2400 50125 7128 518400) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 518400) 28 178554537868148121 := ⟨r4,72,358,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 198230037780997218 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 518400) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 198230037780997218 12612331077129589 [⟨28,100000000,178554537868148121⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 518400) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2376 2400 50125 7128 518400) 28 178554537868148121 := ⟨r4,72,358,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2400 198230037780997218 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2376 2400 50125 7128 518400) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2400 198230037780997218 18921325760196459 [⟨28,100000000,178554537868148121⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2376 2400 50125 7128 518400) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2376 2400 50125 7128 518400 198230037780997218 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4317,3846437,3879258⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2376 2400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 699 900000 120249719105001063768 := approveClipFast 4000 1312 699 900000 30 940 3205 120249719105001063768 (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 699 4317 382010968638812376 := approveClipFast 4000 1312 699 4317 30 940 3205 382010968638812376 (by decide +kernel)
theorem e19 : Band.Earn 4000 1204 602 4317 356289582246144192 := approveClipFast 4000 1204 602 4317 100 760 3310 356289582246144192 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,900000,4317,8,696,347,634,699,602,1204,6⟩,691,696,636,8,7,0,11151,182861,1927852,274149,1828239,259983,36970,⟨4479,6,667,79,59,97,12,157,33,4006500730016,592,179⟩,⟨31495,6,667,115,371,270,20,407,88,43,1094,316⟩,5689,1720,1575,181⟩
theorem ts5 : SoundFracSemi r5 2400 50125 7128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2376 2400 50125 7128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2376 2400 g0 g2 g0loss 120249719105001063768 382010968638812376 110348072346683194272 356289582246144192 g0ok g2ok g0lossok fp e17 e18 e9 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2376 2400 50125 7128 446400) 27 224305780718307328 := ⟨r5,62,349,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2400 246120555129482770 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2376 2400 50125 7128 446400) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2400 246120555129482770 7003100916308111 [⟨27,100000000,224305780718307328⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2376 2400 50125 7128 446400) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 446400) 27 224305780718307328 := ⟨r5,62,349,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 246120555129482770 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 446400) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 246120555129482770 14012488276244240 [⟨27,100000000,224305780718307328⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 446400) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2376 2400 50125 7128 446400) 27 224305780718307328 := ⟨r5,62,349,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2400 246120555129482770 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2376 2400 50125 7128 446400) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2400 246120555129482770 21021875636180368 [⟨27,100000000,224305780718307328⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2376 2400 50125 7128 446400) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2376 2400 50125 7128 446400 246120555129482770 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4233,3801669,3834038⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2376 2400 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 693 900000 120702305369787541416 := approveClipFast 4000 1312 693 900000 30 940 3211 120702305369787541416 (by decide +kernel)
theorem e21 : Band.Earn 4000 1312 693 4233 372651565822235136 := approveClipFast 4000 1312 693 4233 30 940 3211 372651565822235136 (by decide +kernel)
theorem e22 : Band.Earn 4000 1204 602 4233 345974203086092352 := approveClipFast 4000 1204 602 4233 100 760 3310 345974203086092352 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,900000,4233,8,693,347,634,693,602,1204,6⟩,688,693,636,8,7,0,11151,182861,1802656,256345,1717433,244226,34730,⟨4790,6,667,79,64,103,12,163,34,4007100720016,592,181⟩,⟨33683,6,667,117,399,265,21,420,91,44,1119,323⟩,5722,1750,1612,185⟩
theorem ts6 : SoundFracSemi r6 2400 50125 7128 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2376 2400 50125 7128 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2376 2400 g0 g2 g0loss 120702305369787541416 372651565822235136 110348072346683194272 345974203086092352 g0ok g2ok g0lossok fp e20 e21 e9 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2376 2400 50125 7128 424800) 26 236380876754486071 := ⟨r6,59,346,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2400 260661642359856924 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2376 2400 50125 7128 424800) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2400 260661642359856924 7810398380063793 [⟨26,100000000,236380876754486071⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2376 2400 50125 7128 424800) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 424800) 26 236380876754486071 := ⟨r6,59,346,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 260661642359856924 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 424800) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2400 260661642359856924 15627807887014863 [⟨26,100000000,236380876754486071⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2376 2400 50125 7128 424800) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2376 2400 50125 7128 424800) 26 236380876754486071 := ⟨r6,59,346,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2400 260661642359856924 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2376 2400 50125 7128 424800) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2400 260661642359856924 23445217393965932 [⟨26,100000000,236380876754486071⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2376 2400 50125 7128 424800) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2376 2400 50125 7128 424800 260661642359856924 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨648000,123790333399554039,141974532690829672⟩,⟨561600,92888633773284530,172876232317099181⟩,⟨518400,67534828309386493,198230037780997218⟩,⟨446400,19644310960900941,246120555129482770⟩,⟨424800,5103223730526787,260661642359856924⟩]
theorem gate : doorsSemantic d0 2376 2400 50125 7128 stops := ⟨f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨461472213911984799745,351774420485824513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2376 2400 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2400 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22027],[34664,31333],[52445,51082,46740],[58352,57259,53890,37763],[64240,63341,60630,49331,40355]],[(0,424800),(424800,47749),(472549,47749),(520298,47749),(568047,47749),(615796,47749),(663545,47749),(711294,47749),(759043,47749),(806792,47749),(854541,95498),(950039,190996),(1141035,2130929633)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2376 2400 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2376 2400 50125 7128 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2376to2400

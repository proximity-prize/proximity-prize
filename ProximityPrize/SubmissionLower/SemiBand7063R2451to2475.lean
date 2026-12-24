import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2451to2475
theorem fp : FracPrice 2451 50200 7353 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,950000,591840,591840⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 950000 116488178989571194272 := approveClipFast 4000 1204 602 950000 100 760 3310 116488178989571194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5245,4360774,4397626⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2451 2475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 735 950000 123938999072658280656 := approveClipFast 4000 1312 735 950000 30 940 3169 123938999072658280656 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 735 5245 491254235876238336 := approveClipFast 4000 1312 735 5245 30 940 3169 491254235876238336 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5245 470249961538145472 := approveClipFast 4000 1204 602 5245 100 760 3310 470249961538145472 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,950000,5245,7,721,354,634,735,602,1204,6⟩,713,714,637,11,11,1,15470,178417,2965454,434362,4364471,639282,93638,⟨2912,6,667,60,51,75,11,115,31,3005800540015,436,139⟩,⟨19879,6,667,85,353,235,17,324,72,36,831,240⟩,6111,1950,1379,127⟩
theorem ts1 : SoundFracSemi r1 2475 50200 7353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2451 2475 50200 7353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2451 2475 g0 g1 g0loss 123938999072658280656 491254235876238336 116488178989571194272 470249961538145472 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2451 2475 50200 7353 645975) 33 124943659760780659 := ⟨r1,87,367,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2475 137302974334041993 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2451 2475 50200 7353 645975) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2475 137302974334041993 3915756173443266 [⟨33,100000000,124943659760780659⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2451 2475 50200 7353 645975) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 645975) 33 124943659760780659 := ⟨r1,87,367,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2475 137302974334041993 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 645975) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2475 137302974334041993 7835027386972287 [⟨33,100000000,124943659760780659⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 645975) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2451 2475 50200 7353 645975) 33 124943659760780659 := ⟨r1,87,367,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2475 137302974334041993 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2451 2475 50200 7353 645975) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2475 137302974334041993 11754298600501308 [⟨33,100000000,124943659760780659⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2451 2475 50200 7353 645975) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2451 2475 50200 7353 645975 137302974334041993 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4783,4175744,4210785⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2451 2475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 719 950000 125302092142493009664 := approveClipFast 4000 1312 719 950000 30 940 3185 125302092142493009664 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 719 4783 436994378731697616 := approveClipFast 4000 1312 719 4783 30 940 3185 436994378731697616 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4783 413515376157860352 := approveClipFast 4000 1204 602 4783 100 760 3310 413515376157860352 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,950000,4783,7,709,350,634,719,602,1204,6⟩,704,709,637,10,9,0,15689,180956,2560174,374999,2460498,360399,52789,⟨3373,6,667,65,55,86,11,129,31,3006300580015,474,151⟩,⟨23025,6,667,95,343,247,18,342,80,40,909,268⟩,4409,1406,1417,163⟩
theorem ts3 : SoundFracSemi r3 2475 50200 7353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2451 2475 50200 7353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2451 2475 g0 g1 g0loss 125302092142493009664 436994378731697616 116488178989571194272 413515376157860352 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2451 2475 50200 7353 556875) 30 155919992210202341 := ⟨r3,75,359,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2475 172114717482073633 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2451 2475 50200 7353 556875) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2475 172114717482073633 5166153557819950 [⟨30,100000000,155919992210202341⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2451 2475 50200 7353 556875) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 556875) 30 155919992210202341 := ⟨r3,75,359,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2475 172114717482073633 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 556875) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2475 172114717482073633 10336944594594299 [⟨30,100000000,155919992210202341⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 556875) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2451 2475 50200 7353 556875) 30 155919992210202341 := ⟨r3,75,359,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2475 172114717482073633 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2451 2475 50200 7353 556875) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2475 172114717482073633 15507735631368649 [⟨30,100000000,155919992210202341⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2451 2475 50200 7353 556875) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2451 2475 50200 7353 556875 172114717482073633 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4426,4006315,4039697⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2451 2475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 701 950000 126780455717998255008 := approveClipFast 4000 1312 701 950000 30 940 3203 126780455717998255008 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 701 4426 395933354901415152 := approveClipFast 4000 1312 701 4426 30 940 3203 395933354901415152 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4426 369675014727640032 := approveClipFast 4000 1204 602 4426 100 760 3310 369675014727640032 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,950000,4426,7,697,347,633,701,602,1204,6⟩,692,697,635,9,8,0,11770,181939,2067904,302894,2014038,295004,43210,⟨4176,6,667,72,61,110,11,159,32,4006800660016,552,167⟩,⟨28506,6,667,106,380,264,20,410,85,42,1043,295⟩,5355,1622,1517,174⟩
theorem ts4 : SoundFracSemi r4 2475 50200 7353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2451 2475 50200 7353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2451 2475 g0 g1 g0loss 126780455717998255008 395933354901415152 116488178989571194272 369675014727640032 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2451 2475 50200 7353 475200) 28 199446159851587874 := ⟨r4,64,350,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2475 219143347010324000 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2451 2475 50200 7353 475200) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2475 219143347010324000 6310421937800407 [⟨28,100000000,199446159851587874⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2451 2475 50200 7353 475200) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 475200) 28 199446159851587874 := ⟨r4,64,350,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2475 219143347010324000 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 475200) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2475 219143347010324000 12626508525054687 [⟨28,100000000,199446159851587874⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 475200) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2451 2475 50200 7353 475200) 28 199446159851587874 := ⟨r4,64,350,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2475 219143347010324000 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2451 2475 50200 7353 475200) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2475 219143347010324000 18942595112308968 [⟨28,100000000,199446159851587874⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2451 2475 50200 7353 475200) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2451 2475 50200 7353 475200 219143347010324000 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4225,3898327,3930651⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2451 2475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 687 950000 127890202377822015456 := approveClipFast 4000 1312 687 950000 30 940 3217 127890202377822015456 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 687 4225 373433292311219856 := approveClipFast 4000 1312 687 4225 30 940 3217 373433292311219856 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4225 344991786023230272 := approveClipFast 4000 1204 602 4225 100 760 3310 344991786023230272 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,950000,4225,7,690,347,633,687,602,1204,6⟩,685,690,635,8,7,0,11770,181939,1768067,258976,1740678,254964,37345,⟨4884,6,667,79,65,105,12,166,34,4007200730017,601,183⟩,⟨33341,6,667,117,392,263,21,425,89,44,1124,321⟩,6026,1836,1603,183⟩
theorem ts6 : SoundFracSemi r6 2475 50200 7353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2451 2475 50200 7353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2451 2475 g0 g1 g0loss 127890202377822015456 373433292311219856 116488178989571194272 344991786023230272 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2451 2475 50200 7353 423225) 27 242218825426208368 := ⟨r6,57,343,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2475 264057678681738510 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2451 2475 50200 7353 423225) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2475 264057678681738510 7010973061270687 [⟨27,100000000,242218825426208368⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2451 2475 50200 7353 423225) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 423225) 27 242218825426208368 := ⟨r6,57,343,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2475 264057678681738510 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 423225) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2475 264057678681738510 14028239632724069 [⟨27,100000000,242218825426208368⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2451 2475 50200 7353 423225) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2451 2475 50200 7353 423225) 27 242218825426208368 := ⟨r6,57,343,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2475 264057678681738510 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2451 2475 50200 7353 423225) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2475 264057678681738510 21045506204177451 [⟨27,100000000,242218825426208368⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2451 2475 50200 7353 423225) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2451 2475 50200 7353 423225 264057678681738510 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨645975,128461891756341718,137302974334041993⟩,⟨556875,93650148608310078,172114717482073633⟩,⟨475200,46621519080059711,219143347010324000⟩,⟨423225,1707187408645201,264057678681738510⟩]
theorem gate : doorsSemantic d0 2451 2475 50200 7353 stops := ⟨f1,f3,f4,f6,trivial⟩
def ticket : Ticket := ⟨461990952140596690945,352169800233242113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2451 2475 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2475 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[15210],[46304,45728],[58490,58131,46439],[65016,64726,55909,41984]],[(0,423225),(423225,47749),(470974,4226),(475200,43523),(518723,4226),(522949,43523),(566472,4226),(570698,43523),(614221,4226),(618447,43523),(661970,4226),(666196,47749),(713945,47749),(761694,47749),(809443,47749),(857192,95498),(952690,186770),(1139460,2130929183)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2451 2475 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2451 2475 50200 7353 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2451to2475

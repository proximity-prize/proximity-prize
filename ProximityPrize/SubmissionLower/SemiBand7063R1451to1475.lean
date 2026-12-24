import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1451to1475
theorem fp : FracPrice 1451 49200 4353 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,520000,591366,591366⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 831 520000 63046216797541468272 := approveClipFast 4000 1312 831 520000 0 1070 3073 63046216797541468272 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 520000 68926734499936014288 := approveClipFast 4000 1276 638 520000 100 760 3269 68926734499936014288 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,6618,3060525,3101270⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1451 1475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 831 6618 615745720639162224 := approveClipFast 4000 1312 831 6618 0 1070 3073 615745720639162224 (by decide +kernel)
theorem e5 : Band.Earn 4000 1276 638 6618 690169944679121808 := approveClipFast 4000 1276 638 6618 100 760 3269 690169944679121808 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,520000,6618,12,802,387,645,831,638,1276,5⟩,792,802,649,13,12,0,6655,167297,4172397,369155,4172397,398147,35226,⟨2070,6,667,51,43,72,10,110,28,14,413,128⟩,⟨23390,6,667,89,444,275,18,390,77,38,921,253⟩,4000,1312,1680,172⟩
theorem ts1 : SoundFracSemi r1 1475 49200 4353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1451 1475 49200 4353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1451 1475 g0 g1 g0loss 63046216797541468272 615745720639162224 68926734499936014288 690169944679121808 g0ok g1ok g0lossok fp e0 e4 e2 e5 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1451 1475 49200 4353 694725) 25 120641475664644288 := ⟨r1,157,415,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1475 147410962195920416 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1451 1475 49200 4353 694725) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1475 147410962195920416 8625895437334942 [⟨25,100000000,120641475664644288⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1451 1475 49200 4353 694725) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 694725) 25 120641475664644288 := ⟨r1,157,415,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 147410962195920416 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 694725) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 147410962195920416 17259534045310436 [⟨25,100000000,120641475664644288⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 694725) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1451 1475 49200 4353 694725) 25 120641475664644288 := ⟨r1,157,415,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1475 147410962195920416 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1451 1475 49200 4353 694725) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1475 147410962195920416 25893172653285931 [⟨25,100000000,120641475664644288⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1451 1475 49200 4353 694725) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1451 1475 49200 4353 694725 147410962195920416 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,5010,2772047,2808020⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1451 1475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 791 520000 65103233140618461720 := approveClipFast 4000 1312 791 520000 0 1070 3113 65103233140618461720 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 791 5010 437234796894013560 := approveClipFast 4000 1312 791 5010 0 1070 3113 437234796894013560 (by decide +kernel)
theorem e11 : Band.Earn 4000 1276 638 5010 476441384260460688 := approveClipFast 4000 1276 638 5010 100 760 3269 476441384260460688 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,520000,5010,12,769,374,643,791,638,1276,6⟩,759,769,647,10,9,0,6913,173862,2999648,265395,2999648,291632,25802,⟨2879,6,667,64,47,64,12,112,32,3005500560016,448,147⟩,⟨32534,7,656,101,486,256,21,416,89,44,1120,289⟩,4287,1408,1724,176⟩
theorem ts3 : SoundFracSemi r3 1475 49200 4353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1451 1475 49200 4353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1451 1475 g0 g1 g0loss 65103233140618461720 437234796894013560 68926734499936014288 476441384260460688 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1451 1475 49200 4353 557550) 21 133076856010597727 := ⟨r3,126,395,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1475 176940791636674771 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1451 1475 49200 4353 557550) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1475 176940791636674771 14238236120078788 [⟨21,100000000,133076856010597727⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1451 1475 49200 4353 557550) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 557550) 21 133076856010597727 := ⟨r3,126,395,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 176940791636674771 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 557550) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 176940791636674771 28489253416639390 [⟨21,100000000,133076856010597727⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 557550) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1451 1475 49200 4353 557550) 21 133076856010597727 := ⟨r3,126,395,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1475 176940791636674771 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1451 1475 49200 4353 557550) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1475 176940791636674771 42740270713199992 [⟨21,100000000,133076856010597727⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1451 1475 49200 4353 557550) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1451 1475 49200 4353 557550 176940791636674771 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4390,2604380,2637580⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1451 1475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 763 520000 66450136216648378176 := approveClipFast 4000 1312 763 520000 0 940 3141 66450136216648378176 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 763 4390 369843876664038576 := approveClipFast 4000 1312 763 4390 0 940 3141 369843876664038576 (by decide +kernel)
theorem e14 : Band.Earn 4000 1276 638 4390 394033605989583888 := approveClipFast 4000 1276 638 4390 100 760 3269 394033605989583888 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,520000,4390,12,750,369,642,763,638,1276,6⟩,742,750,646,9,8,0,7003,176164,2451544,216901,2176529,192569,17037,⟨3522,6,667,71,52,94,11,138,32,3005800640016,519,161⟩,⟨39808,6,667,119,523,321,21,497,92,46,1208,328⟩,4521,1404,1785,204⟩
theorem ts4 : SoundFracSemi r4 1475 49200 4353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1451 1475 49200 4353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1451 1475 g0 g1 g0loss 66450136216648378176 369843876664038576 68926734499936014288 394033605989583888 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1451 1475 49200 4353 477900) 19 162747483260894378 := ⟨r4,108,381,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1475 220935397609675400 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1451 1475 49200 4353 477900) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1475 220935397609675400 18951092275824867 [⟨19,100000000,162747483260894378⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1451 1475 49200 4353 477900) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 477900) 19 162747483260894378 := ⟨r4,108,381,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 220935397609675400 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 477900) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 220935397609675400 37919196297547028 [⟨19,100000000,162747483260894378⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 477900) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1451 1475 49200 4353 477900) 19 162747483260894378 := ⟨r4,108,381,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1475 220935397609675400 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1451 1475 49200 4353 477900) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1475 220935397609675400 56887300319269189 [⟨19,100000000,162747483260894378⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1451 1475 49200 4353 477900) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1451 1475 49200 4353 477900 220935397609675400 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4162,2530162,2562135⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1451 1475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 747 520000 67185054522438508368 := approveClipFast 4000 1312 747 520000 0 940 3157 67185054522438508368 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 747 4162 345761584806057696 := approveClipFast 4000 1312 747 4162 0 940 3157 345761584806057696 (by decide +kernel)
theorem e17 : Band.Earn 4000 1276 638 4162 363728810109325968 := approveClipFast 4000 1276 638 4162 100 760 3269 363728810109325968 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,520000,4162,12,741,368,641,747,638,1276,6⟩,733,741,645,8,7,0,6992,175890,2180503,192921,1949485,172481,15260,⟨3960,6,667,78,53,86,12,141,33,3005900710017,564,175⟩,⟨44756,6,667,128,529,321,22,520,96,48,1285,350⟩,5044,1566,1843,211⟩
theorem ts5 : SoundFracSemi r5 1475 49200 4353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1451 1475 49200 4353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1451 1475 g0 g1 g0loss 67185054522438508368 345761584806057696 68926734499936014288 363728810109325968 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1451 1475 49200 4353 442500) 18 187042073252090556 := ⟨r5,100,373,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1475 254801501937949857 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1451 1475 49200 4353 442500) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1475 254801501937949857 22103621257705049 [⟨18,100000000,187042073252090556⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1451 1475 49200 4353 442500) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 442500) 18 187042073252090556 := ⟨r5,100,373,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 254801501937949857 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 442500) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 254801501937949857 44227084178506520 [⟨18,100000000,187042073252090556⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 442500) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1451 1475 49200 4353 442500) 18 187042073252090556 := ⟨r5,100,373,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1475 254801501937949857 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1451 1475 49200 4353 442500) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1475 254801501937949857 66350547099307991 [⟨18,100000000,187042073252090556⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1451 1475 49200 4353 442500) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1451 1475 49200 4353 442500 254801501937949857 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4056,2492817,2524171⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1451 1475 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 737 520000 67631733959988083400 := approveClipFast 4000 1312 737 520000 0 940 3167 67631733959988083400 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 737 4056 335071458900058824 := approveClipFast 4000 1312 737 4056 0 940 3167 335071458900058824 (by decide +kernel)
theorem e20 : Band.Earn 4000 1276 638 4056 349639738340434128 := approveClipFast 4000 1276 638 4056 100 760 3269 349639738340434128 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,520000,4056,12,737,369,641,737,638,1276,6⟩,729,737,645,8,7,0,6967,175248,2046023,181023,1836544,162489,14376,⟨4221,6,667,79,56,92,12,145,34,3006300710017,568,179⟩,⟨47698,6,667,131,562,317,23,537,100,49,1320,360⟩,5118,1614,1879,214⟩
theorem ts6 : SoundFracSemi r6 1475 49200 4353 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1451 1475 49200 4353 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1451 1475 g0 g1 g0loss 67631733959988083400 335071458900058824 68926734499936014288 349639738340434128 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1451 1475 49200 4353 424800) 18 197014873714321364 := ⟨r6,96,368,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1475 264774302400180665 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1451 1475 49200 4353 424800) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1475 264774302400180665 22103621257705049 [⟨18,100000000,197014873714321364⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1451 1475 49200 4353 424800) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 424800) 18 197014873714321364 := ⟨r6,96,368,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 264774302400180665 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 424800) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1475 264774302400180665 44227084178506520 [⟨18,100000000,197014873714321364⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1451 1475 49200 4353 424800) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1451 1475 49200 4353 424800) 18 197014873714321364 := ⟨r6,96,368,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1475 264774302400180665 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1451 1475 49200 4353 424800) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1475 264774302400180665 66350547099307991 [⟨18,100000000,197014873714321364⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1451 1475 49200 4353 424800) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1451 1475 49200 4353 424800 264774302400180665 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨694725,118353903894463295,147410962195920416⟩,⟨557550,88824074453708940,176940791636674771⟩,⟨477900,44829468480708311,220935397609675400⟩,⟨442500,10963364152433854,254801501937949857⟩,⟨424800,990563690203046,264774302400180665⟩]
theorem gate : doorsSemantic d0 1451 1475 49200 4353 stops := ⟨f1,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨455098402501445074945,346916332520474113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1451 1475 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1475 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[12710],[28629,27731],[45930,45588,41809],[57753,57536,55261,45642],[63577,63398,61541,54210,39931]],[(0,424800),(424800,17700),(442500,30049),(472549,17700),(490249,30049),(520298,47749),(568047,47749),(615796,47749),(663545,31180),(694725,16569),(711294,31180),(742474,16569),(759043,31180),(790223,16569),(806792,31180),(837972,16569),(854541,31180),(885721,16569),(902290,47749),(950039,190996),(1141035,2130934681)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1451 1475 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1451 1475 49200 4353 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1451to1475

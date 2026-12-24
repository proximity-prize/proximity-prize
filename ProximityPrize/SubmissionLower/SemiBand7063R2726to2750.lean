import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2726to2750
theorem fp : FracPrice 2726 50475 8178 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1000000,591544,591544⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 717 1000000 132083133897047891760 := approveClipFast 4000 1312 717 1000000 30 940 3187 132083133897047891760 (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 1000000 122628285632459194272 := approveClipFast 4000 1204 602 1000000 100 760 3310 122628285632459194272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5355,4826810,4864048⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2726 2750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 717 5355 513408231740258280 := approveClipFast 4000 1312 717 5355 30 940 3187 513408231740258280 (by decide +kernel)
theorem e5 : Band.Earn 4000 1204 602 5355 483758196152499072 := approveClipFast 4000 1204 602 5355 100 760 3310 483758196152499072 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,1000000,5355,7,716,358,632,717,602,1204,6⟩,708,709,634,12,11,1,13780,174057,3052486,494566,4620592,748632,121293,⟨2829,6,667,56,54,73,11,113,31,3006200500015,410,133⟩,⟨17459,6,667,82,304,202,17,303,70,35,792,232⟩,5857,1900,1305,115⟩
theorem ts1 : SoundFracSemi r1 2750 50475 8178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2726 2750 50475 8178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2726 2750 g0 g1 g0loss 132083133897047891760 513408231740258280 122628285632459194272 483758196152499072 g0ok g1ok g0lossok fp e0 e4 e2 e5 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2726 2750 50475 8178 693000) 37 117449113153372044 := ⟨r1,84,358,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2750 126425755053234849 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2726 2750 50475 8178 693000) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2750 126425755053234849 2816360719269946 [⟨37,100000000,117449113153372044⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2726 2750 50475 8178 693000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 693000) 37 117449113153372044 := ⟨r1,84,358,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 126425755053234849 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 693000) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 126425755053234849 5635249589013438 [⟨37,100000000,117449113153372044⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 693000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2726 2750 50475 8178 693000) 37 117449113153372044 := ⟨r1,84,358,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2750 126425755053234849 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2726 2750 50475 8178 693000) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2750 126425755053234849 8454138458756929 [⟨37,100000000,117449113153372044⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2726 2750 50475 8178 693000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2726 2750 50475 8178 693000 126425755053234849 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4875,4621345,4656774⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2726 2750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 713 1000000 132383049993760139352 := approveClipFast 4000 1312 713 1000000 75 940 3191 132383049993760139352 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 713 4875 451281241572155352 := approveClipFast 4000 1312 713 4875 75 940 3191 451281241572155352 (by decide +kernel)
theorem e11 : Band.Earn 4000 1204 602 4875 424813172380774272 := approveClipFast 4000 1204 602 4875 100 760 3310 424813172380774272 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,1000000,4875,7,703,347,631,713,602,1204,6⟩,698,703,633,11,10,0,14256,180101,2660730,431093,2660730,460022,74533,⟨3246,6,667,60,58,83,11,126,31,4006400550015,453,141⟩,⟨20029,6,667,88,325,209,18,317,73,37,842,247⟩,4340,1352,1334,141⟩
theorem ts3 : SoundFracSemi r3 2750 50475 8178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2726 2750 50475 8178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2726 2750 g0 g1 g0loss 132383049993760139352 451281241572155352 122628285632459194272 424813172380774272 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2726 2750 50475 8178 594000) 33 143632785155823952 := ⟨r3,72,356,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2750 156041672410706035 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2726 2750 50475 8178 594000) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2750 156041672410706035 3931898671580004 [⟨33,100000000,143632785155823952⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2726 2750 50475 8178 594000) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 594000) 33 143632785155823952 := ⟨r3,72,356,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 156041672410706035 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 594000) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 156041672410706035 7867326873812979 [⟨33,100000000,143632785155823952⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 594000) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2726 2750 50475 8178 594000) 33 143632785155823952 := ⟨r3,72,356,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2750 156041672410706035 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2726 2750 50475 8178 594000) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2750 156041672410706035 11802755076045955 [⟨33,100000000,143632785155823952⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2726 2750 50475 8178 594000) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2726 2750 50475 8178 594000 156041672410706035 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4535,4449497,4483413⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2726 2750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 699 1000000 133723502594165994120 := approveClipFast 4000 1312 699 1000000 75 940 3205 133723502594165994120 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 699 4535 411548255938494720 := approveClipFast 4000 1312 699 4535 75 940 3205 411548255938494720 (by decide +kernel)
theorem e14 : Band.Earn 4000 1204 602 4535 383060447209135872 := approveClipFast 4000 1204 602 4535 100 760 3310 383060447209135872 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,1000000,4535,7,693,344,631,699,602,1204,6⟩,688,693,633,9,8,0,14406,181997,2186867,354318,2186867,382845,62028,⟨3949,6,667,71,59,86,12,145,33,4006500650017,532,163⟩,⟨24369,6,667,101,327,231,19,346,81,41,949,281⟩,5266,1614,1419,150⟩
theorem ts4 : SoundFracSemi r4 2750 50475 8178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2726 2750 50475 8178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2726 2750 g0 g1 g0loss 133723502594165994120 411548255938494720 122628285632459194272 383060447209135872 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2726 2750 50475 8178 511500) 31 186567263788584754 := ⟨r4,62,349,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2750 201382867901469060 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2726 2750 50475 8178 511500) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2750 201382867901469060 4716166546257949 [⟨31,100000000,186567263788584754⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2726 2750 50475 8178 511500) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 511500) 31 186567263788584754 := ⟨r4,62,349,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 201382867901469060 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 511500) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 201382867901469060 9436566633555461 [⟨31,100000000,186567263788584754⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 511500) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2726 2750 50475 8178 511500) 31 186567263788584754 := ⟨r4,62,349,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2750 201382867901469060 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2726 2750 50475 8178 511500) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2750 201382867901469060 14156966720852973 [⟨31,100000000,186567263788584754⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2726 2750 50475 8178 511500) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2726 2750 50475 8178 511500 201382867901469060 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4383,4364049,4397213⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2726 2750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 693 1000000 134286269767872193656 := approveClipFast 4000 1312 693 1000000 75 940 3211 134286269767872193656 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 693 4383 393356882161305432 := approveClipFast 4000 1312 693 4383 75 940 3211 393356882161305432 (by decide +kernel)
theorem e17 : Band.Earn 4000 1204 602 4383 364394523014756352 := approveClipFast 4000 1204 602 4383 100 760 3310 364394523014756352 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,1000000,4383,7,688,342,631,693,602,1204,6⟩,684,688,633,8,8,0,14506,183261,2009914,325647,1781889,288703,46775,⟨4296,6,667,79,57,93,12,151,33,4006400710017,574,179⟩,⟨26515,6,667,104,351,250,19,359,85,42,980,291⟩,5140,1604,1456,170⟩
theorem ts5 : SoundFracSemi r5 2750 50475 8178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2726 2750 50475 8178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2726 2750 g0 g1 g0loss 134286269767872193656 393356882161305432 122628285632459194272 364394523014756352 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2726 2750 50475 8178 470250) 30 218842473547298215 := ⟨r5,57,346,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2750 235102471340258091 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2726 2750 50475 8178 470250) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2750 235102471340258091 5187450753173122 [⟨30,100000000,218842473547298215⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2726 2750 50475 8178 470250) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 470250) 30 218842473547298215 := ⟨r5,57,346,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 235102471340258091 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 470250) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 235102471340258091 10379558103062849 [⟨30,100000000,218842473547298215⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 470250) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2726 2750 50475 8178 470250) 30 218842473547298215 := ⟨r5,57,346,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2750 235102471340258091 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2726 2750 50475 8178 470250) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2750 235102471340258091 15571665452952577 [⟨30,100000000,218842473547298215⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2726 2750 50475 8178 470250) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2726 2750 50475 8178 470250 235102471340258091 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4240,4278068,4310475⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2726 2750 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 687 1000000 134842029373926777096 := approveClipFast 4000 1312 687 1000000 75 940 3217 134842029373926777096 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 687 4240 376187659346234376 := approveClipFast 4000 1312 687 4240 75 940 3217 376187659346234376 (by decide +kernel)
theorem e20 : Band.Earn 4000 1204 602 4240 346833818016096672 := approveClipFast 4000 1204 602 4240 100 760 3310 346833818016096672 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,1000000,4240,7,682,339,630,687,602,1204,6⟩,678,682,632,8,7,0,14582,184233,1788619,289793,1597523,258831,41936,⟨4828,6,667,79,65,104,12,159,36,4007100730018,594,181⟩,⟨29795,6,667,113,354,256,20,381,90,44,1056,314⟩,5393,1644,1518,177⟩
theorem ts6 : SoundFracSemi r6 2750 50475 8178 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2726 2750 50475 8178 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2726 2750 g0 g1 g0loss 134842029373926777096 376187659346234376 122628285632459194272 346833818016096672 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2726 2750 50475 8178 429000) 29 242383738985710194 := ⟨r6,52,343,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2750 260285764260881006 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2726 2750 50475 8178 429000) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2750 260285764260881006 5723679458806684 [⟨29,100000000,242383738985710194⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2726 2750 50475 8178 429000) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 429000) 29 242383738985710194 := ⟨r6,52,343,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 260285764260881006 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 429000) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2750 260285764260881006 11452496868457235 [⟨29,100000000,242383738985710194⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2726 2750 50475 8178 429000) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2726 2750 50475 8178 429000) 29 242383738985710194 := ⟨r6,52,343,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2750 260285764260881006 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2726 2750 50475 8178 429000) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2750 260285764260881006 17181314278107786 [⟨29,100000000,242383738985710194⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2726 2750 50475 8178 429000) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2726 2750 50475 8178 429000 260285764260881006 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨693000,139339111037148862,126425755053234849⟩,⟨594000,109723193679677676,156041672410706035⟩,⟨511500,64381998188914651,201382867901469060⟩,⟨470250,30662394750125620,235102471340258091⟩,⟨429000,5479101829502705,260285764260881006⟩]
theorem gate : doorsSemantic d0 2726 2750 50475 8178 stops := ⟨f1,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨463895485455182905345,353621426235213313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2726 2750 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2750 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22522],[40179,37611],[51521,50009,41481],[61590,60543,55190,45810],[66717,65827,61393,54213,39714]],[(0,429000),(429000,47749),(476749,47749),(524498,47749),(572247,21753),(594000,25996),(619996,47749),(667745,47749),(715494,47749),(763243,47749),(810992,47749),(858741,238745),(1097486,2130966931)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2726 2750 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2726 2750 50475 8178 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2726to2750

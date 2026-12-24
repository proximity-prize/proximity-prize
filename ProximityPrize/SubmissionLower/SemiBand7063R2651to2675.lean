import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2651to2675
theorem fp : FracPrice 2651 50400 7953 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,980000,591586,591586⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 980000 120172242975303994272 := approveClipFast 4000 1204 602 980000 100 760 3310 120172242975303994272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5427,4737365,4774847⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2651 2675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 733 980000 128037373160259019968 := approveClipFast 4000 1312 733 980000 30 940 3171 128037373160259019968 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 733 5427 515926185386044248 := approveClipFast 4000 1312 733 5427 30 940 3171 515926185386044248 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5427 492599949718257792 := approveClipFast 4000 1204 602 5427 100 760 3310 492599949718257792 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,980000,5427,7,720,354,633,733,602,1204,6⟩,713,713,635,12,12,1,13328,177502,3231541,509929,4188860,660992,104302,⟨2672,6,667,55,52,69,11,116,29,3005800500015,413,129⟩,⟨16933,6,667,79,318,196,17,286,71,36,757,227⟩,5043,1576,1294,124⟩
theorem ts1 : SoundFracSemi r1 2675 50400 7953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2651 2675 50400 7953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2651 2675 g0 g1 g0loss 128037373160259019968 515926185386044248 120172242975303994272 492599949718257792 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2651 2675 50400 7953 698175) 36 114652277857425553 := ⟨r1,87,366,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2675 124341243163640423 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2651 2675 50400 7953 698175) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2675 124341243163640423 3047522952466609 [⟨36,100000000,114652277857425553⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2651 2675 50400 7953 698175) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 698175) 36 114652277857425553 := ⟨r1,87,366,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2675 124341243163640423 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 698175) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2675 124341243163640423 6097781561819321 [⟨36,100000000,114652277857425553⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 698175) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2651 2675 50400 7953 698175) 36 114652277857425553 := ⟨r1,87,366,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2675 124341243163640423 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2651 2675 50400 7953 698175) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2675 124341243163640423 9148040171172033 [⟨36,100000000,114652277857425553⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2651 2675 50400 7953 698175) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2651 2675 50400 7953 698175 124341243163640423 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4934,4537284,4572954⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2651 2675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 717 980000 129349261941253719192 := approveClipFast 4000 1312 717 980000 75 940 3187 129349261941253719192 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 717 4934 457396873359888600 := approveClipFast 4000 1312 717 4934 75 940 3187 457396873359888600 (by decide +kernel)
theorem e9 : Band.Earn 4000 1204 602 4934 432058498219382112 := approveClipFast 4000 1204 602 4934 100 760 3310 432058498219382112 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,980000,4934,7,707,349,632,717,602,1204,6⟩,702,707,634,11,10,0,13496,179754,2737505,431971,2737505,447564,70624,⟨3155,6,667,60,56,80,11,134,29,3006300540015,455,141⟩,⟨19989,6,667,88,324,208,18,311,78,39,836,252⟩,4360,1352,1341,145⟩
theorem ts2 : SoundFracSemi r2 2675 50400 7953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2651 2675 50400 7953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2651 2675 g0 g1 g0loss 129349261941253719192 457396873359888600 120172242975303994272 432058498219382112 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2651 2675 50400 7953 601875) 33 141602619677163360 := ⟨r2,75,358,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2675 153997976996516441 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2651 2675 50400 7953 601875) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2675 153997976996516441 3927492878874699 [⟨33,100000000,141602619677163360⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2651 2675 50400 7953 601875) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 601875) 33 141602619677163360 := ⟨r2,75,358,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2675 153997976996516441 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 601875) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2675 153997976996516441 7858511333473287 [⟨33,100000000,141602619677163360⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 601875) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2651 2675 50400 7953 601875) 33 141602619677163360 := ⟨r2,75,358,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2675 153997976996516441 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2651 2675 50400 7953 601875) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2675 153997976996516441 11789529788071876 [⟨33,100000000,141602619677163360⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2651 2675 50400 7953 601875) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2651 2675 50400 7953 601875 153997976996516441 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4430,4286715,4320117⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2651 2675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 697 980000 131229716171303783304 := approveClipFast 4000 1312 697 980000 75 940 3207 131229716171303783304 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 697 4430 398219604683798664 := approveClipFast 4000 1312 697 4430 75 940 3207 398219604683798664 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4430 370166223259071072 := approveClipFast 4000 1204 602 4430 100 760 3310 370166223259071072 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,980000,4430,7,691,343,631,697,602,1204,6⟩,686,691,633,9,8,0,13711,182629,2042425,322289,2042425,340187,53680,⟨4228,6,667,72,62,92,12,154,32,4006900660016,547,167⟩,⟨26791,6,667,104,358,231,20,362,85,42,983,291⟩,5446,1664,1471,158⟩
theorem ts4 : SoundFracSemi r4 2675 50400 7953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2651 2675 50400 7953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2651 2675 g0 g1 g0loss 131229716171303783304 398219604683798664 120172242975303994272 370166223259071072 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2651 2675 50400 7953 481500) 30 200010327617088818 := ⟨r4,60,348,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2675 216252510497212218 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2651 2675 50400 7953 481500) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2675 216252510497212218 5181638082350077 [⟨30,100000000,200010327617088818⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2651 2675 50400 7953 481500) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 481500) 30 200010327617088818 := ⟨r4,60,348,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2675 216252510497212218 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 481500) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2675 216252510497212218 10367927543581420 [⟨30,100000000,200010327617088818⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 481500) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2651 2675 50400 7953 481500) 30 200010327617088818 := ⟨r4,60,348,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2675 216252510497212218 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2651 2675 50400 7953 481500) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2675 216252510497212218 15554217004812762 [⟨30,100000000,200010327617088818⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2651 2675 50400 7953 481500) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2651 2675 50400 7953 481500 216252510497212218 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4229,4170131,4202477⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2651 2675 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 689 980000 131960477273951893392 := approveClipFast 4000 1312 689 980000 75 940 3215 131960477273951893392 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 689 4229 374019472659506832 := approveClipFast 4000 1312 689 4229 75 940 3215 374019472659506832 (by decide +kernel)
theorem e21 : Band.Earn 4000 1204 602 4229 345482994554661312 := approveClipFast 4000 1204 602 4229 100 760 3310 345482994554661312 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,980000,4229,7,684,340,631,689,602,1204,6⟩,679,684,633,8,7,0,13853,184525,1743772,275163,1743772,294043,46399,⟨4952,6,667,79,66,107,12,167,35,4007400720017,596,183⟩,⟨31379,6,667,115,369,248,21,392,92,44,1079,320⟩,6067,1864,1556,166⟩
theorem ts6 : SoundFracSemi r6 2675 50400 7953 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2651 2675 50400 7953 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2651 2675 g0 g1 g0loss 131960477273951893392 374019472659506832 120172242975303994272 345482994554661312 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2651 2675 50400 7953 425325) 28 243963838114947057 := ⟨r6,53,344,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2675 263718917490835899 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2651 2675 50400 7953 425325) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2675 263718917490835899 6329336180708153 [⟨28,100000000,243963838114947057⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2651 2675 50400 7953 425325) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 425325) 28 243963838114947057 := ⟨r6,53,344,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2675 263718917490835899 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 425325) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2675 263718917490835899 12664353989537663 [⟨28,100000000,243963838114947057⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2651 2675 50400 7953 425325) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2651 2675 50400 7953 425325) 28 243963838114947057 := ⟨r6,53,344,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2675 263718917490835899 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2651 2675 50400 7953 425325) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2675 263718917490835899 18999371798367174 [⟨28,100000000,243963838114947057⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2651 2675 50400 7953 425325) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2651 2675 50400 7953 425325 263718917490835899 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨698175,141423622926743288,124341243163640423⟩,⟨601875,111766889093867270,153997976996516441⟩,⟨481500,49512355593171493,216252510497212218⟩,⟨425325,2045948599547812,263718917490835899⟩]
theorem gate : doorsSemantic d0 2651 2675 50400 7953 stops := ⟨f1,f2,f4,f6,trivial⟩
def ticket : Ticket := ⟨463375678736709894145,353225232090035713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2651 2675 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2675 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[16155],[47199,46537],[61995,61612,50963],[67074,66748,58066,39747]],[(0,425325),(425325,47749),(473074,8426),(481500,39323),(520823,8426),(529249,39323),(568572,8426),(576998,24877),(601875,14446),(616321,8426),(624747,24877),(649624,14446),(664070,8426),(672496,25679),(698175,13644),(711819,8426),(720245,25679),(745924,13644),(759568,8426),(767994,25679),(793673,13644),(807317,8426),(815743,47749),(863492,47749),(911241,182570),(1093811,2130978481)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2651 2675 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2651 2675 50400 7953 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2651to2675

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1826to1850
theorem fp : FracPrice 1826 49575 5478 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,700000,591763,591763⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 700000 89332742001894835536 := approveClipFast 4000 1240 620 700000 100 760 3289 89332742001894835536 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,6050,3590962,3630311⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1826 1850 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 791 700000 87705903542668440624 := approveClipFast 4000 1312 791 700000 0 940 3113 87705903542668440624 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 791 6050 568348346203303824 := approveClipFast 4000 1312 791 6050 0 940 3113 568348346203303824 (by decide +kernel)
theorem e6 : Band.Earn 4000 1240 620 6050 592030805391103536 := approveClipFast 4000 1240 620 6050 100 760 3289 592030805391103536 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,700000,6050,10,766,371,641,791,620,1240,6⟩,758,766,645,13,12,0,10790,173964,3794341,419271,3794341,459467,50770,⟨2276,6,667,51,47,72,10,110,28,14,413,128⟩,⟨20594,6,667,85,383,251,17,339,74,37,846,242⟩,4000,1312,1507,159⟩
theorem ts1 : SoundFracSemi r1 1850 49575 5478 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1826 1850 49575 5478 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1826 1850 g0 g1 g0loss 87705903542668440624 568348346203303824 89332742001894835536 592030805391103536 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1826 1850 49575 5478 693750) 28 121039527615219873 := ⟨r1,125,395,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1850 140556359983984765 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1826 1850 49575 5478 693750) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1850 140556359983984765 6251497362531630 [⟨28,100000000,121039527615219873⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1826 1850 49575 5478 693750) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 693750) 28 121039527615219873 := ⟨r1,125,395,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1850 140556359983984765 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 693750) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1850 140556359983984765 12508606479945835 [⟨28,100000000,121039527615219873⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 693750) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1826 1850 49575 5478 693750) 28 121039527615219873 := ⟨r1,125,395,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1850 140556359983984765 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1826 1850 49575 5478 693750) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1850 140556359983984765 18765715597360041 [⟨28,100000000,121039527615219873⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1826 1850 49575 5478 693750) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1826 1850 49575 5478 693750 140556359983984765 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4939,3312647,3348338⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1826 1850 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 759 700000 89769382044562890000 := approveClipFast 4000 1312 759 700000 0 940 3145 89769382044562890000 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 759 4939 441780134286000096 := approveClipFast 4000 1312 759 4939 0 940 3145 441780134286000096 (by decide +kernel)
theorem e12 : Band.Earn 4000 1240 620 4939 449958710659039776 := approveClipFast 4000 1240 620 4939 100 760 3289 449958710659039776 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,700000,4939,10,740,361,639,759,620,1240,6⟩,733,740,642,10,10,0,8812,178542,2833955,313149,2768489,305915,33803,⟨3047,6,667,65,49,68,12,116,32,3005600580016,461,149⟩,⟨27573,6,667,98,452,260,19,394,80,39,979,274⟩,4333,1402,1576,177⟩
theorem ts3 : SoundFracSemi r3 1850 49575 5478 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1826 1850 49575 5478 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1826 1850 g0 g1 g0loss 89769382044562890000 441780134286000096 89332742001894835536 449958710659039776 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1826 1850 49575 5478 560550) 24 142368648960664192 := ⟨r3,101,379,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1850 172590918396807873 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1826 1850 49575 5478 560550) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1850 172590918396807873 9757937227186171 [⟨24,100000000,142368648960664192⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1826 1850 49575 5478 560550) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 560550) 24 142368648960664192 := ⟨r3,101,379,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1850 172590918396807873 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 560550) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1850 172590918396807873 19524633820121534 [⟨24,100000000,142368648960664192⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 560550) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1826 1850 49575 5478 560550) 24 142368648960664192 := ⟨r3,101,379,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1850 172590918396807873 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1826 1850 49575 5478 560550) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1850 172590918396807873 29291330413056898 [⟨24,100000000,142368648960664192⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1826 1850 49575 5478 560550) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1826 1850 49575 5478 560550 172590918396807873 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4430,3138520,3171922⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1826 1850 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 735 700000 91228585788040899240 := approveClipFast 4000 1312 735 700000 0 940 3169 91228585788040899240 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 735 4430 384519474280497960 := approveClipFast 4000 1312 735 4430 0 940 3169 384519474280497960 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4430 384868975088724336 := approveClipFast 4000 1240 620 4430 100 760 3289 384868975088724336 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,700000,4430,10,724,357,638,735,620,1240,6⟩,717,724,641,9,8,0,8892,180179,2254856,249159,2233566,246807,27272,⟨3830,6,667,71,57,84,12,140,32,4006400640016,521,163⟩,⟨34654,6,667,113,460,273,21,438,90,45,1113,314⟩,5079,1590,1673,188⟩
theorem ts4 : SoundFracSemi r4 1850 49575 5478 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1826 1850 49575 5478 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1826 1850 g0 g1 g0loss 91228585788040899240 384519474280497960 89332742001894835536 384868975088724336 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1826 1850 49575 5478 477300) 22 175569060145283386 := ⟨r4,86,367,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1850 214239327341672340 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1826 1850 49575 5478 477300) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1850 214239327341672340 12531254144389243 [⟨22,100000000,175569060145283386⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1826 1850 49575 5478 477300) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 477300) 22 175569060145283386 := ⟨r4,86,367,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1850 214239327341672340 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 477300) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1850 214239327341672340 25073757166055640 [⟨22,100000000,175569060145283386⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 477300) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1826 1850 49575 5478 477300) 22 175569060145283386 := ⟨r4,86,367,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1850 214239327341672340 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1826 1850 49575 5478 477300) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1850 214239327341672340 37616260187722037 [⟨22,100000000,175569060145283386⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1826 1850 49575 5478 477300) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1826 1850 49575 5478 477300 214239327341672340 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4145,3022351,3054226⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1826 1850 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 715 700000 92387225800334314224 := approveClipFast 4000 1312 715 700000 0 940 3189 92387225800334314224 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 715 4145 353342839659034104 := approveClipFast 4000 1312 715 4145 0 940 3189 353342839659034104 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4145 348423838276268736 := approveClipFast 4000 1240 620 4145 100 760 3289 348423838276268736 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,700000,4145,10,714,357,638,715,620,1240,6⟩,707,714,641,8,7,0,8892,180179,1888201,208644,1888201,209252,23122,⟨4573,6,667,79,61,99,12,153,35,4006900710017,576,181⟩,⟨41383,6,667,125,485,298,22,480,98,47,1227,346⟩,5808,1826,1769,198⟩
theorem ts6 : SoundFracSemi r6 1850 49575 5478 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1826 1850 49575 5478 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1826 1850 g0 g1 g0loss 92387225800334314224 353342839659034104 89332742001894835536 348423838276268736 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1826 1850 49575 5478 421800) 21 216038969016809220 := ⟨r6,76,357,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1850 260148685079692626 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1826 1850 49575 5478 421800) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1850 260148685079692626 14318911455182562 [⟨21,100000000,216038969016809220⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1826 1850 49575 5478 421800) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 421800) 21 216038969016809220 := ⟨r6,76,357,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1850 260148685079692626 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 421800) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1850 260148685079692626 28650676506329731 [⟨21,100000000,216038969016809220⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1826 1850 49575 5478 421800) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1826 1850 49575 5478 421800) 21 216038969016809220 := ⟨r6,76,357,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1850 260148685079692626 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1826 1850 49575 5478 421800) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1850 260148685079692626 42982441557476899 [⟨21,100000000,216038969016809220⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1826 1850 49575 5478 421800) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1826 1850 49575 5478 421800 260148685079692626 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨693750,125208506106398946,140556359983984765⟩,⟨560550,93173947693575838,172590918396807873⟩,⟨477300,51525538748711371,214239327341672340⟩,⟨421800,5616181010691085,260148685079692626⟩]
theorem gate : doorsSemantic d0 1826 1850 49575 5478 stops := ⟨f1,f3,f4,f6,trivial⟩
def ticket : Ticket := ⟨457677037651006930945,348881755652762113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1826 1850 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1850 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22814],[48033,46211],[58574,57367,44726],[64663,63678,54147,40959]],[(0,421800),(421800,47749),(469549,7751),(477300,39998),(517298,7751),(525049,39998),(565047,47749),(612796,55500),(668296,39998),(708294,55500),(763794,47749),(811543,87747),(899290,238745),(1138035,2130940681)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1826 1850 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1826 1850 49575 5478 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1826to1850

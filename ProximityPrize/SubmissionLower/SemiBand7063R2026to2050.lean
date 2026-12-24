import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2026to2050
theorem fp : FracPrice 2026 49775 6078 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,780000,591793,591793⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 780000 99562955843987635536 := approveClipFast 4000 1240 620 780000 100 760 3289 99562955843987635536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5430,3762120,3799612⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2026 2050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 761 780000 99911486167430119920 := approveClipFast 4000 1312 761 780000 0 940 3143 99911486167430119920 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 761 5430 504007631942160240 := approveClipFast 4000 1312 761 5430 0 940 3143 504007631942160240 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5430 512746648114884336 := approveClipFast 4000 1240 620 5430 100 760 3289 512746648114884336 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,780000,5430,9,742,362,638,761,620,1240,6⟩,735,742,641,12,11,0,10666,176985,3249807,396832,3249807,427439,52194,⟨2657,6,667,55,51,68,11,115,29,3005600510015,418,129⟩,⟨21758,6,667,88,383,226,18,334,75,37,859,249⟩,4000,1312,1468,157⟩
theorem ts2 : SoundFracSemi r2 2050 49775 6078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2026 2050 49775 6078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2026 2050 g0 g1 g0loss 99911486167430119920 504007631942160240 99562955843987635536 512746648114884336 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2026 2050 49775 6078 639600) 29 126567531395574090 := ⟨r2,104,380,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2050 144286646489611240 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2026 2050 49775 6078 639600) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2050 144286646489611240 5663959680396008 [⟨29,100000000,126567531395574090⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2026 2050 49775 6078 639600) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 639600) 29 126567531395574090 := ⟨r2,104,380,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2050 144286646489611240 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 639600) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2050 144286646489611240 11333003703237983 [⟨29,100000000,126567531395574090⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 639600) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2026 2050 49775 6078 639600) 29 126567531395574090 := ⟨r2,104,380,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2050 144286646489611240 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2026 2050 49775 6078 639600) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2050 144286646489611240 17002047726079958 [⟨29,100000000,126567531395574090⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2026 2050 49775 6078 639600) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2026 2050 49775 6078 639600 144286646489611240 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4857,3581681,3617035⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2026 2050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 739 780000 101440009355716985760 := approveClipFast 4000 1312 739 780000 30 940 3165 101440009355716985760 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 739 4857 438973342961347008 := approveClipFast 4000 1312 739 4857 30 940 3165 438973342961347008 (by decide +kernel)
theorem e11 : Band.Earn 4000 1240 620 4857 439472741470894656 := approveClipFast 4000 1240 620 4857 100 760 3289 439472741470894656 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,780000,4857,9,727,358,637,739,620,1240,6⟩,721,727,640,10,9,0,10764,178622,2688704,328316,2522141,307977,37606,⟨3212,6,667,65,52,81,11,134,29,3005900580015,479,149⟩,⟨26299,6,667,99,393,227,20,363,84,41,954,280⟩,4344,1352,1526,176⟩
theorem ts3 : SoundFracSemi r3 2050 49775 6078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2026 2050 49775 6078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2026 2050 g0 g1 g0loss 101440009355716985760 438973342961347008 99562955843987635536 439472741470894656 g0ok g1ok g0lossok fp e9 e10 e2 e11 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2026 2050 49775 6078 553500) 26 151196816511499818 := ⟨r3,90,369,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2050 175352543382401381 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2026 2050 49775 6078 553500) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2050 175352543382401381 7769492017004126 [⟨26,100000000,151196816511499818⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2026 2050 49775 6078 553500) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 553500) 26 151196816511499818 := ⟨r3,90,369,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2050 175352543382401381 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 553500) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2050 175352543382401381 15545958440655669 [⟨26,100000000,151196816511499818⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 553500) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2026 2050 49775 6078 553500) 26 151196816511499818 := ⟨r3,90,369,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2050 175352543382401381 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2026 2050 49775 6078 553500) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2050 175352543382401381 23322424864307212 [⟨26,100000000,151196816511499818⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2026 2050 49775 6078 553500) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2026 2050 49775 6078 553500 175352543382401381 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4424,3414328,3447700⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2026 2050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 727 780000 102289973279981212728 := approveClipFast 4000 1312 727 780000 30 940 3177 102289973279981212728 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 727 4424 386793818708564664 := approveClipFast 4000 1312 727 4424 30 940 3177 386793818708564664 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 4424 384101709050567376 := approveClipFast 4000 1240 620 4424 100 760 3289 384101709050567376 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,780000,4424,9,714,351,637,727,620,1240,6⟩,708,714,640,9,8,0,11031,183087,2195384,268077,2086550,254787,31111,⟨3933,6,667,71,58,100,11,148,31,4006500650015,538,163⟩,⟨32209,6,667,110,430,254,21,419,87,44,1076,305⟩,5056,1532,1612,185⟩
theorem ts5 : SoundFracSemi r5 2050 49775 6078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2026 2050 49775 6078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2026 2050 g0 g1 g0loss 102289973279981212728 386793818708564664 99562955843987635536 384101709050567376 g0ok g1ok g0lossok fp e15 e16 e2 e17 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2026 2050 49775 6078 473550) 24 184157756092637739 := ⟨r5,77,363,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2050 214469727625306662 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2026 2050 49775 6078 473550) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2050 214469727625306662 9787322327724301 [⟨24,100000000,184157756092637739⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2026 2050 49775 6078 473550) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 473550) 24 184157756092637739 := ⟨r5,77,363,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2050 214469727625306662 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 473550) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2050 214469727625306662 19583430399195234 [⟨24,100000000,184157756092637739⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 473550) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2026 2050 49775 6078 473550) 24 184157756092637739 := ⟨r5,77,363,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2050 214469727625306662 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2026 2050 49775 6078 473550) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2050 214469727625306662 29379538470666167 [⟨24,100000000,184157756092637739⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2026 2050 49775 6078 473550) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2026 2050 49775 6078 473550 214469727625306662 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4194,3311385,3343537⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2026 2050 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 711 780000 103390050793185614376 := approveClipFast 4000 1312 711 780000 30 940 3193 103390050793185614376 (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 711 4194 361760431836654792 := approveClipFast 4000 1312 711 4194 30 940 3193 361760431836654792 (by decide +kernel)
theorem e20 : Band.Earn 4000 1240 620 4194 354689844254550576 := approveClipFast 4000 1240 620 4194 100 760 3289 354689844254550576 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,780000,4194,9,705,350,636,711,620,1240,6⟩,699,705,639,8,7,0,11014,182800,1880614,229640,1805880,220515,26926,⟨4592,6,667,79,61,99,12,160,34,4006800720016,589,181⟩,⟨37600,6,667,121,444,272,22,456,94,46,1179,334⟩,5726,1760,1696,195⟩
theorem ts6 : SoundFracSemi r6 2050 49775 6078 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2026 2050 49775 6078 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2026 2050 g0 g1 g0loss 103390050793185614376 361760431836654792 99562955843987635536 354689844254550576 g0ok g1ok g0lossok fp e18 e19 e2 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2026 2050 49775 6078 424350) 23 223517763352394997 := ⟨r6,69,355,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2050 257715481842009693 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2026 2050 49775 6078 424350) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2050 257715481842009693 11062421250773453 [⟨23,100000000,223517763352394997⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2026 2050 49775 6078 424350) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 424350) 23 223517763352394997 := ⟨r6,69,355,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2050 257715481842009693 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 424350) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2050 257715481842009693 22134772857886685 [⟨23,100000000,223517763352394997⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2026 2050 49775 6078 424350) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2026 2050 49775 6078 424350) 23 223517763352394997 := ⟨r6,69,355,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2050 257715481842009693 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2026 2050 49775 6078 424350) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2050 257715481842009693 33207124464999917 [⟨23,100000000,223517763352394997⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2026 2050 49775 6078 424350) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2026 2050 49775 6078 424350 257715481842009693 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨639600,121478219600772471,144286646489611240⟩,⟨553500,90412322707982330,175352543382401381⟩,⟨473550,51295138465077049,214469727625306662⟩,⟨424350,8049384248374018,257715481842009693⟩]
theorem gate : doorsSemantic d0 2026 2050 49775 6078 stops := ⟨f2,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨459055288550992134145,349932251765555713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2026 2050 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2050 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[25727],[47912,45248],[57928,56148,43752],[63948,62497,53218,40498]],[(0,424350),(424350,47749),(472099,49200),(521299,47749),(569048,47749),(616797,47749),(664546,47749),(712295,47749),(760044,47749),(807793,47749),(855542,94047),(949589,190996),(1140585,2130921683)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2026 2050 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2026 2050 49775 6078 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2026to2050

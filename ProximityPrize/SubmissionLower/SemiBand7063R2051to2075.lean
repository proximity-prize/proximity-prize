import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2051to2075
theorem fp : FracPrice 2051 49800 6153 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,780000,591728,591728⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 780000 99562955843987635536 := approveClipFast 4000 1240 620 780000 100 760 3289 99562955843987635536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5874,3918215,3957077⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2051 2075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 773 780000 99063313883127600264 := approveClipFast 4000 1312 773 780000 0 940 3131 99063313883127600264 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 773 5874 555190446970472904 := approveClipFast 4000 1312 773 5874 0 940 3131 555190446970472904 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 5874 569524334938499376 := approveClipFast 4000 1240 620 5874 100 760 3289 569524334938499376 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,780000,5874,9,751,365,639,773,620,1240,6⟩,744,751,642,13,12,0,10859,175982,3659147,452103,3659147,490027,60544,⟨2360,6,667,52,48,73,10,111,28,14,420,130⟩,⟨19098,6,667,82,366,228,17,315,72,36,804,234⟩,4000,1312,1430,151⟩
theorem ts2 : SoundFracSemi r2 2075 49800 6153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2051 2075 49800 6153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2051 2075 g0 g1 g0loss 99063313883127600264 555190446970472904 99562955843987635536 569524334938499376 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2051 2075 49800 6153 697200) 30 121759112565925205 := ⟨r2,112,386,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2075 137859135680107522 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2051 2075 49800 6153 697200) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2075 137859135680107522 5135254025841833 [⟨30,100000000,121759112565925205⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2051 2075 49800 6153 697200) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 697200) 30 121759112565925205 := ⟨r2,112,386,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2075 137859135680107522 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 697200) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2075 137859135680107522 10275117793187438 [⟨30,100000000,121759112565925205⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 697200) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2051 2075 49800 6153 697200) 30 121759112565925205 := ⟨r2,112,386,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2075 137859135680107522 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2051 2075 49800 6153 697200) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2075 137859135680107522 15414981560533042 [⟨30,100000000,121759112565925205⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2051 2075 49800 6153 697200) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2051 2075 49800 6153 697200 137859135680107522 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4894,3631595,3667102⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2051 2075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 743 780000 101151926718099110856 := approveClipFast 4000 1312 743 780000 30 940 3161 101151926718099110856 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 743 4894 442186955072139816 := approveClipFast 4000 1312 743 4894 30 940 3161 442186955072139816 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4894 444204215372862576 := approveClipFast 4000 1240 620 4894 100 760 3289 444204215372862576 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,780000,4894,9,727,356,637,743,620,1240,6⟩,721,727,640,10,10,0,11099,179898,2734312,337835,2594814,320600,39611,⟨3158,6,667,65,51,80,11,131,29,3005800580015,476,149⟩,⟨25558,6,667,96,407,221,20,354,83,41,927,273⟩,4364,1366,1510,172⟩
theorem ts4 : SoundFracSemi r4 2075 49800 6153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2051 2075 49800 6153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2051 2075 g0 g1 g0loss 101151926718099110856 442186955072139816 99562955843987635536 444204215372862576 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2051 2075 49800 6153 560250) 27 148956828430668453 := ⟨r4,90,371,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2075 170667417489527951 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2051 2075 49800 6153 560250) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2075 170667417489527951 6969039389752826 [⟨27,100000000,148956828430668453⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2051 2075 49800 6153 560250) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 560250) 27 148956828430668453 := ⟨r4,90,371,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2075 170667417489527951 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 560250) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2075 170667417489527951 13944334647268903 [⟨27,100000000,148956828430668453⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 560250) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2051 2075 49800 6153 560250) 27 148956828430668453 := ⟨r4,90,371,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2075 170667417489527951 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2051 2075 49800 6153 560250) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2075 170667417489527951 20919629904784979 [⟨27,100000000,148956828430668453⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2051 2075 49800 6153 560250) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2051 2075 49800 6153 560250 170667417489527951 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4455,3462314,3495840⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2051 2075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 727 780000 102289973279981212728 := approveClipFast 4000 1312 727 780000 30 940 3177 102289973279981212728 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 727 4455 390866918654023848 := approveClipFast 4000 1312 727 4455 30 940 3177 390866918654023848 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4455 388065916914378336 := approveClipFast 4000 1240 620 4455 100 760 3289 388065916914378336 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,780000,4455,9,714,351,637,727,620,1240,6⟩,708,714,640,9,8,0,11294,183087,2220188,274313,2135187,263811,32595,⟨3889,6,667,71,58,85,12,142,33,4006500640017,523,165⟩,⟨31476,6,667,109,422,248,21,414,86,43,1065,302⟩,4962,1566,1599,182⟩
theorem ts5 : SoundFracSemi r5 2075 49800 6153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2051 2075 49800 6153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2051 2075 g0 g1 g0loss 102289973279981212728 390866918654023848 99562955843987635536 388065916914378336 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2051 2075 49800 6153 479325) 24 181936186800199304 := ⟨r5,77,363,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2075 212259380577880116 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2051 2075 49800 6153 479325) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2075 212259380577880116 9790998571766659 [⟨24,100000000,181936186800199304⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2051 2075 49800 6153 479325) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 479325) 24 181936186800199304 := ⟨r5,77,363,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2075 212259380577880116 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 479325) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2075 212259380577880116 19590786187318205 [⟨24,100000000,181936186800199304⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 479325) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2051 2075 49800 6153 479325) 24 181936186800199304 := ⟨r5,77,363,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2075 212259380577880116 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2051 2075 49800 6153 479325) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2075 212259380577880116 29390573802869751 [⟨24,100000000,181936186800199304⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2051 2075 49800 6153 479325) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2051 2075 49800 6153 479325 212259380577880116 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4194,3344877,3377029⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2051 2075 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 707 780000 103659163389231619392 := approveClipFast 4000 1312 707 780000 30 940 3197 103659163389231619392 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 707 4194 363033205303759488 := approveClipFast 4000 1312 707 4194 30 940 3197 363033205303759488 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4194 354689844254550576 := approveClipFast 4000 1240 620 4194 100 760 3289 354689844254550576 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,780000,4194,9,704,351,636,707,620,1240,6⟩,698,704,639,8,7,0,11237,182163,1858216,229590,1808288,223421,27604,⟨4647,6,667,79,62,100,12,155,36,4007000710018,581,181⟩,⟨37608,6,667,121,444,272,22,453,94,45,1176,334⟩,5713,1780,1696,192⟩
theorem ts6 : SoundFracSemi r6 2075 49800 6153 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2051 2075 49800 6153 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2051 2075 g0 g1 g0loss 103659163389231619392 363033205303759488 99562955843987635536 354689844254550576 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2051 2075 49800 6153 423300) 23 224203365640984055 := ⟨r6,68,353,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2075 258413759966666862 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2051 2075 49800 6153 423300) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2075 258413759966666862 11066576438357497 [⟨23,100000000,224203365640984055⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2051 2075 49800 6153 423300) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 423300) 23 224203365640984055 := ⟨r6,68,353,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2075 258413759966666862 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 423300) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2075 258413759966666862 22143086963024229 [⟨23,100000000,224203365640984055⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2051 2075 49800 6153 423300) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2051 2075 49800 6153 423300) 23 224203365640984055 := ⟨r6,68,353,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2075 258413759966666862 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2051 2075 49800 6153 423300) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2075 258413759966666862 33219597487690962 [⟨23,100000000,224203365640984055⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2051 2075 49800 6153 423300) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2051 2075 49800 6153 423300 258413759966666862 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨697200,127905730410276189,137859135680107522⟩,⟨560250,95097448600855760,170667417489527951⟩,⟨479325,53505485512503595,212259380577880116⟩,⟨423300,7351106123716849,258413759966666862⟩]
theorem gate : doorsSemantic d0 2051 2075 49800 6153 stops := ⟨f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨459227715616653164545,350063674833894913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2051 2075 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2075 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24950],[48588,46241],[58909,57344,44655],[65053,63777,54262,41241]],[(0,423300),(423300,47749),(471049,8276),(479325,39473),(518798,8276),(527074,39473),(566547,47749),(614296,47749),(662045,47749),(709794,56025),(765819,39473),(805292,95498),(900790,238745),(1139535,2130891132)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2051 2075 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2051 2075 49800 6153 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2051to2075

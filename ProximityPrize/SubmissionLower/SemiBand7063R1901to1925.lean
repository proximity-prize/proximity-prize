import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1901to1925
theorem fp : FracPrice 1901 49650 5703 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,700000,591544,591544⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 700000 89332742001894835536 := approveClipFast 4000 1240 620 700000 100 760 3289 89332742001894835536 (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,5558,3599902,3637811⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1901 1925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 775 700000 88754552960458095072 := approveClipFast 4000 1312 775 700000 0 940 3129 88754552960458095072 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 775 5558 514058155993145664 := approveClipFast 4000 1312 775 5558 0 940 3129 514058155993145664 (by decide +kernel)
theorem e12 : Band.Earn 4000 1240 620 5558 529114990262232816 := approveClipFast 4000 1240 620 5558 100 760 3289 529114990262232816 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,700000,5558,9,751,364,639,775,620,1240,6⟩,744,751,642,12,11,0,9418,176622,3411411,391848,3411411,394820,45350,⟨2531,6,667,55,49,75,11,115,31,3005300510015,418,131⟩,⟨22035,6,667,88,395,272,18,386,77,38,911,251⟩,4000,1312,1494,162⟩
theorem ts3 : SoundFracSemi r3 1925 49650 5703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1901 1925 49650 5703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1901 1925 g0 g1 g0loss 88754552960458095072 514058155993145664 89332742001894835536 529114990262232816 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1901 1925 49650 5703 646800) 28 123534814722989162 := ⟨r3,112,387,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1925 143073244995460122 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1901 1925 49650 5703 646800) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1925 143073244995460122 6258553716858449 [⟨28,100000000,123534814722989162⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1901 1925 49650 5703 646800) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 646800) 28 123534814722989162 := ⟨r3,112,387,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1925 143073244995460122 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 646800) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1925 143073244995460122 12522725522846862 [⟨28,100000000,123534814722989162⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 646800) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1901 1925 49650 5703 646800) 28 123534814722989162 := ⟨r3,112,387,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1925 143073244995460122 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1901 1925 49650 5703 646800) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1925 143073244995460122 18786897328835275 [⟨28,100000000,123534814722989162⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1901 1925 49650 5703 646800) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1901 1925 49650 5703 646800 143073244995460122 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4922,3418731,3454353⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 1901 1925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 753 700000 90141257191630448088 := approveClipFast 4000 1312 753 700000 0 940 3151 90141257191630448088 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 753 4922 441929648317474008 := approveClipFast 4000 1312 753 4922 0 940 3151 441929648317474008 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4922 447784790217595056 := approveClipFast 4000 1240 620 4922 100 760 3289 447784790217595056 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,700000,4922,9,736,360,639,753,620,1240,6⟩,729,736,642,10,9,0,9553,179182,2782439,319602,2782439,325614,37401,⟨3104,6,667,65,50,86,11,129,31,3005800570015,468,149⟩,⟨27016,6,667,100,402,261,20,405,85,42,1002,283⟩,4511,1436,1557,168⟩
theorem ts4 : SoundFracSemi r4 1925 49650 5703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1901 1925 49650 5703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1901 1925 g0 g1 g0loss 90141257191630448088 441929648317474008 89332742001894835536 447784790217595056 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1901 1925 49650 5703 560175) 25 144304989993666969 := ⟨r4,97,376,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 1925 171253684509308143 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1901 1925 49650 5703 560175) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 1925 171253684509308143 8684562278132721 [⟨25,100000000,144304989993666969⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 1901 1925 49650 5703 560175) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 560175) 25 144304989993666969 := ⟨r4,97,376,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1925 171253684509308143 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 560175) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1925 171253684509308143 17376920390117894 [⟨25,100000000,144304989993666969⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 560175) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1901 1925 49650 5703 560175) 25 144304989993666969 := ⟨r4,97,376,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1925 171253684509308143 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1901 1925 49650 5703 560175) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1925 171253684509308143 26069278502103067 [⟨25,100000000,144304989993666969⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 1901 1925 49650 5703 560175) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 1901 1925 49650 5703 560175 171253684509308143 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4447,3249626,3283113⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1901 1925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 731 700000 91526638200346502712 := approveClipFast 4000 1312 731 700000 30 940 3173 91526638200346502712 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 731 4447 388404244846495800 := approveClipFast 4000 1312 731 4447 30 940 3173 388404244846495800 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4447 387042895530169056 := approveClipFast 4000 1240 620 4447 100 760 3289 387042895530169056 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,700000,4447,9,721,356,638,731,620,1240,6⟩,714,721,641,9,8,0,9640,180818,2234653,256681,2234653,265169,30458,⟨3864,6,667,71,57,84,12,139,33,4006400650017,526,163⟩,⟨33639,6,667,112,445,265,21,433,88,44,1102,310⟩,5184,1608,1652,178⟩
theorem ts5 : SoundFracSemi r5 1925 49650 5703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1901 1925 49650 5703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1901 1925 g0 g1 g0loss 91526638200346502712 388404244846495800 89332742001894835536 387042895530169056 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1901 1925 49650 5703 479325) 23 178040426742360719 := ⟨r5,83,365,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1925 212174801755801529 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1901 1925 49650 5703 479325) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1925 212174801755801529 11041657016815734 [⟨23,100000000,178040426742360719⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1901 1925 49650 5703 479325) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 479325) 23 178040426742360719 := ⟨r5,83,365,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1925 212174801755801529 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 479325) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1925 212174801755801529 22093225750630216 [⟨23,100000000,178040426742360719⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 479325) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1901 1925 49650 5703 479325) 23 178040426742360719 := ⟨r5,83,365,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1925 212174801755801529 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1901 1925 49650 5703 479325) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1925 212174801755801529 33144794484444698 [⟨23,100000000,178040426742360719⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1901 1925 49650 5703 479325) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1901 1925 49650 5703 479325 212174801755801529 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4160,3128739,3160700⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1901 1925 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 711 700000 92765921527740494376 := approveClipFast 4000 1312 711 700000 30 940 3193 92765921527740494376 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 711 4160 357245176898840616 := approveClipFast 4000 1312 711 4160 30 940 3193 357245176898840616 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4160 350342003371661136 := approveClipFast 4000 1240 620 4160 100 760 3289 350342003371661136 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,700000,4160,9,710,355,637,711,620,1240,6⟩,703,710,640,8,7,0,9625,180535,1857786,213392,1857786,223414,25662,⟨4648,6,667,79,62,100,12,152,36,4007000710018,575,181⟩,⟨40462,6,667,124,476,291,22,475,96,46,1216,342⟩,5799,1826,1752,188⟩
theorem ts6 : SoundFracSemi r6 1925 49650 5703 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1901 1925 49650 5703 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1901 1925 g0 g1 g0loss 92765921527740494376 357245176898840616 89332742001894835536 350342003371661136 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1901 1925 49650 5703 421575) 22 220020155682678112 := ⟨r6,73,355,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1925 258733543719735308 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1901 1925 49650 5703 421575) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1925 258733543719735308 12545398750757023 [⟨22,100000000,220020155682678112⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1901 1925 49650 5703 421575) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 421575) 22 220020155682678112 := ⟨r6,73,355,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1925 258733543719735308 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 421575) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1925 258733543719735308 25102059075919463 [⟨22,100000000,220020155682678112⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1901 1925 49650 5703 421575) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1901 1925 49650 5703 421575) 22 220020155682678112 := ⟨r6,73,355,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1925 258733543719735308 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1901 1925 49650 5703 421575) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1925 258733543719735308 37658719401081902 [⟨22,100000000,220020155682678112⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1901 1925 49650 5703 421575) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1901 1925 49650 5703 421575 258733543719735308 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨646800,122691621094923589,143073244995460122⟩,⟨560175,94511181581075568,171253684509308143⟩,⟨479325,53590064334582182,212174801755801529⟩,⟨421575,7031322370648403,258733543719735308⟩]
theorem gate : doorsSemantic d0 1901 1925 49650 5703 stops := ⟨f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨458193638899896582145,349275506604659713,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1901 1925 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1925 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[24598],[48651,46411],[58832,57328,44446],[64201,62946,52975,39220]],[(0,421575),(421575,47749),(469324,10001),(479325,37748),(517073,10001),(527074,37748),(564822,47749),(612571,47749),(660320,57750),(718070,37748),(755818,47749),(803567,95498),(899065,238745),(1137810,2130931658)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1901 1925 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1901 1925 49650 5703 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1901to1925

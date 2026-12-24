import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2126to2150
theorem fp : FracPrice 2126 49875 6378 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,780000,591531,591531⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 780000 99562955843987635536 := approveClipFast 4000 1240 620 780000 100 760 3289 99562955843987635536 (by decide +kernel)
def auxSeed2 : Seed := ⟨g0,5422,3915968,3953434⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2126 2150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 753 780000 100465200984219248088 := approveClipFast 4000 1312 753 780000 0 940 3151 100465200984219248088 (by decide +kernel)
theorem e8 : Band.Earn 4000 1312 753 5422 506454297021154008 := approveClipFast 4000 1312 753 5422 0 940 3151 506454297021154008 (by decide +kernel)
theorem e9 : Band.Earn 4000 1240 620 5422 511723626730675056 := approveClipFast 4000 1240 620 5422 100 760 3289 511723626730675056 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,780000,5422,8,738,362,638,753,620,1240,6⟩,730,730,641,11,11,1,11698,176985,3161049,404234,4002878,511886,65459,⟨2732,6,667,59,49,61,12,109,32,3005500530016,424,137⟩,⟨21360,6,667,87,383,222,18,333,74,37,852,246⟩,5088,1644,1453,140⟩
theorem ts2 : SoundFracSemi r2 2150 49875 6378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2126 2150 49875 6378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2126 2150 g0 g1 g0loss 100465200984219248088 506454297021154008 99562955843987635536 511723626730675056 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2126 2150 49875 6378 645000) 30 122472342771821174 := ⟨r2,100,376,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2150 138590100901784251 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2126 2150 49875 6378 645000) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2150 138590100901784251 5141040627759075 [⟨30,100000000,122472342771821174⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2126 2150 49875 6378 645000) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 645000) 30 122472342771821174 := ⟨r2,100,376,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2150 138590100901784251 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 645000) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2150 138590100901784251 10286696191456100 [⟨30,100000000,122472342771821174⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 645000) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2126 2150 49875 6378 645000) 30 122472342771821174 := ⟨r2,100,376,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2150 138590100901784251 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2126 2150 49875 6378 645000) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2150 138590100901784251 15432351755153124 [⟨30,100000000,122472342771821174⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2126 2150 49875 6378 645000) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2126 2150 49875 6378 645000 138590100901784251 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4851,3726771,3762100⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2126 2150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 737 780000 101583156956759947296 := approveClipFast 4000 1312 737 780000 30 940 3167 101583156956759947296 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 737 4851 438983040640136400 := approveClipFast 4000 1312 737 4851 30 940 3167 438983040640136400 (by decide +kernel)
theorem e15 : Band.Earn 4000 1240 620 4851 438705475432737696 := approveClipFast 4000 1240 620 4851 100 760 3289 438705475432737696 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,780000,4851,8,723,355,637,737,620,1240,6⟩,717,723,640,10,9,0,11931,180535,2658538,339973,2619770,335015,42841,⟨3248,6,667,65,53,89,11,133,31,3005900590015,484,149⟩,⟨25397,6,667,98,378,264,19,384,83,41,969,277⟩,4618,1422,1499,165⟩
theorem ts4 : SoundFracSemi r4 2150 49875 6378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2126 2150 49875 6378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2126 2150 g0 g1 g0loss 101583156956759947296 438983040640136400 99562955843987635536 438705475432737696 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2126 2150 49875 6378 554700) 27 151390981071931459 := ⟨r4,86,368,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2150 173125590360187749 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2126 2150 49875 6378 554700) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2150 173125590360187749 6976892371609448 [⟨27,100000000,151390981071931459⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2126 2150 49875 6378 554700) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 554700) 27 151390981071931459 := ⟨r4,86,368,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2150 173125590360187749 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 554700) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2150 173125590360187749 13960047660334761 [⟨27,100000000,151390981071931459⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 554700) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2126 2150 49875 6378 554700) 27 151390981071931459 := ⟨r4,86,368,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2150 173125590360187749 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2126 2150 49875 6378 554700) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2150 173125590360187749 20943202949060073 [⟨27,100000000,151390981071931459⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2126 2150 49875 6378 554700) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2126 2150 49875 6378 554700 173125590360187749 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4450,3564887,3598389⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2126 2150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 719 780000 102844744655260529664 := approveClipFast 4000 1312 719 780000 30 940 3185 102844744655260529664 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 719 4450 393004398065530464 := approveClipFast 4000 1312 719 4450 30 940 3185 393004398065530464 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4450 387426528549247536 := approveClipFast 4000 1240 620 4450 100 760 3289 387426528549247536 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,780000,4450,8,710,351,636,719,620,1240,6⟩,704,710,639,9,8,0,12037,182163,2164098,276744,2161987,276474,35355,⟨3990,6,667,71,59,108,11,160,31,4006600650015,550,163⟩,⟨31200,6,667,109,416,295,20,442,88,44,1093,304⟩,5451,1616,1591,174⟩
theorem ts5 : SoundFracSemi r5 2150 49875 6378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2126 2150 49875 6378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2126 2150 g0 g1 g0loss 102844744655260529664 393004398065530464 99562955843987635536 387426528549247536 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2126 2150 49875 6378 477300) 25 187564149060701825 := ⟨r5,74,359,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2150 214602675338396026 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2126 2150 49875 6378 477300) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2150 214602675338396026 8713970262947804 [⟨25,100000000,187564149060701825⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2126 2150 49875 6378 477300) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 477300) 25 187564149060701825 := ⟨r5,74,359,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2150 214602675338396026 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 477300) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2150 214602675338396026 17435762758287930 [⟨25,100000000,187564149060701825⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 477300) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2126 2150 49875 6378 477300) 25 187564149060701825 := ⟨r5,74,359,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2150 214602675338396026 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2126 2150 49875 6378 477300) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2150 214602675338396026 26157555253628056 [⟨25,100000000,187564149060701825⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2126 2150 49875 6378 477300) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2126 2150 49875 6378 477300 214602675338396026 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4217,3456686,3488966⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2126 2150 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 701 780000 104058417250647775008 := approveClipFast 4000 1312 701 780000 30 940 3203 104058417250647775008 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 701 4217 367998613491554856 := approveClipFast 4000 1312 701 4217 30 940 3203 367998613491554856 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4217 357631030734152256 := approveClipFast 4000 1240 620 4217 100 760 3289 357631030734152256 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,780000,4217,8,702,352,636,701,620,1240,6⟩,696,702,639,8,7,0,11996,181526,1840029,235302,1840029,237733,30401,⟨4693,6,667,79,63,101,12,168,32,4006900730016,603,181⟩,⟨36695,6,667,120,434,288,21,455,91,45,1172,329⟩,6128,1840,1680,183⟩
theorem ts6 : SoundFracSemi r6 2150 49875 6378 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2126 2150 49875 6378 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2126 2150 g0 g1 g0loss 104058417250647775008 367998613491554856 99562955843987635536 357631030734152256 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2126 2150 49875 6378 425700) 24 230158220294022500 := ⟨r6,66,350,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2150 260515093450667289 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2126 2150 49875 6378 425700) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2150 260515093450667289 9802031445860518 [⟨24,100000000,230158220294022500⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2126 2150 49875 6378 425700) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 425700) 24 230158220294022500 := ⟨r6,66,350,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2150 260515093450667289 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 425700) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2150 260515093450667289 19612861839338794 [⟨24,100000000,230158220294022500⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2126 2150 49875 6378 425700) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2126 2150 49875 6378 425700) 24 230158220294022500 := ⟨r6,66,350,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2150 260515093450667289 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2126 2150 49875 6378 425700) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2150 260515093450667289 29423692232817070 [⟨24,100000000,230158220294022500⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2126 2150 49875 6378 425700) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2126 2150 49875 6378 425700 260515093450667289 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨645000,127174765188599460,138590100901784251⟩,⟨554700,92639275730195962,173125590360187749⟩,⟨477300,51162190751987685,214602675338396026⟩,⟨425700,5249772639716422,260515093450667289⟩]
theorem gate : doorsSemantic d0 2126 2150 49875 6378 stops := ⟨f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨459745191084520095745,350458092111232513,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2126 2150 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2150 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[22267],[47847,46142],[58373,57244,44597],[64903,63994,54632,41941]],[(0,425700),(425700,47749),(473449,3851),(477300,43898),(521198,3851),(525049,43898),(568947,47749),(616696,47749),(664445,51600),(716045,47749),(763794,47749),(811543,47749),(859292,47749),(907041,234894),(1141935,2130925733)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2126 2150 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2126 2150 49875 6378 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2126to2150

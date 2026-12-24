import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1190to1200
theorem fp : FracPrice 1190 48939 3570 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,261800,589227,589227⟩
def g1 : Grid := ⟨4200,1382,3087,⟨1680812640,8182636246968,3020181212856,92235767458941216⟩,17876274101820⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 91136024805884112
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4800,2408803,2423733⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1190 1200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4200 1382 858 261800 38887832017874471472 := approveClipFast 4200 1382 858 261800 44 1406 3241 38887832017874471472 (by decide +kernel)
theorem e1 : Band.Earn 4200 1382 858 4800 469401146620871472 := approveClipFast 4200 1382 858 4800 44 1406 3241 469401146620871472 (by decide +kernel)
theorem e2 : Band.Earn 4200 1382 691 261800 43810655760221019264 := approveClipFast 4200 1382 691 261800 111 905 3408 43810655760221019264 (by decide +kernel)
theorem e3 : Band.Earn 4200 1382 691 4800 554929690563915264 := approveClipFast 4200 1382 691 4800 111 905 3408 554929690563915264 (by decide +kernel)
def r0 : Suite := ⟨⟨4200,1382,261800,4800,14,827,400,684,858,691,1382,5⟩,817,827,687,10,9,0,4197,195205,3308192,241325,2957349,215732,15737,⟨3039,6,700,67,47,68,12,130,28,3005400600068,490,151⟩,⟨41658,6,700,119,593,312,32,855,108,54,1566,344⟩,4240,1382,1861,165⟩
theorem ts0 : SoundFracSemi r0 1200 48939 3570 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1190 1200 48939 3570 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1190 1200 g1 g1 g1loss 38887832017874471472 469401146620871472 43810655760221019264 554929690563915264 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨200,66⟩) 1190 1200 48939 3570 558000) 18 142496346694371145 := ⟨r0,143,427,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨200,66⟩) 1200 173802813429957597 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨200,66⟩) 1190 1200 48939 3570 558000) := schedule (strip auxSeed0 empty ⟨200,66⟩) 1200 173802813429957597 208361789342260 [⟨18,100000000,142496346694371145⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨200,66⟩) 1190 1200 48939 3570 558000) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 825 261800 31796539625824013448 := approveClipFast 4000 1316 825 261800 38 1363 3079 31796539625824013448 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 825 4800 392255025557501448 := approveClipFast 4000 1316 825 4800 38 1363 3079 392255025557501448 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 261800 36052378820176740768 := approveClipFast 4000 1316 658 261800 105 862 3246 36052378820176740768 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4800 466448241055524768 := approveClipFast 4000 1316 658 4800 105 862 3246 466448241055524768 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,261800,4800,14,794,449,652,825,658,1316,5⟩,784,794,656,10,9,0,3614,133198,2531158,184642,2278050,166179,12122,⟨3430,6,667,65,56,67,13,138,29,3006300590067,489,151⟩,⟨47020,6,667,125,688,312,32,855,108,54,1602,356⟩,4259,1316,2026,179⟩
theorem ts1 : SoundFracSemi r1 1200 48939 3570 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1190 1200 48939 3570 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1190 1200 g0 g0 g0loss 31796539625824013448 392255025557501448 36052378820176740768 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1190 1200 48939 3570 558000) 24 162759484388791435 := ⟨r1,142,345,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,261800,4800,14,794,383,652,825,658,1316,5⟩,784,794,655,10,9,0,3792,176292,3029832,221020,2713849,197969,14441,⟨2866,6,667,64,47,64,12,124,27,3005300570064,466,145⟩,⟨39281,6,667,116,563,312,32,855,108,54,1548,338⟩,4003,1316,1852,164⟩
theorem ts2 : SoundFracSemi r2 1200 48939 3570 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1190 1200 48939 3570 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1190 1200 g0 g0 g0loss 31796539625824013448 392255025557501448 36052378820176740768 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1190 1200 48939 3570 558000) 19 133924666965149840 := ⟨r2,142,411,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1200 173802813429957597 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1190 1200 48939 3570 558000) := schedule (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1200 173802813429957597 33771233378346137 [⟨24,20221098,162759484388791435⟩,⟨19,100000000,133924666965149840⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1190 1200 48939 3570 558000) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 1190 1200 48939 3570 558000 173802813429957597 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨200,66⟩ sched0_0 (WindowCoverSemantic.last ⟨200,66⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4800,2408803,2423733⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1190 1200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4200,1382,261800,4800,14,827,400,708,858,691,1382,5⟩,817,827,711,8,7,0,4706,219059,2711786,197819,2462153,179609,13102,⟨3708,6,700,82,47,72,13,143,31,3005300730072,578,181⟩,⟨50819,6,700,136,569,312,32,855,108,54,1668,378⟩,5282,1654,2056,181⟩
theorem ts3 : SoundFracSemi r3 1200 48939 3570 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1190 1200 48939 3570 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1190 1200 g1 g1 g1loss 38887832017874471472 469401146620871472 43810655760221019264 554929690563915264 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨200,66⟩) 1190 1200 48939 3570 428400) 18 198072366877479808 := ⟨r3,119,427,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨200,66⟩) 1200 229243204220845405 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨200,66⟩) 1190 1200 48939 3570 428400) := schedule (strip auxSeed1 empty ⟨200,66⟩) 1200 229243204220845405 208361789342260 [⟨18,100000000,198072366877479808⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨200,66⟩) 1190 1200 48939 3570 428400) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,261800,4800,14,794,435,675,825,658,1316,5⟩,784,794,678,8,7,0,3507,162899,2177906,158873,1987454,144980,10576,⟨3987,6,667,78,53,77,13,149,31,3005900710075,572,175⟩,⟨54647,6,667,138,641,312,32,855,108,54,1680,382⟩,5227,1600,2185,192⟩
theorem ts4 : SoundFracSemi r4 1200 48939 3570 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1190 1200 48939 3570 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1190 1200 g0 g0 g0loss 31796539625824013448 392255025557501448 36052378820176740768 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1190 1200 48939 3570 428400) 23 216397132578795426 := ⟨r4,119,359,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,261800,4800,14,794,383,675,825,658,1316,5⟩,784,794,678,8,7,0,4257,198048,2502407,182545,2275329,165980,12107,⟨3470,6,667,78,46,68,13,139,29,3005200700068,556,173⟩,⟨47560,6,667,131,558,312,32,855,108,54,1638,368⟩,5037,1568,2038,179⟩
theorem ts5 : SoundFracSemi r5 1200 48939 3570 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1190 1200 48939 3570 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1190 1200 g0 g0 g0loss 31796539625824013448 392255025557501448 36052378820176740768 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1190 1200 48939 3570 428400) 19 184965318801002825 := ⟨r5,119,411,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1200 229243204220845405 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1190 1200 48939 3570 428400) := schedule (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1200 229243204220845405 38170972333380960 [⟨23,16798554,216397132578795426⟩,⟨19,100000000,184965318801002825⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1190 1200 48939 3570 428400) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1190 1200 48939 3570 428400 229243204220845405 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨200,66⟩ sched1_0 (WindowCoverSemantic.last ⟨200,66⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4800,2408803,2423733⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 1190 1200 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4200,1382,261800,4800,14,827,400,714,858,691,1382,5⟩,817,827,716,8,7,0,3612,225202,2562685,186942,2338142,170562,12442,⟨3923,6,700,82,49,76,13,147,31,3005600740075,588,183⟩,⟨53776,6,700,139,599,312,32,855,108,54,1686,384⟩,5419,1688,2115,186⟩
theorem ts6 : SoundFracSemi r6 1200 48939 3570 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1190 1200 48939 3570 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1190 1200 g1 g1 g1loss 38887832017874471472 469401146620871472 43810655760221019264 554929690563915264 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨200,66⟩) 1190 1200 48939 3570 406800) 18 212183135248818296 := ⟨r6,113,427,t6,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨200,66⟩) 1200 241480470771692281 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨200,66⟩) 1190 1200 48939 3570 406800) := schedule (strip auxSeed2 empty ⟨200,66⟩) 1200 241480470771692281 208361789342260 [⟨18,100000000,212183135248818296⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨200,66⟩) 1190 1200 48939 3570 406800) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,261800,4800,14,794,435,681,825,658,1316,5⟩,784,794,684,8,7,0,3625,168437,2058159,150138,1887351,137678,10043,⟨4219,6,667,79,56,81,13,153,32,3006200720077,582,179⟩,⟨57826,6,667,141,680,312,32,855,108,54,1698,388⟩,5370,1652,2247,197⟩
theorem ts7 : SoundFracSemi r7 1200 48939 3570 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 1190 1200 48939 3570 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 1190 1200 g0 g0 g0loss 31796539625824013448 392255025557501448 36052378820176740768 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨200,66⟩ (finish auxSeed2)) 1190 1200 48939 3570 406800) 23 233150565508131936 := ⟨r7,113,359,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,261800,4800,14,794,383,681,825,658,1316,5⟩,784,794,683,8,7,0,3271,203897,2364818,172508,2160727,157620,11498,⟨3672,6,667,78,49,72,13,142,30,3005400710072,568,173⟩,⟨50327,6,667,133,603,312,32,855,108,54,1650,372⟩,5185,1580,2096,184⟩
theorem ts8 : SoundFracSemi r8 1200 48939 3570 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 1190 1200 48939 3570 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 1190 1200 g0 g0 g0loss 31796539625824013448 392255025557501448 36052378820176740768 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨200,66⟩ (finish auxSeed2)) 1190 1200 48939 3570 406800) 19 197202585351849701 := ⟨r8,113,411,t8,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨200,66⟩ (finish auxSeed2)) 1200 241480470771692281 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨200,66⟩ (finish auxSeed2)) 1190 1200 48939 3570 406800) := schedule (strip auxSeed2 ⟨200,66⟩ (finish auxSeed2)) 1200 241480470771692281 38170972333380960 [⟨23,16798554,233150565508131936⟩,⟨19,100000000,197202585351849701⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨200,66⟩ (finish auxSeed2)) 1190 1200 48939 3570 406800) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
theorem f2 : windowSemantic d0 1190 1200 48939 3570 406800 241480470771692281 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨200,66⟩ sched2_0 (WindowCoverSemantic.last ⟨200,66⟩ sched2_1)⟩
def stops : List Stop := [⟨558000,91936289978218114,173802813429957597⟩,⟨428400,36495899187330306,229243204220845405⟩,⟨406800,24258632636483430,241480470771692281⟩]
theorem gate : doorsSemantic d0 1190 1200 48939 3570 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨455707019005884753409,346324363578698689,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1190 1200 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1200 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[37366],[42852,29694],[58397,52704,49298]],[(0,406800),(406800,21600),(428400,26149),(454549,21600),(476149,26149),(502298,21600),(523898,26149),(550047,7953),(558000,13647),(571647,26149),(597796,7953),(605749,13647),(619396,26149),(645545,7953),(653498,13647),(667145,26149),(693294,7953),(701247,13647),(714894,26149),(741043,7953),(748996,13647),(762643,26149),(788792,7953),(796745,13647),(810392,26149),(836541,7953),(844494,13647),(858141,26149),(884290,7953),(892243,13647),(905890,26149),(932039,7953),(939992,13647),(953639,26149),(979788,7953),(987741,13647),(1001388,26149),(1027537,7953),(1035490,13647),(1049137,26149),(1075286,7953),(1083239,13647),(1096886,26149),(1123035,7953),(1130988,13647),(1144635,26149),(1170784,7953),(1178737,13647),(1192384,26149),(1218533,7953),(1226486,13647),(1240133,26149),(1266282,7953),(1274235,13647),(1287882,26149),(1314031,7953),(1321984,13647),(1335631,26149),(1361780,7953),(1369733,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1190 1200 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1190 1200 48939 3570 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1190to1200

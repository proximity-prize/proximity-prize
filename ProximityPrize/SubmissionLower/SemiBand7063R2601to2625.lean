import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2601to2625
theorem fp : FracPrice 2601 50350 7803 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,980000,591690,591690⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 980000 120172242975303994272 := approveClipFast 4000 1204 602 980000 100 760 3310 120172242975303994272 (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5210,4577447,4614174⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 2601 2625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 719 980000 129156995911542850008 := approveClipFast 4000 1312 719 980000 75 940 3185 129156995911542850008 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 719 5210 492968832501703608 := approveClipFast 4000 1312 719 5210 75 940 3185 492968832501703608 (by decide +kernel)
theorem e6 : Band.Earn 4000 1204 602 5210 465951886888123872 := approveClipFast 4000 1204 602 5210 100 760 3310 465951886888123872 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,980000,5210,7,716,357,633,719,602,1204,6⟩,708,709,635,11,11,1,12718,175600,2891094,448047,4334704,671771,104107,⟨2987,6,667,60,53,91,10,132,28,3005800550014,459,139⟩,⟨19271,6,667,84,344,222,17,324,72,36,825,238⟩,6592,1998,1353,122⟩
theorem ts1 : SoundFracSemi r1 2625 50350 7803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 2601 2625 50350 7803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 2601 2625 g0 g1 g0loss 129156995911542850008 492968832501703608 120172242975303994272 465951886888123872 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2601 2625 50350 7803 653625) 35 129572045074355109 := ⟨r1,83,359,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 2625 140057161170318253 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2601 2625 50350 7803 653625) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 2625 140057161170318253 3306129769493545 [⟨35,100000000,129572045074355109⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 2601 2625 50350 7803 653625) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 653625) 35 129572045074355109 := ⟨r1,83,359,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2625 140057161170318253 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 653625) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2625 140057161170318253 6615227338347861 [⟨35,100000000,129572045074355109⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 653625) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2601 2625 50350 7803 653625) 35 129572045074355109 := ⟨r1,83,359,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2625 140057161170318253 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2601 2625 50350 7803 653625) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2625 140057161170318253 9924324907202177 [⟨35,100000000,129572045074355109⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 2601 2625 50350 7803 653625) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 2601 2625 50350 7803 653625 140057161170318253 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4754,4381152,4416067⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 2601 2625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 707 980000 130299069962883747312 := approveClipFast 4000 1312 707 980000 75 940 3197 130299069962883747312 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 707 4754 437672340257257440 := approveClipFast 4000 1312 707 4754 75 940 3197 437672340257257440 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 4754 409954114304985312 := approveClipFast 4000 1204 602 4754 100 760 3310 409954114304985312 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,980000,4754,7,703,350,632,707,602,1204,6⟩,698,703,634,10,9,0,12972,179121,2487124,385442,2487124,393865,61039,⟨3472,6,667,65,57,89,11,134,31,3006300590015,485,151⟩,⟨22401,6,667,95,327,233,18,341,75,37,908,263⟩,4709,1466,1393,153⟩
theorem ts3 : SoundFracSemi r3 2625 50350 7803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 2601 2625 50350 7803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 2601 2625 g0 g1 g0loss 130299069962883747312 437672340257257440 120172242975303994272 409954114304985312 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2601 2625 50350 7803 559125) 32 159297197273647588 := ⟨r3,71,353,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 2625 172812455291006137 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2601 2625 50350 7803 559125) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 2625 172812455291006137 4292255628613708 [⟨32,100000000,159297197273647588⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 2601 2625 50350 7803 559125) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 559125) 32 159297197273647588 := ⟨r3,71,353,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2625 172812455291006137 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 559125) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2625 172812455291006137 8588364267967771 [⟨32,100000000,159297197273647588⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 559125) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2601 2625 50350 7803 559125) 32 159297197273647588 := ⟨r3,71,353,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2625 172812455291006137 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2601 2625 50350 7803 559125) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2625 172812455291006137 12884472907321834 [⟨32,100000000,159297197273647588⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 2601 2625 50350 7803 559125) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 2601 2625 50350 7803 559125 172812455291006137 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4431,4217670,4251078⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2601 2625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 691 980000 131690764310877076608 := approveClipFast 4000 1312 691 980000 100 940 3213 131690764310877076608 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 691 4431 400245202630468512 := approveClipFast 4000 1312 691 4431 100 940 3213 400245202630468512 (by decide +kernel)
theorem e15 : Band.Earn 4000 1204 602 4431 370289025391928832 := approveClipFast 4000 1204 602 4431 100 760 3310 370289025391928832 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,980000,4431,7,693,348,632,691,602,1204,6⟩,688,693,634,9,8,0,13063,180386,2036077,315541,2036077,326074,50533,⟨4241,6,667,72,62,106,11,158,31,4006900660015,551,167⟩,⟨27364,6,667,105,362,236,20,369,85,42,996,293⟩,5490,1664,1487,163⟩
theorem ts4 : SoundFracSemi r4 2625 50350 7803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2601 2625 50350 7803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2601 2625 g0 g1 g0loss 131690764310877076608 400245202630468512 120172242975303994272 370289025391928832 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2601 2625 50350 7803 480375) 30 201313688112178801 := ⟨r4,61,345,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2625 217543999932151197 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2601 2625 50350 7803 480375) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2625 217543999932151197 5177764778808729 [⟨30,100000000,201313688112178801⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2601 2625 50350 7803 480375) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 480375) 30 201313688112178801 := ⟨r4,61,345,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2625 217543999932151197 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 480375) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2625 217543999932151197 10360177459566909 [⟨30,100000000,201313688112178801⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 480375) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2601 2625 50350 7803 480375) 30 201313688112178801 := ⟨r4,61,345,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2625 217543999932151197 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2601 2625 50350 7803 480375) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2625 217543999932151197 15542590140325089 [⟨30,100000000,201313688112178801⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2601 2625 50350 7803 480375) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2601 2625 50350 7803 480375 217543999932151197 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def auxSeed6 : Seed := ⟨g0,4230,4103338,4135690⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2601 2625 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e18 : Band.Earn 4000 1312 691 4230 373194943406612928 := approveClipFast 4000 1312 691 4230 100 940 3213 373194943406612928 (by decide +kernel)
theorem e19 : Band.Earn 4000 1204 602 4230 345605796687519072 := approveClipFast 4000 1204 602 4230 100 760 3310 345605796687519072 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,980000,4230,7,686,341,632,691,602,1204,6⟩,682,686,634,8,7,0,13383,184817,1808022,280198,1539415,238571,36972,⟨4776,6,667,79,64,103,12,166,33,4007100720016,598,181⟩,⟨30815,6,667,114,366,243,21,392,90,44,1073,316⟩,5178,1568,1542,187⟩
theorem ts6 : SoundFracSemi r6 2625 50350 7803 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2601 2625 50350 7803 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2601 2625 g0 g1 g0loss 131690764310877076608 373194943406612928 120172242975303994272 345605796687519072 g0ok g1ok g0lossok fp e13 e18 e2 e19 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2601 2625 50350 7803 425250) 28 242430051454693033 := ⟨r6,54,345,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2625 262170649654277245 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2601 2625 50350 7803 425250) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2625 262170649654277245 6324604966398410 [⟨28,100000000,242430051454693033⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2601 2625 50350 7803 425250) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 425250) 28 242430051454693033 := ⟨r6,54,345,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2625 262170649654277245 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 425250) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2625 262170649654277245 12654887313869276 [⟨28,100000000,242430051454693033⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2601 2625 50350 7803 425250) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2601 2625 50350 7803 425250) 28 242430051454693033 := ⟨r6,54,345,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2625 262170649654277245 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2601 2625 50350 7803 425250) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2625 262170649654277245 18985169661340143 [⟨28,100000000,242430051454693033⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2601 2625 50350 7803 425250) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2601 2625 50350 7803 425250 262170649654277245 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨653625,125707704920065458,140057161170318253⟩,⟨559125,92952410799377574,172812455291006137⟩,⟨480375,48220866158232514,217543999932151197⟩,⟨425250,3594216436106466,262170649654277245⟩]
theorem gate : doorsSemantic d0 2601 2625 50350 7803 stops := ⟨f1,f3,f4,f6,trivial⟩
def ticket : Ticket := ⟨463029302816797753345,352961226053517313,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2601 2625 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2625 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[19549],[46795,45596],[58300,57535,45632],[64498,63875,54854,41105]],[(0,425250),(425250,47749),(472999,7376),(480375,40373),(520748,7376),(528124,40373),(568497,7376),(575873,40373),(616246,7376),(623622,40373),(663995,7376),(671371,40373),(711744,7376),(719120,40373),(759493,47749),(807242,55125),(862367,40373),(902740,238745),(1141485,2130934808)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2601 2625 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2601 2625 50350 7803 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2601to2625

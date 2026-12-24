import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1149to1154
theorem fp : FracPrice 1149 48898 3447 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,252780,589265,589265⟩
def g1 : Grid := ⟨4240,1394,3116,⟨1726650976,8484914660110,3129571471500,96576158241139344⟩,18535792831212⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 95426779376296176
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4800,2359383,2366872⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1149 1154 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4240 1394 874 252780 38688811277580590544 := approveClipFast 4240 1394 874 252780 41 1444 3264 38688811277580590544 (by decide +kernel)
theorem e1 : Band.Earn 4240 1394 874 4800 479932434200469744 := approveClipFast 4240 1394 874 4800 41 1444 3264 479932434200469744 (by decide +kernel)
theorem e2 : Band.Earn 4240 1394 697 252780 43874911427774904864 := approveClipFast 4240 1394 697 252780 112 913 3441 43874911427774904864 (by decide +kernel)
theorem e3 : Band.Earn 4240 1394 697 4800 573253547853981024 := approveClipFast 4240 1394 697 4800 112 913 3441 573253547853981024 (by decide +kernel)
def r0 : Suite := ⟨⟨4240,1394,252780,4800,15,840,406,690,874,697,1394,5⟩,830,840,693,10,9,0,3953,196915,3475781,245020,2991298,210867,14864,⟨2972,6,707,68,45,66,12,128,27,3004900630066,503,151⟩,⟨42149,6,707,120,588,312,32,855,108,54,1572,346⟩,4240,1394,1864,169⟩
theorem ts0 : SoundFracSemi r0 1154 48898 3447 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1149 1154 48898 3447 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1149 1154 g1 g1 g1loss 38688811277580590544 479932434200469744 43874911427774904864 573253547853981024 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨240,78⟩) 1149 1154 48898 3447 553920) 17 144295406318812030 := ⟨r0,150,434,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨240,78⟩) 1154 175221336220241081 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨240,78⟩) 1149 1154 48898 3447 553920) := schedule (strip auxSeed0 empty ⟨240,78⟩) 1154 175221336220241081 344817874857827 [⟨17,100000000,144295406318812030⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨240,78⟩) 1149 1154 48898 3447 553920) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 833 252780 30488129300872841328 := approveClipFast 4000 1316 833 252780 35 1387 3071 30488129300872841328 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 833 4800 388510687274045328 := approveClipFast 4000 1316 833 4800 35 1387 3071 388510687274045328 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 252780 34803409583508751008 := approveClipFast 4000 1316 658 252780 105 862 3246 34803409583508751008 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4800 466448241055524768 := approveClipFast 4000 1316 658 4800 105 862 3246 466448241055524768 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,252780,4800,15,800,456,651,833,658,1316,5⟩,790,800,655,10,9,0,3239,127779,2587697,182416,2243246,158134,11147,⟨3356,6,667,65,54,74,12,135,29,3006100590071,486,151⟩,⟨47594,6,667,126,679,312,32,855,108,54,1608,358⟩,4073,1316,2039,184⟩
theorem ts1 : SoundFracSemi r1 1154 48898 3447 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1149 1154 48898 3447 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1149 1154 g0 g0 g0loss 30488129300872841328 388510687274045328 34803409583508751008 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1149 1154 48898 3447 553920) 24 163126953386247610 := ⟨r1,149,344,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,252780,4800,15,800,385,651,833,658,1316,5⟩,790,800,654,10,9,0,3497,174066,3137479,221172,2705994,190755,13447,⟨2768,6,667,64,45,62,12,124,26,3004800600062,481,144⟩,⟨39254,6,667,116,562,312,32,855,108,54,1548,338⟩,4000,1316,1851,167⟩
theorem ts2 : SoundFracSemi r2 1154 48898 3447 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1149 1154 48898 3447 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1149 1154 g0 g0 g0loss 30488129300872841328 388510687274045328 34803409583508751008 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1149 1154 48898 3447 553920) 18 134292025222210578 := ⟨r2,149,415,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1154 175221336220241081 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1149 1154 48898 3447 553920) := schedule (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1154 175221336220241081 34669059625641369 [⟨24,24368365,163126953386247610⟩,⟨18,100000000,134292025222210578⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨240,78⟩ (finish auxSeed0)) 1149 1154 48898 3447 553920) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 1149 1154 48898 3447 553920 175221336220241081 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨240,78⟩ sched0_0 (WindowCoverSemantic.last ⟨240,78⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4800,2359383,2366872⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1149 1154 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4240,1394,252780,4800,15,840,406,723,874,697,1394,5⟩,830,840,726,8,7,0,4618,230208,2657156,187312,2333712,164511,11597,⟨3887,6,707,82,49,75,13,146,31,3005400750075,593,181⟩,⟨55135,6,707,140,618,312,32,855,108,54,1692,386⟩,5260,1606,2132,191⟩
theorem ts3 : SoundFracSemi r3 1154 48898 3447 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1149 1154 48898 3447 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1149 1154 g1 g1 g1loss 38688811277580590544 479932434200469744 43874911427774904864 573253547853981024 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨240,78⟩) 1149 1154 48898 3447 405054) 17 209987881235531849 := ⟨r3,117,434,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨240,78⟩) 1154 238922803547644090 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨240,78⟩) 1149 1154 48898 3447 405054) := schedule (strip auxSeed1 empty ⟨240,78⟩) 1154 238922803547644090 344817874857827 [⟨17,100000000,209987881235531849⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨240,78⟩) 1149 1154 48898 3447 405054) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,252780,4800,15,800,442,683,833,658,1316,5⟩,790,800,686,8,7,0,3327,165511,2075962,146342,1833538,129252,9111,⟨4183,6,667,79,55,81,13,151,32,3006000730077,586,177⟩,⟨59326,6,667,142,711,312,32,855,108,54,1704,390⟩,5205,1574,2276,203⟩
theorem ts4 : SoundFracSemi r4 1154 48898 3447 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1149 1154 48898 3447 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1149 1154 g0 g0 g0loss 30488129300872841328 388510687274045328 34803409583508751008 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1149 1154 48898 3447 405054) 23 232417546304978361 := ⟨r4,117,358,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,252780,4800,15,800,386,683,833,658,1316,5⟩,790,800,686,8,7,0,4091,203811,2409809,169876,2120164,149458,10535,⟨3603,6,667,78,48,70,13,140,30,3005400700070,557,173⟩,⟨51107,6,667,134,609,312,32,855,108,54,1656,374⟩,4882,1518,2113,189⟩
theorem ts5 : SoundFracSemi r5 1154 48898 3447 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1149 1154 48898 3447 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1149 1154 g0 g0 g0loss 30488129300872841328 388510687274045328 34803409583508751008 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1149 1154 48898 3447 405054) 19 193599969135196392 := ⟨r5,117,414,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1154 238922803547644090 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1149 1154 48898 3447 405054) := schedule (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1154 238922803547644090 39185767986881249 [⟨23,16798554,232417546304978361⟩,⟨19,100000000,193599969135196392⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨240,78⟩ (finish auxSeed1)) 1149 1154 48898 3447 405054) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1149 1154 48898 3447 405054 238922803547644090 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨240,78⟩ sched1_0 (WindowCoverSemantic.last ⟨240,78⟩ sched1_1)⟩
def stops : List Stop := [⟨553920,90517767187934630,175221336220241081⟩,⟨405054,26816299860531621,238922803547644090⟩]
theorem gate : doorsSemantic d0 1149 1154 48898 3447 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨455390128432681394401,346083565270793401,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1149 1154 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1154 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[38653],[58107,51658]],[(0,405054),(405054,47749),(452803,47749),(500552,47749),(548301,5619),(553920,42130),(596050,5619),(601669,42130),(643799,5619),(649418,42130),(691548,5619),(697167,42130),(739297,5619),(744916,42130),(787046,5619),(792665,42130),(834795,5619),(840414,42130),(882544,5619),(888163,42130),(930293,5619),(935912,42130),(978042,5619),(983661,42130),(1025791,5619),(1031410,42130),(1073540,5619),(1079159,42130),(1121289,5619),(1126908,42130),(1169038,5619),(1174657,42130),(1216787,5619),(1222406,42130),(1264536,5619),(1270155,42130),(1312285,5619),(1317904,42130),(1360034,5619),(1365653,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1149 1154 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1149 1154 48898 3447 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1149to1154

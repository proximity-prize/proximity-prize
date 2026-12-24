import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3151to3175
theorem fp : FracPrice 3151 50900 9453 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1318,2940,⟨1455775200,6750832169400,2494548786840,72447234824449056⟩,14742146325672⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71580693871866792
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1100000,593276,593276⟩
def g1 : Grid := ⟨4000,1168,2915,⟨1169382825,5340931268400,1781690522040,59306999588343936⟩,11864485999140⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5355,5494602,5531888⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3151 3175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1318 707 1100000 147468373655375441880 := approveClipFast 4000 1318 707 1100000 75 940 3197 147468373655375441880 (by decide +kernel)
theorem e1 : Band.Earn 4000 1318 707 5355 522084466983165120 := approveClipFast 4000 1318 707 5355 75 940 3197 522084466983165120 (by decide +kernel)
theorem e2 : Band.Earn 4000 1168 584 1100000 129300937847336668680 := approveClipFast 4000 1168 584 1100000 100 760 3331 129300937847336668680 (by decide +kernel)
theorem e3 : Band.Earn 4000 1168 584 5355 464144107485339360 := approveClipFast 4000 1168 584 5355 100 760 3331 464144107485339360 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1318,1100000,5355,6,707,354,629,707,584,1168,6⟩,699,701,631,13,12,1,18090,173862,3139119,582988,5636143,1046728,194395,⟨2774,6,667,52,58,71,11,111,31,4006500470015,390,127⟩,⟨14933,6,667,75,289,192,16,284,68,34,731,216⟩,6561,2138,1204,95⟩
theorem ts0 : SoundFracSemi r0 3175 50900 9453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3151 3175 50900 9453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3151 3175 g0 g1 g0loss 147468373655375441880 522084466983165120 129300937847336668680 464144107485339360 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1772,728⟩) 3151 3175 50900 9453 742950) 42 106578351456204667 := ⟨r0,78,353,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1772,728⟩) 3175 113446180040194958 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1772,728⟩) 3151 3175 50900 9453 742950) := schedule (strip auxSeed0 empty ⟨1772,728⟩) 3175 113446180040194958 1972244908414005 [⟨42,100000000,106578351456204667⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1772,728⟩) 3151 3175 50900 9453 742950) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 742950) 42 106578351456204667 := ⟨r0,78,353,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 113446180040194958 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 742950) := schedule (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 113446180040194958 3946261824151310 [⟨42,100000000,106578351456204667⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 742950) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3151 3175 50900 9453 742950) 42 106578351456204667 := ⟨r0,78,353,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3175 113446180040194958 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3151 3175 50900 9453 742950) := schedule (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3175 113446180040194958 5920278739888614 [⟨42,100000000,106578351456204667⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3151 3175 50900 9453 742950) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3151 3175 50900 9453 742950 113446180040194958 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched0_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched0_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5187,5416540,5453232⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3151 3175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1318 685 1100000 149738352914593160280 := approveClipFast 4000 1318 685 1100000 75 940 3219 149738352914593160280 (by decide +kernel)
theorem e5 : Band.Earn 4000 1318 685 5187 509138833609720440 := approveClipFast 4000 1318 685 5187 75 940 3219 509138833609720440 (by decide +kernel)
theorem e6 : Band.Earn 4000 1168 584 5187 444370956054240672 := approveClipFast 4000 1168 584 5187 100 760 3331 444370956054240672 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1318,1100000,5187,6,703,361,629,685,584,1168,6⟩,696,697,631,12,12,1,17633,169453,2905135,539533,4537082,842613,156487,⟨2997,6,667,56,57,76,11,128,29,4006400510015,431,133⟩,⟨16136,6,667,77,312,170,18,261,75,38,720,227⟩,6392,1974,1232,105⟩
theorem ts1 : SoundFracSemi r1 3175 50900 9453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3151 3175 50900 9453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3151 3175 g0 g1 g0loss 149738352914593160280 509138833609720440 129300937847336668680 444370956054240672 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1772,728⟩) 3151 3175 50900 9453 704850) 42 122040638291067779 := ⟨r1,74,342,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1772,728⟩) 3175 128908466875058070 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1772,728⟩) 3151 3175 50900 9453 704850) := schedule (strip auxSeed1 empty ⟨1772,728⟩) 3175 128908466875058070 1972244908414005 [⟨42,100000000,122040638291067779⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1772,728⟩) 3151 3175 50900 9453 704850) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 704850) 42 122040638291067779 := ⟨r1,74,342,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 128908466875058070 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 704850) := schedule (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 128908466875058070 3946261824151310 [⟨42,100000000,122040638291067779⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 704850) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3151 3175 50900 9453 704850) 42 122040638291067779 := ⟨r1,74,342,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3175 128908466875058070 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3151 3175 50900 9453 704850) := schedule (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3175 128908466875058070 5920278739888614 [⟨42,100000000,122040638291067779⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3151 3175 50900 9453 704850) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3151 3175 50900 9453 704850 128908466875058070 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched1_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched1_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4915,5278843,5314486⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3151 3175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e7 : Band.Earn 4000 1318 697 1100000 148513045151544971832 := approveClipFast 4000 1318 697 1100000 75 940 3207 148513045151544971832 (by decide +kernel)
theorem e8 : Band.Earn 4000 1318 697 4915 467174626385716152 := approveClipFast 4000 1318 697 4915 75 940 3207 467174626385716152 (by decide +kernel)
theorem e9 : Band.Earn 4000 1168 584 4915 412357282308652320 := approveClipFast 4000 1168 584 4915 100 760 3331 412357282308652320 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1318,1100000,4915,6,696,348,629,697,584,1168,6⟩,692,696,631,12,11,0,18482,177642,2789149,517992,2789149,520440,96654,⟨3122,6,667,56,60,84,11,126,31,4006900500015,426,135⟩,⟨16807,6,667,81,294,195,17,295,70,35,778,230⟩,4045,1318,1224,131⟩
theorem ts2 : SoundFracSemi r2 3175 50900 9453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3151 3175 50900 9453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3151 3175 g0 g1 g0loss 148513045151544971832 467174626385716152 129300937847336668680 412357282308652320 g0ok g1ok g0lossok fp e7 e8 e2 e9 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1772,728⟩) 3151 3175 50900 9453 638175) 39 134687471500134417 := ⟨r2,67,348,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1772,728⟩) 3175 142535666361124621 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1772,728⟩) 3151 3175 50900 9453 638175) := schedule (strip auxSeed2 empty ⟨1772,728⟩) 3175 142535666361124621 2450113686457379 [⟨39,100000000,134687471500134417⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1772,728⟩) 3151 3175 50900 9453 638175) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 638175) 39 134687471500134417 := ⟨r2,67,348,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 142535666361124621 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 638175) := schedule (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 142535666361124621 4902428732074971 [⟨39,100000000,134687471500134417⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 638175) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3151 3175 50900 9453 638175) 39 134687471500134417 := ⟨r2,67,348,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3175 142535666361124621 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3151 3175 50900 9453 638175) := schedule (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3175 142535666361124621 7354743777692563 [⟨39,100000000,134687471500134417⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3151 3175 50900 9453 638175) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3151 3175 50900 9453 638175 142535666361124621 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched2_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched2_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched2_2))⟩
def g2 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4756,5191058,5226032⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3151 3175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1318 671 1100000 151176888175944437856 := approveClipFast 4000 1318 671 1100000 100 940 3233 151176888175944437856 (by decide +kernel)
theorem e11 : Band.Earn 4000 1318 671 4756 455943279582622656 := approveClipFast 4000 1318 671 4756 100 940 3233 455943279582622656 (by decide +kernel)
theorem e12 : Band.Earn 4000 1204 602 1100000 134908498918235194272 := approveClipFast 4000 1204 602 1100000 100 760 3310 134908498918235194272 (by decide +kernel)
theorem e13 : Band.Earn 4000 1204 602 4756 410199718570700832 := approveClipFast 4000 1204 602 4756 100 760 3310 410199718570700832 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1318,1100000,4756,6,691,356,629,671,602,1204,6⟩,687,691,631,11,10,0,17959,172602,2453175,455596,2453175,460326,85490,⟨3549,6,667,61,62,78,12,131,32,4006900560016,467,145⟩,⟨19109,6,667,87,308,220,17,308,73,36,827,245⟩,4506,1400,1284,137⟩
theorem ts3 : SoundFracSemi r3 3175 50900 9453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3151 3175 50900 9453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3151 3175 g0 g2 g0loss 151176888175944437856 455943279582622656 134908498918235194272 410199718570700832 g0ok g2ok g0lossok fp e10 e11 e12 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1772,728⟩) 3151 3175 50900 9453 590550) 39 157017334181658859 := ⟨r3,62,335,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1772,728⟩) 3175 164865529042649063 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1772,728⟩) 3151 3175 50900 9453 590550) := schedule (strip auxSeed3 empty ⟨1772,728⟩) 3175 164865529042649063 2450113686457379 [⟨39,100000000,157017334181658859⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1772,728⟩) 3151 3175 50900 9453 590550) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 590550) 39 157017334181658859 := ⟨r3,62,335,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 164865529042649063 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 590550) := schedule (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 164865529042649063 4902428732074971 [⟨39,100000000,157017334181658859⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 590550) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3151 3175 50900 9453 590550) 39 157017334181658859 := ⟨r3,62,335,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3175 164865529042649063 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3151 3175 50900 9453 590550) := schedule (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3175 164865529042649063 7354743777692563 [⟨39,100000000,157017334181658859⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3151 3175 50900 9453 590550) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3151 3175 50900 9453 590550 164865529042649063 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched3_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched3_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4525,5052531,5086450⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3151 3175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1318 675 1100000 150758901541926461808 := approveClipFast 4000 1318 675 1100000 100 940 3229 150758901541926461808 (by decide +kernel)
theorem e15 : Band.Earn 4000 1318 675 4525 422636924075483808 := approveClipFast 4000 1318 675 4525 100 940 3229 422636924075483808 (by decide +kernel)
theorem e16 : Band.Earn 4000 1204 602 4525 381832425880558272 := approveClipFast 4000 1204 602 4525 100 760 3310 381832425880558272 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1318,1100000,4525,6,684,347,629,675,602,1204,7⟩,680,684,631,9,9,0,18547,178272,2148410,398996,2148410,406694,75530,⟨4053,6,667,72,59,107,11,159,31,4006500670015,558,165⟩,⟨21819,6,667,94,321,227,18,337,74,37,898,260⟩,5574,1650,1338,143⟩
theorem ts4 : SoundFracSemi r4 3175 50900 9453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3151 3175 50900 9453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3151 3175 g0 g2 g0loss 150758901541926461808 422636924075483808 134908498918235194272 381832425880558272 g0ok g2ok g0lossok fp e14 e15 e12 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1772,728⟩) 3151 3175 50900 9453 523875) 36 196186296217519161 := ⟨r4,55,337,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1772,728⟩) 3175 206025345681613737 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1772,728⟩) 3151 3175 50900 9453 523875) := schedule (strip auxSeed4 empty ⟨1772,728⟩) 3175 206025345681613737 3095715474567593 [⟨36,100000000,196186296217519161⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1772,728⟩) 3151 3175 50900 9453 523875) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 523875) 36 196186296217519161 := ⟨r4,55,337,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 206025345681613737 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 523875) := schedule (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 206025345681613737 6194212363587510 [⟨36,100000000,196186296217519161⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 523875) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3151 3175 50900 9453 523875) 36 196186296217519161 := ⟨r4,55,337,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3175 206025345681613737 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3151 3175 50900 9453 523875) := schedule (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3175 206025345681613737 9292709252607428 [⟨36,100000000,196186296217519161⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3151 3175 50900 9453 523875) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3151 3175 50900 9453 523875 206025345681613737 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched4_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched4_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4344,4933696,4966711⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3151 3175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 4000 1318 675 4344 397797595112402928 := approveClipFast 4000 1318 675 4344 100 940 3229 397797595112402928 (by decide +kernel)
theorem e18 : Band.Earn 4000 1204 602 4344 359605239833303712 := approveClipFast 4000 1204 602 4344 100 760 3310 359605239833303712 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1318,1100000,4344,6,677,340,628,675,602,1204,7⟩,673,677,630,8,7,0,18909,181762,1876518,348501,1876518,358680,66613,⟨4640,6,667,79,62,100,12,166,32,4006800730016,601,181⟩,⟨24981,6,667,108,297,258,18,362,79,38,1007,293⟩,6130,1846,1403,149⟩
theorem ts5 : SoundFracSemi r5 3175 50900 9453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3151 3175 50900 9453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3151 3175 g0 g2 g0loss 150758901541926461808 397797595112402928 134908498918235194272 359605239833303712 g0ok g2ok g0lossok fp e14 e17 e12 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1772,728⟩) 3151 3175 50900 9453 466725) 34 234067472433289396 := ⟨r5,49,337,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1772,728⟩) 3175 245634369733330694 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1772,728⟩) 3151 3175 50900 9453 466725) := schedule (strip auxSeed5 empty ⟨1772,728⟩) 3175 245634369733330694 3657312558210432 [⟨34,100000000,234067472433289396⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1772,728⟩) 3151 3175 50900 9453 466725) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 466725) 34 234067472433289396 := ⟨r5,49,337,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 245634369733330694 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 466725) := schedule (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 245634369733330694 7317911110269345 [⟨34,100000000,234067472433289396⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 466725) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3151 3175 50900 9453 466725) 34 234067472433289396 := ⟨r5,49,337,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3175 245634369733330694 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3151 3175 50900 9453 466725) := schedule (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3175 245634369733330694 10978509662328258 [⟨34,100000000,234067472433289396⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3151 3175 50900 9453 466725) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3151 3175 50900 9453 466725 245634369733330694 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched5_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched5_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4259,4874405,4906968⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3151 3175 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1318 675 4259 386132716870072128 := approveClipFast 4000 1318 675 4259 100 940 3229 386132716870072128 (by decide +kernel)
theorem e20 : Band.Earn 4000 1204 602 4259 349167058540394112 := approveClipFast 4000 1204 602 4259 100 760 3310 349167058540394112 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1318,1100000,4259,6,674,337,628,675,602,1204,7⟩,670,674,630,8,7,0,19104,183649,1747028,324453,1747028,335262,62264,⟨4984,6,667,80,66,107,12,172,34,4007200740016,616,183⟩,⟨26832,6,667,110,319,253,19,375,82,39,1032,300⟩,6315,1876,1440,153⟩
theorem ts6 : SoundFracSemi r6 3175 50900 9453 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3151 3175 50900 9453 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3151 3175 g0 g2 g0loss 150758901541926461808 386132716870072128 134908498918235194272 349167058540394112 g0ok g2ok g0lossok fp e14 e19 e12 e20 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1772,728⟩) 3151 3175 50900 9453 438150) 33 250751383287556691 := ⟨r6,46,337,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1772,728⟩) 3175 263339257785675666 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1772,728⟩) 3151 3175 50900 9453 438150) := schedule (strip auxSeed6 empty ⟨1772,728⟩) 3175 263339257785675666 3989600954947900 [⟨33,100000000,250751383287556691⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1772,728⟩) 3151 3175 50900 9453 438150) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 438150) 33 250751383287556691 := ⟨r6,46,337,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 263339257785675666 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 438150) := schedule (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3175 263339257785675666 7982786455648233 [⟨33,100000000,250751383287556691⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3151 3175 50900 9453 438150) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3151 3175 50900 9453 438150) 33 250751383287556691 := ⟨r6,46,337,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3175 263339257785675666 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3151 3175 50900 9453 438150) := schedule (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3175 263339257785675666 11975971956348566 [⟨33,100000000,250751383287556691⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3151 3175 50900 9453 438150) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3151 3175 50900 9453 438150 263339257785675666 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched6_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched6_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched6_2))⟩
def stops : List Stop := [⟨742950,152280022251464753,113446180040194958⟩,⟨704850,136817735416601641,128908466875058070⟩,⟨638175,123190535930535090,142535666361124621⟩,⟨590550,100860673249010648,164865529042649063⟩,⟨523875,59700856610045974,206025345681613737⟩,⟨466725,20091832558329017,245634369733330694⟩,⟨438150,2386944505984045,263339257785675666⟩]
theorem gate : doorsSemantic d0 3151 3175 50900 9453 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨470703601718254948837,357177127266250903,1001112,[]⟩
theorem fit : fitAllPlus d0 g0loss 3151 3175 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3175 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[16931],[34697,33254],[49991,49312,43569],[59588,59112,55317,44134],[63713,63297,60027,51032,35949],[65989,65602,62574,54466,42179,30454],[68396,68036,65234,57903,47551,39284,31775]],[(0,438150),(438150,28575),(466725,19174),(485899,47749),(533648,47749),(581397,9153),(590550,38596),(629146,9153),(638299,38596),(676895,9153),(686048,19422),(705470,19174),(724644,9153),(733797,38596),(772393,47749),(820142,95498),(915640,190996),(1106636,2130954207)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3151 3175 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3151 3175 50900 9453 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3151to3175

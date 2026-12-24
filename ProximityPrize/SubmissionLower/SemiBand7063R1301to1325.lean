import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1301to1325
theorem fp : FracPrice 1301 49050 3903 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,420000,590714,590714⟩
def g1 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,6500,2791242,2831716⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1301 1325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 853 420000 49917515698773614232 := approveClipFast 4000 1312 853 420000 0 1070 3051 49917515698773614232 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 853 6500 588109808880254232 := approveClipFast 4000 1312 853 6500 0 1070 3051 588109808880254232 (by decide +kernel)
theorem e2 : Band.Earn 4000 1276 638 420000 55635157359472014288 := approveClipFast 4000 1276 638 420000 100 760 3269 55635157359472014288 (by decide +kernel)
theorem e3 : Band.Earn 4000 1276 638 6500 674485883653374288 := approveClipFast 4000 1276 638 6500 100 760 3269 674485883653374288 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,420000,6500,13,815,389,647,853,638,1276,5⟩,804,815,651,13,12,0,5400,167815,4170990,331893,4170990,352851,28077,⟨2071,6,667,51,43,54,11,96,29,15,399,129⟩,⟨26016,6,667,93,501,225,20,363,82,41,918,266⟩,4000,1312,1756,172⟩
theorem ts0 : SoundFracSemi r0 1325 49050 3903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1301 1325 49050 3903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1301 1325 g0 g1 g0loss 49917515698773614232 588109808880254232 55635157359472014288 674485883653374288 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1301 1325 49050 3903 667800) 23 118440718832609721 := ⟨r0,168,426,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1325 152271873497082642 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1301 1325 49050 3903 667800) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1325 152271873497082642 10942260225748777 [⟨23,100000000,118440718832609721⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1301 1325 49050 3903 667800) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 667800) 23 118440718832609721 := ⟨r0,168,426,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1325 152271873497082642 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 667800) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1325 152271873497082642 21894342943404259 [⟨23,100000000,118440718832609721⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 667800) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1301 1325 49050 3903 667800) 23 118440718832609721 := ⟨r0,168,426,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1325 152271873497082642 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1301 1325 49050 3903 667800) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1325 152271873497082642 32846425661059742 [⟨23,100000000,118440718832609721⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1301 1325 49050 3903 667800) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1301 1325 49050 3903 667800 152271873497082642 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed1 : Seed := ⟨g0,5700,2676079,2714429⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 1301 1325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1312 835 420000 50712463675971852048 := approveClipFast 4000 1312 835 420000 0 1070 3069 50712463675971852048 (by decide +kernel)
theorem e5 : Band.Earn 4000 1312 835 5700 502061163759844848 := approveClipFast 4000 1312 835 5700 0 1070 3069 502061163759844848 (by decide +kernel)
theorem e6 : Band.Earn 4000 1276 638 5700 568153266529662288 := approveClipFast 4000 1276 638 5700 100 760 3269 568153266529662288 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1312,420000,5700,13,801,392,658,835,638,1276,5⟩,790,801,662,11,10,0,5659,175935,3305031,262987,3305031,283436,22553,⟨2613,6,667,59,46,67,11,111,29,3005400520015,420,137⟩,⟨32832,6,667,106,515,259,21,423,88,43,1056,298⟩,4000,1312,1848,180⟩
theorem ts1 : SoundFracSemi r1 1325 49050 3903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1301 1325 49050 3903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1301 1325 g0 g1 g0loss 50712463675971852048 502061163759844848 55635157359472014288 568153266529662288 g0ok g1ok g0lossok fp e4 e5 e2 e6 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1301 1325 49050 3903 568425) 22 130572730473368827 := ⟨r1,143,409,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1770,726⟩) 1325 168941832850411529 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1301 1325 49050 3903 568425) := schedule (strip auxSeed1 empty ⟨1770,726⟩) 1325 168941832850411529 12432465304573937 [⟨22,100000000,130572730473368827⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1770,726⟩) 1301 1325 49050 3903 568425) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 568425) 22 130572730473368827 := ⟨r1,143,409,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1325 168941832850411529 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 568425) := schedule (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1325 168941832850411529 24876090807069983 [⟨22,100000000,130572730473368827⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 568425) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1301 1325 49050 3903 568425) 22 130572730473368827 := ⟨r1,143,409,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1325 168941832850411529 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1301 1325 49050 3903 568425) := schedule (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1325 168941832850411529 37319716309566028 [⟨22,100000000,130572730473368827⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2885,1050⟩ (finish auxSeed1)) 1301 1325 49050 3903 568425) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 1301 1325 49050 3903 568425 168941832850411529 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched1_2))⟩
def auxSeed3 : Seed := ⟨g0,4850,2512099,2547424⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1301 1325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 809 420000 51814889346369712752 := approveClipFast 4000 1312 809 420000 0 1070 3095 51814889346369712752 (by decide +kernel)
theorem e11 : Band.Earn 4000 1312 809 4850 409898511460423152 := approveClipFast 4000 1312 809 4850 0 1070 3095 409898511460423152 (by decide +kernel)
theorem e12 : Band.Earn 4000 1276 638 4850 455174860835718288 := approveClipFast 4000 1276 638 4850 100 760 3269 455174860835718288 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,420000,4850,13,780,388,662,809,638,1276,5⟩,769,780,666,9,8,0,5862,182306,2497623,198740,2497623,218321,17372,⟨3457,6,667,71,51,89,11,134,31,3005800630015,509,161⟩,⟨43446,6,667,123,571,331,22,543,94,47,1278,338⟩,4980,1576,1961,190⟩
theorem ts3 : SoundFracSemi r3 1325 49050 3903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1301 1325 49050 3903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1301 1325 g0 g1 g0loss 51814889346369712752 409898511460423152 55635157359472014288 455174860835718288 g0ok g1ok g0lossok fp e10 e11 e2 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1301 1325 49050 3903 469050) 20 169975089946894570 := ⟨r3,118,392,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1325 220210078933482252 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1301 1325 49050 3903 469050) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1325 220210078933482252 16333636255345113 [⟨20,100000000,169975089946894570⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1301 1325 49050 3903 469050) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 469050) 20 169975089946894570 := ⟨r3,118,392,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1325 220210078933482252 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 469050) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1325 220210078933482252 32681934656043676 [⟨20,100000000,169975089946894570⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 469050) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1301 1325 49050 3903 469050) 20 169975089946894570 := ⟨r3,118,392,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1325 220210078933482252 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1301 1325 49050 3903 469050) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1325 220210078933482252 49030233056742238 [⟨20,100000000,169975089946894570⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1301 1325 49050 3903 469050) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1301 1325 49050 3903 469050 220210078933482252 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed6 : Seed := ⟨g0,5050,2555648,2591776⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1301 1325 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 815 420000 51565281941185247448 := approveClipFast 4000 1312 815 420000 0 1070 3089 51565281941185247448 (by decide +kernel)
theorem e14 : Band.Earn 4000 1312 815 5050 432080103388554648 := approveClipFast 4000 1312 815 5050 0 1070 3089 432080103388554648 (by decide +kernel)
theorem e15 : Band.Earn 4000 1276 638 5050 481758015116646288 := approveClipFast 4000 1276 638 5050 100 760 3269 481758015116646288 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,420000,5050,13,785,382,681,815,638,1276,5⟩,774,785,684,8,7,0,5232,204579,2248450,178913,2248450,199165,15847,⟨3841,6,667,78,51,84,12,140,32,3005800700016,557,175⟩,⟨48260,6,667,131,577,320,23,557,97,48,1340,357⟩,5560,1748,2109,203⟩
theorem ts6 : SoundFracSemi r6 1325 49050 3903 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1301 1325 49050 3903 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1301 1325 g0 g1 g0loss 51565281941185247448 432080103388554648 55635157359472014288 481758015116646288 g0ok g1ok g0lossok fp e13 e14 e2 e15 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1301 1325 49050 3903 413400) 20 213275226582596339 := ⟨r6,104,403,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1325 263510215569184021 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1301 1325 49050 3903 413400) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1325 263510215569184021 16333636255345113 [⟨20,100000000,213275226582596339⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1301 1325 49050 3903 413400) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 413400) 20 213275226582596339 := ⟨r6,104,403,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1325 263510215569184021 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 413400) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1325 263510215569184021 32681934656043676 [⟨20,100000000,213275226582596339⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1301 1325 49050 3903 413400) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1301 1325 49050 3903 413400) 20 213275226582596339 := ⟨r6,104,403,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1325 263510215569184021 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1301 1325 49050 3903 413400) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1325 263510215569184021 49030233056742238 [⟨20,100000000,213275226582596339⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1301 1325 49050 3903 413400) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1301 1325 49050 3903 413400 263510215569184021 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨667800,113492992593301069,152271873497082642⟩,⟨568425,96823033239972182,168941832850411529⟩,⟨469050,45554787156901459,220210078933482252⟩,⟨413400,2254650521199690,263510215569184021⟩]
theorem gate : doorsSemantic d0 1301 1325 49050 3903 stops := ⟨f0,f1,f3,f6,trivial⟩
def ticket : Ticket := ⟨454068988285900652545,346131718026918913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1301 1325 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1325 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[16809],[46213,45433],[59489,59022,48080],[62738,62318,52835,32983]],[(0,413400),(413400,47749),(461149,7901),(469050,39848),(508898,7901),(516799,39848),(556647,7901),(564548,39848),(604396,11778),(616174,35971),(652145,15655),(667800,32094),(699894,15655),(715549,47749),(763298,47749),(811047,79843),(890890,238745),(1129635,2130909207)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1301 1325 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1301 1325 49050 3903 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1301to1325

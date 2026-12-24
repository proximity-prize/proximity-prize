import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1551to1575
theorem fp : FracPrice 1551 49300 4653 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,520000,590972,590972⟩
def g1 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,7148,3301534,3343381⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 1551 1575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 811 520000 64094808990575903760 := approveClipFast 4000 1312 811 520000 0 940 3093 64094808990575903760 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 811 7148 693471025572224112 := approveClipFast 4000 1312 811 7148 0 940 3093 693471025572224112 (by decide +kernel)
theorem e2 : Band.Earn 4000 1240 620 520000 66314760857186035536 := approveClipFast 4000 1240 620 520000 100 760 3289 66314760857186035536 (by decide +kernel)
theorem e3 : Band.Earn 4000 1240 620 7148 732440490373827216 := approveClipFast 4000 1240 620 7148 100 760 3289 732440490373827216 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,520000,7148,11,801,396,644,811,620,1240,6⟩,792,801,648,14,13,0,7275,160588,4385079,413869,4385079,428578,40449,⟨1970,6,667,48,43,70,10,107,28,14,392,122⟩,⟨20863,6,667,84,420,246,18,341,80,40,842,246⟩,4000,1312,1649,166⟩
theorem ts0 : SoundFracSemi r0 1575 49300 4653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1551 1575 49300 4653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1551 1575 g0 g1 g0loss 64094808990575903760 693471025572224112 66314760857186035536 732440490373827216 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1551 1575 49300 4653 741825) 28 124096566931180431 := ⟨r0,157,405,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 1575 143534311218900861 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1551 1575 49300 4653 741825) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 1575 143534311218900861 6225658117645976 [⟨28,100000000,124096566931180431⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 1551 1575 49300 4653 741825) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 741825) 28 124096566931180431 := ⟨r0,157,405,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 143534311218900861 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 741825) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 143534311218900861 12456904795170156 [⟨28,100000000,124096566931180431⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 741825) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1551 1575 49300 4653 741825) 28 124096566931180431 := ⟨r0,157,405,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1575 143534311218900861 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1551 1575 49300 4653 741825) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1575 143534311218900861 18688151472694336 [⟨28,100000000,124096566931180431⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 1551 1575 49300 4653 741825) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 1551 1575 49300 4653 741825 143534311218900861 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed2 : Seed := ⟨g0,5365,3005908,3043180⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 1551 1575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 769 520000 66168098678345465448 := approveClipFast 4000 1312 769 520000 0 940 3135 66168098678345465448 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 769 5365 492181256310767208 := approveClipFast 4000 1312 769 5365 0 940 3135 492181256310767208 (by decide +kernel)
theorem e8 : Band.Earn 4000 1240 620 5365 504434599368183936 := approveClipFast 4000 1240 620 5365 100 760 3289 504434599368183936 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,520000,5365,11,770,386,643,769,620,1240,6⟩,761,770,647,11,10,0,7523,166135,3182844,300401,3182844,316075,29831,⟨2713,6,667,59,48,73,11,113,31,3005600520015,422,137⟩,⟨28743,6,667,100,462,247,20,388,85,43,985,283⟩,4000,1312,1677,169⟩
theorem ts2 : SoundFracSemi r2 1575 49300 4653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1551 1575 49300 4653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1551 1575 g0 g1 g0loss 66168098678345465448 492181256310767208 66314760857186035536 504434599368183936 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1551 1575 49300 4653 600075) 24 127630340948674459 := ⟨r2,127,384,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 1575 157729490217180685 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1551 1575 49300 4653 600075) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 1575 157729490217180685 9717604853201133 [⟨24,100000000,127630340948674459⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 1551 1575 49300 4653 600075) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 600075) 24 127630340948674459 := ⟨r2,127,384,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 157729490217180685 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 600075) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 157729490217180685 19443932867161916 [⟨24,100000000,127630340948674459⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 600075) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1551 1575 49300 4653 600075) 24 127630340948674459 := ⟨r2,127,384,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1575 157729490217180685 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1551 1575 49300 4653 600075) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1575 157729490217180685 29170260881122698 [⟨24,100000000,127630340948674459⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 1551 1575 49300 4653 600075) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 1551 1575 49300 4653 600075 157729490217180685 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def g2 : Grid := ⟨4000,1276,2933,⟨1373183523,6341037574554,2280210678702,68679467117232480⟩,13909470669600⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed3 : Seed := ⟨g0,4684,2833612,2868218⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 1551 1575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e9 : Band.Earn 4000 1312 765 520000 66356514963272787264 := approveClipFast 4000 1312 765 520000 0 940 3139 66356514963272787264 (by decide +kernel)
theorem e10 : Band.Earn 4000 1312 765 4684 406776009454752960 := approveClipFast 4000 1312 765 4684 0 940 3139 406776009454752960 (by decide +kernel)
theorem e11 : Band.Earn 4000 1276 638 520000 68926734499936014288 := approveClipFast 4000 1276 638 520000 100 760 3269 68926734499936014288 (by decide +kernel)
theorem e12 : Band.Earn 4000 1276 638 4684 433110842782548048 := approveClipFast 4000 1276 638 4684 100 760 3269 433110842782548048 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1312,520000,4684,11,751,369,642,765,638,1276,6⟩,743,751,646,9,9,0,7971,176164,2653401,250431,2510878,236980,22366,⟨3255,6,667,71,48,83,11,134,29,3005400640015,515,159⟩,⟨34478,6,667,110,499,271,21,433,90,45,1090,308⟩,4773,1474,1716,183⟩
theorem ts3 : SoundFracSemi r3 1575 49300 4653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1551 1575 49300 4653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1551 1575 g0 g2 g0loss 66356514963272787264 406776009454752960 68926734499936014288 433110842782548048 g0ok g2ok g0lossok fp e9 e10 e11 e12 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1551 1575 49300 4653 515025) 21 156451750261177761 := ⟨r3,109,382,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1770,726⟩) 1575 200381159442262555 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1551 1575 49300 4653 515025) := schedule (strip auxSeed3 empty ⟨1770,726⟩) 1575 200381159442262555 14259727256880889 [⟨21,100000000,156451750261177761⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1770,726⟩) 1551 1575 49300 4653 515025) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 515025) 21 156451750261177761 := ⟨r3,109,382,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 200381159442262555 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 515025) := schedule (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 200381159442262555 28532254982100388 [⟨21,100000000,156451750261177761⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 515025) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1551 1575 49300 4653 515025) 21 156451750261177761 := ⟨r3,109,382,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1575 200381159442262555 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1551 1575 49300 4653 515025) := schedule (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1575 200381159442262555 42804782707319887 [⟨21,100000000,156451750261177761⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2885,1050⟩ (finish auxSeed3)) 1551 1575 49300 4653 515025) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 1551 1575 49300 4653 515025 200381159442262555 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched3_2))⟩
def auxSeed5 : Seed := ⟨g0,4210,2680795,2713037⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 1551 1575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 737 520000 67631733959988083400 := approveClipFast 4000 1312 737 520000 0 940 3167 67631733959988083400 (by decide +kernel)
theorem e17 : Band.Earn 4000 1312 737 4210 355158301706967240 := approveClipFast 4000 1312 737 4210 0 940 3167 355158301706967240 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4210 356735887022969136 := approveClipFast 4000 1240 620 4210 100 760 3289 356735887022969136 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,520000,4210,11,735,367,641,737,620,1240,6⟩,727,735,645,8,7,0,7988,176532,2128550,200895,2042053,192731,18190,⟨4057,6,667,78,54,88,12,144,34,3006100700016,561,177⟩,⟨42979,6,667,126,511,309,22,505,95,47,1258,345⟩,5389,1702,1817,194⟩
theorem ts5 : SoundFracSemi r5 1575 49300 4653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1551 1575 49300 4653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1551 1575 g0 g1 g0loss 67631733959988083400 355158301706967240 66314760857186035536 356735887022969136 g0ok g1ok g0lossok fp e16 e17 e2 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1551 1575 49300 4653 444150) 19 191540920087606194 := ⟨r5,94,368,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 1575 249815863389235100 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1551 1575 49300 4653 444150) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 1575 249815863389235100 18979696978908462 [⟨19,100000000,191540920087606194⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 1551 1575 49300 4653 444150) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 444150) 19 191540920087606194 := ⟨r5,94,368,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 249815863389235100 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 444150) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 249815863389235100 37976431381175616 [⟨19,100000000,191540920087606194⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 444150) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1551 1575 49300 4653 444150) 19 191540920087606194 := ⟨r5,94,368,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1575 249815863389235100 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1551 1575 49300 4653 444150) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1575 249815863389235100 56973165783442769 [⟨19,100000000,191540920087606194⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 1551 1575 49300 4653 444150) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 1551 1575 49300 4653 444150 249815863389235100 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4077,2631534,2663013⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 1551 1575 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 725 520000 68154971082178135032 := approveClipFast 4000 1312 725 520000 0 940 3179 68154971082178135032 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 725 4077 341411158455833880 := approveClipFast 4000 1312 725 4077 0 940 3179 341411158455833880 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4077 339728156510489856 := approveClipFast 4000 1240 620 4077 100 760 3289 339728156510489856 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,520000,4077,11,729,367,640,725,620,1240,6⟩,721,729,644,8,7,0,7947,175616,1955353,184548,1886577,178057,16805,⟨4416,6,667,79,59,96,12,148,35,4006600710017,571,181⟩,⟨46786,6,667,130,553,311,23,527,99,48,1304,357⟩,5543,1758,1865,199⟩
theorem ts6 : SoundFracSemi r6 1575 49300 4653 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 1551 1575 49300 4653 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 1551 1575 g0 g1 g0loss 68154971082178135032 341411158455833880 66314760857186035536 339728156510489856 g0ok g1ok g0lossok fp e19 e20 e2 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1551 1575 49300 4653 420525) 19 205596695119259308 := ⟨r6,89,362,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 1575 263871638420888214 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1551 1575 49300 4653 420525) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 1575 263871638420888214 18979696978908462 [⟨19,100000000,205596695119259308⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 1551 1575 49300 4653 420525) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 420525) 19 205596695119259308 := ⟨r6,89,362,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 263871638420888214 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 420525) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1575 263871638420888214 37976431381175616 [⟨19,100000000,205596695119259308⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 1551 1575 49300 4653 420525) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1551 1575 49300 4653 420525) 19 205596695119259308 := ⟨r6,89,362,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1575 263871638420888214 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1551 1575 49300 4653 420525) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1575 263871638420888214 56973165783442769 [⟨19,100000000,205596695119259308⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 1551 1575 49300 4653 420525) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 1551 1575 49300 4653 420525 263871638420888214 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨741825,122230554871482850,143534311218900861⟩,⟨600075,108035375873203026,157729490217180685⟩,⟨515025,65383706648121156,200381159442262555⟩,⟨444150,15949002701148611,249815863389235100⟩,⟨420525,1893227669495497,263871638420888214⟩]
theorem gate : doorsSemantic d0 1551 1575 49300 4653 stops := ⟨f0,f2,f3,f5,f6,trivial⟩
def ticket : Ticket := ⟨455785326214754156545,347439902423910913,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 1551 1575 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1575 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[15824],[32456,31107],[52095,51585,47436],[61634,61270,58425,45147],[64234,63899,61297,49710,31210]],[(0,420525),(420525,47749),(468274,47749),(516023,47749),(563772,47749),(611521,47749),(659270,47749),(707019,47749),(754768,47749),(802517,95498),(898015,238745),(1136760,2130933732)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1551 1575 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1551 1575 49300 4653 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1551to1575

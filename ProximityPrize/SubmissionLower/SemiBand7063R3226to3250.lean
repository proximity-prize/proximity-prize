import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3226to3250
theorem fp : FracPrice 3226 50975 9678 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1318,2940,⟨1455775200,6750832169400,2494548786840,72447234824449056⟩,14742146325672⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71580693871866792
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1100000,593136,593136⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5716,5766964,5805410⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3226 3250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1318 707 1100000 147468373655375441880 := approveClipFast 4000 1318 707 1100000 75 940 3197 147468373655375441880 (by decide +kernel)
theorem e1 : Band.Earn 4000 1318 707 5716 570545484387903288 := approveClipFast 4000 1318 707 5716 75 940 3197 570545484387903288 (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 1100000 134908498918235194272 := approveClipFast 4000 1204 602 1100000 100 760 3310 134908498918235194272 (by decide +kernel)
theorem e3 : Band.Earn 4000 1204 602 5716 528089766114150432 := approveClipFast 4000 1204 602 5716 100 760 3310 528089766114150432 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1318,1100000,5716,6,714,361,630,707,602,1204,6⟩,706,708,632,14,14,1,18519,170352,3517428,667811,6309056,1197823,227416,⟨2475,6,667,49,54,64,11,111,29,3006200440015,372,119⟩,⟨13037,6,667,69,282,188,15,272,61,30,683,197⟩,6197,1984,1162,91⟩
theorem ts0 : SoundFracSemi r0 3250 50975 9678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3226 3250 50975 9678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3226 3250 g0 g1 g0loss 147468373655375441880 570545484387903288 134908498918235194272 528089766114150432 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1772,728⟩) 3226 3250 50975 9678 819000) 46 96444381968679451 := ⟨r0,84,353,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1772,728⟩) 3250 102828970294617072 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1772,728⟩) 3226 3250 50975 9678 819000) := schedule (strip auxSeed0 empty ⟨1772,728⟩) 3250 102828970294617072 1512020692133657 [⟨46,100000000,96444381968679451⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1772,728⟩) 3226 3250 50975 9678 819000) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 819000) 46 96444381968679451 := ⟨r0,84,353,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 102828970294617072 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 819000) := schedule (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 102828970294617072 3025399892902835 [⟨46,100000000,96444381968679451⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 819000) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3226 3250 50975 9678 819000) 46 96444381968679451 := ⟨r0,84,353,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3250 102828970294617072 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3226 3250 50975 9678 819000) := schedule (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3250 102828970294617072 4538779093672013 [⟨46,100000000,96444381968679451⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2886,1054⟩ (finish auxSeed0)) 3226 3250 50975 9678 819000) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3226 3250 50975 9678 819000 102828970294617072 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched0_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched0_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched0_2))⟩
def g2 : Grid := ⟨4000,1168,2915,⟨1169382825,5340931268400,1781690522040,59306999588343936⟩,11864485999140⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,5134,5504905,5541401⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3226 3250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 4000 1318 709 1100000 147256860131241191424 := approveClipFast 4000 1318 709 1100000 75 940 3195 147256860131241191424 (by decide +kernel)
theorem e5 : Band.Earn 4000 1318 709 5134 491534892068914368 := approveClipFast 4000 1318 709 5134 75 940 3195 491534892068914368 (by decide +kernel)
theorem e6 : Band.Earn 4000 1168 584 1100000 129300937847336668680 := approveClipFast 4000 1168 584 1100000 100 760 3331 129300937847336668680 (by decide +kernel)
theorem e7 : Band.Earn 4000 1168 584 5134 438132997567048824 := approveClipFast 4000 1168 584 5134 100 760 3331 438132997567048824 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1318,1100000,5134,6,700,346,628,709,584,1168,6⟩,692,694,630,12,11,1,19346,177989,2912214,552906,5321386,1010306,191814,⟨2990,6,667,56,57,67,12,115,32,4006600500016,412,135⟩,⟨15746,6,667,79,279,202,16,292,69,35,763,225⟩,7126,2336,1211,94⟩
theorem ts1 : SoundFracSemi r1 3250 50975 9678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3226 3250 50975 9678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3226 3250 g0 g2 g0loss 147256860131241191424 491534892068914368 129300937847336668680 438132997567048824 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1772,728⟩) 3226 3250 50975 9678 702000) 40 115951133449667076 := ⟨r1,72,354,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1772,728⟩) 3250 123266639778848676 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1772,728⟩) 3226 3250 50975 9678 702000) := schedule (strip auxSeed1 empty ⟨1772,728⟩) 3250 123266639778848676 2277716868870050 [⟨40,100000000,115951133449667076⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1772,728⟩) 3226 3250 50975 9678 702000) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 702000) 40 115951133449667076 := ⟨r1,72,354,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 123266639778848676 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 702000) := schedule (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 123266639778848676 4557480203143470 [⟨40,100000000,115951133449667076⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 702000) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3226 3250 50975 9678 702000) 40 115951133449667076 := ⟨r1,72,354,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3250 123266639778848676 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3226 3250 50975 9678 702000) := schedule (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3250 123266639778848676 6837243537416889 [⟨40,100000000,115951133449667076⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2886,1054⟩ (finish auxSeed1)) 3226 3250 50975 9678 702000) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3226 3250 50975 9678 702000 123266639778848676 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched1_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched1_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4905,5384747,5420349⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3226 3250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 4000 1318 701 1100000 148097753620896697128 := approveClipFast 4000 1318 701 1100000 75 940 3203 148097753620896697128 (by decide +kernel)
theorem e9 : Band.Earn 4000 1318 701 4905 464172938128023048 := approveClipFast 4000 1318 701 4905 75 940 3203 464172938128023048 (by decide +kernel)
theorem e10 : Band.Earn 4000 1168 584 4905 411180309009182160 := approveClipFast 4000 1168 584 4905 100 760 3331 411180309009182160 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1318,1100000,4905,6,694,344,628,701,584,1168,6⟩,690,694,630,12,11,0,19482,179247,2813150,534098,2813150,549092,104249,⟨3095,6,667,56,59,91,10,132,28,4006500520014,441,135⟩,⟨16300,6,667,80,287,189,17,283,70,35,760,228⟩,4204,1318,1204,126⟩
theorem ts2 : SoundFracSemi r2 3250 50975 9678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3226 3250 50975 9678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3226 3250 g0 g2 g0loss 148097753620896697128 464172938128023048 129300937847336668680 411180309009182160 g0ok g2ok g0lossok fp e8 e9 e6 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1772,728⟩) 3226 3250 50975 9678 643500) 39 134721663730669485 := ⟨r2,66,350,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1772,728⟩) 3250 142578300021978858 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1772,728⟩) 3226 3250 50975 9678 643500) := schedule (strip auxSeed2 empty ⟨1772,728⟩) 3250 142578300021978858 2452851942490511 [⟨39,100000000,134721663730669485⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1772,728⟩) 3226 3250 50975 9678 643500) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 643500) 39 134721663730669485 := ⟨r2,66,350,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 142578300021978858 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 643500) := schedule (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 142578300021978858 4907907704388298 [⟨39,100000000,134721663730669485⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 643500) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3226 3250 50975 9678 643500) 39 134721663730669485 := ⟨r2,66,350,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3250 142578300021978858 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3226 3250 50975 9678 643500) := schedule (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3250 142578300021978858 7362963466286085 [⟨39,100000000,134721663730669485⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2886,1054⟩ (finish auxSeed2)) 3226 3250 50975 9678 643500) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3226 3250 50975 9678 643500 142578300021978858 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched2_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched2_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4722,5280349,5315175⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3226 3250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 4000 1318 689 1100000 149268583917374504616 := approveClipFast 4000 1318 689 1100000 100 940 3215 149268583917374504616 (by decide +kernel)
theorem e12 : Band.Earn 4000 1318 689 4722 444008470391989416 := approveClipFast 4000 1318 689 4722 100 940 3215 444008470391989416 (by decide +kernel)
theorem e13 : Band.Earn 4000 1204 602 4722 406024446053536992 := approveClipFast 4000 1204 602 4722 100 760 3310 406024446053536992 (by decide +kernel)
def r3 : Suite := ⟨⟨4000,1318,1100000,4722,6,689,345,629,689,602,1204,6⟩,685,689,631,11,10,0,19513,179532,2479048,470666,2479048,487133,92486,⟨3512,6,667,61,62,93,11,137,32,4007000550016,467,145⟩,⟨18497,6,667,86,299,236,16,319,71,35,832,241⟩,4507,1400,1259,131⟩
theorem ts3 : SoundFracSemi r3 3250 50975 9678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3226 3250 50975 9678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3226 3250 g0 g1 g0loss 149268583917374504616 444008470391989416 134908498918235194272 406024446053536992 g0ok g1ok g0lossok fp e11 e12 e2 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1772,728⟩) 3226 3250 50975 9678 585000) 38 154148660921922770 := ⟨r3,60,344,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1772,728⟩) 3250 162602780852930723 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1772,728⟩) 3226 3250 50975 9678 585000) := schedule (strip auxSeed3 empty ⟨1772,728⟩) 3250 162602780852930723 2646412183607153 [⟨38,100000000,154148660921922770⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1772,728⟩) 3226 3250 50975 9678 585000) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 585000) 38 154148660921922770 := ⟨r3,60,344,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 162602780852930723 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 585000) := schedule (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 162602780852930723 5295202095127212 [⟨38,100000000,154148660921922770⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 585000) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3226 3250 50975 9678 585000) 38 154148660921922770 := ⟨r3,60,344,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3250 162602780852930723 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3226 3250 50975 9678 585000) := schedule (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3250 162602780852930723 7943992006647270 [⟨38,100000000,154148660921922770⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2886,1054⟩ (finish auxSeed3)) 3226 3250 50975 9678 585000) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3226 3250 50975 9678 585000 162602780852930723 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched3_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched3_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4525,5158529,5192449⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3226 3250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 4000 1318 681 1100000 150125411864778307776 := approveClipFast 4000 1318 681 1100000 100 940 3223 150125411864778307776 (by decide +kernel)
theorem e15 : Band.Earn 4000 1318 681 4525 420340353695035776 := approveClipFast 4000 1318 681 4525 100 940 3223 420340353695035776 (by decide +kernel)
theorem e16 : Band.Earn 4000 1204 602 4525 381832425880558272 := approveClipFast 4000 1204 602 4525 100 760 3310 381832425880558272 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1318,1100000,4525,6,682,342,628,681,602,1204,7⟩,678,682,630,9,9,0,19619,180504,2165360,411110,2165360,428974,81444,⟨4021,6,667,72,59,102,11,152,31,4006500660015,545,165⟩,⟨21176,6,667,93,313,220,18,331,73,37,886,257⟩,5428,1644,1318,137⟩
theorem ts4 : SoundFracSemi r4 3250 50975 9678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3226 3250 50975 9678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3226 3250 g0 g1 g0loss 150125411864778307776 420340353695035776 134908498918235194272 381832425880558272 g0ok g1ok g0lossok fp e14 e15 e2 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1772,728⟩) 3226 3250 50975 9678 526500) 36 192532269840052174 := ⟨r4,54,340,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1772,728⟩) 3250 202381964027660534 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1772,728⟩) 3226 3250 50975 9678 526500) := schedule (strip auxSeed4 empty ⟨1772,728⟩) 3250 202381964027660534 3099175257524583 [⟨36,100000000,192532269840052174⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1772,728⟩) 3226 3250 50975 9678 526500) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 526500) 36 192532269840052174 := ⟨r4,54,340,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 202381964027660534 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 526500) := schedule (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 202381964027660534 6201135038020474 [⟨36,100000000,192532269840052174⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 526500) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3226 3250 50975 9678 526500) 36 192532269840052174 := ⟨r4,54,340,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3250 202381964027660534 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3226 3250 50975 9678 526500) := schedule (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3250 202381964027660534 9303094818516365 [⟨36,100000000,192532269840052174⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2886,1054⟩ (finish auxSeed4)) 3226 3250 50975 9678 526500) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3226 3250 50975 9678 526500 202381964027660534 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched4_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched4_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4344,5036866,5069881⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3226 3250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 4000 1318 677 1100000 150548606853374000016 := approveClipFast 4000 1318 677 1100000 100 940 3227 150548606853374000016 (by decide +kernel)
theorem e18 : Band.Earn 4000 1318 677 4344 397069396680874896 := approveClipFast 4000 1318 677 4344 100 940 3227 397069396680874896 (by decide +kernel)
theorem e19 : Band.Earn 4000 1204 602 4344 359605239833303712 := approveClipFast 4000 1204 602 4344 100 760 3310 359605239833303712 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1318,1100000,4344,6,676,338,628,677,602,1204,7⟩,672,676,630,8,7,0,19891,183020,1877762,356507,1877762,375791,71347,⟨4637,6,667,79,62,100,12,162,33,4006900720016,591,181⟩,⟨24420,6,667,108,288,231,19,353,79,39,998,293⟩,6014,1842,1387,144⟩
theorem ts5 : SoundFracSemi r5 3250 50975 9678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3226 3250 50975 9678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3226 3250 g0 g1 g0loss 150548606853374000016 397069396680874896 134908498918235194272 359605239833303712 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1772,728⟩) 3226 3250 50975 9678 468000) 34 232067992001375386 := ⟨r5,48,338,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1772,728⟩) 3250 243647448545885992 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1772,728⟩) 3226 3250 50975 9678 468000) := schedule (strip auxSeed5 empty ⟨1772,728⟩) 3250 243647448545885992 3661399984125777 [⟨34,100000000,232067992001375386⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1772,728⟩) 3226 3250 50975 9678 468000) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 468000) 34 232067992001375386 := ⟨r5,48,338,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 243647448545885992 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 468000) := schedule (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 243647448545885992 7326089634538800 [⟨34,100000000,232067992001375386⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 468000) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3226 3250 50975 9678 468000) 34 232067992001375386 := ⟨r5,48,338,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3250 243647448545885992 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3226 3250 50975 9678 468000) := schedule (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3250 243647448545885992 10990779284951823 [⟨34,100000000,232067992001375386⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2886,1054⟩ (finish auxSeed5)) 3226 3250 50975 9678 468000) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3226 3250 50975 9678 468000 243647448545885992 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched5_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched5_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4259,4976164,5008727⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3226 3250 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 4000 1318 675 1100000 150758901541926461808 := approveClipFast 4000 1318 675 1100000 100 940 3229 150758901541926461808 (by decide +kernel)
theorem e21 : Band.Earn 4000 1318 675 4259 386132716870072128 := approveClipFast 4000 1318 675 4259 100 940 3229 386132716870072128 (by decide +kernel)
theorem e22 : Band.Earn 4000 1204 602 4259 349167058540394112 := approveClipFast 4000 1204 602 4259 100 760 3310 349167058540394112 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1318,1100000,4259,6,673,336,628,675,602,1204,7⟩,669,673,630,8,7,0,20027,184278,1736904,329764,1736904,349736,66400,⟨5013,6,667,80,66,108,12,167,35,4007400730017,602,185⟩,⟨26400,6,667,110,311,249,19,367,82,40,1024,300⟩,6159,1894,1428,148⟩
theorem ts6 : SoundFracSemi r6 3250 50975 9678 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3226 3250 50975 9678 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3226 3250 g0 g1 g0loss 150758901541926461808 386132716870072128 134908498918235194272 349167058540394112 g0ok g1ok g0lossok fp e20 e21 e2 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1772,728⟩) 3226 3250 50975 9678 438750) 33 251074266239474448 := ⟨r6,45,337,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1772,728⟩) 3250 263675832036694292 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1772,728⟩) 3226 3250 50975 9678 438750) := schedule (strip auxSeed6 empty ⟨1772,728⟩) 3250 263675832036694292 3994059747592934 [⟨33,100000000,251074266239474448⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1772,728⟩) 3226 3250 50975 9678 438750) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 438750) 33 251074266239474448 := ⟨r6,45,337,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 263675832036694292 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 438750) := schedule (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3250 263675832036694292 7991708047039768 [⟨33,100000000,251074266239474448⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1772,728⟩ ⟨2886,1054⟩) 3226 3250 50975 9678 438750) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3226 3250 50975 9678 438750) 33 251074266239474448 := ⟨r6,45,337,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3250 263675832036694292 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3226 3250 50975 9678 438750) := schedule (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3250 263675832036694292 11989356346486602 [⟨33,100000000,251074266239474448⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2886,1054⟩ (finish auxSeed6)) 3226 3250 50975 9678 438750) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3226 3250 50975 9678 438750 263675832036694292 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1772,728⟩ sched6_0 (WindowCoverSemantic.more ⟨1772,728⟩ ⟨2886,1054⟩ sched6_1 (WindowCoverSemantic.last ⟨2886,1054⟩ sched6_2))⟩
def stops : List Stop := [⟨819000,162897231997042639,102828970294617072⟩,⟨702000,142459562512811035,123266639778848676⟩,⟨643500,123147902269680853,142578300021978858⟩,⟨585000,103123421438728988,162602780852930723⟩,⟨526500,63344238263999177,202381964027660534⟩,⟨468000,22078753745773719,243647448545885992⟩,⟨438750,2050370254965419,263675832036694292⟩]
theorem gate : doorsSemantic d0 3226 3250 50975 9678 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨471229661788179891637,357576262372415503,1001112,[]⟩
theorem fit : fitAllPlus d0 g0loss 3226 3250 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3250 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[16076],[35799,34647],[50974,50415,44155],[60009,59607,55359,43615],[63681,63325,59607,50001,34644],[66863,66539,63199,54914,43452,34225],[69930,69634,66604,59306,49993,43604,34883]],[(0,438750),(438750,29250),(468000,18499),(486499,29250),(515749,18499),(534248,47749),(581997,3003),(585000,44746),(629746,13754),(643500,36998),(680498,26247),(706745,21502),(728247,47749),(775996,44746),(820742,47749),(868491,47749),(916240,190996),(1107236,2130948181)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3226 3250 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3226 3250 50975 9678 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3226to3250

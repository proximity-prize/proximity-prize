import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan915to940
theorem fp : FracPrice 915 48664 2745 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,201300,589051,589051⟩
def g1 : Grid := ⟨4400,1448,3234,⟨1932723125,9857226440000,3638707055900,116394343547876160⟩,21533466448140⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 115006358508660720
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4700,2033849,2071231⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 915 940 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4400 1448 948 201300 34597735271787945024 := approveClipFast 4400 1448 948 201300 26 1620 3346 34597735271787945024 (by decide +kernel)
theorem e1 : Band.Earn 4400 1448 948 4700 503476194062361024 := approveClipFast 4400 1448 948 4700 26 1620 3346 503476194062361024 (by decide +kernel)
theorem e2 : Band.Earn 4400 1448 724 201300 40491397920637408752 := approveClipFast 4400 1448 724 201300 116 948 3570 40491397920637408752 (by decide +kernel)
theorem e3 : Band.Earn 4400 1448 724 4700 633639578048032752 := approveClipFast 4400 1448 724 4700 116 948 3570 633639578048032752 (by decide +kernel)
def r0 : Suite := ⟨⟨4400,1448,201300,4700,18,906,435,716,948,724,1448,5⟩,893,906,720,10,9,0,3264,202173,4085412,230446,3613219,203811,11496,⟨2830,6,734,70,42,63,12,127,27,3004600640063,508,155⟩,⟨50169,6,734,130,671,312,32,855,108,54,1632,366⟩,4400,1448,1974,176⟩
theorem ts0 : SoundFracSemi r0 940 48664 2745 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 915 940 48664 2745 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 915 940 g1 g1 g1loss 34597735271787945024 503476194062361024 40491397920637408752 633639578048032752 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨400,132⟩) 915 940 48664 2745 564000) 15 131203412300768686 := ⟨r0,190,471,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨400,132⟩) 940 175661568286309275 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨400,132⟩) 915 940 48664 2745 564000) := schedule (strip auxSeed0 empty ⟨400,132⟩) 940 175661568286309275 1445890425242414 [⟨15,100000000,131203412300768686⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨400,132⟩) 915 940 48664 2745 564000) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 876 201300 23351111416928710728 := approveClipFast 4000 1316 876 201300 18 1516 3028 23351111416928710728 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 876 4700 356580198070448328 := approveClipFast 4000 1316 876 4700 18 1516 3028 356580198070448328 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 201300 27675146135208516768 := approveClipFast 4000 1316 658 201300 105 862 3246 27675146135208516768 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4700 452601575460535968 := approveClipFast 4000 1316 658 4700 105 862 3246 452601575460535968 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,201300,4700,18,836,486,661,876,658,1316,5⟩,823,836,667,9,8,0,2690,116500,2535810,143037,2282059,128724,7260,⟨3424,6,667,71,50,67,13,137,29,3005700640067,518,161⟩,⟨60697,6,667,142,789,312,32,855,108,54,1704,390⟩,4565,1420,2278,201⟩
theorem ts1 : SoundFracSemi r1 940 48664 2745 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 915 940 48664 2745 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 915 940 g0 g0 g0loss 23351111416928710728 356580198070448328 27675146135208516768 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨400,132⟩ (finish auxSeed0)) 915 940 48664 2745 564000) 22 168568227822865180 := ⟨r1,175,350,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,201300,4700,18,836,400,652,876,658,1316,5⟩,823,836,656,10,9,0,2671,165192,3359632,189507,2988895,168595,9509,⟨2585,6,667,64,42,67,11,119,26,3004700580065,464,143⟩,⟨45813,6,667,124,649,312,32,855,108,54,1596,354⟩,4000,1316,1979,176⟩
theorem ts2 : SoundFracSemi r2 940 48664 2745 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 915 940 48664 2745 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 915 940 g0 g0 g0loss 23351111416928710728 356580198070448328 27675146135208516768 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨400,132⟩ (finish auxSeed0)) 915 940 48664 2745 564000) 17 119423580990559138 := ⟨r2,184,436,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨400,132⟩ (finish auxSeed0)) 940 175661568286309275 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨400,132⟩ (finish auxSeed0)) 915 940 48664 2745 564000) := schedule (strip auxSeed0 ⟨400,132⟩ (finish auxSeed0)) 940 175661568286309275 49680696403593940 [⟨22,22018607,168568227822865180⟩,⟨17,100000000,119423580990559138⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨400,132⟩ (finish auxSeed0)) 915 940 48664 2745 564000) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 915 940 48664 2745 564000 175661568286309275 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨400,132⟩ sched0_0 (WindowCoverSemantic.last ⟨400,132⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4700,2033849,2071231⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 915 940 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4400,1448,201300,4700,18,906,435,753,948,724,1448,5⟩,893,906,756,8,7,0,3088,240501,3231870,182300,2909953,164142,9258,⟨3578,6,734,85,43,70,13,142,30,3004800770070,601,185⟩,⟨63419,6,734,149,684,312,32,855,108,54,1746,404⟩,5484,1690,2220,197⟩
theorem ts3 : SoundFracSemi r3 940 48664 2745 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 915 940 48664 2745 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 915 940 g1 g1 g1loss 34597735271787945024 503476194062361024 40491397920637408752 633639578048032752 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨400,132⟩) 915 940 48664 2745 431460) 15 186264729407338278 := ⟨r3,153,471,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨400,132⟩) 940 218238400300068868 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨400,132⟩) 915 940 48664 2745 431460) := schedule (strip auxSeed1 empty ⟨400,132⟩) 940 218238400300068868 1445890425242414 [⟨15,100000000,186264729407338278⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨400,132⟩) 915 940 48664 2745 431460) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,201300,4700,18,836,486,683,876,658,1316,5⟩,823,836,688,8,7,0,2653,135418,2191648,123624,1995331,112551,6348,⟨3962,6,667,78,53,77,13,148,31,3005900710075,571,175⟩,⟨70228,6,667,153,836,312,32,855,108,54,1770,412⟩,5199,1594,2451,215⟩
theorem ts4 : SoundFracSemi r4 940 48664 2745 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 915 940 48664 2745 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 915 940 g0 g0 g0loss 23351111416928710728 356580198070448328 27675146135208516768 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨400,132⟩ (finish auxSeed1)) 915 940 48664 2745 431460) 22 211008080041827618 := ⟨r4,153,350,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,201300,4700,18,836,400,683,876,658,1316,5⟩,823,836,686,8,7,0,2496,194236,2750923,155171,2485598,140205,7908,⟨3156,6,667,77,42,70,12,132,28,3004800690070,546,169⟩,⟨55950,6,667,139,662,312,32,855,108,54,1686,384⟩,4887,1514,2187,193⟩
theorem ts5 : SoundFracSemi r5 940 48664 2745 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 915 940 48664 2745 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 915 940 g0 g0 g0loss 23351111416928710728 356580198070448328 27675146135208516768 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨400,132⟩ (finish auxSeed1)) 915 940 48664 2745 431460) 17 162000413004318731 := ⟨r5,153,436,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨400,132⟩ (finish auxSeed1)) 940 218238400300068868 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨400,132⟩ (finish auxSeed1)) 915 940 48664 2745 431460) := schedule (strip auxSeed1 ⟨400,132⟩ (finish auxSeed1)) 940 218238400300068868 49680696403593940 [⟨22,22018607,211008080041827618⟩,⟨17,100000000,162000413004318731⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨400,132⟩ (finish auxSeed1)) 915 940 48664 2745 431460) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 915 940 48664 2745 431460 218238400300068868 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨400,132⟩ sched1_0 (WindowCoverSemantic.last ⟨400,132⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4700,2033849,2071231⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 915 940 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4400,1448,201300,4700,18,906,435,766,948,724,1448,5⟩,893,906,769,7,6,0,3268,254618,2931977,165384,2662860,150204,8472,⟨3944,6,734,95,42,76,13,147,31,3004800850075,654,205⟩,⟨69906,6,734,160,663,312,32,855,108,54,1812,426⟩,6175,1936,2331,206⟩
theorem ts6 : SoundFracSemi r6 940 48664 2745 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 915 940 48664 2745 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 915 940 g1 g1 g1loss 34597735271787945024 503476194062361024 40491397920637408752 633639578048032752 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨400,132⟩) 915 940 48664 2745 394800) 15 224949587357871392 := ⟨r6,140,471,t6,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨400,132⟩) 940 260824904967218743 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨400,132⟩) 915 940 48664 2745 394800) := schedule (strip auxSeed2 empty ⟨400,132⟩) 940 260824904967218743 1445890425242414 [⟨15,100000000,224949587357871392⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨400,132⟩) 915 940 48664 2745 394800) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,201300,4700,18,836,468,696,876,658,1316,5⟩,823,836,700,7,6,0,2583,159597,2094475,118143,1919802,108290,6108,⟨4146,6,667,87,49,80,13,150,32,3005400800076,627,191⟩,⟨73486,6,667,159,768,312,32,855,108,54,1806,424⟩,5883,1794,2507,220⟩
theorem ts7 : SoundFracSemi r7 940 48664 2745 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 915 940 48664 2745 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 915 940 g0 g0 g0loss 23351111416928710728 356580198070448328 27675146135208516768 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨400,132⟩ (finish auxSeed2)) 915 940 48664 2745 394800) 21 240715140975482704 := ⟨r7,140,368,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,201300,4700,18,836,400,696,876,658,1316,5⟩,823,836,699,7,6,0,2659,206988,2495658,140773,2274538,128300,7237,⟨3479,6,667,87,41,68,13,139,29,3004600780068,604,189⟩,⟨61673,6,667,149,640,312,32,855,108,54,1746,404⟩,5597,1752,2297,202⟩
theorem ts8 : SoundFracSemi r8 940 48664 2745 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 915 940 48664 2745 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 915 940 g0 g0 g0loss 23351111416928710728 356580198070448328 27675146135208516768 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨400,132⟩ (finish auxSeed2)) 915 940 48664 2745 394800) 17 197499673321632092 := ⟨r8,140,436,t8,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨400,132⟩ (finish auxSeed2)) 940 260824904967218743 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨400,132⟩ (finish auxSeed2)) 915 940 48664 2745 394800) := schedule (strip auxSeed2 ⟨400,132⟩ (finish auxSeed2)) 940 260824904967218743 56767940753430454 [⟨21,18350701,240715140975482704⟩,⟨17,100000000,197499673321632092⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨400,132⟩ (finish auxSeed2)) 915 940 48664 2745 394800) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
theorem f2 : windowSemantic d0 915 940 48664 2745 394800 260824904967218743 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨400,132⟩ sched2_0 (WindowCoverSemantic.last ⟨400,132⟩ sched2_1)⟩
def stops : List Stop := [⟨564000,90077535121866436,175661568286309275⟩,⟨431460,47500703108106843,218238400300068868⟩,⟨394800,4914198440956968,260824904967218743⟩]
theorem gate : doorsSemantic d0 915 940 48664 2745 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨453917347539811178689,344964430853718769,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 915 940 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 940 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[21871],[46871,45187],[58076,56995,45183]],[(0,394800),(394800,36660),(431460,11089),(442549,36660),(479209,11089),(490298,36660),(526958,11089),(538047,25953),(564000,10707),(574707,11089),(585796,25953),(611749,10707),(622456,11089),(633545,25953),(659498,10707),(670205,11089),(681294,25953),(707247,10707),(717954,11089),(729043,25953),(754996,10707),(765703,11089),(776792,25953),(802745,10707),(813452,11089),(824541,25953),(850494,10707),(861201,11089),(872290,25953),(898243,10707),(908950,11089),(920039,25953),(945992,10707),(956699,11089),(967788,25953),(993741,10707),(1004448,11089),(1015537,25953),(1041490,10707),(1052197,11089),(1063286,25953),(1089239,10707),(1099946,11089),(1111035,25953),(1136988,10707),(1147695,11089),(1158784,25953),(1184737,10707),(1195444,11089),(1206533,25953),(1232486,10707),(1243193,11089),(1254282,25953),(1280235,10707),(1290942,11089),(1302031,25953),(1327984,10707),(1338691,11089),(1349780,25953),(1375733,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 915 940 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 915 940 48664 2745 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan915to940

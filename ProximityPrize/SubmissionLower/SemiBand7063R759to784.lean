import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan759to784
theorem fp : FracPrice 759 48508 2277 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,166980,588999,588999⟩
def g1 : Grid := ⟨4780,1572,3513,⟨2474379155,13708458153598,5057602517586,175872166284372288⟩,29946100573584⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 173778463256375616
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,5060,1953728,1994070⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 759 784 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4780 1572 1090 166980 38022158861157058344 := approveClipFast 4780 1572 1090 166980 4 1942 3575 38022158861157058344 (by decide +kernel)
theorem e1 : Band.Earn 4780 1572 1090 5060 704851407375664608 := approveClipFast 4780 1572 1090 5060 4 1849 3575 704851407375664608 (by decide +kernel)
theorem e2 : Band.Earn 4780 1572 786 166980 46615029182497997784 := approveClipFast 4780 1572 786 166980 126 1030 3879 46615029182497997784 (by decide +kernel)
theorem e3 : Band.Earn 4780 1572 786 5060 944759334238864344 := approveClipFast 4780 1572 786 5060 126 1030 3879 944759334238864344 (by decide +kernel)
def r0 : Suite := ⟨⟨4780,1572,166980,5060,22,1034,496,815,1090,786,1572,5⟩,1018,1034,820,10,9,0,3512,261093,5066655,237832,4564094,214241,10056,⟨2923,6,797,76,39,65,12,126,27,3004400690065,537,167⟩,⟨62250,6,797,145,744,312,32,855,108,54,1722,396⟩,4780,1572,2190,194⟩
theorem ts0 : SoundFracSemi r0 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 759 784 g1 g1 g1loss 38022158861157058344 704851407375664608 46615029182497997784 944759334238864344 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨780,256⟩) 759 784 48508 2277 515088) 15 143157041778231466 := ⟨r0,219,538,t0,by decide +kernel⟩
def r1 : Suite := ⟨⟨4780,1572,166980,5060,22,1034,491,815,1090,786,1572,5⟩,1018,1034,819,10,9,0,2959,265173,5115183,240110,4606509,216232,10150,⟨2895,6,797,76,39,65,12,125,27,3004300690065,536,165⟩,⟨61659,6,797,144,751,312,32,855,108,54,1716,394⟩,4780,1572,2180,193⟩
theorem ts1 : SoundFracSemi r1 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 759 784 g1 g1 g1loss 38022158861157058344 704851407375664608 46615029182497997784 944759334238864344 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨780,256⟩) 759 784 48508 2277 515088) 14 141827953496839072 := ⟨r1,219,543,t1,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨780,256⟩) 784 184232773718017388 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨780,256⟩) 759 784 48508 2277 515088) := schedule (strip auxSeed0 empty ⟨780,256⟩) 784 184232773718017388 6043161213117581 [⟨15,6257659,143157041778231466⟩,⟨14,100000000,141827953496839072⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨780,256⟩) 759 784 48508 2277 515088) (by decide +kernel) ⟨leaf0_0_0,leaf0_0_1,trivial⟩
theorem e4 : Band.Earn 4000 1316 937 166980 18228537851671521720 := approveClipFast 4000 1316 937 166980 0 1699 2967 18228537851671521720 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 937 5060 367195383142359480 := approveClipFast 4000 1316 937 5060 0 1699 2967 367195383142359480 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 166980 22922970503008360608 := approveClipFast 4000 1316 658 166980 105 862 3246 22922970503008360608 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 5060 502449571602495648 := approveClipFast 4000 1316 658 5060 105 862 3246 502449571602495648 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1316,166980,5060,22,888,499,694,937,658,1316,5⟩,872,888,700,8,8,0,2171,136206,2719582,127659,2511846,117907,5534,⟨3193,6,667,78,42,71,12,133,28,3004700700070,550,171⟩,⟨68008,6,667,150,870,312,32,855,108,54,1752,406⟩,5040,1568,2503,218⟩
theorem ts2 : SoundFracSemi r2 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 759 784 g0 g0 g0loss 18228537851671521720 367195383142359480 22922970503008360608 502449571602495648 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨780,256⟩ (finish auxSeed0)) 759 784 48508 2277 515088) 22 177988536547728675 := ⟨r2,194,389,t2,by decide +kernel⟩
def r3 : Suite := ⟨⟨4000,1316,166980,5060,22,888,478,683,937,658,1316,5⟩,872,888,689,9,8,0,2243,140889,3050083,143173,2797451,131314,6163,⟨2847,6,667,70,42,64,12,127,26,3004700630064,502,155⟩,⟨60639,6,667,142,784,312,32,855,108,54,1704,390⟩,4474,1382,2363,206⟩
theorem ts3 : SoundFracSemi r3 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 759 784 g0 g0 g0loss 18228537851671521720 367195383142359480 22922970503008360608 502449571602495648 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨780,256⟩ (finish auxSeed0)) 759 784 48508 2277 515088) 21 145667637290456549 := ⟨r3,205,410,t3,by decide +kernel⟩
def r4 : Suite := ⟨⟨4000,1316,166980,5060,22,888,421,669,937,658,1316,5⟩,872,888,674,10,9,0,2254,166813,3749745,176015,3402412,159711,7496,⟨2316,6,667,64,37,60,11,113,24,3004100580060,458,141⟩,⟨49325,6,667,128,708,312,32,855,108,54,1620,362⟩,4000,1316,2131,187⟩
theorem ts4 : SoundFracSemi r4 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 759 784 g0 g0 g0loss 18228537851671521720 367195383142359480 22922970503008360608 502449571602495648 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨780,256⟩ (finish auxSeed0)) 759 784 48508 2277 515088) 18 113315377038427785 := ⟨r4,219,467,t4,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨780,256⟩ (finish auxSeed0)) 784 184232773718017388 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨780,256⟩ (finish auxSeed0)) 759 784 48508 2277 515088) := schedule (strip auxSeed0 ⟨780,256⟩ (finish auxSeed0)) 784 184232773718017388 63468935443863706 [⟨22,4350452,177988536547728675⟩,⟨21,17540168,145667637290456549⟩,⟨18,100000000,113315377038427785⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨780,256⟩ (finish auxSeed0)) 759 784 48508 2277 515088) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,leaf0_1_2,trivial⟩
theorem f0 : windowSemantic d0 759 784 48508 2277 515088 184232773718017388 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨780,256⟩ sched0_0 (WindowCoverSemantic.last ⟨780,256⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,5060,1953728,1994070⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 759 784 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r5 : Suite := ⟨⟨4780,1572,166980,5060,22,1034,496,866,1090,786,1572,5⟩,1018,1034,870,7,6,0,3584,321624,3794531,178117,3503258,164445,7719,⟨3902,6,797,103,38,76,13,146,31,3004300920075,695,219⟩,⟨83119,6,797,175,717,312,32,855,108,54,1902,456⟩,6794,2142,2531,221⟩
theorem ts5 : SoundFracSemi r5 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 759 784 g1 g1 g1loss 38022158861157058344 704851407375664608 46615029182497997784 944759334238864344 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨780,256⟩) 759 784 48508 2277 395136) 15 238951446845091748 := ⟨r5,168,538,t5,by decide +kernel⟩
def r6 : Suite := ⟨⟨4780,1572,166980,5060,22,1034,491,866,1090,786,1572,5⟩,1018,1034,870,7,6,0,3632,325959,3830874,179823,3535814,165973,7790,⟨3865,6,797,103,38,75,13,145,31,3004300920075,694,219⟩,⟨82331,6,797,174,715,312,32,855,108,54,1896,454⟩,6780,2140,2519,220⟩
theorem ts6 : SoundFracSemi r6 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 759 784 g1 g1 g1loss 38022158861157058344 704851407375664608 46615029182497997784 944759334238864344 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨780,256⟩) 759 784 48508 2277 395136) 14 236478943654931383 := ⟨r6,168,543,t6,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨780,256⟩) 784 250948027494645926 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨780,256⟩) 759 784 48508 2277 395136) := schedule (strip auxSeed1 empty ⟨780,256⟩) 784 250948027494645926 6043161213117581 [⟨15,6257659,238951446845091748⟩,⟨14,100000000,236478943654931383⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨780,256⟩) 759 784 48508 2277 395136) (by decide +kernel) ⟨leaf1_0_0,leaf1_0_1,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,166980,5060,22,888,520,720,937,658,1316,5⟩,872,888,726,7,6,0,2307,144906,2191865,102887,2057993,96603,4534,⟨3961,6,667,87,47,77,13,148,31,3005300780075,613,191⟩,⟨84382,6,667,169,863,312,32,855,108,54,1866,444⟩,5868,1830,2788,241⟩
theorem ts7 : SoundFracSemi r7 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 759 784 g0 g0 g0loss 18228537851671521720 367195383142359480 22922970503008360608 502449571602495648 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨780,256⟩ (finish auxSeed1)) 759 784 48508 2277 395136) 23 244565503877935152 := ⟨r7,168,368,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,166980,5060,22,888,499,720,937,658,1316,5⟩,872,888,725,7,6,0,2166,160045,2322617,109025,2175422,102115,4793,⟨3738,6,667,87,44,73,13,144,31,3005000780073,609,191⟩,⟨79632,6,667,165,813,312,32,855,108,54,1842,436⟩,5810,1824,2708,234⟩
theorem ts8 : SoundFracSemi r8 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 759 784 g0 g0 g0loss 18228537851671521720 367195383142359480 22922970503008360608 502449571602495648 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨780,256⟩ (finish auxSeed1)) 759 784 48508 2277 395136) 22 230140511367958385 := ⟨r8,168,389,t8,by decide +kernel⟩
def r9 : Suite := ⟨⟨4000,1316,166980,5060,22,888,421,720,937,658,1316,5⟩,872,888,724,7,6,0,2416,216278,2808267,131822,2611586,122589,5754,⟨3092,6,667,86,36,69,12,131,28,3004100770069,590,185⟩,⟨65860,6,667,153,677,312,32,855,108,54,1770,412⟩,5543,1738,2463,213⟩
theorem ts9 : SoundFracSemi r9 784 48508 2277 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t9 : PreparedSemantic r9 759 784 48508 2277 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r9 759 784 g0 g0 g0loss 18228537851671521720 367195383142359480 22922970503008360608 502449571602495648 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts9.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨780,256⟩ (finish auxSeed1)) 759 784 48508 2277 395136) 18 184339297364965362 := ⟨r9,168,467,t9,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨780,256⟩ (finish auxSeed1)) 784 250948027494645926 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨780,256⟩ (finish auxSeed1)) 759 784 48508 2277 395136) := schedule (strip auxSeed1 ⟨780,256⟩ (finish auxSeed1)) 784 250948027494645926 55861294671982762 [⟨23,4168982,244565503877935152⟩,⟨22,21081349,230140511367958385⟩,⟨18,100000000,184339297364965362⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨780,256⟩ (finish auxSeed1)) 759 784 48508 2277 395136) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,leaf1_1_2,trivial⟩
theorem f1 : windowSemantic d0 759 784 48508 2277 395136 250948027494645926 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨780,256⟩ sched1_0 (WindowCoverSemantic.last ⟨780,256⟩ sched1_1)⟩
def stops : List Stop := [⟨515088,81506329690158323,184232773718017388⟩,⟨395136,14791075913529785,250948027494645926⟩]
theorem gate : doorsSemantic d0 759 784 48508 2277 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨452845234901302225921,344149755596493121,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 759 784 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 784 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[31714],[56208,52563]],[(0,395136),(395136,47749),(442885,47749),(490634,24454),(515088,23295),(538383,24454),(562837,23295),(586132,24454),(610586,23295),(633881,24454),(658335,23295),(681630,24454),(706084,23295),(729379,24454),(753833,23295),(777128,24454),(801582,23295),(824877,24454),(849331,23295),(872626,24454),(897080,23295),(920375,24454),(944829,23295),(968124,24454),(992578,23295),(1015873,24454),(1040327,23295),(1063622,24454),(1088076,23295),(1111371,24454),(1135825,23295),(1159120,24454),(1183574,23295),(1206869,24454),(1231323,23295),(1254618,24454),(1279072,23295),(1302367,24454),(1326821,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 759 784 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 759 784 48508 2277 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan759to784

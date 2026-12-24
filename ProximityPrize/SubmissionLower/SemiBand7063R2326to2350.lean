import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan2326to2350
theorem fp : FracPrice 2326 50075 6978 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1312,2939,⟨1443865905,6691586249088,2463215391216,71904842530053120⟩,14621915914380⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71053263851236608
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,900000,591829,591829⟩
def g1 : Grid := ⟨4000,1204,2921,⟨1235906991,5665608782370,1939561023330,62379792963978912⟩,12530697238620⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5969,4389339,4428467⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 2326 2350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4000 1312 749 900000 116266545126363446352 := approveClipFast 4000 1312 749 900000 0 940 3155 116266545126363446352 (by decide +kernel)
theorem e1 : Band.Earn 4000 1312 749 5969 578953197729228528 := approveClipFast 4000 1312 749 5969 0 940 3155 578953197729228528 (by decide +kernel)
theorem e2 : Band.Earn 4000 1204 602 900000 110348072346683194272 := approveClipFast 4000 1204 602 900000 100 760 3310 110348072346683194272 (by decide +kernel)
theorem e3 : Band.Earn 4000 1204 602 5969 559158705727163712 := approveClipFast 4000 1204 602 5969 100 760 3310 559158705727163712 (by decide +kernel)
def r0 : Suite := ⟨⟨4000,1312,900000,5969,8,741,367,636,749,602,1204,6⟩,733,733,639,13,13,1,13502,171972,3628665,505658,4622811,644193,89768,⟨2380,6,667,52,48,75,10,113,28,3005600460014,386,123⟩,⟨17076,6,667,77,355,227,16,309,70,35,768,222⟩,4583,1462,1363,134⟩
theorem ts0 : SoundFracSemi r0 2350 50075 6978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 2326 2350 50075 6978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 2326 2350 g0 g1 g0loss 116266545126363446352 578953197729228528 110348072346683194272 559158705727163712 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2326 2350 50075 6978 740250) 35 107562268735371919 := ⟨r0,105,374,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1770,726⟩) 2350 118005607544471909 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2326 2350 50075 6978 740250) := schedule (strip auxSeed0 empty ⟨1770,726⟩) 2350 118005607544471909 3292543703471706 [⟨35,100000000,107562268735371919⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1770,726⟩) 2326 2350 50075 6978 740250) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 740250) 35 107562268735371919 := ⟨r0,105,374,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 118005607544471909 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 740250) := schedule (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 118005607544471909 6588043010558441 [⟨35,100000000,107562268735371919⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 740250) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2326 2350 50075 6978 740250) 35 107562268735371919 := ⟨r0,105,374,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2350 118005607544471909 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2326 2350 50075 6978 740250) := schedule (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2350 118005607544471909 9883542317645177 [⟨35,100000000,107562268735371919⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2885,1050⟩ (finish auxSeed0)) 2326 2350 50075 6978 740250) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 2326 2350 50075 6978 740250 118005607544471909 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched0_2))⟩
def auxSeed2 : Seed := ⟨g0,5334,4199165,4236331⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 2326 2350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e6 : Band.Earn 4000 1312 741 900000 116889318171767663784 := approveClipFast 4000 1312 741 900000 0 940 3163 116889318171767663784 (by decide +kernel)
theorem e7 : Band.Earn 4000 1312 741 5334 500118322205940840 := approveClipFast 4000 1312 741 5334 0 940 3163 500118322205940840 (by decide +kernel)
theorem e8 : Band.Earn 4000 1204 602 5334 481179351362486112 := approveClipFast 4000 1204 602 5334 100 760 3310 481179351362486112 (by decide +kernel)
def r2 : Suite := ⟨⟨4000,1312,900000,5334,8,728,358,636,741,602,1204,6⟩,720,720,639,11,11,1,13949,177705,3053168,425461,3937150,548645,76454,⟨2828,6,667,60,50,72,11,118,30,3005700530015,436,139⟩,⟨20294,6,667,86,356,233,17,323,74,37,836,244⟩,5352,1708,1405,138⟩
theorem ts2 : SoundFracSemi r2 2350 50075 6978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 2326 2350 50075 6978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 2326 2350 g0 g1 g0loss 116889318171767663784 500118322205940840 110348072346683194272 481179351362486112 g0ok g1ok g0lossok fp e6 e7 e2 e8 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2326 2350 50075 6978 648600) 32 126705067815661654 := ⟨r2,92,370,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1770,726⟩) 2350 140166195167890645 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2326 2350 50075 6978 648600) := schedule (strip auxSeed2 empty ⟨1770,726⟩) 2350 140166195167890645 4274617219834040 [⟨32,100000000,126705067815661654⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1770,726⟩) 2326 2350 50075 6978 648600) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 648600) 32 126705067815661654 := ⟨r2,92,370,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 140166195167890645 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 648600) := schedule (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 140166195167890645 8553071617013513 [⟨32,100000000,126705067815661654⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 648600) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2326 2350 50075 6978 648600) 32 126705067815661654 := ⟨r2,92,370,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2350 140166195167890645 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2326 2350 50075 6978 648600) := schedule (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2350 140166195167890645 12831526014192987 [⟨32,100000000,126705067815661654⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2885,1050⟩ (finish auxSeed2)) 2326 2350 50075 6978 648600) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 2326 2350 50075 6978 648600 140166195167890645 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched2_2))⟩
def auxSeed4 : Seed := ⟨g0,4821,4008951,4044154⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 2326 2350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e12 : Band.Earn 4000 1312 727 900000 118056811778532892728 := approveClipFast 4000 1312 727 900000 30 940 3177 118056811778532892728 (by decide +kernel)
theorem e13 : Band.Earn 4000 1312 727 4821 438955776074606472 := approveClipFast 4000 1312 727 4821 30 940 3177 438955776074606472 (by decide +kernel)
theorem e14 : Band.Earn 4000 1204 602 4821 418181857206455232 := approveClipFast 4000 1204 602 4821 100 760 3310 418181857206455232 (by decide +kernel)
def r4 : Suite := ⟨⟨4000,1312,900000,4821,8,714,351,635,727,602,1204,6⟩,708,714,638,10,9,0,14224,181241,2573356,358599,2573356,388149,54088,⟨3356,6,667,65,54,85,11,136,29,3006100590015,487,151⟩,⟨24078,6,667,97,352,249,18,355,78,39,934,270⟩,4727,1466,1455,157⟩
theorem ts4 : SoundFracSemi r4 2350 50075 6978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 2326 2350 50075 6978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 2326 2350 g0 g1 g0loss 118056811778532892728 438955776074606472 110348072346683194272 418181857206455232 g0ok g1ok g0lossok fp e12 e13 e2 e14 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2326 2350 50075 6978 556950) 29 156298427813487765 := ⟨r4,79,363,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1770,726⟩) 2350 174095815521758627 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2326 2350 50075 6978 556950) := schedule (strip auxSeed4 empty ⟨1770,726⟩) 2350 174095815521758627 5689515519599107 [⟨29,100000000,156298427813487765⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1770,726⟩) 2326 2350 50075 6978 556950) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 556950) 29 156298427813487765 := ⟨r4,79,363,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 174095815521758627 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 556950) := schedule (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 174095815521758627 11384138322244986 [⟨29,100000000,156298427813487765⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 556950) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2326 2350 50075 6978 556950) 29 156298427813487765 := ⟨r4,79,363,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2350 174095815521758627 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2326 2350 50075 6978 556950) := schedule (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2350 174095815521758627 17078761124890865 [⟨29,100000000,156298427813487765⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2885,1050⟩ (finish auxSeed4)) 2326 2350 50075 6978 556950) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 2326 2350 50075 6978 556950 174095815521758627 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched4_2))⟩
def g2 : Grid := ⟨4000,1240,2927,⟨1303852221,5999010828480,2105695556100,65504217085100352⟩,13212379851264⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed5 : Seed := ⟨g0,4468,3852700,3886291⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 2326 2350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e15 : Band.Earn 4000 1312 713 900000 119169953274174945192 := approveClipFast 4000 1312 713 900000 30 940 3191 119169953274174945192 (by decide +kernel)
theorem e16 : Band.Earn 4000 1312 713 4468 397321960193292888 := approveClipFast 4000 1312 713 4468 75 940 3191 397321960193292888 (by decide +kernel)
theorem e17 : Band.Earn 4000 1240 620 900000 114908276607126835536 := approveClipFast 4000 1240 620 900000 100 760 3289 114908276607126835536 (by decide +kernel)
theorem e18 : Band.Earn 4000 1240 620 4468 389728326663718416 := approveClipFast 4000 1240 620 4468 100 760 3289 389728326663718416 (by decide +kernel)
def r5 : Suite := ⟨⟨4000,1312,900000,4468,8,703,347,635,713,620,1240,6⟩,698,703,638,9,8,0,14422,183785,2152947,300015,1984614,276557,38538,⟨4011,6,667,72,59,102,11,152,31,4006500660015,545,165⟩,⟨28780,6,667,106,386,247,20,388,85,43,1021,295⟩,4988,1510,1531,180⟩
theorem ts5 : SoundFracSemi r5 2350 50075 6978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 2326 2350 50075 6978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 2326 2350 g0 g2 g0loss 119169953274174945192 397321960193292888 114908276607126835536 389728326663718416 g0ok g2ok g0lossok fp e15 e16 e17 e18 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2326 2350 50075 6978 479400) 27 193350850753299465 := ⟨r5,68,356,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1770,726⟩) 2350 215149580116309967 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2326 2350 50075 6978 479400) := schedule (strip auxSeed5 empty ⟨1770,726⟩) 2350 215149580116309967 6997855276474849 [⟨27,100000000,193350850753299465⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1770,726⟩) 2326 2350 50075 6978 479400) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 479400) 27 193350850753299465 := ⟨r5,68,356,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 215149580116309967 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 479400) := schedule (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 215149580116309967 14001992287746657 [⟨27,100000000,193350850753299465⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 479400) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2326 2350 50075 6978 479400) 27 193350850753299465 := ⟨r5,68,356,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2350 215149580116309967 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2326 2350 50075 6978 479400) := schedule (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2350 215149580116309967 21006129299018465 [⟨27,100000000,193350850753299465⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2885,1050⟩ (finish auxSeed5)) 2326 2350 50075 6978 479400) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 2326 2350 50075 6978 479400 215149580116309967 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4261,3749035,3781556⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 2326 2350 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e19 : Band.Earn 4000 1312 701 900000 120097503227601055008 := approveClipFast 4000 1312 701 900000 30 940 3203 120097503227601055008 (by decide +kernel)
theorem e20 : Band.Earn 4000 1312 701 4261 374150887039795968 := approveClipFast 4000 1312 701 4261 75 940 3203 374150887039795968 (by decide +kernel)
theorem e21 : Band.Earn 4000 1240 620 4261 363257648347303296 := approveClipFast 4000 1240 620 4261 100 760 3289 363257648347303296 (by decide +kernel)
def r6 : Suite := ⟨⟨4000,1312,900000,4261,8,695,345,634,701,620,1240,6⟩,690,695,637,8,7,0,14449,184131,1859672,259147,1730562,241155,33605,⟨4643,6,667,79,62,100,12,162,33,4006900720016,591,181⟩,⟨33319,6,667,116,399,285,20,417,91,45,1110,321⟩,5577,1708,1609,188⟩
theorem ts6 : SoundFracSemi r6 2350 50075 6978 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 2326 2350 50075 6978 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 2326 2350 g0 g2 g0loss 120097503227601055008 374150887039795968 114908276607126835536 363257648347303296 g0ok g2ok g0lossok fp e19 e20 e17 e21 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2326 2350 50075 6978 430050) 26 231614675715842770 := ⟨r6,61,350,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1770,726⟩) 2350 255877558543797052 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2326 2350 50075 6978 430050) := schedule (strip auxSeed6 empty ⟨1770,726⟩) 2350 255877558543797052 7804548037858857 [⟨26,100000000,231614675715842770⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1770,726⟩) 2326 2350 50075 6978 430050) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 430050) 26 231614675715842770 := ⟨r6,61,350,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 255877558543797052 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 430050) := schedule (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2350 255877558543797052 15616101950953341 [⟨26,100000000,231614675715842770⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1770,726⟩ ⟨2885,1050⟩) 2326 2350 50075 6978 430050) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2326 2350 50075 6978 430050) 26 231614675715842770 := ⟨r6,61,350,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2350 255877558543797052 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2326 2350 50075 6978 430050) := schedule (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2350 255877558543797052 23427655864047825 [⟨26,100000000,231614675715842770⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2885,1050⟩ (finish auxSeed6)) 2326 2350 50075 6978 430050) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 2326 2350 50075 6978 430050 255877558543797052 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1770,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1770,726⟩ ⟨2885,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2885,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨740250,147759258545911802,118005607544471909⟩,⟨648600,125598670922493066,140166195167890645⟩,⟨556950,91669050568625084,174095815521758627⟩,⟨479400,50615285974073744,215149580116309967⟩,⟨430050,9887307546586659,255877558543797052⟩]
theorem gate : doorsSemantic d0 2326 2350 50075 6978 stops := ⟨f0,f2,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨461126550318646738945,351510957381146113,1001116,[]⟩
theorem fit : fitAllPlus d0 g0loss 2326 2350 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 2350 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[27529],[47627,44281],[58109,55930,44399],[64568,62821,54328,41651],[68176,66614,59249,49294,36104]],[(0,430050),(430050,47749),(477799,49350),(527149,47749),(574898,47749),(622647,29801),(652448,17948),(670396,47749),(718145,29801),(747946,17948),(765894,95498),(861392,237144),(1098536,2130972732)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 2326 2350 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 2326 2350 50075 6978 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan2326to2350

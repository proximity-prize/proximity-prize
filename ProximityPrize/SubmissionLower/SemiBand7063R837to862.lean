import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan837to862
theorem fp : FracPrice 837 48586 2511 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,184140,589027,589027⟩
def g1 : Grid := ⟨4630,1524,3403,⟨2252411861,12088518060780,4463177694150,150188484987403968⟩,26404779900360⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 148397011566686016
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4910,2014600,2053737⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 837 862 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4630 1524 1024 184140 37976720364616159152 := approveClipFast 4630 1524 1024 184140 17 1784 3495 37976720364616159152 (by decide +kernel)
theorem e1 : Band.Earn 4630 1524 1024 4910 622396444767228432 := approveClipFast 4630 1524 1024 4910 17 1784 3495 622396444767228432 (by decide +kernel)
theorem e2 : Band.Earn 4630 1524 762 184140 45363709039772740680 := approveClipFast 4630 1524 762 184140 122 998 3757 45363709039772740680 (by decide +kernel)
theorem e3 : Band.Earn 4630 1524 762 4910 808685936942521320 := approveClipFast 4630 1524 762 4910 122 998 3757 808685936942521320 (by decide +kernel)
def r0 : Suite := ⟨⟨4630,1524,184140,4910,20,975,466,776,1024,762,1524,5⟩,961,975,780,10,9,0,3271,241622,4549272,235113,3957629,204536,10570,⟨2963,6,772,74,41,66,12,128,27,3004400690066,539,163⟩,⟨57316,6,772,139,717,312,32,855,108,54,1686,384⟩,4630,1524,2103,189⟩
theorem ts0 : SoundFracSemi r0 862 48586 2511 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 837 862 48586 2511 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 837 862 g1 g1 g1loss 37976720364616159152 622396444767228432 45363709039772740680 808685936942521320 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨630,208⟩) 837 862 48586 2511 514614) 15 145687869525470284 := ⟨r0,199,509,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨630,208⟩) 862 184715255278649139 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨630,208⟩) 837 862 48586 2511 514614) := schedule (strip auxSeed0 empty ⟨630,208⟩) 862 184715255278649139 3744781582183757 [⟨15,100000000,145687869525470284⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨630,208⟩) 837 862 48586 2511 514614) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 906 184140 20769051326917597632 := approveClipFast 4000 1316 906 184140 6 1606 2998 20769051326917597632 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 906 4910 366559601320566432 := approveClipFast 4000 1316 906 4910 6 1606 2998 366559601320566432 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 184140 25299058319108438688 := approveClipFast 4000 1316 658 184140 105 862 3246 25299058319108438688 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4910 481679573210012448 := approveClipFast 4000 1316 658 4910 105 862 3246 481679573210012448 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,184140,4910,20,861,485,673,906,658,1316,5⟩,847,861,679,9,8,0,2463,127373,2758159,142545,2439173,126060,6514,⟨3148,6,667,70,47,70,12,132,28,3005300630070,507,157⟩,⟨60906,6,667,142,812,312,32,855,108,54,1704,390⟩,4368,1354,2333,207⟩
theorem ts1 : SoundFracSemi r1 862 48586 2511 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 837 862 48586 2511 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 837 862 g0 g0 g0loss 20769051326917597632 366559601320566432 25299058319108438688 481679573210012448 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨630,208⟩ (finish auxSeed0)) 837 862 48586 2511 514614) 22 159254018794416881 := ⟨r1,188,376,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,184140,4910,20,861,409,662,906,658,1316,5⟩,847,861,666,10,9,0,2286,168385,3548054,183368,3103551,160396,8289,⟨2447,6,667,64,39,63,11,117,25,3004200600063,474,143⟩,⟨47347,6,667,126,662,312,32,855,108,54,1608,358⟩,4000,1316,2057,184⟩
theorem ts2 : SoundFracSemi r2 862 48586 2511 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 837 862 48586 2511 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 837 862 g0 g0 g0loss 20769051326917597632 366559601320566432 25299058319108438688 481679573210012448 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨630,208⟩ (finish auxSeed0)) 837 862 48586 2511 514614) 18 120253944938500780 := ⟨r2,199,452,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨630,208⟩ (finish auxSeed0)) 862 184715255278649139 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨630,208⟩ (finish auxSeed0)) 837 862 48586 2511 514614) := schedule (strip auxSeed0 ⟨630,208⟩ (finish auxSeed0)) 862 184715255278649139 57838645054598445 [⟨22,17540168,159254018794416881⟩,⟨18,100000000,120253944938500780⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨630,208⟩ (finish auxSeed0)) 837 862 48586 2511 514614) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 837 862 48586 2511 514614 184715255278649139 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨630,208⟩ sched0_0 (WindowCoverSemantic.last ⟨630,208⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4910,2014600,2053737⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 837 862 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4630,1524,184140,4910,20,975,466,822,1024,762,1524,5⟩,961,975,825,7,7,0,3164,293781,3418393,176667,3043019,157267,8127,⟨3943,6,772,100,40,76,13,147,31,3004500900075,684,215⟩,⟨76277,6,772,162,783,312,32,855,108,54,1824,430⟩,6415,2018,2426,216⟩
theorem ts3 : SoundFracSemi r3 862 48586 2511 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 837 862 48586 2511 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 837 862 g1 g1 g1loss 37976720364616159152 622396444767228432 45363709039772740680 808685936942521320 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨630,208⟩) 837 862 48586 2511 395658) 15 237585126092313376 := ⟨r3,153,509,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨630,208⟩) 862 255371647537028291 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨630,208⟩) 837 862 48586 2511 395658) := schedule (strip auxSeed1 empty ⟨630,208⟩) 862 255371647537028291 3744781582183757 [⟨15,100000000,237585126092313376⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨630,208⟩) 837 862 48586 2511 395658) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,184140,4910,20,861,485,708,906,658,1316,5⟩,847,861,713,7,6,0,2605,158800,2203509,113880,1985187,102597,5302,⟨3940,6,667,87,47,76,13,147,31,3005300780075,612,191⟩,⟨76237,6,667,162,781,312,32,855,108,54,1824,430⟩,5622,1756,2610,230⟩
theorem ts4 : SoundFracSemi r4 862 48586 2511 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 837 862 48586 2511 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 837 862 g0 g0 g0loss 20769051326917597632 366559601320566432 25299058319108438688 481679573210012448 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨630,208⟩ (finish auxSeed1)) 837 862 48586 2511 395658) 22 237453041115284237 := ⟨r4,153,376,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,184140,4910,20,861,409,708,906,658,1316,5⟩,847,861,711,7,7,0,2294,212678,2666063,137786,2386319,123328,6373,⟨3257,6,667,86,39,72,12,133,29,3004300780071,598,185⟩,⟨63010,6,667,146,744,312,32,855,108,54,1728,398⟩,5419,1678,2373,210⟩
theorem ts5 : SoundFracSemi r5 862 48586 2511 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 837 862 48586 2511 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 837 862 g0 g0 g0loss 20769051326917597632 366559601320566432 25299058319108438688 481679573210012448 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨630,208⟩ (finish auxSeed1)) 837 862 48586 2511 395658) 18 190910337196879932 := ⟨r5,153,452,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨630,208⟩ (finish auxSeed1)) 862 255371647537028291 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨630,208⟩ (finish auxSeed1)) 837 862 48586 2511 395658) := schedule (strip auxSeed1 ⟨630,208⟩ (finish auxSeed1)) 862 255371647537028291 57838645054598445 [⟨22,17540168,237453041115284237⟩,⟨18,100000000,190910337196879932⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨630,208⟩ (finish auxSeed1)) 837 862 48586 2511 395658) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 837 862 48586 2511 395658 255371647537028291 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨630,208⟩ sched1_0 (WindowCoverSemantic.last ⟨630,208⟩ sched1_1)⟩
def stops : List Stop := [⟨514614,81023848129526572,184715255278649139⟩,⟨395658,10367455871147420,255371647537028291⟩]
theorem gate : doorsSemantic d0 837 862 48586 2511 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨453381132760450278049,344556972814690729,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 837 862 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 862 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[28132],[56074,53561]],[(0,395658),(395658,47749),(443407,47749),(491156,23458),(514614,24291),(538905,23458),(562363,24291),(586654,23458),(610112,24291),(634403,23458),(657861,24291),(682152,23458),(705610,24291),(729901,23458),(753359,24291),(777650,23458),(801108,24291),(825399,23458),(848857,24291),(873148,23458),(896606,24291),(920897,23458),(944355,24291),(968646,23458),(992104,24291),(1016395,23458),(1039853,24291),(1064144,23458),(1087602,24291),(1111893,23458),(1135351,24291),(1159642,23458),(1183100,24291),(1207391,23458),(1230849,24291),(1255140,23458),(1278598,24291),(1302889,23458),(1326347,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 837 862 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 837 862 48586 2511 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan837to862

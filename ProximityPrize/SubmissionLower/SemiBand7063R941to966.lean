import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan941to966
theorem fp : FracPrice 941 48690 2823 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,207020,589058,589058⟩
def g1 : Grid := ⟨4360,1434,3204,⟨1878569456,9493203048270,3502611322500,111096142255490736⟩,20732880860496⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 109773107318568240
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4700,2061614,2098886⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 941 966 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4360 1434 933 207020 34456160357484479424 := approveClipFast 4360 1434 933 207020 28 1587 3322 34456160357484479424 (by decide +kernel)
theorem e1 : Band.Earn 4360 1434 933 4700 491363136087079104 := approveClipFast 4360 1434 933 4700 28 1587 3322 491363136087079104 (by decide +kernel)
theorem e2 : Band.Earn 4360 1434 717 207020 40130361520174931832 := approveClipFast 4360 1434 717 207020 115 939 3538 40130361520174931832 (by decide +kernel)
theorem e3 : Band.Earn 4360 1434 717 4700 613281659431523832 := approveClipFast 4360 1434 717 4700 115 939 3538 613281659431523832 (by decide +kernel)
def r0 : Suite := ⟨⟨4360,1434,207020,4700,18,892,428,708,933,717,1434,5⟩,879,892,712,10,9,0,3401,199209,3937475,228291,3590121,208151,12068,⟨2854,6,727,69,43,64,12,128,27,3004800620064,497,153⟩,⟨49223,6,727,129,657,312,32,855,108,54,1626,364⟩,4395,1434,1965,173⟩
theorem ts0 : SoundFracSemi r0 966 48690 2823 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 941 966 48690 2823 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 941 966 g1 g1 g1loss 34456160357484479424 491363136087079104 40130361520174931832 613281659431523832 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨360,118⟩) 941 966 48690 2823 565110) 15 128685679442717519 := ⟨r0,184,464,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨360,118⟩) 966 172865205843026264 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨360,118⟩) 941 966 48690 2823 565110) := schedule (strip auxSeed0 empty ⟨360,118⟩) 966 172865205843026264 1147104849203005 [⟨15,100000000,128685679442717519⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨360,118⟩) 941 966 48690 2823 565110) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 869 207020 24168635914848733944 := approveClipFast 4000 1316 869 207020 21 1495 3035 24168635914848733944 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 869 4700 359798512257354744 := approveClipFast 4000 1316 869 4700 21 1495 3035 359798512257354744 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 207020 28467175407241876128 := approveClipFast 4000 1316 658 207020 105 862 3246 28467175407241876128 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4700 452601575460535968 := approveClipFast 4000 1316 658 4700 105 862 3246 452601575460535968 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,207020,4700,18,830,480,655,869,658,1316,5⟩,817,830,661,9,9,0,2819,115444,2591505,150253,2397241,138989,8058,⟨3351,6,667,71,49,74,12,135,29,3005400650071,522,159⟩,⟨57782,6,667,139,743,312,32,855,108,54,1686,384⟩,4728,1440,2223,194⟩
theorem ts1 : SoundFracSemi r1 966 48690 2823 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 941 966 48690 2823 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 941 966 g0 g0 g0loss 24168635914848733944 359798512257354744 28467175407241876128 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨360,118⟩ (finish auxSeed0)) 941 966 48690 2823 565110) 22 163319142746730316 := ⟨r1,175,350,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,207020,4700,18,830,397,651,869,658,1316,5⟩,817,830,655,10,9,0,2843,166243,3308923,191848,3032948,175847,10195,⟨2624,6,667,64,42,59,12,119,26,3004800570059,461,143⟩,⟨45254,6,667,123,655,312,32,855,108,54,1590,352⟩,4040,1316,1967,172⟩
theorem ts2 : SoundFracSemi r2 966 48690 2823 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 941 966 48690 2823 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 941 966 g0 g0 g0loss 24168635914848733944 359798512257354744 28467175407241876128 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨360,118⟩ (finish auxSeed0)) 941 966 48690 2823 565110) 17 118042265886826596 := ⟨r2,179,433,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨360,118⟩ (finish auxSeed0)) 966 172865205843026264 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨360,118⟩ (finish auxSeed0)) 941 966 48690 2823 565110) := schedule (strip auxSeed0 ⟨360,118⟩ (finish auxSeed0)) 966 172865205843026264 48306277016878195 [⟨22,22018607,163319142746730316⟩,⟨17,100000000,118042265886826596⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨360,118⟩ (finish auxSeed0)) 941 966 48690 2823 565110) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 941 966 48690 2823 565110 172865205843026264 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨360,118⟩ sched0_0 (WindowCoverSemantic.last ⟨360,118⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4700,2061614,2098886⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 941 966 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4360,1434,207020,4700,18,892,428,743,933,717,1434,5⟩,879,892,746,8,7,0,3192,235080,3132854,181639,2908250,168617,9776,⟨3587,6,727,84,44,70,13,142,30,3004900760070,598,183⟩,⟨61865,6,727,147,679,312,32,855,108,54,1734,400⟩,5616,1720,2203,192⟩
theorem ts3 : SoundFracSemi r3 966 48690 2823 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 941 966 48690 2823 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 941 966 g1 g1 g1loss 34456160357484479424 491363136087079104 40130361520174931832 613281659431523832 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨360,118⟩) 941 966 48690 2823 431802) 15 185381235677220251 := ⟨r3,149,464,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨360,118⟩) 966 219530284898298602 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨360,118⟩) 941 966 48690 2823 431802) := schedule (strip auxSeed1 empty ⟨360,118⟩) 966 219530284898298602 1147104849203005 [⟨15,100000000,185381235677220251⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨360,118⟩) 941 966 48690 2823 431802) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,207020,4700,18,830,480,681,869,658,1316,5⟩,817,830,686,8,7,0,2853,137750,2176323,126181,2041675,118374,6863,⟨3990,6,667,78,53,77,13,149,31,3005900710075,572,175⟩,⟨68805,6,667,152,800,312,32,855,108,54,1764,410⟩,5368,1644,2426,210⟩
theorem ts4 : SoundFracSemi r4 966 48690 2823 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 941 966 48690 2823 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 941 966 g0 g0 g0loss 24168635914848733944 359798512257354744 28467175407241876128 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨360,118⟩ (finish auxSeed1)) 941 966 48690 2823 431802) 22 211290642014335744 := ⟨r4,149,350,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,207020,4700,18,830,397,681,869,658,1316,5⟩,817,830,684,8,7,0,2641,194350,2711937,157235,2525443,146422,8489,⟨3202,6,667,78,42,71,12,133,28,3004800700070,550,171⟩,⟨55216,6,667,138,659,312,32,855,108,54,1680,382⟩,5085,1582,2173,189⟩
theorem ts5 : SoundFracSemi r5 966 48690 2823 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 941 966 48690 2823 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 941 966 g0 g0 g0loss 24168635914848733944 359798512257354744 28467175407241876128 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨360,118⟩ (finish auxSeed1)) 941 966 48690 2823 431802) 17 164707344942098934 := ⟨r5,149,433,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨360,118⟩ (finish auxSeed1)) 966 219530284898298602 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨360,118⟩ (finish auxSeed1)) 941 966 48690 2823 431802) := schedule (strip auxSeed1 ⟨360,118⟩ (finish auxSeed1)) 966 219530284898298602 48306277016878195 [⟨22,22018607,211290642014335744⟩,⟨17,100000000,164707344942098934⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨360,118⟩ (finish auxSeed1)) 941 966 48690 2823 431802) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 941 966 48690 2823 431802 219530284898298602 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨360,118⟩ sched1_0 (WindowCoverSemantic.last ⟨360,118⟩ sched1_1)⟩
def auxSeed2 : Seed := ⟨g1,4700,2061614,2098886⟩
theorem auxSeed2s : SafePlus auxSeed2 g1loss 941 966 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r6 : Suite := ⟨⟨4360,1434,207020,4700,18,892,428,756,933,717,1434,5⟩,879,892,759,7,6,0,3380,249028,2833913,164307,2654915,153929,8924,⟨3966,6,727,94,43,77,13,148,31,3004800850075,655,203⟩,⟨68391,6,727,159,646,312,32,855,108,54,1806,424⟩,6373,1976,2317,201⟩
theorem ts6 : SoundFracSemi r6 966 48690 2823 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 941 966 48690 2823 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 941 966 g1 g1 g1loss 34456160357484479424 491363136087079104 40130361520174931832 613281659431523832 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨360,118⟩) 941 966 48690 2823 394128) 15 225427581837169540 := ⟨r6,136,464,t6,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨360,118⟩) 966 261695359702271318 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨360,118⟩) 941 966 48690 2823 394128) := schedule (strip auxSeed2 empty ⟨360,118⟩) 966 261695359702271318 1147104849203005 [⟨15,100000000,225427581837169540⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨360,118⟩) 941 966 48690 2823 394128) (by decide +kernel) ⟨leaf2_0_0,trivial⟩
def r7 : Suite := ⟨⟨4000,1316,207020,4700,18,830,462,694,869,658,1316,5⟩,817,830,698,7,6,0,2771,161918,2073741,120233,1959572,113614,6587,⟨4187,6,667,87,50,81,13,152,32,3005500790077,623,193⟩,⟨72209,6,667,158,752,312,32,855,108,54,1800,422⟩,6029,1868,2485,214⟩
theorem ts7 : SoundFracSemi r7 966 48690 2823 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t7 : PreparedSemantic r7 941 966 48690 2823 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r7 941 966 g0 g0 g0loss 24168635914848733944 359798512257354744 28467175407241876128 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts7.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨360,118⟩ (finish auxSeed2)) 941 966 48690 2823 394128) 21 242268770056696591 := ⟨r7,136,368,t7,by decide +kernel⟩
def r8 : Suite := ⟨⟨4000,1316,207020,4700,18,830,397,694,869,658,1316,5⟩,817,830,697,7,6,0,2813,207089,2453160,142231,2305453,133668,7749,⟨3540,6,667,87,42,69,13,141,30,3004700780069,606,189⟩,⟨61041,6,667,148,640,312,32,855,108,54,1740,402⟩,5794,1808,2285,197⟩
theorem ts8 : SoundFracSemi r8 966 48690 2823 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t8 : PreparedSemantic r8 941 966 48690 2823 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r8 941 966 g0 g0 g0loss 24168635914848733944 359798512257354744 28467175407241876128 452601575460535968 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts8.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_1_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨360,118⟩ (finish auxSeed2)) 941 966 48690 2823 394128) 17 199981244427829917 := ⟨r8,136,433,t8,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨360,118⟩ (finish auxSeed2)) 966 261695359702271318 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨360,118⟩ (finish auxSeed2)) 941 966 48690 2823 394128) := schedule (strip auxSeed2 ⟨360,118⟩ (finish auxSeed2)) 966 261695359702271318 55197452335119928 [⟨21,18350701,242268770056696591⟩,⟨17,100000000,199981244427829917⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨360,118⟩ (finish auxSeed2)) 941 966 48690 2823 394128) (by decide +kernel) ⟨leaf2_1_0,leaf2_1_1,trivial⟩
theorem f2 : windowSemantic d0 941 966 48690 2823 394128 261695359702271318 := ⟨auxSeed2,g1loss,g1ok,g1lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨360,118⟩ sched2_0 (WindowCoverSemantic.last ⟨360,118⟩ sched2_1)⟩
def stops : List Stop := [⟨565110,92873897565149447,172865205843026264⟩,⟨431802,46208818509877109,219530284898298602⟩,⟨394128,4043743705904393,261695359702271318⟩]
theorem gate : doorsSemantic d0 941 966 48690 2823 stops := ⟨f0,f1,f2,trivial⟩
def ticket : Ticket := ⟨454096156226312111905,345100303715801545,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 941 966 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 966 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[20477],[46434,45031],[58665,57798,46587]],[(0,394128),(394128,37674),(431802,10075),(441877,37674),(479551,10075),(489626,37674),(527300,10075),(537375,27735),(565110,9939),(575049,10075),(585124,27735),(612859,9939),(622798,10075),(632873,27735),(660608,9939),(670547,10075),(680622,27735),(708357,9939),(718296,10075),(728371,27735),(756106,9939),(766045,10075),(776120,27735),(803855,9939),(813794,10075),(823869,27735),(851604,9939),(861543,10075),(871618,27735),(899353,9939),(909292,10075),(919367,27735),(947102,9939),(957041,10075),(967116,27735),(994851,9939),(1004790,10075),(1014865,27735),(1042600,9939),(1052539,10075),(1062614,27735),(1090349,9939),(1100288,10075),(1110363,27735),(1138098,9939),(1148037,10075),(1158112,27735),(1185847,9939),(1195786,10075),(1205861,27735),(1233596,9939),(1243535,10075),(1253610,27735),(1281345,9939),(1291284,10075),(1301359,27735),(1329094,9939),(1339033,10075),(1349108,27735),(1376843,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 941 966 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 941 966 48690 2823 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan941to966

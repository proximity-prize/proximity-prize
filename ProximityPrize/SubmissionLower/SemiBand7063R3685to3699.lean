import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3685to3699
theorem fp : FracPrice 3685 51434 11055 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1312,2926,⟨1435232925,6622686435708,2448116304816,70707906857014560⟩,14468510705364⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69861296642305728
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1230000,589898,589898⟩
def g1 : Grid := ⟨3980,1176,2902,⟨1177102953,5356947317084,1805187784372,58992251046234720⟩,11872654119480⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5091,6162462,6183610⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3685 3699 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3980 1312 693 1230000 162970736366041839720 := approveClipFast 3980 1312 693 1230000 57 899 3187 162970736366041839720 (by decide +kernel)
theorem e1 : Band.Earn 3980 1312 693 5091 482954720390177256 := approveClipFast 3980 1312 693 5091 58 899 3187 482954720390177256 (by decide +kernel)
theorem e2 : Band.Earn 3980 1176 588 1230000 144114030037458667152 := approveClipFast 3980 1176 588 1230000 97 760 3310 144114030037458667152 (by decide +kernel)
theorem e3 : Band.Earn 3980 1176 588 5091 432245870480613312 := approveClipFast 3980 1176 588 5091 98 760 3310 432245870480613312 (by decide +kernel)
def r0 : Suite := ⟨⟨3980,1312,1230000,5091,5,689,343,622,693,588,1176,6⟩,682,684,623,13,12,1,16116,174422,2990197,642699,5657717,1216045,261371,⟨2871,6,664,52,60,73,11,129,26,4006400490073,420,125⟩,⟨13355,6,664,73,254,156,17,275,55,28,710,199⟩,7501,2234,1113,84⟩
theorem ts0 : SoundFracSemi r0 3699 51434 11055 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3685 3699 51434 11055 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3685 3699 g0 g1 g0loss 162970736366041839720 482954720390177256 144114030037458667152 432245870480613312 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1764,726⟩) 3685 3699 51434 11055 743499) 45 106705801853076050 := ⟨r0,67,346,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1764,726⟩) 3699 113117744592856656 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1764,726⟩) 3685 3699 51434 11055 743499) := schedule (strip auxSeed0 empty ⟨1764,726⟩) 3699 113117744592856656 1601613524550897 [⟨45,100000000,106705801853076050⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1764,726⟩) 3685 3699 51434 11055 743499) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 743499) 45 106705801853076050 := ⟨r0,67,346,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 113117744592856656 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 743499) := schedule (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 113117744592856656 3203227048541960 [⟨45,100000000,106705801853076050⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 743499) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3685 3699 51434 11055 743499) 45 106705801853076050 := ⟨r0,67,346,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3699 113117744592856656 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3685 3699 51434 11055 743499) := schedule (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3699 113117744592856656 4804840572533022 [⟨45,100000000,106705801853076050⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3685 3699 51434 11055 743499) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3685 3699 51434 11055 743499 113117744592856656 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched0_2))⟩
def g2 : Grid := ⟨3980,1168,2901,⟨1162538325,5286305313900,1771033631640,58325506008939936⟩,11730838979340⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,4812,5992297,6012799⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3685 3699 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3980 1312 683 1230000 164092389982608296232 := approveClipFast 3980 1312 683 1230000 67 890 3196 164092389982608296232 (by decide +kernel)
theorem e5 : Band.Earn 3980 1312 683 4812 449930285686342224 := approveClipFast 3980 1312 683 4812 68 890 3196 449930285686342224 (by decide +kernel)
theorem e6 : Band.Earn 3980 1168 584 1230000 142740058682530447344 := approveClipFast 3980 1168 584 1230000 97 754 3313 142740058682530447344 (by decide +kernel)
theorem e7 : Band.Earn 3980 1168 584 4812 395828031509056368 := approveClipFast 3980 1168 584 4812 97 754 3313 395828031509056368 (by decide +kernel)
def r1 : Suite := ⟨⟨3980,1312,1230000,4812,5,681,340,621,683,584,1168,6⟩,675,676,622,11,11,1,16205,175386,2632993,565924,4294515,923044,198395,⟨3260,6,664,60,58,83,11,139,27,4006400550083,466,141⟩,⟨15166,6,664,78,270,160,18,294,59,29,759,213⟩,7325,2218,1153,94⟩
theorem ts1 : SoundFracSemi r1 3699 51434 11055 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3685 3699 51434 11055 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3685 3699 g0 g2 g0loss 164092389982608296232 449930285686342224 142740058682530447344 395828031509056368 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1764,726⟩) 3685 3699 51434 11055 665820) 43 130841656877693457 := ⟨r1,60,341,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1764,726⟩) 3699 137493570712165181 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1764,726⟩) 3685 3699 51434 11055 665820) := schedule (strip auxSeed1 empty ⟨1764,726⟩) 3699 137493570712165181 1830093139858261 [⟨43,100000000,130841656877693457⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1764,726⟩) 3685 3699 51434 11055 665820) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 665820) 43 130841656877693457 := ⟨r1,60,341,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 137493570712165181 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 665820) := schedule (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 137493570712165181 3660186279076824 [⟨43,100000000,130841656877693457⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 665820) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3685 3699 51434 11055 665820) 43 130841656877693457 := ⟨r1,60,341,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3699 137493570712165181 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3685 3699 51434 11055 665820) := schedule (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3699 137493570712165181 5490279418295387 [⟨43,100000000,130841656877693457⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3685 3699 51434 11055 665820) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3685 3699 51434 11055 665820 137493570712165181 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4607,5854133,5874109⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3685 3699 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3980 1312 677 1230000 164786638642364955312 := approveClipFast 3980 1312 677 1230000 82 876 3210 164786638642364955312 (by decide +kernel)
theorem e9 : Band.Earn 3980 1312 677 4607 424927530661495104 := approveClipFast 3980 1312 677 4607 83 876 3210 424927530661495104 (by decide +kernel)
theorem e10 : Band.Earn 3980 1168 584 4607 372010815470816208 := approveClipFast 3980 1168 584 4607 97 754 3313 372010815470816208 (by decide +kernel)
def r2 : Suite := ⟨⟨3980,1312,1230000,4607,5,675,337,621,677,584,1168,6⟩,672,675,622,11,10,0,16377,177252,2476142,532211,2283968,490906,105513,⟨3467,6,664,60,62,89,11,149,27,4006700560089,482,143⟩,⟨16127,6,664,82,266,145,20,289,65,32,778,227⟩,4307,1312,1163,128⟩
theorem ts2 : SoundFracSemi r2 3699 51434 11055 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3685 3699 51434 11055 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3685 3699 g0 g2 g0loss 164786638642364955312 424927530661495104 142740058682530447344 372010815470816208 g0ok g2ok g0lossok fp e8 e9 e6 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1764,726⟩) 3685 3699 51434 11055 599238) 41 154763321547501459 := ⟨r2,54,338,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1764,726⟩) 3699 161702337892386647 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1764,726⟩) 3685 3699 51434 11055 599238) := schedule (strip auxSeed2 empty ⟨1764,726⟩) 3699 161702337892386647 2104182243085062 [⟨41,100000000,154763321547501459⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1764,726⟩) 3685 3699 51434 11055 599238) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 599238) 41 154763321547501459 := ⟨r2,54,338,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 161702337892386647 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 599238) := schedule (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 161702337892386647 4208364485434621 [⟨41,100000000,154763321547501459⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 599238) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3685 3699 51434 11055 599238) 41 154763321547501459 := ⟨r2,54,338,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3699 161702337892386647 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3685 3699 51434 11055 599238) := schedule (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3699 161702337892386647 6312546727784179 [⟨41,100000000,154763321547501459⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3685 3699 51434 11055 599238) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3685 3699 51434 11055 599238 161702337892386647 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4420,5716925,5736380⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3685 3699 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3980 1312 667 1230000 165907598533976896704 := approveClipFast 3980 1312 667 1230000 86 872 3214 165907598533976896704 (by decide +kernel)
theorem e12 : Band.Earn 3980 1312 667 4420 403472661104583072 := approveClipFast 3980 1312 667 4420 87 872 3214 403472661104583072 (by decide +kernel)
theorem e13 : Band.Earn 3980 1168 584 4420 350284867182275184 := approveClipFast 3980 1168 584 4420 97 754 3313 350284867182275184 (by decide +kernel)
def r3 : Suite := ⟨⟨3980,1312,1230000,4420,5,669,336,621,667,584,1168,6⟩,666,669,622,10,9,0,16435,177874,2135996,459101,1984940,426634,91698,⟨4019,6,664,66,65,88,12,155,30,4007000620088,524,155⟩,⟨18695,6,664,90,276,152,21,317,67,34,854,245⟩,4802,1422,1227,135⟩
theorem ts3 : SoundFracSemi r3 3699 51434 11055 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3685 3699 51434 11055 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3685 3699 g0 g2 g0loss 165907598533976896704 403472661104583072 142740058682530447344 350284867182275184 g0ok g2ok g0lossok fp e11 e12 e6 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1764,726⟩) 3685 3699 51434 11055 532656) 39 182879130656291488 := ⟨r3,48,333,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1764,726⟩) 3699 190675271642367612 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1764,726⟩) 3685 3699 51434 11055 532656) := schedule (strip auxSeed3 empty ⟨1764,726⟩) 3699 190675271642367612 2435853969151345 [⟨39,100000000,182879130656291488⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1764,726⟩) 3685 3699 51434 11055 532656) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 532656) 39 182879130656291488 := ⟨r3,48,333,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 190675271642367612 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 532656) := schedule (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 190675271642367612 4871707937451253 [⟨39,100000000,182879130656291488⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 532656) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3685 3699 51434 11055 532656) 39 182879130656291488 := ⟨r3,48,333,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3699 190675271642367612 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3685 3699 51434 11055 532656) := schedule (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3699 190675271642367612 7307561905751160 [⟨39,100000000,182879130656291488⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3685 3699 51434 11055 532656) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3685 3699 51434 11055 532656 190675271642367612 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4303,5625015,5644121⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3685 3699 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3980 1312 663 1230000 166364307709773541344 := approveClipFast 3980 1312 663 1230000 91 866 3219 166364307709773541344 (by decide +kernel)
theorem e15 : Band.Earn 3980 1312 663 4303 389122376164605072 := approveClipFast 3980 1312 663 4303 92 866 3219 389122376164605072 (by decide +kernel)
theorem e16 : Band.Earn 3980 1168 584 4303 336691626809230800 := approveClipFast 3980 1168 584 4303 97 754 3313 336691626809230800 (by decide +kernel)
def r4 : Suite := ⟨⟨3980,1312,1230000,4303,5,665,334,621,663,584,1168,6⟩,662,665,622,9,8,0,16550,179118,1923632,413457,1798534,386569,83087,⟨4462,6,664,72,66,97,12,157,33,4007300660097,550,169⟩,⟨20759,6,664,97,278,167,21,340,69,35,919,261⟩,5149,1582,1276,140⟩
theorem ts4 : SoundFracSemi r4 3699 51434 11055 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3685 3699 51434 11055 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3685 3699 g0 g2 g0loss 166364307709773541344 389122376164605072 142740058682530447344 336691626809230800 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1764,726⟩) 3685 3699 51434 11055 488268) 38 210546515487437845 := ⟨r4,44,331,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1764,726⟩) 3699 218935650734028115 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1764,726⟩) 3685 3699 51434 11055 488268) := schedule (strip auxSeed4 empty ⟨1764,726⟩) 3699 218935650734028115 2628072860730729 [⟨38,100000000,210546515487437845⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1764,726⟩) 3685 3699 51434 11055 488268) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 488268) 38 210546515487437845 := ⟨r4,44,331,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 218935650734028115 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 488268) := schedule (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 218935650734028115 5256145720542831 [⟨38,100000000,210546515487437845⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 488268) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3685 3699 51434 11055 488268) 38 210546515487437845 := ⟨r4,44,331,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3699 218935650734028115 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3685 3699 51434 11055 488268) := schedule (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3699 218935650734028115 7884218580354933 [⟨38,100000000,210546515487437845⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3685 3699 51434 11055 488268) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3685 3699 51434 11055 488268 218935650734028115 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4201,5540712,5559498⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3685 3699 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3980 1312 659 1230000 166824113200905277512 := approveClipFast 3980 1312 659 1230000 97 861 3224 166824113200905277512 (by decide +kernel)
theorem e18 : Band.Earn 3980 1312 659 4201 376728531047424936 := approveClipFast 3980 1312 659 4201 98 861 3224 376728531047424936 (by decide +kernel)
theorem e19 : Band.Earn 3980 1176 588 4201 327848959404343872 := approveClipFast 3980 1176 588 4201 98 760 3310 327848959404343872 (by decide +kernel)
def r5 : Suite := ⟨⟨3980,1312,1230000,4201,5,661,332,621,659,588,1176,7⟩,658,661,622,8,7,0,16665,180361,1715942,368817,1616181,347375,74663,⟨5002,6,664,79,67,95,13,158,37,4007500720095,587,183⟩,⟨23271,6,664,106,278,149,24,345,77,39,978,287⟩,5637,1758,1335,146⟩
theorem ts5 : SoundFracSemi r5 3699 51434 11055 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3685 3699 51434 11055 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3685 3699 g0 g1 g0loss 166824113200905277512 376728531047424936 144114030037458667152 327848959404343872 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1764,726⟩) 3685 3699 51434 11055 443880) 37 247084526871509538 := ⟨r5,40,329,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1764,726⟩) 3699 256130102842101713 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1764,726⟩) 3685 3699 51434 11055 443880) := schedule (strip auxSeed5 empty ⟨1764,726⟩) 3699 256130102842101713 2841060176878665 [⟨37,100000000,247084526871509538⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1764,726⟩) 3685 3699 51434 11055 443880) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 443880) 37 247084526871509538 := ⟨r5,40,329,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 256130102842101713 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 443880) := schedule (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 256130102842101713 5682120352764254 [⟨37,100000000,247084526871509538⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 443880) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3685 3699 51434 11055 443880) 37 247084526871509538 := ⟨r5,40,329,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3699 256130102842101713 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3685 3699 51434 11055 443880) := schedule (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3699 256130102842101713 8523180528649844 [⟨37,100000000,247084526871509538⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3685 3699 51434 11055 443880) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3685 3699 51434 11055 443880 256130102842101713 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4165,5509972,5528641⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3685 3699 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3980 1312 657 1230000 167054151525886607904 := approveClipFast 3980 1312 657 1230000 100 858 3227 167054151525886607904 (by decide +kernel)
theorem e21 : Band.Earn 3980 1312 657 4165 372545323253809200 := approveClipFast 3980 1312 657 4165 101 858 3227 372545323253809200 (by decide +kernel)
theorem e22 : Band.Earn 3980 1168 584 4165 320658574061537424 := approveClipFast 3980 1168 584 4165 97 754 3313 320658574061537424 (by decide +kernel)
def r6 : Suite := ⟨⟨3980,1312,1230000,4165,5,659,331,620,657,584,1168,7⟩,656,659,621,8,7,0,16638,180071,1661598,357136,1566454,336686,72366,⟨5166,6,664,79,69,98,13,167,36,4007600730098,602,183⟩,⟨24032,6,664,107,286,154,24,352,78,39,991,290⟩,5809,1766,1351,148⟩
theorem ts6 : SoundFracSemi r6 3699 51434 11055 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3685 3699 51434 11055 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3685 3699 g0 g2 g0loss 167054151525886607904 372545323253809200 142740058682530447344 320658574061537424 g0ok g2ok g0lossok fp e20 e21 e6 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1764,726⟩) 3685 3699 51434 11055 432783) 36 255758730219226593 := ⟨r6,39,328,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1764,726⟩) 3699 265532956599942808 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1764,726⟩) 3685 3699 51434 11055 432783) := schedule (strip auxSeed6 empty ⟨1764,726⟩) 3699 265532956599942808 3077698340190829 [⟨36,100000000,255758730219226593⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1764,726⟩) 3685 3699 51434 11055 432783) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 432783) 36 255758730219226593 := ⟨r6,39,328,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 265532956599942808 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 432783) := schedule (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3699 265532956599942808 6155396679305869 [⟨36,100000000,255758730219226593⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3685 3699 51434 11055 432783) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3685 3699 51434 11055 432783) 36 255758730219226593 := ⟨r6,39,328,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3699 265532956599942808 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3685 3699 51434 11055 432783) := schedule (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3699 265532956599942808 9233095018420908 [⟨36,100000000,255758730219226593⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3685 3699 51434 11055 432783) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3685 3699 51434 11055 432783 265532956599942808 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨743499,152675110550967055,113117744592856656⟩,⟨665820,128299284431658530,137493570712165181⟩,⟨599238,104090517251437064,161702337892386647⟩,⟨532656,75117583501456099,190675271642367612⟩,⟨488268,46857204409795596,218935650734028115⟩,⟨443880,9662752301721998,256130102842101713⟩,⟨432783,259898543880903,265532956599942808⟩]
theorem gate : doorsSemantic d0 3685 3699 51434 11055 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨467683961913582243841,356508371033032321,1001117,[]⟩
theorem fit : fitAllPlus d0 g0loss 3685 3699 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3699 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[7975],[27188,26939],[46192,46106,42751],[54105,54042,51666,38988],[60348,60298,58412,49394,39315],[64723,64679,63049,55589,48194,37015],[68602,68563,67117,60682,54687,46756,37101]],[(0,432783),(432783,11097),(443880,36652),(480532,11097),(491629,36652),(528281,11097),(539378,36652),(576030,23208),(599238,24541),(623779,47749),(671528,47749),(719277,24222),(743499,23527),(767026,24222),(791248,23527),(814775,24222),(838997,34624),(873621,227648),(1101269,2130968386)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3685 3699 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3685 3699 51434 11055 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3685to3699

import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan3700to3719
theorem fp : FracPrice 3700 51449 11100 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨3980,1312,2926,⟨1435232925,6622686435708,2448116304816,70707906857014560⟩,14468510705364⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 69861296642305728
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,1230000,589865,589865⟩
def g1 : Grid := ⟨3980,1176,2902,⟨1177102953,5356947317084,1805187784372,58992251046234720⟩,11872654119480⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def auxSeed0 : Seed := ⟨g0,5098,6189167,6217889⟩
theorem auxSeed0s : SafePlus auxSeed0 g0loss 3700 3719 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 3980 1312 693 1230000 162970736366041839720 := approveClipFast 3980 1312 693 1230000 57 899 3187 162970736366041839720 (by decide +kernel)
theorem e1 : Band.Earn 3980 1312 693 5098 483883307117128440 := approveClipFast 3980 1312 693 5098 58 899 3187 483883307117128440 (by decide +kernel)
theorem e2 : Band.Earn 3980 1176 588 1230000 144114030037458667152 := approveClipFast 3980 1176 588 1230000 97 760 3310 144114030037458667152 (by decide +kernel)
theorem e3 : Band.Earn 3980 1176 588 5098 433066969781213184 := approveClipFast 3980 1176 588 5098 98 760 3310 433066969781213184 (by decide +kernel)
def r0 : Suite := ⟨⟨3980,1312,1230000,5098,5,689,343,622,693,588,1176,6⟩,682,684,623,13,12,1,16239,174422,2996608,646511,5682789,1226048,264517,⟨2865,6,664,52,60,73,11,129,26,4006400490073,420,125⟩,⟨13276,6,664,73,252,156,17,274,55,28,709,199⟩,7518,2238,1110,84⟩
theorem ts0 : SoundFracSemi r0 3719 51449 11100 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 3700 3719 51449 11100 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 3700 3719 g0 g1 g0loss 162970736366041839720 483883307117128440 144114030037458667152 433066969781213184 g0ok g1ok g0lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1764,726⟩) 3700 3719 51449 11100 747519) 45 106558240781404953 := ⟨r0,67,346,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨1764,726⟩) 3719 112970685654956262 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1764,726⟩) 3700 3719 51449 11100 747519) := schedule (strip auxSeed0 empty ⟨1764,726⟩) 3719 112970685654956262 1602088896448199 [⟨45,100000000,106558240781404953⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨1764,726⟩) 3700 3719 51449 11100 747519) (by decide +kernel) ⟨leaf0_0,trivial⟩
theorem leaf0_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 747519) 45 106558240781404953 := ⟨r0,67,346,t0,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 112970685654956262 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 747519) := schedule (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 112970685654956262 3204177792336397 [⟨45,100000000,106558240781404953⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 747519) (by decide +kernel) ⟨leaf0_1,trivial⟩
theorem leaf0_2 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3700 3719 51449 11100 747519) 45 106558240781404953 := ⟨r0,67,346,t0,by decide +kernel⟩
theorem sched0_2 : Schedule (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3719 112970685654956262 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3700 3719 51449 11100 747519) := schedule (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3719 112970685654956262 4806266688224596 [⟨45,100000000,106558240781404953⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨2872,1050⟩ (finish auxSeed0)) 3700 3719 51449 11100 747519) (by decide +kernel) ⟨leaf0_2,trivial⟩
theorem f0 : windowSemantic d0 3700 3719 51449 11100 747519 112970685654956262 := ⟨auxSeed0,g0loss,g0ok,g0lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched0_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched0_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched0_2))⟩
def g2 : Grid := ⟨3980,1168,2901,⟨1162538325,5286305313900,1771033631640,58325506008939936⟩,11730838979340⟩
theorem g2ok : Ready g2 := Ready.ok _ (by decide +kernel)
def auxSeed1 : Seed := ⟨g0,4817,6017499,6045339⟩
theorem auxSeed1s : SafePlus auxSeed1 g0loss 3700 3719 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e4 : Band.Earn 3980 1312 683 1230000 164092389982608296232 := approveClipFast 3980 1312 683 1230000 67 890 3196 164092389982608296232 (by decide +kernel)
theorem e5 : Band.Earn 3980 1312 683 4817 450598123774635984 := approveClipFast 3980 1312 683 4817 68 890 3196 450598123774635984 (by decide +kernel)
theorem e6 : Band.Earn 3980 1168 584 1230000 142740058682530447344 := approveClipFast 3980 1168 584 1230000 97 754 3313 142740058682530447344 (by decide +kernel)
theorem e7 : Band.Earn 3980 1168 584 4817 396408939217306128 := approveClipFast 3980 1168 584 4817 97 754 3313 396408939217306128 (by decide +kernel)
def r1 : Suite := ⟨⟨3980,1312,1230000,4817,5,681,340,621,683,584,1168,6⟩,675,676,622,11,11,1,16328,175386,2638163,569177,4308610,929572,200553,⟨3254,6,664,60,58,82,11,139,27,4006400550082,466,141⟩,⟨15080,6,664,78,267,159,18,294,59,29,759,213⟩,7335,2220,1150,94⟩
theorem ts1 : SoundFracSemi r1 3719 51449 11100 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 3700 3719 51449 11100 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 3700 3719 g0 g2 g0loss 164092389982608296232 450598123774635984 142740058682530447344 396408939217306128 g0ok g2ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1764,726⟩) 3700 3719 51449 11100 669420) 43 130666811269550412 := ⟨r1,60,341,t1,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨1764,726⟩) 3719 137319297540588356 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1764,726⟩) 3700 3719 51449 11100 669420) := schedule (strip auxSeed1 empty ⟨1764,726⟩) 3719 137319297540588356 1830636326360371 [⟨43,100000000,130666811269550412⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨1764,726⟩) 3700 3719 51449 11100 669420) (by decide +kernel) ⟨leaf1_0,trivial⟩
theorem leaf1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 669420) 43 130666811269550412 := ⟨r1,60,341,t1,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 137319297540588356 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 669420) := schedule (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 137319297540588356 3661272652080855 [⟨43,100000000,130666811269550412⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 669420) (by decide +kernel) ⟨leaf1_1,trivial⟩
theorem leaf1_2 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3700 3719 51449 11100 669420) 43 130666811269550412 := ⟨r1,60,341,t1,by decide +kernel⟩
theorem sched1_2 : Schedule (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3719 137319297540588356 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3700 3719 51449 11100 669420) := schedule (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3719 137319297540588356 5491908977801339 [⟨43,100000000,130666811269550412⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨2872,1050⟩ (finish auxSeed1)) 3700 3719 51449 11100 669420) (by decide +kernel) ⟨leaf1_2,trivial⟩
theorem f1 : windowSemantic d0 3700 3719 51449 11100 669420 137319297540588356 := ⟨auxSeed1,g0loss,g0ok,g0lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched1_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched1_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched1_2))⟩
def auxSeed2 : Seed := ⟨g0,4612,5879066,5906196⟩
theorem auxSeed2s : SafePlus auxSeed2 g0loss 3700 3719 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e8 : Band.Earn 3980 1312 677 1230000 164786638642364955312 := approveClipFast 3980 1312 677 1230000 82 876 3210 164786638642364955312 (by decide +kernel)
theorem e9 : Band.Earn 3980 1312 677 4612 425598182865309744 := approveClipFast 3980 1312 677 4612 83 876 3210 425598182865309744 (by decide +kernel)
theorem e10 : Band.Earn 3980 1168 584 4612 372591723179065968 := approveClipFast 3980 1168 584 4612 97 754 3313 372591723179065968 (by decide +kernel)
def r2 : Suite := ⟨⟨3980,1312,1230000,4612,5,675,337,621,677,584,1168,6⟩,672,675,622,11,10,0,16502,177252,2480741,535214,2297097,495593,106923,⟨3460,6,664,60,62,89,11,149,27,4006700560089,482,143⟩,⟨16036,6,664,82,264,145,20,289,65,32,778,227⟩,4324,1312,1161,127⟩
theorem ts2 : SoundFracSemi r2 3719 51449 11100 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 3700 3719 51449 11100 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 3700 3719 g0 g2 g0loss 164786638642364955312 425598182865309744 142740058682530447344 372591723179065968 g0ok g2ok g0lossok fp e8 e9 e6 e10 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf2_0 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1764,726⟩) 3700 3719 51449 11100 602478) 41 154233951162447993 := ⟨r2,54,338,t2,by decide +kernel⟩
theorem sched2_0 : Schedule (strip auxSeed2 empty ⟨1764,726⟩) 3719 161173624147817587 (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1764,726⟩) 3700 3719 51449 11100 602478) := schedule (strip auxSeed2 empty ⟨1764,726⟩) 3719 161173624147817587 2104806781458291 [⟨41,100000000,154233951162447993⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 empty ⟨1764,726⟩) 3700 3719 51449 11100 602478) (by decide +kernel) ⟨leaf2_0,trivial⟩
theorem leaf2_1 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 602478) 41 154233951162447993 := ⟨r2,54,338,t2,by decide +kernel⟩
theorem sched2_1 : Schedule (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 161173624147817587 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 602478) := schedule (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 161173624147817587 4209613562180860 [⟨41,100000000,154233951162447993⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 602478) (by decide +kernel) ⟨leaf2_1,trivial⟩
theorem leaf2_2 : (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3700 3719 51449 11100 602478) 41 154233951162447993 := ⟨r2,54,338,t2,by decide +kernel⟩
theorem sched2_2 : Schedule (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3719 161173624147817587 (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3700 3719 51449 11100 602478) := schedule (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3719 161173624147817587 6314420342903429 [⟨41,100000000,154233951162447993⟩] (testStripSemantic d0 auxSeed2 (strip auxSeed2 ⟨2872,1050⟩ (finish auxSeed2)) 3700 3719 51449 11100 602478) (by decide +kernel) ⟨leaf2_2,trivial⟩
theorem f2 : windowSemantic d0 3700 3719 51449 11100 602478 161173624147817587 := ⟨auxSeed2,g0loss,g0ok,g0lossok,auxSeed2s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched2_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched2_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched2_2))⟩
def auxSeed3 : Seed := ⟨g0,4424,5740839,5767258⟩
theorem auxSeed3s : SafePlus auxSeed3 g0loss 3700 3719 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e11 : Band.Earn 3980 1312 667 1230000 165907598533976896704 := approveClipFast 3980 1312 667 1230000 86 872 3214 165907598533976896704 (by decide +kernel)
theorem e12 : Band.Earn 3980 1312 667 4424 404012835239356512 := approveClipFast 3980 1312 667 4424 87 872 3214 404012835239356512 (by decide +kernel)
theorem e13 : Band.Earn 3980 1168 584 4424 350749593348874992 := approveClipFast 3980 1168 584 4424 97 754 3313 350749593348874992 (by decide +kernel)
def r3 : Suite := ⟨⟨3980,1312,1230000,4424,5,669,336,621,667,584,1168,6⟩,666,669,622,10,9,0,16560,177874,2137416,461142,1994149,430233,92821,⟨4016,6,664,66,65,87,12,155,30,4007000620087,524,155⟩,⟨18612,6,664,90,274,151,21,316,67,34,853,245⟩,4821,1428,1225,134⟩
theorem ts3 : SoundFracSemi r3 3719 51449 11100 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 3700 3719 51449 11100 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 3700 3719 g0 g2 g0loss 165907598533976896704 404012835239356512 142740058682530447344 350749593348874992 g0ok g2ok g0lossok fp e11 e12 e6 e13 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf3_0 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1764,726⟩) 3700 3719 51449 11100 535536) 39 182760647622632272 := ⟨r3,48,333,t3,by decide +kernel⟩
theorem sched3_0 : Schedule (strip auxSeed3 empty ⟨1764,726⟩) 3719 190559016331372936 (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1764,726⟩) 3700 3719 51449 11100 535536) := schedule (strip auxSeed3 empty ⟨1764,726⟩) 3719 190559016331372936 2436576950385654 [⟨39,100000000,182760647622632272⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 empty ⟨1764,726⟩) 3700 3719 51449 11100 535536) (by decide +kernel) ⟨leaf3_0,trivial⟩
theorem leaf3_1 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 535536) 39 182760647622632272 := ⟨r3,48,333,t3,by decide +kernel⟩
theorem sched3_1 : Schedule (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 190559016331372936 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 535536) := schedule (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 190559016331372936 4873153899919618 [⟨39,100000000,182760647622632272⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 535536) (by decide +kernel) ⟨leaf3_1,trivial⟩
theorem leaf3_2 : (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3700 3719 51449 11100 535536) 39 182760647622632272 := ⟨r3,48,333,t3,by decide +kernel⟩
theorem sched3_2 : Schedule (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3719 190559016331372936 (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3700 3719 51449 11100 535536) := schedule (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3719 190559016331372936 7309730849453582 [⟨39,100000000,182760647622632272⟩] (testStripSemantic d0 auxSeed3 (strip auxSeed3 ⟨2872,1050⟩ (finish auxSeed3)) 3700 3719 51449 11100 535536) (by decide +kernel) ⟨leaf3_2,trivial⟩
theorem f3 : windowSemantic d0 3700 3719 51449 11100 535536 190559016331372936 := ⟨auxSeed3,g0loss,g0ok,g0lossok,auxSeed3s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched3_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched3_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched3_2))⟩
def auxSeed4 : Seed := ⟨g0,4336,5672019,5698085⟩
theorem auxSeed4s : SafePlus auxSeed4 g0loss 3700 3719 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e14 : Band.Earn 3980 1312 665 1230000 166141490736388448304 := approveClipFast 3980 1312 665 1230000 91 866 3219 166141490736388448304 (by decide +kernel)
theorem e15 : Band.Earn 3980 1312 665 4336 392885834689923984 := approveClipFast 3980 1312 665 4336 92 866 3219 392885834689923984 (by decide +kernel)
theorem e16 : Band.Earn 3980 1168 584 4336 340525617683679216 := approveClipFast 3980 1168 584 4336 97 754 3313 340525617683679216 (by decide +kernel)
def r4 : Suite := ⟨⟨3980,1312,1230000,4336,5,666,334,621,665,584,1168,6⟩,663,666,622,9,8,0,16676,179118,1980170,427217,1855749,400373,86379,⟨4335,6,664,72,64,94,12,156,33,4007100660094,552,167⟩,⟨20090,6,664,96,271,162,21,335,69,35,908,259⟩,5176,1566,1260,137⟩
theorem ts4 : SoundFracSemi r4 3719 51449 11100 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 3700 3719 51449 11100 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 3700 3719 g0 g2 g0loss 166141490736388448304 392885834689923984 142740058682530447344 340525617683679216 g0ok g2ok g0lossok fp e14 e15 e6 e16 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf4_0 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1764,726⟩) 3700 3719 51449 11100 502065) 38 205051291287566348 := ⟨r4,45,332,t4,by decide +kernel⟩
theorem sched4_0 : Schedule (strip auxSeed4 empty ⟨1764,726⟩) 3719 213442828466154649 (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1764,726⟩) 3700 3719 51449 11100 502065) := schedule (strip auxSeed4 empty ⟨1764,726⟩) 3719 213442828466154649 2628852894092649 [⟨38,100000000,205051291287566348⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 empty ⟨1764,726⟩) 3700 3719 51449 11100 502065) (by decide +kernel) ⟨leaf4_0,trivial⟩
theorem leaf4_1 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 502065) 38 205051291287566348 := ⟨r4,45,332,t4,by decide +kernel⟩
theorem sched4_1 : Schedule (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 213442828466154649 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 502065) := schedule (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 213442828466154649 5257705787266399 [⟨38,100000000,205051291287566348⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 502065) (by decide +kernel) ⟨leaf4_1,trivial⟩
theorem leaf4_2 : (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3700 3719 51449 11100 502065) 38 205051291287566348 := ⟨r4,45,332,t4,by decide +kernel⟩
theorem sched4_2 : Schedule (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3719 213442828466154649 (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3700 3719 51449 11100 502065) := schedule (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3719 213442828466154649 7886558680440150 [⟨38,100000000,205051291287566348⟩] (testStripSemantic d0 auxSeed4 (strip auxSeed4 ⟨2872,1050⟩ (finish auxSeed4)) 3700 3719 51449 11100 502065) (by decide +kernel) ⟨leaf4_2,trivial⟩
theorem f4 : windowSemantic d0 3700 3719 51449 11100 502065 213442828466154649 := ⟨auxSeed4,g0loss,g0ok,g0lossok,auxSeed4s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched4_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched4_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched4_2))⟩
def auxSeed5 : Seed := ⟨g0,4233,5587834,5613468⟩
theorem auxSeed5s : SafePlus auxSeed5 g0loss 3700 3719 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e17 : Band.Earn 3980 1312 661 1230000 166599885831994699776 := approveClipFast 3980 1312 661 1230000 97 861 3224 166599885831994699776 (by decide +kernel)
theorem e18 : Band.Earn 3980 1312 661 4233 380382362469612000 := approveClipFast 3980 1312 661 4233 98 861 3224 380382362469612000 (by decide +kernel)
theorem e19 : Band.Earn 3980 1176 588 4233 331602556207086144 := approveClipFast 3980 1176 588 4233 98 760 3310 331602556207086144 (by decide +kernel)
def r5 : Suite := ⟨⟨3980,1312,1230000,4233,5,662,332,621,661,588,1176,7⟩,659,662,622,8,7,0,16792,180361,1770304,381939,1670805,360472,77771,⟨4849,6,664,79,65,93,13,157,37,4007400710093,580,183⟩,⟨22472,6,664,105,270,155,23,339,76,38,966,284⟩,5572,1758,1317,143⟩
theorem ts5 : SoundFracSemi r5 3719 51449 11100 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 3700 3719 51449 11100 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 3700 3719 g0 g1 g0loss 166599885831994699776 380382362469612000 144114030037458667152 331602556207086144 g0ok g1ok g0lossok fp e17 e18 e2 e19 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf5_0 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1764,726⟩) 3700 3719 51449 11100 457437) 37 239947241297599908 := ⟨r5,41,330,t5,by decide +kernel⟩
theorem sched5_0 : Schedule (strip auxSeed5 empty ⟨1764,726⟩) 3719 248995412146415070 (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1764,726⟩) 3700 3719 51449 11100 457437) := schedule (strip auxSeed5 empty ⟨1764,726⟩) 3719 248995412146415070 2841903426605224 [⟨37,100000000,239947241297599908⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 empty ⟨1764,726⟩) 3700 3719 51449 11100 457437) (by decide +kernel) ⟨leaf5_0,trivial⟩
theorem leaf5_1 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 457437) 37 239947241297599908 := ⟨r5,41,330,t5,by decide +kernel⟩
theorem sched5_1 : Schedule (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 248995412146415070 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 457437) := schedule (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 248995412146415070 5683806852217079 [⟨37,100000000,239947241297599908⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 457437) (by decide +kernel) ⟨leaf5_1,trivial⟩
theorem leaf5_2 : (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3700 3719 51449 11100 457437) 37 239947241297599908 := ⟨r5,41,330,t5,by decide +kernel⟩
theorem sched5_2 : Schedule (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3719 248995412146415070 (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3700 3719 51449 11100 457437) := schedule (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3719 248995412146415070 8525710277828933 [⟨37,100000000,239947241297599908⟩] (testStripSemantic d0 auxSeed5 (strip auxSeed5 ⟨2872,1050⟩ (finish auxSeed5)) 3700 3719 51449 11100 457437) (by decide +kernel) ⟨leaf5_2,trivial⟩
theorem f5 : windowSemantic d0 3700 3719 51449 11100 457437 248995412146415070 := ⟨auxSeed5,g0loss,g0ok,g0lossok,auxSeed5s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched5_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched5_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched5_2))⟩
def auxSeed6 : Seed := ⟨g0,4169,5533430,5558785⟩
theorem auxSeed6s : SafePlus auxSeed6 g0loss 3700 3719 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e20 : Band.Earn 3980 1312 657 1230000 167054151525886607904 := approveClipFast 3980 1312 657 1230000 100 858 3227 167054151525886607904 (by decide +kernel)
theorem e21 : Band.Earn 3980 1312 657 4169 373089224686165488 := approveClipFast 3980 1312 657 4169 101 858 3227 373089224686165488 (by decide +kernel)
theorem e22 : Band.Earn 3980 1168 584 4169 321123300228137232 := approveClipFast 3980 1168 584 4169 97 754 3313 321123300228137232 (by decide +kernel)
def r6 : Suite := ⟨⟨3980,1312,1230000,4169,5,659,331,620,657,584,1168,7⟩,656,659,621,8,7,0,16765,180071,1663842,358970,1572670,339299,73203,⟨5159,6,664,79,69,98,13,167,36,4007600730098,602,183⟩,⟨23910,6,664,107,284,153,24,350,78,39,989,290⟩,5825,1772,1348,147⟩
theorem ts6 : SoundFracSemi r6 3719 51449 11100 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t6 : PreparedSemantic r6 3700 3719 51449 11100 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r6 3700 3719 g0 g2 g0loss 167054151525886607904 373089224686165488 142740058682530447344 321123300228137232 g0ok g2ok g0lossok fp e20 e21 e6 e22 (by decide +kernel) P hm
  exact ts6.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf6_0 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1764,726⟩) 3700 3719 51449 11100 435123) 36 255619861089782760 := ⟨r6,39,328,t6,by decide +kernel⟩
theorem sched6_0 : Schedule (strip auxSeed6 empty ⟨1764,726⟩) 3719 265396896625169229 (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1764,726⟩) 3700 3719 51449 11100 435123) := schedule (strip auxSeed6 empty ⟨1764,726⟩) 3719 265396896625169229 3078611826045483 [⟨36,100000000,255619861089782760⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 empty ⟨1764,726⟩) 3700 3719 51449 11100 435123) (by decide +kernel) ⟨leaf6_0,trivial⟩
theorem leaf6_1 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 435123) 36 255619861089782760 := ⟨r6,39,328,t6,by decide +kernel⟩
theorem sched6_1 : Schedule (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 265396896625169229 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 435123) := schedule (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3719 265396896625169229 6157223651014857 [⟨36,100000000,255619861089782760⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨1764,726⟩ ⟨2872,1050⟩) 3700 3719 51449 11100 435123) (by decide +kernel) ⟨leaf6_1,trivial⟩
theorem leaf6_2 : (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3700 3719 51449 11100 435123) 36 255619861089782760 := ⟨r6,39,328,t6,by decide +kernel⟩
theorem sched6_2 : Schedule (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3719 265396896625169229 (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3700 3719 51449 11100 435123) := schedule (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3719 265396896625169229 9235835475984231 [⟨36,100000000,255619861089782760⟩] (testStripSemantic d0 auxSeed6 (strip auxSeed6 ⟨2872,1050⟩ (finish auxSeed6)) 3700 3719 51449 11100 435123) (by decide +kernel) ⟨leaf6_2,trivial⟩
theorem f6 : windowSemantic d0 3700 3719 51449 11100 435123 265396896625169229 := ⟨auxSeed6,g0loss,g0ok,g0lossok,auxSeed6s,WindowCoverSemantic.more empty ⟨1764,726⟩ sched6_0 (WindowCoverSemantic.more ⟨1764,726⟩ ⟨2872,1050⟩ sched6_1 (WindowCoverSemantic.last ⟨2872,1050⟩ sched6_2))⟩
def stops : List Stop := [⟨747519,152822169488867449,112970685654956262⟩,⟨669420,128473557603235355,137319297540588356⟩,⟨602478,104619230996006124,161173624147817587⟩,⟨535536,75233838812450775,190559016331372936⟩,⟨502065,52350026677669062,213442828466154649⟩,⟨457437,16797442997408641,248995412146415070⟩,⟨435123,395958518654482,265396896625169229⟩]
theorem gate : doorsSemantic d0 3700 3719 51449 11100 stops := ⟨f0,f1,f2,f3,f4,f5,f6,trivial⟩
def ticket : Ticket := ⟨467822774310521057281,356614173164845441,1001117,[]⟩
theorem fit : fitAllPlus d0 g0loss 3700 3719 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 3719 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[9211],[32738,32476],[47935,47814,42104],[54127,54032,49735,36319],[60445,60368,57005,47911,39498],[64746,64679,61780,54341,48207,36829],[68617,68558,65995,59632,54689,46628,37083]],[(0,435123),(435123,22314),(457437,25435),(482872,22314),(505186,25435),(530621,22314),(552935,25435),(578370,24108),(602478,23641),(626119,24108),(650227,23641),(673868,24108),(697976,23641),(721617,25902),(747519,21847),(769366,25902),(795268,21847),(817115,25902),(843017,21847),(864864,47749),(912613,190996),(1103609,2130969286)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 3700 3719 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 3700 3719 51449 11100 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan3700to3719

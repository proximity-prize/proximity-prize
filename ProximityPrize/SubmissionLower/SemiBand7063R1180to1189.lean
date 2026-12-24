import ProximityPrize.SubmissionLower.BookPersistentSemantic7064
import ProximityPrize.SubmissionLower.UltraPhysicalSemiFast
import ProximityPrize.SubmissionLower.FractionRouteSemi7063
import ProximityPrize.SubmissionLower.FractionBridge7063
open Koala7054.Rect.Ladder.Route Koala7054.Columns Koala7054.Columns.Fast Koala7054.Columns.Range Koala7054.Columns.Rise Koala7054.Columns.Tight Koala7054.Columns.Tight.Clip
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
namespace Koala7054.Scan1180to1189
theorem fp : FracPrice 1180 48929 3540 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
def g0 : Grid := ⟨4000,1316,2940,⟨1451801383,6731057583234,2484077776362,72266284718344992⟩,14705983191696⟩
theorem g0ok : Ready g0 := Ready.ok _ (by decide +kernel)
def g0loss : ℤ := 71404841269957224
theorem g0lossok : GoodLoss g0 g0loss := checkLossFull_ok _ _ g0ok (by decide +kernel)
def d0 : Seed := ⟨g0,259600,589234,589234⟩
def g1 : Grid := ⟨4200,1382,3087,⟨1680812640,8182636246968,3020181212856,92235767458941216⟩,17876274101820⟩
theorem g1ok : Ready g1 := Ready.ok _ (by decide +kernel)
def g1loss : ℤ := 91136024805884112
theorem g1lossok : GoodLoss g1 g1loss := checkLossFull_ok _ _ g1ok (by decide +kernel)
def auxSeed0 : Seed := ⟨g1,4800,2393873,2407310⟩
theorem auxSeed0s : SafePlus auxSeed0 g1loss 1180 1189 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
theorem e0 : Band.Earn 4200 1382 860 259600 38499603713698892040 := approveClipFast 4200 1382 860 259600 43 1412 3239 38499603713698892040 (by decide +kernel)
theorem e1 : Band.Earn 4200 1382 860 4800 468345408882533640 := approveClipFast 4200 1382 860 4800 43 1412 3239 468345408882533640 (by decide +kernel)
theorem e2 : Band.Earn 4200 1382 691 259600 43440373280247300864 := approveClipFast 4200 1382 691 259600 111 905 3408 43440373280247300864 (by decide +kernel)
theorem e3 : Band.Earn 4200 1382 691 4800 554929690563915264 := approveClipFast 4200 1382 691 4800 111 905 3408 554929690563915264 (by decide +kernel)
def r0 : Suite := ⟨⟨4200,1382,259600,4800,14,828,400,683,860,691,1382,5⟩,818,828,686,10,9,0,4108,194236,3342110,241800,2960770,214210,15498,⟨3008,6,700,67,47,67,12,130,28,3005300600067,490,151⟩,⟨41576,6,700,119,589,312,32,855,108,54,1566,344⟩,4201,1382,1859,166⟩
theorem ts0 : SoundFracSemi r0 1189 48929 3540 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t0 : PreparedSemantic r0 1180 1189 48929 3540 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r0 1180 1189 g1 g1 g1loss 38499603713698892040 468345408882533640 43440373280247300864 554929690563915264 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts0.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_0_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨200,66⟩) 1180 1189 48929 3540 556452) 17 141951649202569696 := ⟨r0,145,428,t0,by decide +kernel⟩
theorem sched0_0 : Schedule (strip auxSeed0 empty ⟨200,66⟩) 1189 173587819095806895 (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨200,66⟩) 1180 1189 48929 3540 556452) := schedule (strip auxSeed0 empty ⟨200,66⟩) 1189 173587819095806895 245013002728868 [⟨17,100000000,141951649202569696⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 empty ⟨200,66⟩) 1180 1189 48929 3540 556452) (by decide +kernel) ⟨leaf0_0_0,trivial⟩
theorem e4 : Band.Earn 4000 1316 826 259600 31499028862222136184 := approveClipFast 4000 1316 826 259600 38 1366 3078 31499028862222136184 (by decide +kernel)
theorem e5 : Band.Earn 4000 1316 826 4800 391758845083620984 := approveClipFast 4000 1316 826 4800 38 1366 3078 391758845083620984 (by decide +kernel)
theorem e6 : Band.Earn 4000 1316 658 259600 35747752177086987168 := approveClipFast 4000 1316 658 259600 105 862 3246 35747752177086987168 (by decide +kernel)
theorem e7 : Band.Earn 4000 1316 658 4800 466448241055524768 := approveClipFast 4000 1316 658 4800 105 862 3246 466448241055524768 (by decide +kernel)
def r1 : Suite := ⟨⟨4000,1316,259600,4800,14,795,451,651,826,658,1316,5⟩,785,795,655,10,9,0,3497,131038,2544033,184060,2269308,164183,11878,⟨3413,6,667,65,55,67,13,137,29,3006200590067,488,151⟩,⟨47169,6,667,125,704,312,32,855,108,54,1602,356⟩,4211,1316,2029,180⟩
theorem ts1 : SoundFracSemi r1 1189 48929 3540 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t1 : PreparedSemantic r1 1180 1189 48929 3540 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r1 1180 1189 g0 g0 g0loss 31499028862222136184 391758845083620984 35747752177086987168 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts1.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_0 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1180 1189 48929 3540 556452) 24 162845889771106278 := ⟨r1,144,344,t1,by decide +kernel⟩
def r2 : Suite := ⟨⟨4000,1316,259600,4800,14,795,383,651,826,658,1316,5⟩,785,795,654,10,9,0,3711,175370,3061689,221512,2717642,196620,14225,⟨2836,6,667,64,46,63,12,127,27,3005300570063,466,145⟩,⟨39194,6,667,115,587,312,32,855,108,54,1542,336⟩,4000,1316,1850,164⟩
theorem ts2 : SoundFracSemi r2 1189 48929 3540 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t2 : PreparedSemantic r2 1180 1189 48929 3540 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r2 1180 1189 g0 g0 g0loss 31499028862222136184 391758845083620984 35747752177086987168 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts2.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf0_1_1 : (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1180 1189 48929 3540 556452) 19 133715430204698223 := ⟨r2,144,412,t2,by decide +kernel⟩
theorem sched0_1 : Schedule (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1189 173587819095806895 (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1180 1189 48929 3540 556452) := schedule (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1189 173587819095806895 33765616916115684 [⟨24,20221098,162845889771106278⟩,⟨19,100000000,133715430204698223⟩] (testStripSemantic d0 auxSeed0 (strip auxSeed0 ⟨200,66⟩ (finish auxSeed0)) 1180 1189 48929 3540 556452) (by decide +kernel) ⟨leaf0_1_0,leaf0_1_1,trivial⟩
theorem f0 : windowSemantic d0 1180 1189 48929 3540 556452 173587819095806895 := ⟨auxSeed0,g1loss,g1ok,g1lossok,auxSeed0s,WindowCoverSemantic.more empty ⟨200,66⟩ sched0_0 (WindowCoverSemantic.last ⟨200,66⟩ sched0_1)⟩
def auxSeed1 : Seed := ⟨g1,4800,2393873,2407310⟩
theorem auxSeed1s : SafePlus auxSeed1 g1loss 1180 1189 1 := safePlus_ok _ _ _ _ _ (by decide +kernel)
def r3 : Suite := ⟨⟨4200,1382,259600,4800,14,828,400,714,860,691,1382,5⟩,818,828,716,8,7,0,3553,225202,2575280,186320,2328252,168448,12187,⟨3904,6,700,82,49,76,13,146,31,3005400750075,593,181⟩,⟨53955,6,700,139,603,312,32,855,108,54,1686,384⟩,5415,1654,2118,187⟩
theorem ts3 : SoundFracSemi r3 1189 48929 3540 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t3 : PreparedSemantic r3 1180 1189 48929 3540 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r3 1180 1189 g1 g1 g1loss 38499603713698892040 468345408882533640 43440373280247300864 554929690563915264 g1ok g1ok g1lossok fp e0 e1 e2 e3 (by decide +kernel) P hm
  exact ts3.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_0_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨200,66⟩) 1180 1189 48929 3540 406638) 17 211070336381270194 := ⟨r3,114,428,t3,by decide +kernel⟩
theorem sched1_0 : Schedule (strip auxSeed1 empty ⟨200,66⟩) 1189 240287887547843213 (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨200,66⟩) 1180 1189 48929 3540 406638) := schedule (strip auxSeed1 empty ⟨200,66⟩) 1189 240287887547843213 245013002728868 [⟨17,100000000,211070336381270194⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 empty ⟨200,66⟩) 1180 1189 48929 3540 406638) (by decide +kernel) ⟨leaf1_0_0,trivial⟩
def r4 : Suite := ⟨⟨4000,1316,259600,4800,14,795,437,681,826,658,1316,5⟩,785,795,684,8,7,0,3537,167073,2057707,148874,1870013,135294,9788,⟨4220,6,667,79,56,81,13,153,32,3006200720077,582,179⟩,⟨58317,6,667,141,699,312,32,855,108,54,1698,388⟩,5322,1638,2257,199⟩
theorem ts4 : SoundFracSemi r4 1189 48929 3540 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t4 : PreparedSemantic r4 1180 1189 48929 3540 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r4 1180 1189 g0 g0 g0loss 31499028862222136184 391758845083620984 35747752177086987168 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts4.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_0 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1180 1189 48929 3540 406638) 23 233720750031776147 := ⟨r4,114,358,t4,by decide +kernel⟩
def r5 : Suite := ⟨⟨4000,1316,259600,4800,14,795,383,681,826,658,1316,5⟩,785,795,683,8,7,0,3217,203897,2376792,171960,2151894,155688,11264,⟨3653,6,667,78,48,71,13,141,30,3005400710071,564,173⟩,⟨50488,6,667,134,591,312,32,855,108,54,1656,374⟩,5097,1564,2100,185⟩
theorem ts5 : SoundFracSemi r5 1189 48929 3540 := SoundFracSemi.ok_fast _ _ _ _ (by decide +kernel)
theorem t5 : PreparedSemantic r5 1180 1189 48929 3540 := by
  refine ⟨?_⟩
  intro u δ M Γ P A c L f y m n a b rule hm ht hs hq hf
  have vv := prepareViewsFrac r5 1180 1189 g0 g0 g0loss 31499028862222136184 391758845083620984 35747752177086987168 466448241055524768 g0ok g0ok g0lossok fp e4 e5 e6 e7 (by decide +kernel) P hm
  exact ts5.count rule hm.rangeOK hm.top vv ht hs hq hf
theorem leaf1_1_1 : (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1180 1189 48929 3540 406638) 19 196016491418169411 := ⟨r5,114,412,t5,by decide +kernel⟩
theorem sched1_1 : Schedule (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1189 240287887547843213 (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1180 1189 48929 3540 406638) := schedule (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1189 240287887547843213 38164624154680814 [⟨23,16798554,233720750031776147⟩,⟨19,100000000,196016491418169411⟩] (testStripSemantic d0 auxSeed1 (strip auxSeed1 ⟨200,66⟩ (finish auxSeed1)) 1180 1189 48929 3540 406638) (by decide +kernel) ⟨leaf1_1_0,leaf1_1_1,trivial⟩
theorem f1 : windowSemantic d0 1180 1189 48929 3540 406638 240287887547843213 := ⟨auxSeed1,g1loss,g1ok,g1lossok,auxSeed1s,WindowCoverSemantic.more empty ⟨200,66⟩ sched1_0 (WindowCoverSemantic.last ⟨200,66⟩ sched1_1)⟩
def stops : List Stop := [⟨556452,92151284312368816,173587819095806895⟩,⟨406638,25451215860332498,240287887547843213⟩]
theorem gate : doorsSemantic d0 1180 1189 48929 3540 stops := ⟨f0,f1,trivial⟩
def ticket : Ticket := ⟨455631230797863906241,346266773754974641,1001113,[]⟩
theorem fit : fitAllPlus d0 g0loss 1180 1189 270444635826093711 stops = true := by decide +kernel
theorem fees : ticket.ready d0 1189 = true := by decide +kernel
def persistPlan : RisePersistent.Plan := ⟨[[],[37974],[58446,52451]],[(0,406638),(406638,47749),(454387,47749),(502136,47749),(549885,6567),(556452,41182),(597634,6567),(604201,41182),(645383,6567),(651950,41182),(693132,6567),(699699,41182),(740881,6567),(747448,41182),(788630,6567),(795197,41182),(836379,6567),(842946,41182),(884128,6567),(890695,41182),(931877,6567),(938444,41182),(979626,6567),(986193,41182),(1027375,6567),(1033942,41182),(1075124,6567),(1081691,41182),(1122873,6567),(1129440,41182),(1170622,6567),(1177189,41182),(1218371,6567),(1224938,41182),(1266120,6567),(1272687,41182),(1313869,6567),(1320436,41182),(1361618,6567),(1368185,2130706433)]⟩
theorem persistOK : RisePersistent.ok persistPlan d0 ticket stops = true := by decide +kernel
theorem cert : Works 1180 1189 270444635826093711 := RisePersistent.finalizeSemantic d0 g0loss 1180 1189 48929 3540 270444635826093711 stops ticket persistPlan g0ok g0lossok fp gate fees persistOK fit
#print axioms cert
end Koala7054.Scan1180to1189

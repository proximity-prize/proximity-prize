import ProximityPrize.SubmissionLower.Band74M_WideShrink

namespace Band74M

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6974.Band74M.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6974.Band74M.WideShrink
  (Profile running_eq_table weightedBill_eq_of_table pointwise_of_checked
   pairedCap_le_witness fixedLimit_eq_sumNat rate_spec_of_fast running_eq_table_fast history_step_of_fast)

section Prof_syn_29_13_9
def syn_29_13_9 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 9767⟩, ⟨537, 748, 169, 9171⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 59968⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 159491, 715638, 4942102],
    ![9859, 159491, 715638, 4207136],
    ![9859, 153694, 715638, 4207136],
    ![3187, 47961, 308360, 1886204],
    ![2580, 47961, 308360, 1886204],
    ![2244, 23281, 201464, 823923],
    ![1820, 20718, 180259, 823923],
    ![1820, 20718, 180259, 823923],
    ![1313, 20718, 180259, 823923],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (268585224 / 52441 : ℚ), 46345, 266695],
    ![(215629994 / 786615 : ℚ), (268585224 / 52441 : ℚ), 46345, 266695]
  ]
  degreeRates := [380205987, 257035937, 514071874, 508993702, 182592134, 103543439, 68106839, 54331537, 59150713, 109002032, 46649706, 80803458, 91263754, 37974336, 136895631, 136895631, 80803458, 44670230, 26305018, 88997212, 71295391, 98575784, 276657528, 234166748, 151532438]
  heightRates := [906461, 1413209, 605662, 611241, 2084982, 3813439, 5909024, 7455919, 6831675, 3620579, 8715765, 4945082, 4361139, 10749905, 2844222, 2844222, 4945082, 9110514, 15605875, 4475685, 5635478, 4023559, 1312609, 1581835, 2546968]
  retainedCredit := ![51521028920000, 2915295110688, 776854338624, 4441792680]
  lossCap := 381937018989268209
  prefixCap := 384078514738391755
  degCap := 274
  widCap := 5121

private def syn_29_13_9_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9767, 438, 127, 0],
  ![9767, 438, 127, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![59968, 3228, 936, 0],
  ![179904, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_29_13_9_seedTab (i : ℕ) : Mass := syn_29_13_9_seedTabList.getD i (fun _ => 0)
private theorem syn_29_13_9_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_13_9.cutWeight 0) i k = syn_29_13_9_seedTab i k :=
  running_eq_table_fast 25 (syn_29_13_9.cutWeight 0) syn_29_13_9_seedTab (by decide) (by decide +kernel)
theorem syn_29_13_9_seedLimit_eq : syn_29_13_9.seedLimit = (773474171085412 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_29_13_9.cutWeight 0) syn_29_13_9.history syn_29_13_9_seedTab syn_29_13_9_seedRun]
  decide +kernel

private def syn_29_13_9_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9767, 565],
  ![0, 0, 9767, 565],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 59968, 4164],
  ![0, 0, 179904, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_29_13_9_pointTab (i : ℕ) : Mass := syn_29_13_9_pointTabList.getD i (fun _ => 0)
private theorem syn_29_13_9_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_13_9.cutWeight 2) i k = syn_29_13_9_pointTab i k :=
  running_eq_table_fast 25 (syn_29_13_9.cutWeight 2) syn_29_13_9_pointTab (by decide) (by decide +kernel)
private theorem syn_29_13_9_pointLimit_eq : syn_29_13_9.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_29_13_9.cutWeight 2) (fun _ => syn_29_13_9.initialMass) syn_29_13_9_pointTab syn_29_13_9_pointRun]
  decide +kernel

private def syn_29_13_9_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3713471875029, 175383626893, 48286160349, 115120547],
  ![3713471875029, 175383626893, 48286160349, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 529585428],
  ![10041879986716, 462157963132, 130574255996, 644471191],
  ![10041879986716, 462157963132, 130574255996, 998625056],
  ![10041879986716, 462157963132, 130574255996, 998625056],
  ![10041879986716, 462157963132, 130574255996, 1154553075],
  ![10041879986716, 462157963132, 130574255996, 1223755702],
  ![10041879986716, 462157963132, 130574255996, 1223755702],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 3505267316],
  ![10041879986716, 559487416864, 130574255996, 3766051224],
  ![49771795917312, 2915295110688, 776854338624, 3766051224],
  ![49771795917312, 2915295110688, 776854338624, 4441792680],
  ![51521028920000, 2915295110688, 776854338624, 4441792680]
]
private def syn_29_13_9_chTab (i : ℕ) : Mass := syn_29_13_9_chTabList.getD i (fun _ => 0)
private theorem syn_29_13_9_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_29_13_9.chargedWeight i k = syn_29_13_9_chTab i k :=
  running_eq_table_fast 25 syn_29_13_9.chargedWeight syn_29_13_9_chTab (by decide) (by decide +kernel)

private def syn_29_13_9_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 175383626893), (159491, 0), (159491, 286774336239), (153694, 0), (47961, 0), (47961, 0), (23281, 0), (20718, 0), (20718, 0), (20718, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 97329453732), (6252, 2355807693824), ((268585224 / 52441 : ℚ), 0), ((268585224 / 52441 : ℚ), 0)], [(973837, 48286160349), (715638, 0), (715638, 82288095647), (715638, 0), (308360, 0), (308360, 0), (201464, 0), (180259, 0), (180259, 0), (180259, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 646280082628), (46345, 0), (46345, 0)]⟩
private def syn_29_13_9_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_29_13_9_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨258199, (71839327228828376441 / 2148739527475200 : ℚ), 175383626893⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_29_13_9_pointwise : syn_29_13_9.Pointwise :=
  pointwise_of_checked syn_29_13_9 syn_29_13_9_chTab syn_29_13_9_chRun syn_29_13_9_frame syn_29_13_9_v0 syn_29_13_9_rest 241739479436503469
    (by decide +kernel) (by decide +kernel) (by rw [syn_29_13_9_seedLimit_eq]; decide +kernel)

private theorem syn_29_13_9_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_29_13_9.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_29_13_9.movingShape j) (WideData.reserve j) true k) ≤
      syn_29_13_9.history (i.val + 1) k :=
  history_step_of_fast syn_29_13_9 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 82, some 78, some 14, none, none, none] (by decide +kernel) i k

theorem syn_29_13_9_valid : syn_29_13_9.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_29_13_9_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_29_13_9_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_29_13_9 _ syn_29_13_9_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_29_13_9_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_29_13_9_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_29_13_9

section Prof_syn_29_20_20
def syn_29_20_20 : Profile where
  helperShape := ![⟨348, 484, 109, 7069⟩, ⟨406, 565, 127, 9767⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 20374⟩, ⟨2987, 4164, 936, 42224⟩]
  historyTable := [
    ![16714, 214079, 979357, 5380701],
    ![9859, 159491, 715638, 4942102],
    ![9859, 159491, 715638, 4207136],
    ![9859, 153694, 715638, 4207136],
    ![3187, 47961, 308360, 1886204],
    ![2580, 47961, 308360, 1886204],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 9660, 93451, 419746],
    ![772, 9660, 93451, 419746],
    ![772, 9660, 93451, 419746],
    ![549, 7582, 66375, 377847],
    ![404, 7582, 66375, 377847],
    ![298, 7582, 66375, 377847],
    ![298, (222646008 / 52441 : ℚ), 40887, 210337],
    ![(215629994 / 786615 : ℚ), (222646008 / 52441 : ℚ), 40887, 210337]
  ]
  degreeRates := [381390579, 257035937, 514071874, 508993702, 182592134, 100091399, 60617012, 51504474, 52960602, 97978542, 44592731, 83449384, 82413902, 35917361, 123620853, 123620853, 83449384, 55382337, 26305018, 110275698, 79896546, 104685140, 297553344, 210357334, 143777563]
  heightRates := [903208, 1413209, 605662, 611241, 2084982, 3959452, 6662527, 7876087, 7651720, 4048821, 9126521, 4787624, 4849245, 11377883, 3169218, 3169218, 4787624, 7306394, 15605875, 3576268, 5003977, 3770765, 1205476, 1778020, 2693006]
  retainedCredit := ![48884371420000, 3034206639168, 835529789952, 4992680160]
  lossCap := 395272834752913116
  prefixCap := 397426094571414010
  degCap := 274
  widCap := 4245

private def syn_29_20_20_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9767, 438, 127, 0],
  ![9767, 438, 127, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![20374, 1158, 338, 0],
  ![20374, 1158, 338, 0],
  ![20374, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![40748, 2142, 622, 0],
  ![40748, 2142, 622, 0],
  ![44761, 3228, 936, 0],
  ![126672, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_29_20_20_seedTab (i : ℕ) : Mass := syn_29_20_20_seedTabList.getD i (fun _ => 0)
private theorem syn_29_20_20_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_20_20.cutWeight 0) i k = syn_29_20_20_seedTab i k :=
  running_eq_table_fast 25 (syn_29_20_20.cutWeight 0) syn_29_20_20_seedTab (by decide) (by decide +kernel)
theorem syn_29_20_20_seedLimit_eq : syn_29_20_20.seedLimit = (794456946862192 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_29_20_20.cutWeight 0) syn_29_20_20.history syn_29_20_20_seedTab syn_29_20_20_seedRun]
  decide +kernel

private def syn_29_20_20_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9767, 565],
  ![0, 0, 9767, 565],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 20374, 1496],
  ![0, 0, 20374, 1496],
  ![0, 0, 20374, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 40748, 2764],
  ![0, 0, 40748, 2764],
  ![0, 0, 44761, 4164],
  ![0, 0, 126672, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_29_20_20_pointTab (i : ℕ) : Mass := syn_29_20_20_pointTabList.getD i (fun _ => 0)
private theorem syn_29_20_20_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_20_20.cutWeight 2) i k = syn_29_20_20_pointTab i k :=
  running_eq_table_fast 25 (syn_29_20_20.cutWeight 2) syn_29_20_20_pointTab (by decide) (by decide +kernel)
private theorem syn_29_20_20_pointLimit_eq : syn_29_20_20.pointLimit = 400197096892 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_29_20_20.cutWeight 2) (fun _ => syn_29_20_20.initialMass) syn_29_20_20_pointTab syn_29_20_20_pointRun]
  decide +kernel

private def syn_29_20_20_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3725041785093, 175870706138, 48436603533, 114707416],
  ![3725041785093, 175870706138, 48436603533, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 529585428],
  ![10041879986716, 462157963132, 130574255996, 669147388],
  ![10041879986716, 462157963132, 130574255996, 1125967063],
  ![10041879986716, 462157963132, 130574255996, 1125967063],
  ![10041879986716, 462157963132, 130574255996, 1293140680],
  ![10041879986716, 462157963132, 130574255996, 1368501498],
  ![10041879986716, 462157963132, 130574255996, 1368501498],
  ![10041879986716, 462157963132, 130574255996, 1488951064],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 2272288534],
  ![10041879986716, 462157963132, 130574255996, 2272288534],
  ![10041879986716, 462157963132, 130574255996, 2272288534],
  ![10041879986716, 462157963132, 130574255996, 3112473694],
  ![10041879986716, 506706844085, 130574255996, 3529436040],
  ![37691677191168, 3034206639168, 835529789952, 3529436040],
  ![38423239556438, 3034206639168, 835529789952, 4992680160],
  ![48884371420000, 3034206639168, 835529789952, 4992680160]
]
private def syn_29_20_20_chTab (i : ℕ) : Mass := syn_29_20_20_chTabList.getD i (fun _ => 0)
private theorem syn_29_20_20_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_29_20_20.chargedWeight i k = syn_29_20_20_chTab i k :=
  running_eq_table_fast 25 syn_29_20_20.chargedWeight syn_29_20_20_chTab (by decide) (by decide +kernel)

private def syn_29_20_20_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 214079, 979357, [(214079, 175870706138), (159491, 0), (159491, 286287256994), (153694, 0), (47961, 0), (47961, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (9660, 0), (9660, 0), (9660, 0), (7582, 0), (7582, 44548880953), (7582, 2527499795083), ((222646008 / 52441 : ℚ), 0), ((222646008 / 52441 : ℚ), 0)], [(979357, 48436603533), (715638, 0), (715638, 82137652463), (715638, 0), (308360, 0), (308360, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (93451, 0), (93451, 0), (93451, 0), (66375, 0), (66375, 0), (66375, 704955533956), (40887, 0), (40887, 0)]⟩
private def syn_29_20_20_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_29_20_20_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨263719, (3743593993199669753 / 97669978521600 : ℚ), 175870706138⟩,
  ⟨912982, 206497, (1518054393815536599116 / 2753764575 : ℚ)⟩,
  ⟨979357, 206497, (1660676979951702999116 / 2753764575 : ℚ)⟩
]
private theorem syn_29_20_20_pointwise : syn_29_20_20.Pointwise :=
  pointwise_of_checked syn_29_20_20 syn_29_20_20_chTab syn_29_20_20_chRun syn_29_20_20_frame syn_29_20_20_v0 syn_29_20_20_rest 255820714493336529
    (by decide +kernel) (by decide +kernel) (by rw [syn_29_20_20_seedLimit_eq]; decide +kernel)

private theorem syn_29_20_20_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_29_20_20.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_29_20_20.movingShape j) (WideData.reserve j) true k) ≤
      syn_29_20_20.history (i.val + 1) k :=
  history_step_of_fast syn_29_20_20 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 6, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 13, some 12, some 2, none, none, none, some 4, none, none, none, none, some 14, some 87, some 87, some 14, none, none, none] (by decide +kernel) i k

theorem syn_29_20_20_valid : syn_29_20_20.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_29_20_20_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_29_20_20_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_29_20_20 _ syn_29_20_20_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_29_20_20_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_29_20_20_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_29_20_20

section Prof_syn_29_28_20
def syn_29_28_20 : Profile where
  helperShape := ![⟨348, 484, 109, 7069⟩, ⟨406, 565, 127, 9767⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 16705⟩, ⟨2987, 4164, 936, 42224⟩]
  historyTable := [
    ![16714, 214079, 979357, 5380701],
    ![9859, 159491, 715638, 4942102],
    ![9859, 159491, 715638, 4207136],
    ![9859, 153694, 715638, 4207136],
    ![3187, 47961, 308360, 1886204],
    ![2580, 47961, 308360, 1886204],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![549, 6778, 62861, 325797],
    ![404, 6778, 62861, 325797],
    ![298, 6778, 62861, 325797],
    ![298, (222646008 / 52441 : ℚ), 40887, 210337],
    ![(215629994 / 786615 : ℚ), (222646008 / 52441 : ℚ), 40887, 210337]
  ]
  degreeRates := [381390579, 257035937, 514071874, 508993702, 182592134, 100091399, 60617012, 51504474, 52960602, 97978542, 44592731, 78808099, 82413902, 35917361, 123620853, 123620853, 78808099, 49885063, 26305018, 99369206, 75525863, 98800724, 279900096, 210357334, 143777563]
  heightRates := [903208, 1413209, 605662, 611241, 2084982, 3959452, 6662527, 7876087, 7651720, 4048821, 9126521, 5079313, 4849245, 11377883, 3169218, 3169218, 5079313, 8135273, 15605875, 3989999, 5306491, 4014045, 1295985, 1778020, 2693006]
  retainedCredit := ![48884371420000, 2874717541584, 785959469568, 4992680160]
  lossCap := 386448361216748198
  prefixCap := 388601621035249092
  degCap := 274
  widCap := 4245

private def syn_29_28_20_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9767, 438, 127, 0],
  ![9767, 438, 127, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![33410, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![44761, 3228, 936, 0],
  ![126672, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_29_28_20_seedTab (i : ℕ) : Mass := syn_29_28_20_seedTabList.getD i (fun _ => 0)
private theorem syn_29_28_20_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_28_20.cutWeight 0) i k = syn_29_28_20_seedTab i k :=
  running_eq_table_fast 25 (syn_29_28_20.cutWeight 0) syn_29_28_20_seedTab (by decide) (by decide +kernel)
theorem syn_29_28_20_seedLimit_eq : syn_29_28_20.seedLimit = (781490691195427 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_29_28_20.cutWeight 0) syn_29_28_20.history syn_29_28_20_seedTab syn_29_28_20_seedRun]
  decide +kernel

private def syn_29_28_20_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9767, 565],
  ![0, 0, 9767, 565],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 33410, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 44761, 4164],
  ![0, 0, 126672, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_29_28_20_pointTab (i : ℕ) : Mass := syn_29_28_20_pointTabList.getD i (fun _ => 0)
private theorem syn_29_28_20_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_28_20.cutWeight 2) i k = syn_29_28_20_pointTab i k :=
  running_eq_table_fast 25 (syn_29_28_20.cutWeight 2) syn_29_28_20_pointTab (by decide) (by decide +kernel)
private theorem syn_29_28_20_pointLimit_eq : syn_29_28_20.pointLimit = 400197096892 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_29_28_20.cutWeight 2) (fun _ => syn_29_28_20.initialMass) syn_29_28_20_pointTab syn_29_28_20_pointRun]
  decide +kernel

private def syn_29_28_20_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3725041785093, 175870706138, 48436603533, 114707416],
  ![3725041785093, 175870706138, 48436603533, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 529585428],
  ![10041879986716, 462157963132, 130574255996, 669147388],
  ![10041879986716, 462157963132, 130574255996, 1125967063],
  ![10041879986716, 462157963132, 130574255996, 1125967063],
  ![10041879986716, 462157963132, 130574255996, 1293140680],
  ![10041879986716, 462157963132, 130574255996, 1368501498],
  ![10041879986716, 462157963132, 130574255996, 1368501498],
  ![10041879986716, 462157963132, 130574255996, 1579666343],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 2530069903],
  ![10041879986716, 462157963132, 130574255996, 2530069903],
  ![10041879986716, 462157963132, 130574255996, 2530069903],
  ![10041879986716, 462157963132, 130574255996, 3300637402],
  ![10041879986716, 498601405317, 130574255996, 3757146120],
  ![35455504960512, 2874717541584, 785959469568, 3757146120],
  ![38423239556438, 2874717541584, 785959469568, 4992680160],
  ![48884371420000, 2874717541584, 785959469568, 4992680160]
]
private def syn_29_28_20_chTab (i : ℕ) : Mass := syn_29_28_20_chTabList.getD i (fun _ => 0)
private theorem syn_29_28_20_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_29_28_20.chargedWeight i k = syn_29_28_20_chTab i k :=
  running_eq_table_fast 25 syn_29_28_20.chargedWeight syn_29_28_20_chTab (by decide) (by decide +kernel)

private def syn_29_28_20_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 214079, 979357, [(214079, 175870706138), (159491, 0), (159491, 286287256994), (153694, 0), (47961, 0), (47961, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (8486, 0), (8486, 0), (8486, 0), (6778, 0), (6778, 36443442185), (6778, 2376116136267), ((222646008 / 52441 : ℚ), 0), ((222646008 / 52441 : ℚ), 0)], [(979357, 48436603533), (715638, 0), (715638, 82137652463), (715638, 0), (308360, 0), (308360, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (89067, 0), (89067, 0), (89067, 0), (62861, 0), (62861, 0), (62861, 655385213572), (40887, 0), (40887, 0)]⟩
private def syn_29_28_20_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_29_28_20_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨263719, (3743593993199669753 / 97669978521600 : ℚ), 175870706138⟩,
  ⟨916496, 207301, (1523877477934994391116 / 2753764575 : ℚ)⟩,
  ⟨979357, 207301, (1658949393371612938316 / 2753764575 : ℚ)⟩
]
private theorem syn_29_28_20_pointwise : syn_29_28_20.Pointwise :=
  pointwise_of_checked syn_29_28_20 syn_29_28_20_chTab syn_29_28_20_chRun syn_29_28_20_frame syn_29_28_20_v0 syn_29_28_20_rest 247078516598399225
    (by decide +kernel) (by decide +kernel) (by rw [syn_29_28_20_seedLimit_eq]; decide +kernel)

private theorem syn_29_28_20_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_29_28_20.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_29_28_20.movingShape j) (WideData.reserve j) true k) ≤
      syn_29_28_20.history (i.val + 1) k :=
  history_step_of_fast syn_29_28_20 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 4, none, none, none, none, some 14, some 87, some 87, some 14, none, none, none] (by decide +kernel) i k

theorem syn_29_28_20_valid : syn_29_28_20.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_29_28_20_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_29_28_20_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_29_28_20 _ syn_29_28_20_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_29_28_20_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_29_28_20_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_29_28_20

section Prof_syn_29_29_21
def syn_29_29_21 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 9767⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 16705⟩, ⟨2987, 4164, 936, 42224⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 159491, 715638, 4942102],
    ![9859, 159491, 715638, 4207136],
    ![9859, 153694, 715638, 4207136],
    ![3187, 47961, 308360, 1886204],
    ![2580, 47961, 308360, 1886204],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![549, 6778, 62861, 325797],
    ![404, 6778, 62861, 325797],
    ![298, 6778, 62861, 325797],
    ![298, (222646008 / 52441 : ℚ), 40887, 210337],
    ![(215629994 / 786615 : ℚ), (222646008 / 52441 : ℚ), 40887, 210337]
  ]
  degreeRates := [380205987, 257035937, 514071874, 508993702, 182592134, 100091399, 60617012, 51504474, 52960602, 97978542, 44592731, 78808099, 82413902, 35917361, 123620853, 123620853, 78808099, 49885063, 26305018, 99369206, 75525863, 98800724, 279900096, 210357334, 143777563]
  heightRates := [906461, 1413209, 605662, 611241, 2084982, 3959452, 6662527, 7876087, 7651720, 4048821, 9126521, 5079313, 4849245, 11377883, 3169218, 3169218, 5079313, 8135273, 15605875, 3989999, 5306491, 4014045, 1295985, 1778020, 2693006]
  retainedCredit := ![48884371420000, 2874717541584, 785959469568, 4992680160]
  lossCap := 385836417716369275
  prefixCap := 387977913465492821
  degCap := 274
  widCap := 4245

private def syn_29_29_21_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9767, 438, 127, 0],
  ![9767, 438, 127, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![33410, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![44761, 3228, 936, 0],
  ![126672, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_29_29_21_seedTab (i : ℕ) : Mass := syn_29_29_21_seedTabList.getD i (fun _ => 0)
private theorem syn_29_29_21_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_29_21.cutWeight 0) i k = syn_29_29_21_seedTab i k :=
  running_eq_table_fast 25 (syn_29_29_21.cutWeight 0) syn_29_29_21_seedTab (by decide) (by decide +kernel)
theorem syn_29_29_21_seedLimit_eq : syn_29_29_21.seedLimit = (780558873359347 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_29_29_21.cutWeight 0) syn_29_29_21.history syn_29_29_21_seedTab syn_29_29_21_seedRun]
  decide +kernel

private def syn_29_29_21_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9767, 565],
  ![0, 0, 9767, 565],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 33410, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 44761, 4164],
  ![0, 0, 126672, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_29_29_21_pointTab (i : ℕ) : Mass := syn_29_29_21_pointTabList.getD i (fun _ => 0)
private theorem syn_29_29_21_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_29_21.cutWeight 2) i k = syn_29_29_21_pointTab i k :=
  running_eq_table_fast 25 (syn_29_29_21.cutWeight 2) syn_29_29_21_pointTab (by decide) (by decide +kernel)
private theorem syn_29_29_21_pointLimit_eq : syn_29_29_21.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_29_29_21.cutWeight 2) (fun _ => syn_29_29_21.initialMass) syn_29_29_21_pointTab syn_29_29_21_pointRun]
  decide +kernel

private def syn_29_29_21_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3713471875029, 175383626893, 48286160349, 115120547],
  ![3713471875029, 175383626893, 48286160349, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 529585428],
  ![10041879986716, 462157963132, 130574255996, 669147388],
  ![10041879986716, 462157963132, 130574255996, 1125967063],
  ![10041879986716, 462157963132, 130574255996, 1125967063],
  ![10041879986716, 462157963132, 130574255996, 1293140680],
  ![10041879986716, 462157963132, 130574255996, 1368501498],
  ![10041879986716, 462157963132, 130574255996, 1368501498],
  ![10041879986716, 462157963132, 130574255996, 1579666343],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 2530069903],
  ![10041879986716, 462157963132, 130574255996, 2530069903],
  ![10041879986716, 462157963132, 130574255996, 2530069903],
  ![10041879986716, 462157963132, 130574255996, 3300637402],
  ![10041879986716, 498601405317, 130574255996, 3757146120],
  ![35455504960512, 2874717541584, 785959469568, 3757146120],
  ![38423239556438, 2874717541584, 785959469568, 4992680160],
  ![48884371420000, 2874717541584, 785959469568, 4992680160]
]
private def syn_29_29_21_chTab (i : ℕ) : Mass := syn_29_29_21_chTabList.getD i (fun _ => 0)
private theorem syn_29_29_21_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_29_29_21.chargedWeight i k = syn_29_29_21_chTab i k :=
  running_eq_table_fast 25 syn_29_29_21.chargedWeight syn_29_29_21_chTab (by decide) (by decide +kernel)

private def syn_29_29_21_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 175383626893), (159491, 0), (159491, 286774336239), (153694, 0), (47961, 0), (47961, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (8486, 0), (8486, 0), (8486, 0), (6778, 0), (6778, 36443442185), (6778, 2376116136267), ((222646008 / 52441 : ℚ), 0), ((222646008 / 52441 : ℚ), 0)], [(973837, 48286160349), (715638, 0), (715638, 82288095647), (715638, 0), (308360, 0), (308360, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (89067, 0), (89067, 0), (89067, 0), (62861, 0), (62861, 0), (62861, 655385213572), (40887, 0), (40887, 0)]⟩
private def syn_29_29_21_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_29_29_21_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨258199, (71839327228828376441 / 2148739527475200 : ℚ), 175383626893⟩,
  ⟨910976, 206197, (1514388644181663907916 / 2753764575 : ℚ)⟩,
  ⟨973837, 206197, (1649460559618282455116 / 2753764575 : ℚ)⟩
]
private theorem syn_29_29_21_pointwise : syn_29_29_21.Pointwise :=
  pointwise_of_checked syn_29_29_21 syn_29_29_21_chTab syn_29_29_21_chRun syn_29_29_21_frame syn_29_29_21_v0 syn_29_29_21_rest 246552090061315517
    (by decide +kernel) (by decide +kernel) (by rw [syn_29_29_21_seedLimit_eq]; decide +kernel)

private theorem syn_29_29_21_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_29_29_21.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_29_29_21.movingShape j) (WideData.reserve j) true k) ≤
      syn_29_29_21.history (i.val + 1) k :=
  history_step_of_fast syn_29_29_21 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 4, none, none, none, none, some 14, some 87, some 87, some 14, none, none, none] (by decide +kernel) i k

theorem syn_29_29_21_valid : syn_29_29_21.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_29_29_21_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_29_29_21_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_29_29_21 _ syn_29_29_21_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_29_29_21_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_29_29_21_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_29_29_21

section Prof_syn_29_29_25
def syn_29_29_25 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 9767⟩, ⟨537, 748, 169, 9171⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 42224⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 159491, 715638, 4942102],
    ![9859, 159491, 715638, 4207136],
    ![9859, 153694, 715638, 4207136],
    ![3187, 47961, 308360, 1886204],
    ![2580, 47961, 308360, 1886204],
    ![2244, 23281, 201464, 823923],
    ![1820, 20718, 180259, 823923],
    ![1820, 20718, 180259, 823923],
    ![1313, 20718, 180259, 823923],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (222646008 / 52441 : ℚ), 40887, 210337],
    ![(215629994 / 786615 : ℚ), (222646008 / 52441 : ℚ), 40887, 210337]
  ]
  degreeRates := [380205987, 257035937, 514071874, 508993702, 182592134, 103543439, 68106839, 54331537, 59150713, 109002032, 46649706, 80803458, 91263754, 37974336, 136895631, 136895631, 80803458, 44670230, 26305018, 88997212, 71295391, 92432156, 260794392, 210357334, 143777563]
  heightRates := [906461, 1413209, 605662, 611241, 2084982, 3813439, 5909024, 7455919, 6831675, 3620579, 8715765, 4945082, 4361139, 10749905, 2844222, 2844222, 4945082, 9110514, 15605875, 4475685, 5635478, 4302091, 1393939, 1778020, 2693006]
  retainedCredit := ![48884371420000, 2702105933136, 732310652736, 4992680160]
  lossCap := 377131604043668424
  prefixCap := 379273099792791970
  degCap := 274
  widCap := 4245

private def syn_29_29_25_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9767, 438, 127, 0],
  ![9767, 438, 127, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![44761, 3228, 936, 0],
  ![126672, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_29_29_25_seedTab (i : ℕ) : Mass := syn_29_29_25_seedTabList.getD i (fun _ => 0)
private theorem syn_29_29_25_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_29_25.cutWeight 0) i k = syn_29_29_25_seedTab i k :=
  running_eq_table_fast 25 (syn_29_29_25.cutWeight 0) syn_29_29_25_seedTab (by decide) (by decide +kernel)
theorem syn_29_29_25_seedLimit_eq : syn_29_29_25.seedLimit = (772206193329082 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_29_29_25.cutWeight 0) syn_29_29_25.history syn_29_29_25_seedTab syn_29_29_25_seedRun]
  decide +kernel

private def syn_29_29_25_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9767, 565],
  ![0, 0, 9767, 565],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 44761, 4164],
  ![0, 0, 126672, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_29_29_25_pointTab (i : ℕ) : Mass := syn_29_29_25_pointTabList.getD i (fun _ => 0)
private theorem syn_29_29_25_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_29_25.cutWeight 2) i k = syn_29_29_25_pointTab i k :=
  running_eq_table_fast 25 (syn_29_29_25.cutWeight 2) syn_29_29_25_pointTab (by decide) (by decide +kernel)
private theorem syn_29_29_25_pointLimit_eq : syn_29_29_25.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_29_29_25.cutWeight 2) (fun _ => syn_29_29_25.initialMass) syn_29_29_25_pointTab syn_29_29_25_pointRun]
  decide +kernel

private def syn_29_29_25_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3713471875029, 175383626893, 48286160349, 115120547],
  ![3713471875029, 175383626893, 48286160349, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 529585428],
  ![10041879986716, 462157963132, 130574255996, 644471191],
  ![10041879986716, 462157963132, 130574255996, 998625056],
  ![10041879986716, 462157963132, 130574255996, 998625056],
  ![10041879986716, 462157963132, 130574255996, 1154553075],
  ![10041879986716, 462157963132, 130574255996, 1223755702],
  ![10041879986716, 462157963132, 130574255996, 1223755702],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 3505267316],
  ![10041879986716, 490936894819, 130574255996, 4026757176],
  ![33035347223424, 2702105933136, 732310652736, 4026757176],
  ![38423239556438, 2702105933136, 732310652736, 4992680160],
  ![48884371420000, 2702105933136, 732310652736, 4992680160]
]
private def syn_29_29_25_chTab (i : ℕ) : Mass := syn_29_29_25_chTabList.getD i (fun _ => 0)
private theorem syn_29_29_25_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_29_29_25.chargedWeight i k = syn_29_29_25_chTab i k :=
  running_eq_table_fast 25 syn_29_29_25.chargedWeight syn_29_29_25_chTab (by decide) (by decide +kernel)

private def syn_29_29_25_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 175383626893), (159491, 0), (159491, 286774336239), (153694, 0), (47961, 0), (47961, 0), (23281, 0), (20718, 0), (20718, 0), (20718, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 28778931687), (6252, 2211169038317), ((222646008 / 52441 : ℚ), 0), ((222646008 / 52441 : ℚ), 0)], [(973837, 48286160349), (715638, 0), (715638, 82288095647), (715638, 0), (308360, 0), (308360, 0), (201464, 0), (180259, 0), (180259, 0), (180259, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 601736396740), (40887, 0), (40887, 0)]⟩
private def syn_29_29_25_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_29_29_25_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨258199, (71839327228828376441 / 2148739527475200 : ℚ), 175383626893⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_29_29_25_pointwise : syn_29_29_25.Pointwise :=
  pointwise_of_checked syn_29_29_25 syn_29_29_25_chTab syn_29_29_25_chRun syn_29_29_25_frame syn_29_29_25_v0 syn_29_29_25_rest 237828833052423917
    (by decide +kernel) (by decide +kernel) (by rw [syn_29_29_25_seedLimit_eq]; decide +kernel)

private theorem syn_29_29_25_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_29_29_25.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_29_29_25.movingShape j) (WideData.reserve j) true k) ≤
      syn_29_29_25.history (i.val + 1) k :=
  history_step_of_fast syn_29_29_25 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 87, some 87, some 14, none, none, none] (by decide +kernel) i k

theorem syn_29_29_25_valid : syn_29_29_25.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_29_29_25_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_29_29_25_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_29_29_25 _ syn_29_29_25_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_29_29_25_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_29_29_25_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_29_29_25

section Prof_syn_29_29_5
def syn_29_29_5 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 9767⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 16705⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 159491, 715638, 4942102],
    ![9859, 159491, 715638, 4207136],
    ![9859, 153694, 715638, 4207136],
    ![3187, 47961, 308360, 1886204],
    ![2580, 47961, 308360, 1886204],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![549, 6778, 62861, 325797],
    ![404, 6778, 62861, 325797],
    ![298, 6778, 62861, 325797],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [380205987, 257035937, 514071874, 508993702, 182592134, 100091399, 60617012, 51504474, 52960602, 97978542, 44592731, 78808099, 82413902, 35917361, 123620853, 123620853, 78808099, 49885063, 26305018, 99369206, 75525863, 100609432, 286170612, 219995009, 146915440]
  heightRates := [906461, 1413209, 605662, 611241, 2084982, 3959452, 6662527, 7876087, 7651720, 4048821, 9126521, 5079313, 4849245, 11377883, 3169218, 3169218, 5079313, 8135273, 15605875, 3989999, 5306491, 3937541, 1263836, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2957962477512, 803567078496, 4769688456]
  lossCap := 387861083065636880
  prefixCap := 390002578814760426
  degCap := 274
  widCap := 4591

private def syn_29_29_5_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9767, 438, 127, 0],
  ![9767, 438, 127, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![33410, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_29_29_5_seedTab (i : ℕ) : Mass := syn_29_29_5_seedTabList.getD i (fun _ => 0)
private theorem syn_29_29_5_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_29_5.cutWeight 0) i k = syn_29_29_5_seedTab i k :=
  running_eq_table_fast 25 (syn_29_29_5.cutWeight 0) syn_29_29_5_seedTab (by decide) (by decide +kernel)
theorem syn_29_29_5_seedLimit_eq : syn_29_29_5.seedLimit = (780932170946977 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_29_29_5.cutWeight 0) syn_29_29_5.history syn_29_29_5_seedTab syn_29_29_5_seedRun]
  decide +kernel

private def syn_29_29_5_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9767, 565],
  ![0, 0, 9767, 565],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 33410, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_29_29_5_pointTab (i : ℕ) : Mass := syn_29_29_5_pointTabList.getD i (fun _ => 0)
private theorem syn_29_29_5_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_29_5.cutWeight 2) i k = syn_29_29_5_pointTab i k :=
  running_eq_table_fast 25 (syn_29_29_5.cutWeight 2) syn_29_29_5_pointTab (by decide) (by decide +kernel)
private theorem syn_29_29_5_pointLimit_eq : syn_29_29_5.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_29_29_5.cutWeight 2) (fun _ => syn_29_29_5.initialMass) syn_29_29_5_pointTab syn_29_29_5_pointRun]
  decide +kernel

private def syn_29_29_5_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3713471875029, 175383626893, 48286160349, 115120547],
  ![3713471875029, 175383626893, 48286160349, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 529585428],
  ![10041879986716, 462157963132, 130574255996, 669147388],
  ![10041879986716, 462157963132, 130574255996, 1125967063],
  ![10041879986716, 462157963132, 130574255996, 1125967063],
  ![10041879986716, 462157963132, 130574255996, 1293140680],
  ![10041879986716, 462157963132, 130574255996, 1368501498],
  ![10041879986716, 462157963132, 130574255996, 1368501498],
  ![10041879986716, 462157963132, 130574255996, 1579666343],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 1639044810],
  ![10041879986716, 462157963132, 130574255996, 2530069903],
  ![10041879986716, 462157963132, 130574255996, 2530069903],
  ![10041879986716, 462157963132, 130574255996, 2530069903],
  ![10041879986716, 462157963132, 130574255996, 3300637402],
  ![10041879986716, 518643890254, 130574255996, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 4769688456],
  ![49951249600000, 2957962477512, 803567078496, 4769688456]
]
private def syn_29_29_5_chTab (i : ℕ) : Mass := syn_29_29_5_chTabList.getD i (fun _ => 0)
private theorem syn_29_29_5_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_29_29_5.chargedWeight i k = syn_29_29_5_chTab i k :=
  running_eq_table_fast 25 syn_29_29_5.chargedWeight syn_29_29_5_chTab (by decide) (by decide +kernel)

private def syn_29_29_5_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 175383626893), (159491, 0), (159491, 286774336239), (153694, 0), (47961, 0), (47961, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (8486, 0), (8486, 0), (8486, 0), (6778, 0), (6778, 56485927122), (6778, 2439318587258), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 48286160349), (715638, 0), (715638, 82288095647), (715638, 0), (308360, 0), (308360, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (89067, 0), (89067, 0), (89067, 0), (62861, 0), (62861, 0), (62861, 672992822500), (43125, 0), (43125, 0)]⟩
private def syn_29_29_5_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_29_29_5_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨258199, (71839327228828376441 / 2148739527475200 : ℚ), 175383626893⟩,
  ⟨910976, 206197, (1514388644181663907916 / 2753764575 : ℚ)⟩,
  ⟨973837, 206197, (1649460559618282455116 / 2753764575 : ℚ)⟩
]
private theorem syn_29_29_5_pointwise : syn_29_29_5.Pointwise :=
  pointwise_of_checked syn_29_29_5 syn_29_29_5_chTab syn_29_29_5_chRun syn_29_29_5_frame syn_29_29_5_v0 syn_29_29_5_rest 248223156141858509
    (by decide +kernel) (by decide +kernel) (by rw [syn_29_29_5_seedLimit_eq]; decide +kernel)

private theorem syn_29_29_5_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_29_29_5.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_29_29_5.movingShape j) (WideData.reserve j) true k) ≤
      syn_29_29_5.history (i.val + 1) k :=
  history_step_of_fast syn_29_29_5 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_29_29_5_valid : syn_29_29_5.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_29_29_5_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_29_29_5_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_29_29_5 _ syn_29_29_5_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_29_29_5_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_29_29_5_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_29_29_5

section Prof_syn_29_29_9
def syn_29_29_9 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 9767⟩, ⟨537, 748, 169, 9171⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 159491, 715638, 4942102],
    ![9859, 159491, 715638, 4207136],
    ![9859, 153694, 715638, 4207136],
    ![3187, 47961, 308360, 1886204],
    ![2580, 47961, 308360, 1886204],
    ![2244, 23281, 201464, 823923],
    ![1820, 20718, 180259, 823923],
    ![1820, 20718, 180259, 823923],
    ![1313, 20718, 180259, 823923],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 799236],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![1265, 15835, 147113, 640000],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [380205987, 257035937, 514071874, 508993702, 182592134, 103543439, 68106839, 54331537, 59150713, 109002032, 46649706, 80803458, 91263754, 37974336, 136895631, 136895631, 80803458, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [906461, 1413209, 605662, 611241, 2084982, 3813439, 5909024, 7455919, 6831675, 3620579, 8715765, 4945082, 4361139, 10749905, 2844222, 2844222, 4945082, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 378983217217995421
  prefixCap := 381124712967118967
  degCap := 274
  widCap := 4591

private def syn_29_29_9_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9767, 438, 127, 0],
  ![9767, 438, 127, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 876, 254, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![19534, 1158, 338, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_29_29_9_seedTab (i : ℕ) : Mass := syn_29_29_9_seedTabList.getD i (fun _ => 0)
private theorem syn_29_29_9_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_29_9.cutWeight 0) i k = syn_29_29_9_seedTab i k :=
  running_eq_table_fast 25 (syn_29_29_9.cutWeight 0) syn_29_29_9_seedTab (by decide) (by decide +kernel)
theorem syn_29_29_9_seedLimit_eq : syn_29_29_9.seedLimit = (772579490916712 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_29_29_9.cutWeight 0) syn_29_29_9.history syn_29_29_9_seedTab syn_29_29_9_seedRun]
  decide +kernel

private def syn_29_29_9_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9767, 565],
  ![0, 0, 9767, 565],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1130],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 19534, 1496],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_29_29_9_pointTab (i : ℕ) : Mass := syn_29_29_9_pointTabList.getD i (fun _ => 0)
private theorem syn_29_29_9_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_29_9.cutWeight 2) i k = syn_29_29_9_pointTab i k :=
  running_eq_table_fast 25 (syn_29_29_9.cutWeight 2) syn_29_29_9_pointTab (by decide) (by decide +kernel)
private theorem syn_29_29_9_pointLimit_eq : syn_29_29_9.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_29_29_9.cutWeight 2) (fun _ => syn_29_29_9.initialMass) syn_29_29_9_pointTab syn_29_29_9_pointRun]
  decide +kernel

private def syn_29_29_9_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3713471875029, 175383626893, 48286160349, 115120547],
  ![3713471875029, 175383626893, 48286160349, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 179477543],
  ![10041879986716, 462157963132, 130574255996, 529585428],
  ![10041879986716, 462157963132, 130574255996, 644471191],
  ![10041879986716, 462157963132, 130574255996, 998625056],
  ![10041879986716, 462157963132, 130574255996, 998625056],
  ![10041879986716, 462157963132, 130574255996, 1154553075],
  ![10041879986716, 462157963132, 130574255996, 1223755702],
  ![10041879986716, 462157963132, 130574255996, 1223755702],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 1537920502],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 3505267316],
  ![10041879986716, 511535118546, 130574255996, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_29_29_9_chTab (i : ℕ) : Mass := syn_29_29_9_chTabList.getD i (fun _ => 0)
private theorem syn_29_29_9_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_29_29_9.chargedWeight i k = syn_29_29_9_chTab i k :=
  running_eq_table_fast 25 syn_29_29_9.chargedWeight syn_29_29_9_chTab (by decide) (by decide +kernel)

private def syn_29_29_9_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 175383626893), (159491, 0), (159491, 286774336239), (153694, 0), (47961, 0), (47961, 0), (23281, 0), (20718, 0), (20718, 0), (20718, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 49377155414), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 48286160349), (715638, 0), (715638, 82288095647), (715638, 0), (308360, 0), (308360, 0), (201464, 0), (180259, 0), (180259, 0), (180259, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 619344005668), (43125, 0), (43125, 0)]⟩
private def syn_29_29_9_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_29_29_9_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨258199, (71839327228828376441 / 2148739527475200 : ℚ), 175383626893⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_29_29_9_pointwise : syn_29_29_9.Pointwise :=
  pointwise_of_checked syn_29_29_9 syn_29_29_9_chTab syn_29_29_9_chRun syn_29_29_9_frame syn_29_29_9_v0 syn_29_29_9_rest 239381137549347125
    (by decide +kernel) (by decide +kernel) (by rw [syn_29_29_9_seedLimit_eq]; decide +kernel)

private theorem syn_29_29_9_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_29_29_9.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_29_29_9.movingShape j) (WideData.reserve j) true k) ≤
      syn_29_29_9.history (i.val + 1) k :=
  history_step_of_fast syn_29_29_9 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_29_29_9_valid : syn_29_29_9.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_29_29_9_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_29_29_9_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_29_29_9 _ syn_29_29_9_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_29_29_9_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_29_29_9_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_29_29_9

section Prof_syn_31_15_13
def syn_31_15_13 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 6880⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 59968⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 131342, 712448, 4096576],
    ![9859, 131342, 712448, 2968729],
    ![9859, 125466, 712448, 2968729],
    ![3187, 38819, 307785, 1456849],
    ![2580, 38819, 307785, 1456849],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (268585224 / 52441 : ℚ), 46345, 266695],
    ![(215629994 / 786615 : ℚ), (268585224 / 52441 : ℚ), 46345, 266695]
  ]
  degreeRates := [331952669, 215838612, 431677224, 426529848, 156035954, 94701006, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 32265306, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 98575784, 276657528, 234166748, 151532438]
  heightRates := [1038994, 1732855, 765090, 779228, 2471927, 4187453, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 12686893, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4023559, 1312609, 1581835, 2546968]
  retainedCredit := ![51521028920000, 2915295110688, 776854338624, 4441792680]
  lossCap := 298083627926970076
  prefixCap := 300225123676093622
  degCap := 274
  widCap := 5121

private def syn_31_15_13_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6880, 438, 127, 0],
  ![6880, 438, 127, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![13760, 876, 254, 0],
  ![15666, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![59968, 3228, 936, 0],
  ![179904, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_15_13_seedTab (i : ℕ) : Mass := syn_31_15_13_seedTabList.getD i (fun _ => 0)
private theorem syn_31_15_13_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_15_13.cutWeight 0) i k = syn_31_15_13_seedTab i k :=
  running_eq_table_fast 25 (syn_31_15_13.cutWeight 0) syn_31_15_13_seedTab (by decide) (by decide +kernel)
theorem syn_31_15_13_seedLimit_eq : syn_31_15_13.seedLimit = (703762714412827 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_15_13.cutWeight 0) syn_31_15_13.history syn_31_15_13_seedTab syn_31_15_13_seedRun]
  decide +kernel

private def syn_31_15_13_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6880, 565],
  ![0, 0, 6880, 565],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 13760, 1130],
  ![0, 0, 15666, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 59968, 4164],
  ![0, 0, 179904, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_15_13_pointTab (i : ℕ) : Mass := syn_31_15_13_pointTabList.getD i (fun _ => 0)
private theorem syn_31_15_13_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_15_13.cutWeight 2) i k = syn_31_15_13_pointTab i k :=
  running_eq_table_fast 25 (syn_31_15_13.cutWeight 2) syn_31_15_13_pointTab (by decide) (by decide +kernel)
private theorem syn_31_15_13_pointLimit_eq : syn_31_15_13.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_15_13.cutWeight 2) (fun _ => syn_31_15_13.initialMass) syn_31_15_13_pointTab syn_31_15_13_pointRun]
  decide +kernel

private def syn_31_15_13_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2283834362720, 152543547742, 42157988963, 131952238],
  ![2283834362720, 152543547742, 42157988963, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 220072585],
  ![5939878602240, 388676886624, 109646014896, 627869458],
  ![5939878602240, 388676886624, 109646014896, 707679557],
  ![5939878602240, 388676886624, 109646014896, 1125967063],
  ![5939878602240, 388676886624, 109646014896, 1125967063],
  ![5939878602240, 388676886624, 109646014896, 1293140680],
  ![5939878602240, 388676886624, 109646014896, 1368501498],
  ![5939878602240, 388676886624, 109646014896, 1368501498],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 1645100121],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 2833369854],
  ![5939878602240, 388676886624, 109646014896, 3505267316],
  ![5939878602240, 559487416864, 109646014896, 3766051224],
  ![49771795917312, 2915295110688, 776854338624, 3766051224],
  ![49771795917312, 2915295110688, 776854338624, 4441792680],
  ![51521028920000, 2915295110688, 776854338624, 4441792680]
]
private def syn_31_15_13_chTab (i : ℕ) : Mass := syn_31_15_13_chTabList.getD i (fun _ => 0)
private theorem syn_31_15_13_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_15_13.chargedWeight i k = syn_31_15_13_chTab i k :=
  running_eq_table_fast 25 syn_31_15_13.chargedWeight syn_31_15_13_chTab (by decide) (by decide +kernel)

private def syn_31_15_13_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 152543547742), (131342, 0), (131342, 236133338882), (125466, 0), (38819, 0), (38819, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 170810530240), (6252, 2355807693824), ((268585224 / 52441 : ℚ), 0), ((268585224 / 52441 : ℚ), 0)], [(973837, 42157988963), (712448, 0), (712448, 67488025933), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 667208323728), (46345, 0), (46345, 0)]⟩
private def syn_31_15_13_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_15_13_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (70795003588847070133 / 1074369763737600 : ℚ), 152543547742⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_15_13_pointwise : syn_31_15_13.Pointwise :=
  pointwise_of_checked syn_31_15_13 syn_31_15_13_chTab syn_31_15_13_chRun syn_31_15_13_frame syn_31_15_13_v0 syn_31_15_13_rest 207047335713948771
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_15_13_seedLimit_eq]; decide +kernel)

private theorem syn_31_15_13_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_15_13.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_15_13.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_15_13.history (i.val + 1) k :=
  history_step_of_fast syn_31_15_13 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 82, some 78, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_15_13_valid : syn_31_15_13.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_15_13_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_15_13_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_15_13 _ syn_31_15_13_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_15_13_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_15_13_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_15_13

section Prof_syn_31_15_15
def syn_31_15_15 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 5885⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 59968⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![9859, 121641, 712448, 4096576],
    ![9859, 121641, 712448, 2968729],
    ![9859, 115737, 712448, 2968729],
    ![3187, 35668, 307785, 1456849],
    ![2580, 35668, 307785, 1456849],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (268585224 / 52441 : ℚ), 46345, 266695],
    ![(215629994 / 786615 : ℚ), (268585224 / 52441 : ℚ), 46345, 266695]
  ]
  degreeRates := [315322239, 201779869, 403559738, 398387834, 146933548, 92876577, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 31006631, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 98575784, 276657528, 234166748, 151532438]
  heightRates := [1114375, 1853097, 842318, 856523, 2623660, 4279631, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 13208911, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4023559, 1312609, 1581835, 2546968]
  retainedCredit := ![51521028920000, 2915295110688, 776854338624, 4441792680]
  lossCap := 272817558914107211
  prefixCap := 274959054663230757
  degCap := 274
  widCap := 5121

private def syn_31_15_15_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![5885, 438, 127, 0],
  ![5885, 438, 127, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![11770, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![12288, 876, 254, 0],
  ![15666, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![16625, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![59968, 3228, 936, 0],
  ![179904, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_15_15_seedTab (i : ℕ) : Mass := syn_31_15_15_seedTabList.getD i (fun _ => 0)
private theorem syn_31_15_15_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_15_15.cutWeight 0) i k = syn_31_15_15_seedTab i k :=
  running_eq_table_fast 25 (syn_31_15_15.cutWeight 0) syn_31_15_15_seedTab (by decide) (by decide +kernel)
theorem syn_31_15_15_seedLimit_eq : syn_31_15_15.seedLimit = (681884058879472 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_15_15.cutWeight 0) syn_31_15_15.history syn_31_15_15_seedTab syn_31_15_15_seedRun]
  decide +kernel

private def syn_31_15_15_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 5885, 565],
  ![0, 0, 5885, 565],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 11770, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 12288, 1130],
  ![0, 0, 15666, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 16625, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 59968, 4164],
  ![0, 0, 179904, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_15_15_pointTab (i : ℕ) : Mass := syn_31_15_15_pointTabList.getD i (fun _ => 0)
private theorem syn_31_15_15_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_15_15.cutWeight 2) i k = syn_31_15_15_pointTab i k :=
  running_eq_table_fast 25 (syn_31_15_15.cutWeight 2) syn_31_15_15_pointTab (by decide) (by decide +kernel)
private theorem syn_31_15_15_pointLimit_eq : syn_31_15_15.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_15_15.cutWeight 2) (fun _ => syn_31_15_15.initialMass) syn_31_15_15_pointTab syn_31_15_15_pointRun]
  decide +kernel

private def syn_31_15_15_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1855671376515, 144669237557, 40045924353, 141525625],
  ![1855671376515, 144669237557, 40045924353, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 235343319],
  ![4749898116260, 363432413348, 102504173452, 666409640],
  ![4749898116260, 363432413348, 102504173452, 723257639],
  ![4749898116260, 363432413348, 102504173452, 1125967063],
  ![4749898116260, 363432413348, 102504173452, 1125967063],
  ![4749898116260, 363432413348, 102504173452, 1293140680],
  ![4749898116260, 363432413348, 102504173452, 1368501498],
  ![4749898116260, 363432413348, 102504173452, 1368501498],
  ![4749898116260, 363432413348, 102504173452, 1645100121],
  ![4749898116260, 363432413348, 102504173452, 1645100121],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 1677531697],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 363432413348, 102504173452, 2833369854],
  ![4749898116260, 377598477112, 102504173452, 3505267316],
  ![5911392614912, 559487416864, 102504173452, 3766051224],
  ![49771795917312, 2915295110688, 776854338624, 3766051224],
  ![49771795917312, 2915295110688, 776854338624, 4441792680],
  ![51521028920000, 2915295110688, 776854338624, 4441792680]
]
private def syn_31_15_15_chTab (i : ℕ) : Mass := syn_31_15_15_chTabList.getD i (fun _ => 0)
private theorem syn_31_15_15_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_15_15.chargedWeight i k = syn_31_15_15_chTab i k :=
  running_eq_table_fast 25 syn_31_15_15.chargedWeight syn_31_15_15_chTab (by decide) (by decide +kernel)

private def syn_31_15_15_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 144669237557), (121641, 0), (121641, 218763175791), (115737, 0), (35668, 0), (35668, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 14166063764), (6252, 181888939752), (6252, 2355807693824), ((268585224 / 52441 : ℚ), 0), ((268585224 / 52441 : ℚ), 0)], [(973837, 40045924353), (712448, 0), (712448, 62458249099), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 674350165172), (46345, 0), (46345, 0)]⟩
private def syn_31_15_15_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_15_15_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (163274003617708836641 / 2148739527475200 : ℚ), 144669237557⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_31_15_15_pointwise : syn_31_15_15.Pointwise :=
  pointwise_of_checked syn_31_15_15 syn_31_15_15_chTab syn_31_15_15_chRun syn_31_15_15_frame syn_31_15_15_v0 syn_31_15_15_rest 195897523816940857
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_15_15_seedLimit_eq]; decide +kernel)

private theorem syn_31_15_15_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_15_15.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_15_15.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_15_15.history (i.val + 1) k :=
  history_step_of_fast syn_31_15_15 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 82, some 78, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_15_15_valid : syn_31_15_15.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_15_15_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_15_15_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_15_15 _ syn_31_15_15_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_15_15_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_15_15_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_15_15

section Prof_syn_31_28_12
def syn_31_28_12 : Profile where
  helperShape := ![⟨348, 484, 109, 7069⟩, ⟨406, 565, 127, 8401⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 214079, 979357, 5380701],
    ![9859, 146172, 712448, 4250906],
    ![9859, 146172, 712448, 3618731],
    ![9859, 140338, 712448, 3618731],
    ![3187, 43636, 307785, 1622402],
    ![2580, 43636, 307785, 1622402],
    ![2244, 21015, 182675, 703717],
    ![1820, 18888, 164310, 703717],
    ![1820, 18888, 164310, 703717],
    ![1313, 18888, 164310, 703717],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 691625],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![1265, 14568, 135286, 618904],
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [358559255, 237329691, 474659382, 469548798, 169950500, 97490049, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 34189371, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 94240864, 267064908, 219995009, 146915440]
  heightRates := [965916, 1555773, 648962, 661072, 2240073, 4069483, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 11960719, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4210683, 1361791, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2787412164846, 749918261664, 4769688456]
  lossCap := 337726001537377300
  prefixCap := 339879261355878194
  degCap := 274
  widCap := 4591

private def syn_31_28_12_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![8401, 438, 127, 0],
  ![8401, 438, 127, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 876, 254, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![16802, 1158, 338, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![23499, 1737, 507, 0],
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_31_28_12_seedTab (i : ℕ) : Mass := syn_31_28_12_seedTabList.getD i (fun _ => 0)
private theorem syn_31_28_12_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_28_12.cutWeight 0) i k = syn_31_28_12_seedTab i k :=
  running_eq_table_fast 25 (syn_31_28_12.cutWeight 0) syn_31_28_12_seedTab (by decide) (by decide +kernel)
theorem syn_31_28_12_seedLimit_eq : syn_31_28_12.seedLimit = (737603416385032 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_31_28_12.cutWeight 0) syn_31_28_12.history syn_31_28_12_seedTab syn_31_28_12_seedRun]
  decide +kernel

private def syn_31_28_12_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 8401, 565],
  ![0, 0, 8401, 565],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1130],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 16802, 1496],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 23499, 2244],
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_31_28_12_pointTab (i : ℕ) : Mass := syn_31_28_12_pointTabList.getD i (fun _ => 0)
private theorem syn_31_28_12_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_31_28_12.cutWeight 2) i k = syn_31_28_12_pointTab i k :=
  running_eq_table_fast 25 (syn_31_28_12.cutWeight 2) syn_31_28_12_pointTab (by decide) (by decide +kernel)
private theorem syn_31_28_12_pointLimit_eq : syn_31_28_12.pointLimit = 400197096892 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_31_28_12.cutWeight 2) (fun _ => syn_31_28_12.initialMass) syn_31_28_12_pointTab syn_31_28_12_pointRun]
  decide +kernel

private def syn_31_28_12_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3012256301255, 165163614006, 45537025385, 122671332],
  ![3012256301255, 165163614006, 45537025385, 197583171],
  ![7975226936364, 426705478156, 120563483028, 197583171],
  ![7975226936364, 426705478156, 120563483028, 197583171],
  ![7975226936364, 426705478156, 120563483028, 568978542],
  ![7975226936364, 426705478156, 120563483028, 687742627],
  ![7975226936364, 426705478156, 120563483028, 1125967063],
  ![7975226936364, 426705478156, 120563483028, 1125967063],
  ![7975226936364, 426705478156, 120563483028, 1293140680],
  ![7975226936364, 426705478156, 120563483028, 1368501498],
  ![7975226936364, 426705478156, 120563483028, 1368501498],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 1645100121],
  ![7975226936364, 426705478156, 120563483028, 2833369854],
  ![7975226936364, 426705478156, 120563483028, 2833369854],
  ![7975226936364, 426705478156, 120563483028, 2833369854],
  ![7975226936364, 426705478156, 120563483028, 3505267316],
  ![7975226936364, 511535118546, 120563483028, 3941199288],
  ![39449225820312, 2787412164846, 749918261664, 3941199288],
  ![40183628358913, 2787412164846, 749918261664, 4769688456],
  ![49951249600000, 2787412164846, 749918261664, 4769688456]
]
private def syn_31_28_12_chTab (i : ℕ) : Mass := syn_31_28_12_chTabList.getD i (fun _ => 0)
private theorem syn_31_28_12_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_31_28_12.chargedWeight i k = syn_31_28_12_chTab i k :=
  running_eq_table_fast 25 syn_31_28_12.chargedWeight syn_31_28_12_chTab (by decide) (by decide +kernel)

private def syn_31_28_12_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 214079, 979357, [(214079, 165163614006), (146172, 0), (146172, 261541864150), (140338, 0), (43636, 0), (43636, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 84829640390), (6252, 2275877046300), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(979357, 45537025385), (712448, 0), (712448, 75026457643), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 629354778636), (43125, 0), (43125, 0)]⟩
private def syn_31_28_12_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_31_28_12_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨266909, (5395379907154611203 / 97669978521600 : ℚ), 165163614006⟩,
  ⟨921486, 207827, (1533469451185643683916 / 2753764575 : ℚ)⟩,
  ⟨979357, 207827, (1657819156380160983116 / 2753764575 : ℚ)⟩
]
private theorem syn_31_28_12_pointwise : syn_31_28_12.Pointwise :=
  pointwise_of_checked syn_31_28_12 syn_31_28_12_chTab syn_31_28_12_chRun syn_31_28_12_frame syn_31_28_12_v0 syn_31_28_12_rest 222818141554942065
    (by decide +kernel) (by decide +kernel) (by rw [syn_31_28_12_seedLimit_eq]; decide +kernel)

private theorem syn_31_28_12_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_31_28_12.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_31_28_12.movingShape j) (WideData.reserve j) true k) ≤
      syn_31_28_12.history (i.val + 1) k :=
  history_step_of_fast syn_31_28_12 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

theorem syn_31_28_12_valid : syn_31_28_12.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_31_28_12_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_31_28_12_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_31_28_12 _ syn_31_28_12_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_31_28_12_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_31_28_12_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_31_28_12

end
end Koala6974.Band74M.WideProfiles
end Band74M

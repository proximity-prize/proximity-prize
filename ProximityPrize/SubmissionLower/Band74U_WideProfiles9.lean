import ProximityPrize.SubmissionLower.Band74U_WideShrink

namespace Band74U

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6974.Band74U.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6974.Band74U.WideShrink
  (Profile running_eq_table weightedBill_eq_of_table pointwise_of_checked
   pairedCap_le_witness fixedLimit_eq_sumNat rate_spec_of_fast running_eq_table_fast history_step_of_fast)

section Prof_pk2_29_29_29_0
def pk2_29_29_29_0 : Profile where
  helperShape := ![⟨322, 448, 101, 4774⟩, ⟨507, 706, 159, 9445⟩, ⟨507, 706, 159, 7448⟩, ⟨936, 1304, 293, 13653⟩, ⟨2163, 3015, 678, 31503⟩]
  historyTable := [
    ![16578, 203587, 922156, 4882964],
    ![12330, 169641, 759932, 4606799],
    ![12330, 169641, 759932, 3669383],
    ![12310, 163478, 759932, 3669383],
    ![3902, 50594, 323753, 1814196],
    ![3424, 50594, 323753, 1814196],
    ![1991, 19005, 168897, 656318],
    ![1430, 17572, 153871, 656318],
    ![1430, 17572, 153871, 656318],
    ![1306, 17572, 153871, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![732, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![546, 5962, 55769, 260139],
    ![383, 5962, 55769, 260139],
    ![293, 5962, 55769, 260139],
    ![293, (55755432 / 13225 : ℚ), 40822, 197581],
    ![(3488106 / 13225 : ℚ), (55755432 / 13225 : ℚ), 40822, 197581]
  ]
  degreeRates := [414564103, 330079665, 660159330, 653039208, 232012070, 104653597, 52079326, 47583723, 44728013, 87608922, 40876587, 66617847, 72347898, 38486475, 108521847, 108521847, 66617847, 39503154, 26305018, 78897084, 61290518, 64205864, 121949910, 116376320, 153547046]
  heightRates := [812093, 1044139, 445164, 452987, 1599589, 3771863, 7785458, 8538754, 9098579, 4545845, 9972671, 6044256, 5551644, 10605489, 3637285, 3637285, 6044256, 10326937, 15605875, 5073154, 6584833, 6279434, 3216030, 3372176, 2513399]
  retainedCredit := ![60036894986000, 1480999173270, 209930666940, 4572670656]
  lossCap := 491563386562729477
  prefixCap := 493553263960414869
  degCap := 263
  widCap := 4215

private def pk2_29_29_29_0_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![9445, 547, 159, 0],
  ![9445, 547, 159, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![18890, 1094, 318, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![27306, 2022, 586, 0],
  ![30320, 2022, 586, 0],
  ![32536, 2337, 678, 0],
  ![63006, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def pk2_29_29_29_0_seedTab (i : ℕ) : Mass := pk2_29_29_29_0_seedTabList.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 0) i k = pk2_29_29_29_0_seedTab i k :=
  running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0_seedTab (by decide) (by decide +kernel)
private theorem pk2_29_29_29_0_seedLimit_eq : pk2_29_29_29_0.seedLimit = (12560892627103 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 0) pk2_29_29_29_0.history pk2_29_29_29_0_seedTab pk2_29_29_29_0_seedRun]
  decide +kernel

private def pk2_29_29_29_0_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 9445, 706],
  ![0, 0, 9445, 706],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 18890, 1412],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 27306, 2608],
  ![0, 0, 30320, 2608],
  ![0, 0, 32536, 3015],
  ![0, 0, 63006, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def pk2_29_29_29_0_pointTab (i : ℕ) : Mass := pk2_29_29_29_0_pointTabList.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_29_29_29_0.cutWeight 2) i k = pk2_29_29_29_0_pointTab i k :=
  running_eq_table_fast 25 (pk2_29_29_29_0.cutWeight 2) pk2_29_29_29_0_pointTab (by decide) (by decide +kernel)
private theorem pk2_29_29_29_0_pointLimit_eq : pk2_29_29_29_0.pointLimit = 390007268920 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (pk2_29_29_29_0.cutWeight 2) (fun _ => pk2_29_29_29_0.initialMass) pk2_29_29_29_0_pointTab pk2_29_29_29_0_pointRun]
  decide +kernel

private def pk2_29_29_29_0_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![3915557952835, 234436782726, 65915692377, 129122787],
  ![3915557952835, 234436782726, 65915692377, 166018101],
  ![12470409743700, 730623454980, 209930666940, 166018101],
  ![12470409743700, 730623454980, 209930666940, 166018101],
  ![12470409743700, 730623454980, 209930666940, 508669302],
  ![12470409743700, 730623454980, 209930666940, 599726217],
  ![12470409743700, 730623454980, 209930666940, 1237887822],
  ![12470409743700, 730623454980, 209930666940, 1357661886],
  ![12470409743700, 730623454980, 209930666940, 1446674061],
  ![12470409743700, 730623454980, 209930666940, 1446674061],
  ![12470409743700, 730623454980, 209930666940, 1585654689],
  ![12470409743700, 730623454980, 209930666940, 1770967008],
  ![12470409743700, 730623454980, 209930666940, 1770967008],
  ![12470409743700, 730623454980, 209930666940, 1770967008],
  ![12470409743700, 730623454980, 209930666940, 1770967008],
  ![12470409743700, 730623454980, 209930666940, 1770967008],
  ![12470409743700, 730623454980, 209930666940, 1770967008],
  ![12470409743700, 730623454980, 209930666940, 3025792541],
  ![12470409743700, 730623454980, 209930666940, 3025792541],
  ![12470409743700, 730623454980, 209930666940, 3025792541],
  ![12470409743700, 730623454980, 209930666940, 3858712138],
  ![12470409743700, 730623454980, 209930666940, 4257456252],
  ![12470409743700, 772623065520, 209930666940, 4360936680],
  ![16410457635840, 1019460201792, 209930666940, 4572670656],
  ![60036894986000, 1480999173270, 209930666940, 4572670656]
]
private def pk2_29_29_29_0_chTab (i : ℕ) : Mass := pk2_29_29_29_0_chTabList.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running pk2_29_29_29_0.chargedWeight i k = pk2_29_29_29_0_chTab i k :=
  running_eq_table_fast 25 pk2_29_29_29_0.chargedWeight pk2_29_29_29_0_chTab (by decide) (by decide +kernel)

private def pk2_29_29_29_0_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 234436782726), (169641, 0), (169641, 496186672254), (163478, 0), (50594, 0), (50594, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 41999610540), ((55755432 / 13225 : ℚ), 246837136272), ((55755432 / 13225 : ℚ), 461538971478)], [(922156, 65915692377), (759932, 0), (759932, 144014974563), (759932, 0), (323753, 0), (323753, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 0), (40822, 0), (40822, 0)]⟩
private def pk2_29_29_29_0_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def pk2_29_29_29_0_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨162224, 0, (348579269852356771916 / 2753764575 : ℚ)⟩,
  ⟨922156, 33946, (1908534084445967319116 / 2753764575 : ℚ)⟩
]
private theorem pk2_29_29_29_0_pointwise : pk2_29_29_29_0.Pointwise :=
  pointwise_of_checked pk2_29_29_29_0 pk2_29_29_29_0_chTab pk2_29_29_29_0_chRun pk2_29_29_29_0_frame pk2_29_29_29_0_v0 pk2_29_29_29_0_rest 305364876209313622
    (by decide +kernel) (by decide +kernel) (by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel)

private theorem pk2_29_29_29_0_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (pk2_29_29_29_0.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (pk2_29_29_29_0.movingShape j) (WideData.reserve j) true k) ≤
      pk2_29_29_29_0.history (i.val + 1) k :=
  history_step_of_fast pk2_29_29_29_0 [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 2, some 14, some 14, some 2, none, none, none, some 3, none, none, none, none, some 7, some 44, some 43, some 7, none, none, none] (by decide +kernel) i k

theorem pk2_29_29_29_0_valid : pk2_29_29_29_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := pk2_29_29_29_0_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_29_29_29_0_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast pk2_29_29_29_0 _ pk2_29_29_29_0_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := pk2_29_29_29_0_pointwise
  fee_bound := by unfold Profile.totalFee; rw [pk2_29_29_29_0_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_pk2_29_29_29_0

section Prof_h1p_raw_hvy
def h1p_raw_hvy : Profile where
  helperShape := ![⟨322, 448, 101, 8003⟩, ⟨435, 606, 130, 7133⟩, ⟨507, 706, 159, 8713⟩, ⟨936, 1304, 293, 15943⟩, ⟨2163, 3015, 678, 36773⟩]
  historyTable := [
    ![16578, 210367, 956056, 5216879],
    ![10361, 132955, 686752, 3806401],
    ![10361, 132955, 686752, 2771171],
    ![10346, 127899, 686752, 2771171],
    ![3280, 39533, 298925, 1441201],
    ![2878, 39533, 298925, 1441201],
    ![1991, 21019, 182453, 767790],
    ![1430, 19018, 165280, 767790],
    ![1430, 19018, 165280, 767790],
    ![1306, 19018, 165280, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![732, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![546, 6480, 59010, 284623],
    ![383, 6480, 59010, 284623],
    ![293, 6480, 59010, 284623],
    ![293, (60645992 / 13225 : ℚ), 43291, 219237],
    ![(3488106 / 13225 : ℚ), (60645992 / 13225 : ℚ), 43291, 219237]
  ]
  degreeRates := [342672846, 226469353, 452938706, 447911404, 162148396, 94229640, 57855003, 40739158, 49141956, 96123088, 38208874, 73626049, 80001914, 33141466, 120002871, 120002871, 73626049, 44141817, 26305018, 88156090, 65092176, 69236599, 131854058, 121452713, 156969136]
  heightRates := [1009550, 1645260, 706693, 720501, 2370078, 4211251, 6988103, 10006038, 8263994, 4127303, 10683769, 5449838, 4996684, 12345302, 3270577, 3270577, 5449838, 9219655, 15605875, 4518193, 6188389, 5806418, 2954999, 3229959, 2456378]
  retainedCredit := ![61374932176000, 1469808644320, 178794102648, 4379824404]
  lossCap := 273906031632884243
  prefixCap := 275967744252959806
  degCap := 263
  widCap := 4585

private def h1p_raw_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7133, 476, 130, 0],
  ![7133, 476, 130, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![31886, 2022, 586, 0],
  ![31886, 2022, 586, 0],
  ![36773, 2337, 678, 0],
  ![73546, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_raw_hvy_seedTab (i : ℕ) : Mass := h1p_raw_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_raw_hvy.cutWeight 0) i k = h1p_raw_hvy_seedTab i k :=
  running_eq_table_fast 25 (h1p_raw_hvy.cutWeight 0) h1p_raw_hvy_seedTab (by decide) (by decide +kernel)
private theorem h1p_raw_hvy_seedLimit_eq : h1p_raw_hvy.seedLimit = (10617433197953 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_raw_hvy.cutWeight 0) h1p_raw_hvy.history h1p_raw_hvy_seedTab h1p_raw_hvy_seedRun]
  decide +kernel

private def h1p_raw_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7133, 606],
  ![0, 0, 7133, 606],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 31886, 2608],
  ![0, 0, 31886, 2608],
  ![0, 0, 36773, 3015],
  ![0, 0, 73546, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_raw_hvy_pointTab (i : ℕ) : Mass := h1p_raw_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_raw_hvy.cutWeight 2) i k = h1p_raw_hvy_pointTab i k :=
  running_eq_table_fast 25 (h1p_raw_hvy.cutWeight 2) h1p_raw_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_raw_hvy_pointLimit_eq : h1p_raw_hvy.pointLimit = 405275676370 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_raw_hvy.cutWeight 2) (fun _ => h1p_raw_hvy.initialMass) h1p_raw_hvy_pointTab h1p_raw_hvy_pointRun]
  decide +kernel

private def h1p_raw_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2444285410518, 170313394846, 44547469980, 131241500],
  ![2444285410518, 170313394846, 44547469980, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 616220280],
  ![6461623579796, 441279330450, 117764063560, 669588909],
  ![6461623579796, 441279330450, 117764063560, 1111108377],
  ![6461623579796, 441279330450, 117764063560, 1300784940],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1388889970],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 3626395954],
  ![6461623579796, 441279330450, 117764063560, 3936751404],
  ![9697338549668, 833614223546, 178794102648, 4006978644],
  ![17126289965556, 1023132959070, 178794102648, 4379824404],
  ![61374932176000, 1469808644320, 178794102648, 4379824404]
]
private def h1p_raw_hvy_chTab (i : ℕ) : Mass := h1p_raw_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_raw_hvy.chargedWeight i k = h1p_raw_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_raw_hvy.chargedWeight h1p_raw_hvy_chTab (by decide) (by decide +kernel)

private def h1p_raw_hvy_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 210367, 956056, [(210367, 170313394846), (132955, 0), (132955, 270965935604), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 392334893096), ((60645992 / 13225 : ℚ), 189518735524), ((60645992 / 13225 : ℚ), 446675685250)], [(956056, 44547469980), (686752, 0), (686752, 73216593580), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_raw_hvy_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_raw_hvy_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨269304, (54831652539749403733 / 1074369763737600 : ℚ), 170313394846⟩,
  ⟨897046, 203887, (1489420290872402083916 / 2753764575 : ℚ)⟩,
  ⟨956056, 203887, (1616217410388713635916 / 2753764575 : ℚ)⟩
]
private theorem h1p_raw_hvy_pointwise : h1p_raw_hvy.Pointwise :=
  pointwise_of_checked h1p_raw_hvy h1p_raw_hvy_chTab h1p_raw_hvy_chRun h1p_raw_hvy_frame h1p_raw_hvy_v0 h1p_raw_hvy_rest 173787226673153567
    (by decide +kernel) (by decide +kernel) (by rw [h1p_raw_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_raw_hvy_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_raw_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_raw_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_raw_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_raw_hvy [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 3, none, none, none, none, some 7, some 43, some 41, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_raw_hvy_valid : h1p_raw_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_raw_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_raw_hvy_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_raw_hvy _ h1p_raw_hvy_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_raw_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_raw_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_raw_hvy

section Prof_h1p_raw_dp
def h1p_raw_dp : Profile where
  helperShape := ![⟨322, 448, 101, 8003⟩, ⟨435, 606, 130, 6207⟩, ⟨507, 706, 159, 7448⟩, ⟨936, 1304, 293, 13653⟩, ⟨2163, 3015, 678, 31503⟩]
  historyTable := [
    ![16578, 210367, 956056, 5216879],
    ![10361, 123926, 686752, 3806401],
    ![10361, 123926, 686752, 2414916],
    ![10346, 118844, 686752, 2414916],
    ![3280, 36652, 298925, 1441201],
    ![2878, 36652, 298925, 1441201],
    ![1991, 19005, 168897, 656318],
    ![1430, 17572, 153871, 656318],
    ![1430, 17572, 153871, 656318],
    ![1306, 17572, 153871, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![732, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![546, 5962, 55769, 260139],
    ![383, 5962, 55769, 260139],
    ![293, 5962, 55769, 260139],
    ![293, (55755432 / 13225 : ℚ), 40822, 197581],
    ![(3488106 / 13225 : ℚ), (55755432 / 13225 : ℚ), 40822, 197581]
  ]
  degreeRates := [327321618, 212577263, 425154526, 420130252, 153331124, 89013063, 52079326, 37243512, 44728013, 87608922, 36243966, 66617847, 72347898, 30104250, 108521847, 108521847, 66617847, 39503154, 26305018, 78897084, 61290518, 64205864, 121949910, 116376320, 153547046]
  heightRates := [1052855, 1759728, 783006, 796805, 2516997, 4474883, 7785458, 10965671, 9098579, 4545845, 11272031, 6044256, 5551644, 13611006, 3637285, 3637285, 6044256, 10326937, 15605875, 5073154, 6584833, 6279434, 3216030, 3372176, 2513399]
  retainedCredit := ![60036894986000, 1480999173270, 165364077960, 4572670656]
  lossCap := 246274784675954670
  prefixCap := 248336497296030233
  degCap := 263
  widCap := 4215

private def h1p_raw_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6207, 476, 130, 0],
  ![6207, 476, 130, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![27306, 2022, 586, 0],
  ![30320, 2022, 586, 0],
  ![32536, 2337, 678, 0],
  ![63006, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_raw_dp_seedTab (i : ℕ) : Mass := h1p_raw_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_raw_dp.cutWeight 0) i k = h1p_raw_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_raw_dp.cutWeight 0) h1p_raw_dp_seedTab (by decide) (by decide +kernel)
private theorem h1p_raw_dp_seedLimit_eq : h1p_raw_dp.seedLimit = (10108202628878 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_raw_dp.cutWeight 0) h1p_raw_dp.history h1p_raw_dp_seedTab h1p_raw_dp_seedRun]
  decide +kernel

private def h1p_raw_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6207, 606],
  ![0, 0, 6207, 606],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 27306, 2608],
  ![0, 0, 30320, 2608],
  ![0, 0, 32536, 3015],
  ![0, 0, 63006, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_raw_dp_pointTab (i : ℕ) : Mass := h1p_raw_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_raw_dp.cutWeight 2) i k = h1p_raw_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_raw_dp.cutWeight 2) h1p_raw_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_raw_dp_pointLimit_eq : h1p_raw_dp.pointLimit = 405275676370 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_raw_dp.cutWeight 2) (fun _ => h1p_raw_dp.initialMass) h1p_raw_dp_pointTab h1p_raw_dp_pointRun]
  decide +kernel

private def h1p_raw_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2031685282926, 162340161153, 42551810340, 136871150],
  ![2031685282926, 162340161153, 42551810340, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 654419220],
  ![5277868285764, 414467345236, 110540176760, 711506397],
  ![5277868285764, 414467345236, 110540176760, 1237887822],
  ![5277868285764, 414467345236, 110540176760, 1425537230],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1465364030],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3858712138],
  ![5277868285764, 414467345236, 110540176760, 4257456252],
  ![7683576029460, 772623065520, 165364077960, 4360936680],
  ![16410457635840, 1019460201792, 165364077960, 4572670656],
  ![60036894986000, 1480999173270, 165364077960, 4572670656]
]
private def h1p_raw_dp_chTab (i : ℕ) : Mass := h1p_raw_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_raw_dp.chargedWeight i k = h1p_raw_dp_chTab i k :=
  running_eq_table_fast 25 h1p_raw_dp.chargedWeight h1p_raw_dp_chTab (by decide) (by decide +kernel)

private def h1p_raw_dp_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 210367, 956056, [(210367, 162340161153), (123926, 0), (123926, 252127184083), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 358155720284), ((55755432 / 13225 : ℚ), 246837136272), ((55755432 / 13225 : ℚ), 461538971478)], [(956056, 42551810340), (686752, 0), (686752, 67988366420), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_raw_dp_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_raw_dp_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨269304, (131619713571478632941 / 2148739527475200 : ℚ), 162340161153⟩,
  ⟨900287, 204405, (1495271308605717053516 / 2753764575 : ℚ)⟩,
  ⟨956056, 204405, (1615104363313481482316 / 2753764575 : ℚ)⟩
]
private theorem h1p_raw_dp_pointwise : h1p_raw_dp.Pointwise :=
  pointwise_of_checked h1p_raw_dp h1p_raw_dp_chTab h1p_raw_dp_chRun h1p_raw_dp_frame h1p_raw_dp_v0 h1p_raw_dp_rest 160948435957766535
    (by decide +kernel) (by decide +kernel) (by rw [h1p_raw_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_raw_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_raw_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_raw_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_raw_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_raw_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 2, some 14, some 14, some 2, none, none, none, some 3, none, none, none, none, some 7, some 44, some 43, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_raw_dp_valid : h1p_raw_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_raw_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_raw_dp_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_raw_dp _ h1p_raw_dp_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_raw_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_raw_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_raw_dp

section Prof_h1p_na_hvy
def h1p_na_hvy : Profile where
  helperShape := ![⟨322, 448, 101, 6845⟩, ⟨435, 606, 130, 7133⟩, ⟨507, 706, 159, 8713⟩, ⟨936, 1304, 293, 15943⟩, ⟨2163, 3015, 678, 36773⟩]
  historyTable := [
    ![16578, 205735, 932896, 4988753],
    ![10361, 132955, 686752, 3806401],
    ![10361, 132955, 686752, 2771171],
    ![10346, 127899, 686752, 2771171],
    ![3280, 39533, 298925, 1441201],
    ![2878, 39533, 298925, 1441201],
    ![1991, 21019, 182453, 767790],
    ![1430, 19018, 165280, 767790],
    ![1430, 19018, 165280, 767790],
    ![1306, 19018, 165280, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![732, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![546, 6480, 59010, 284623],
    ![383, 6480, 59010, 284623],
    ![293, 6480, 59010, 284623],
    ![293, (60645992 / 13225 : ℚ), 43291, 219237],
    ![(3488106 / 13225 : ℚ), (60645992 / 13225 : ℚ), 43291, 219237]
  ]
  degreeRates := [337457214, 226469353, 452938706, 447911404, 162148396, 94229640, 57855003, 40739158, 49141956, 96123088, 38208874, 73626049, 80001914, 33141466, 120002871, 120002871, 73626049, 44141817, 26305018, 88156090, 65092176, 69236599, 131854058, 121452713, 156969136]
  heightRates := [1023875, 1645260, 706693, 720501, 2370078, 4211251, 6988103, 10006038, 8263994, 4127303, 10683769, 5449838, 4996684, 12345302, 3270577, 3270577, 5449838, 9219655, 15605875, 4518193, 6188389, 5806418, 2954999, 3229959, 2456378]
  retainedCredit := ![61374932176000, 1469808644320, 178794102648, 4379824404]
  lossCap := 271486247651920487
  prefixCap := 273498602679596704
  degCap := 263
  widCap := 4585

private def h1p_na_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7133, 476, 130, 0],
  ![7133, 476, 130, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![31886, 2022, 586, 0],
  ![31886, 2022, 586, 0],
  ![36773, 2337, 678, 0],
  ![73546, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_na_hvy_seedTab (i : ℕ) : Mass := h1p_na_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_na_hvy.cutWeight 0) i k = h1p_na_hvy_seedTab i k :=
  running_eq_table_fast 25 (h1p_na_hvy.cutWeight 0) h1p_na_hvy_seedTab (by decide) (by decide +kernel)
private theorem h1p_na_hvy_seedLimit_eq : h1p_na_hvy.seedLimit = (10548456464753 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_na_hvy.cutWeight 0) h1p_na_hvy.history h1p_na_hvy_seedTab h1p_na_hvy_seedRun]
  decide +kernel

private def h1p_na_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7133, 606],
  ![0, 0, 7133, 606],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 31886, 2608],
  ![0, 0, 31886, 2608],
  ![0, 0, 36773, 3015],
  ![0, 0, 73546, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_na_hvy_pointTab (i : ℕ) : Mass := h1p_na_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_na_hvy.cutWeight 2) i k = h1p_na_hvy_pointTab i k :=
  running_eq_table_fast 25 (h1p_na_hvy.cutWeight 2) h1p_na_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_na_hvy_pointLimit_eq : h1p_na_hvy.pointLimit = 394844516590 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_na_hvy.cutWeight 2) (fun _ => h1p_na_hvy.initialMass) h1p_na_hvy_pointTab h1p_na_hvy_pointRun]
  decide +kernel

private def h1p_na_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2407082307462, 167932934239, 43869437820, 133103750],
  ![2407082307462, 167932934239, 43869437820, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 616220280],
  ![6461623579796, 441279330450, 117764063560, 669588909],
  ![6461623579796, 441279330450, 117764063560, 1111108377],
  ![6461623579796, 441279330450, 117764063560, 1300784940],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1388889970],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 3626395954],
  ![6461623579796, 441279330450, 117764063560, 3936751404],
  ![9697338549668, 833614223546, 178794102648, 4006978644],
  ![17126289965556, 1023132959070, 178794102648, 4379824404],
  ![61374932176000, 1469808644320, 178794102648, 4379824404]
]
private def h1p_na_hvy_chTab (i : ℕ) : Mass := h1p_na_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_na_hvy.chargedWeight i k = h1p_na_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_na_hvy.chargedWeight h1p_na_hvy_chTab (by decide) (by decide +kernel)

private def h1p_na_hvy_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 205735, 932896, [(205735, 167932934239), (132955, 0), (132955, 273346396211), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 392334893096), ((60645992 / 13225 : ℚ), 189518735524), ((60645992 / 13225 : ℚ), 446675685250)], [(932896, 43869437820), (686752, 0), (686752, 73894625740), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_na_hvy_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_na_hvy_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨246144, (66453725714912772491 / 2148739527475200 : ℚ), 167932934239⟩,
  ⟨873886, 199255, (1449608444907341578316 / 2753764575 : ℚ)⟩,
  ⟨932896, 199255, (1576405564423653130316 / 2753764575 : ℚ)⟩
]
private theorem h1p_na_hvy_pointwise : h1p_na_hvy.Pointwise :=
  pointwise_of_checked h1p_na_hvy h1p_na_hvy_chTab h1p_na_hvy_chRun h1p_na_hvy_frame h1p_na_hvy_v0 h1p_na_hvy_rest 171626472152521595
    (by decide +kernel) (by decide +kernel) (by rw [h1p_na_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_na_hvy_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_na_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_na_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_na_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_na_hvy [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 3, none, none, none, none, some 7, some 43, some 41, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_na_hvy_valid : h1p_na_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_na_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_na_hvy_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_na_hvy _ h1p_na_hvy_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_na_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_na_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_na_hvy

section Prof_h1p_na_dp
def h1p_na_dp : Profile where
  helperShape := ![⟨322, 448, 101, 6845⟩, ⟨435, 606, 130, 6207⟩, ⟨507, 706, 159, 7448⟩, ⟨936, 1304, 293, 13653⟩, ⟨2163, 3015, 678, 31503⟩]
  historyTable := [
    ![16578, 205735, 932896, 4988753],
    ![10361, 123926, 686752, 3806401],
    ![10361, 123926, 686752, 2414916],
    ![10346, 118844, 686752, 2414916],
    ![3280, 36652, 298925, 1441201],
    ![2878, 36652, 298925, 1441201],
    ![1991, 19005, 168897, 656318],
    ![1430, 17572, 153871, 656318],
    ![1430, 17572, 153871, 656318],
    ![1306, 17572, 153871, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![732, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![546, 5962, 55769, 260139],
    ![383, 5962, 55769, 260139],
    ![293, 5962, 55769, 260139],
    ![293, (55755432 / 13225 : ℚ), 40822, 197581],
    ![(3488106 / 13225 : ℚ), (55755432 / 13225 : ℚ), 40822, 197581]
  ]
  degreeRates := [322105986, 212577263, 425154526, 420130252, 153331124, 89013063, 52079326, 37243512, 44728013, 87608922, 36243966, 66617847, 72347898, 30104250, 108521847, 108521847, 66617847, 39503154, 26305018, 78897084, 61290518, 64205864, 121949910, 116376320, 153547046]
  heightRates := [1079595, 1759728, 783006, 796805, 2516997, 4474883, 7785458, 10965671, 9098579, 4545845, 11272031, 6044256, 5551644, 13611006, 3637285, 3637285, 6044256, 10326937, 15605875, 5073154, 6584833, 6279434, 3216030, 3372176, 2513399]
  retainedCredit := ![60036894986000, 1480999173270, 165364077960, 4572670656]
  lossCap := 243952528091764126
  prefixCap := 245964883119440343
  degCap := 263
  widCap := 4215

private def h1p_na_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6207, 476, 130, 0],
  ![6207, 476, 130, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![27306, 2022, 586, 0],
  ![30320, 2022, 586, 0],
  ![32536, 2337, 678, 0],
  ![63006, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_na_dp_seedTab (i : ℕ) : Mass := h1p_na_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_na_dp.cutWeight 0) i k = h1p_na_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_na_dp.cutWeight 0) h1p_na_dp_seedTab (by decide) (by decide +kernel)
private theorem h1p_na_dp_seedLimit_eq : h1p_na_dp.seedLimit = (10039225895678 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_na_dp.cutWeight 0) h1p_na_dp.history h1p_na_dp_seedTab h1p_na_dp_seedRun]
  decide +kernel

private def h1p_na_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6207, 606],
  ![0, 0, 6207, 606],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 27306, 2608],
  ![0, 0, 30320, 2608],
  ![0, 0, 32536, 3015],
  ![0, 0, 63006, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_na_dp_pointTab (i : ℕ) : Mass := h1p_na_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_na_dp.cutWeight 2) i k = h1p_na_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_na_dp.cutWeight 2) h1p_na_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_na_dp_pointLimit_eq : h1p_na_dp.pointLimit = 394844516590 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_na_dp.cutWeight 2) (fun _ => h1p_na_dp.initialMass) h1p_na_dp_pointTab h1p_na_dp_pointRun]
  decide +kernel

private def h1p_na_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1999311855102, 160023495501, 41873778180, 140347350],
  ![1999311855102, 160023495501, 41873778180, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 654419220],
  ![5277868285764, 414467345236, 110540176760, 711506397],
  ![5277868285764, 414467345236, 110540176760, 1237887822],
  ![5277868285764, 414467345236, 110540176760, 1425537230],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1465364030],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3858712138],
  ![5277868285764, 414467345236, 110540176760, 4257456252],
  ![7683576029460, 772623065520, 165364077960, 4360936680],
  ![16410457635840, 1019460201792, 165364077960, 4572670656],
  ![60036894986000, 1480999173270, 165364077960, 4572670656]
]
private def h1p_na_dp_chTab (i : ℕ) : Mass := h1p_na_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_na_dp.chargedWeight i k = h1p_na_dp_chTab i k :=
  running_eq_table_fast 25 h1p_na_dp.chargedWeight h1p_na_dp_chTab (by decide) (by decide +kernel)

private def h1p_na_dp_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 205735, 932896, [(205735, 160023495501), (123926, 0), (123926, 254443849735), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 358155720284), ((55755432 / 13225 : ℚ), 246837136272), ((55755432 / 13225 : ℚ), 461538971478)], [(932896, 41873778180), (686752, 0), (686752, 68666398580), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_na_dp_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_na_dp_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨246144, (88234457919749878841 / 2148739527475200 : ℚ), 160023495501⟩,
  ⟨877127, 199773, (1455459462640656547916 / 2753764575 : ℚ)⟩,
  ⟨932896, 199773, (1575292517348420976716 / 2753764575 : ℚ)⟩
]
private theorem h1p_na_dp_pointwise : h1p_na_dp.Pointwise :=
  pointwise_of_checked h1p_na_dp h1p_na_dp_chTab h1p_na_dp_chRun h1p_na_dp_frame h1p_na_dp_v0 h1p_na_dp_rest 158854558755515931
    (by decide +kernel) (by decide +kernel) (by rw [h1p_na_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_na_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_na_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_na_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_na_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_na_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 2, some 14, some 14, some 2, none, none, none, some 3, none, none, none, none, some 7, some 44, some 43, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_na_dp_valid : h1p_na_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_na_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_na_dp_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_na_dp _ h1p_na_dp_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_na_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_na_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_na_dp

section Prof_h1p_hvy_hvy
def h1p_hvy_hvy : Profile where
  helperShape := ![⟨322, 448, 101, 5594⟩, ⟨435, 606, 130, 7133⟩, ⟨507, 706, 159, 8713⟩, ⟨936, 1304, 293, 15943⟩, ⟨2163, 3015, 678, 36773⟩]
  historyTable := [
    ![16578, 203587, 922156, 4882964],
    ![10361, 132955, 686752, 3806401],
    ![10361, 132955, 686752, 2771171],
    ![10346, 127899, 686752, 2771171],
    ![3280, 39533, 298925, 1441201],
    ![2878, 39533, 298925, 1441201],
    ![1991, 21019, 182453, 767790],
    ![1430, 19018, 165280, 767790],
    ![1430, 19018, 165280, 767790],
    ![1306, 19018, 165280, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![732, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![546, 6480, 59010, 284623],
    ![383, 6480, 59010, 284623],
    ![293, 6480, 59010, 284623],
    ![293, (60645992 / 13225 : ℚ), 43291, 219237],
    ![(3488106 / 13225 : ℚ), (60645992 / 13225 : ℚ), 43291, 219237]
  ]
  degreeRates := [335038566, 226469353, 452938706, 447911404, 162148396, 94229640, 57855003, 40739158, 49141956, 96123088, 38208874, 73626049, 80001914, 33141466, 120002871, 120002871, 73626049, 44141817, 26305018, 88156090, 65092176, 69236599, 131854058, 121452713, 156969136]
  heightRates := [1030519, 1645260, 706693, 720501, 2370078, 4211251, 6988103, 10006038, 8263994, 4127303, 10683769, 5449838, 4996684, 12345302, 3270577, 3270577, 5449838, 9219655, 15605875, 4518193, 6188389, 5806418, 2954999, 3229959, 2456378]
  retainedCredit := ![61374932176000, 1469808644320, 178794102648, 4379824404]
  lossCap := 270381975538235317
  prefixCap := 272371441941456915
  degCap := 263
  widCap := 4585

private def h1p_hvy_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7133, 476, 130, 0],
  ![7133, 476, 130, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![31886, 2022, 586, 0],
  ![31886, 2022, 586, 0],
  ![36773, 2337, 678, 0],
  ![73546, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_hvy_hvy_seedTab (i : ℕ) : Mass := h1p_hvy_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_hvy.cutWeight 0) i k = h1p_hvy_hvy_seedTab i k :=
  running_eq_table_fast 25 (h1p_hvy_hvy.cutWeight 0) h1p_hvy_hvy_seedTab (by decide) (by decide +kernel)
private theorem h1p_hvy_hvy_seedLimit_eq : h1p_hvy_hvy.seedLimit = (10516469844953 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_hvy_hvy.cutWeight 0) h1p_hvy_hvy.history h1p_hvy_hvy_seedTab h1p_hvy_hvy_seedRun]
  decide +kernel

private def h1p_hvy_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7133, 606],
  ![0, 0, 7133, 606],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 31886, 2608],
  ![0, 0, 31886, 2608],
  ![0, 0, 36773, 3015],
  ![0, 0, 73546, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_hvy_hvy_pointTab (i : ℕ) : Mass := h1p_hvy_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_hvy.cutWeight 2) i k = h1p_hvy_hvy_pointTab i k :=
  running_eq_table_fast 25 (h1p_hvy_hvy.cutWeight 2) h1p_hvy_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_hvy_hvy_pointLimit_eq : h1p_hvy_hvy.pointLimit = 390007268920 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_hvy_hvy.cutWeight 2) (fun _ => h1p_hvy_hvy.initialMass) h1p_hvy_hvy_pointTab h1p_hvy_hvy_pointRun]
  decide +kernel

private def h1p_hvy_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2389830091278, 166829049443, 43555013580, 133967470],
  ![2389830091278, 166829049443, 43555013580, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 616220280],
  ![6461623579796, 441279330450, 117764063560, 669588909],
  ![6461623579796, 441279330450, 117764063560, 1111108377],
  ![6461623579796, 441279330450, 117764063560, 1300784940],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1388889970],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 3626395954],
  ![6461623579796, 441279330450, 117764063560, 3936751404],
  ![9697338549668, 833614223546, 178794102648, 4006978644],
  ![17126289965556, 1023132959070, 178794102648, 4379824404],
  ![61374932176000, 1469808644320, 178794102648, 4379824404]
]
private def h1p_hvy_hvy_chTab (i : ℕ) : Mass := h1p_hvy_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_hvy_hvy.chargedWeight i k = h1p_hvy_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_hvy_hvy.chargedWeight h1p_hvy_hvy_chTab (by decide) (by decide +kernel)

private def h1p_hvy_hvy_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 166829049443), (132955, 0), (132955, 274450281007), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 392334893096), ((60645992 / 13225 : ℚ), 189518735524), ((60645992 / 13225 : ℚ), 446675685250)], [(922156, 43555013580), (686752, 0), (686752, 74209049980), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_hvy_hvy_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_hvy_hvy_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨235404, (46416102035935026191 / 2148739527475200 : ℚ), 166829049443⟩,
  ⟨863146, 197107, (1431146474887274659916 / 2753764575 : ℚ)⟩,
  ⟨922156, 197107, (1557943594403586211916 / 2753764575 : ℚ)⟩
]
private theorem h1p_hvy_hvy_pointwise : h1p_hvy_hvy.Pointwise :=
  pointwise_of_checked h1p_hvy_hvy h1p_hvy_hvy_chTab h1p_hvy_hvy_chRun h1p_hvy_hvy_frame h1p_hvy_hvy_v0 h1p_hvy_hvy_rest 170642608132885391
    (by decide +kernel) (by decide +kernel) (by rw [h1p_hvy_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_hvy_hvy_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_hvy_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_hvy_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_hvy_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_hvy_hvy [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 3, none, none, none, none, some 7, some 43, some 41, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_hvy_hvy_valid : h1p_hvy_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_hvy_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_hvy_hvy_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_hvy_hvy _ h1p_hvy_hvy_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_hvy_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_hvy_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_hvy_hvy

section Prof_h1p_hvy_dp
def h1p_hvy_dp : Profile where
  helperShape := ![⟨322, 448, 101, 5594⟩, ⟨435, 606, 130, 6207⟩, ⟨507, 706, 159, 7448⟩, ⟨936, 1304, 293, 13653⟩, ⟨2163, 3015, 678, 31503⟩]
  historyTable := [
    ![16578, 203587, 922156, 4882964],
    ![10361, 123926, 686752, 3806401],
    ![10361, 123926, 686752, 2414916],
    ![10346, 118844, 686752, 2414916],
    ![3280, 36652, 298925, 1441201],
    ![2878, 36652, 298925, 1441201],
    ![1991, 19005, 168897, 656318],
    ![1430, 17572, 153871, 656318],
    ![1430, 17572, 153871, 656318],
    ![1306, 17572, 153871, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![732, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![546, 5962, 55769, 260139],
    ![383, 5962, 55769, 260139],
    ![293, 5962, 55769, 260139],
    ![293, (55755432 / 13225 : ℚ), 40822, 197581],
    ![(3488106 / 13225 : ℚ), (55755432 / 13225 : ℚ), 40822, 197581]
  ]
  degreeRates := [319687338, 212577263, 425154526, 420130252, 153331124, 89013063, 52079326, 37243512, 44728013, 87608922, 36243966, 66617847, 72347898, 30104250, 108521847, 108521847, 66617847, 39503154, 26305018, 78897084, 61290518, 64205864, 121949910, 116376320, 153547046]
  heightRates := [1091996, 1759728, 783006, 796805, 2516997, 4474883, 7785458, 10965671, 9098579, 4545845, 11272031, 6044256, 5551644, 13611006, 3637285, 3637285, 6044256, 10326937, 15605875, 5073154, 6584833, 6279434, 3216030, 3372176, 2513399]
  retainedCredit := ![60036894986000, 1480999173270, 165364077960, 4572670656]
  lossCap := 242893031775088197
  prefixCap := 244882498178309795
  degCap := 263
  widCap := 4215

private def h1p_hvy_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6207, 476, 130, 0],
  ![6207, 476, 130, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![27306, 2022, 586, 0],
  ![30320, 2022, 586, 0],
  ![32536, 2337, 678, 0],
  ![63006, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_hvy_dp_seedTab (i : ℕ) : Mass := h1p_hvy_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_dp.cutWeight 0) i k = h1p_hvy_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_hvy_dp.cutWeight 0) h1p_hvy_dp_seedTab (by decide) (by decide +kernel)
private theorem h1p_hvy_dp_seedLimit_eq : h1p_hvy_dp.seedLimit = (10007239275878 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_hvy_dp.cutWeight 0) h1p_hvy_dp.history h1p_hvy_dp_seedTab h1p_hvy_dp_seedRun]
  decide +kernel

private def h1p_hvy_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6207, 606],
  ![0, 0, 6207, 606],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 27306, 2608],
  ![0, 0, 30320, 2608],
  ![0, 0, 32536, 3015],
  ![0, 0, 63006, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_hvy_dp_pointTab (i : ℕ) : Mass := h1p_hvy_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_dp.cutWeight 2) i k = h1p_hvy_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_hvy_dp.cutWeight 2) h1p_hvy_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_hvy_dp_pointLimit_eq : h1p_hvy_dp.pointLimit = 390007268920 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_hvy_dp.cutWeight 2) (fun _ => h1p_hvy_dp.initialMass) h1p_hvy_dp_pointTab h1p_hvy_dp_pointRun]
  decide +kernel

private def h1p_hvy_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1984299306966, 158949192060, 41559353940, 141959480],
  ![1984299306966, 158949192060, 41559353940, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 654419220],
  ![5277868285764, 414467345236, 110540176760, 711506397],
  ![5277868285764, 414467345236, 110540176760, 1237887822],
  ![5277868285764, 414467345236, 110540176760, 1425537230],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1465364030],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3858712138],
  ![5277868285764, 414467345236, 110540176760, 4257456252],
  ![7683576029460, 772623065520, 165364077960, 4360936680],
  ![16410457635840, 1019460201792, 165364077960, 4572670656],
  ![60036894986000, 1480999173270, 165364077960, 4572670656]
]
private def h1p_hvy_dp_chTab (i : ℕ) : Mass := h1p_hvy_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_hvy_dp.chargedWeight i k = h1p_hvy_dp_chTab i k :=
  running_eq_table_fast 25 h1p_hvy_dp.chargedWeight h1p_hvy_dp_chTab (by decide) (by decide +kernel)

private def h1p_hvy_dp_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 158949192060), (123926, 0), (123926, 255518153176), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 358155720284), ((55755432 / 13225 : ℚ), 246837136272), ((55755432 / 13225 : ℚ), 461538971478)], [(922156, 41559353940), (686752, 0), (686752, 68980822820), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_hvy_dp_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_hvy_dp_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨235404, (8514421769161579177 / 268592440934400 : ℚ), 158949192060⟩,
  ⟨866387, 197625, (1436997492620589629516 / 2753764575 : ℚ)⟩,
  ⟨922156, 197625, (1556830547328354058316 / 2753764575 : ℚ)⟩
]
private theorem h1p_hvy_dp_pointwise : h1p_hvy_dp.Pointwise :=
  pointwise_of_checked h1p_hvy_dp h1p_hvy_dp_chTab h1p_hvy_dp_chRun h1p_hvy_dp_frame h1p_hvy_dp_v0 h1p_hvy_dp_rest 157901507099320122
    (by decide +kernel) (by decide +kernel) (by rw [h1p_hvy_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_hvy_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_hvy_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_hvy_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_hvy_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_hvy_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 2, some 14, some 14, some 2, none, none, none, some 3, none, none, none, none, some 7, some 44, some 43, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_hvy_dp_valid : h1p_hvy_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_hvy_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_hvy_dp_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_hvy_dp _ h1p_hvy_dp_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_hvy_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_hvy_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_hvy_dp

section Prof_h1p_dp_hvy
def h1p_dp_hvy : Profile where
  helperShape := ![⟨322, 448, 101, 4774⟩, ⟨435, 606, 130, 7133⟩, ⟨507, 706, 159, 8713⟩, ⟨936, 1304, 293, 15943⟩, ⟨2163, 3015, 678, 36773⟩]
  historyTable := [
    ![16578, 203587, 922156, 4882964],
    ![10361, 132955, 686752, 3806401],
    ![10361, 132955, 686752, 2771171],
    ![10346, 127899, 686752, 2771171],
    ![3280, 39533, 298925, 1441201],
    ![2878, 39533, 298925, 1441201],
    ![1991, 21019, 182453, 767790],
    ![1430, 19018, 165280, 767790],
    ![1430, 19018, 165280, 767790],
    ![1306, 19018, 165280, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![732, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![546, 6480, 59010, 284623],
    ![383, 6480, 59010, 284623],
    ![293, 6480, 59010, 284623],
    ![293, (60645992 / 13225 : ℚ), 43291, 219237],
    ![(3488106 / 13225 : ℚ), (60645992 / 13225 : ℚ), 43291, 219237]
  ]
  degreeRates := [335038566, 226469353, 452938706, 447911404, 162148396, 94229640, 57855003, 40739158, 49141956, 96123088, 38208874, 73626049, 80001914, 33141466, 120002871, 120002871, 73626049, 44141817, 26305018, 88156090, 65092176, 69236599, 131854058, 121452713, 156969136]
  heightRates := [1030519, 1645260, 706693, 720501, 2370078, 4211251, 6988103, 10006038, 8263994, 4127303, 10683769, 5449838, 4996684, 12345302, 3270577, 3270577, 5449838, 9219655, 15605875, 4518193, 6188389, 5806418, 2954999, 3229959, 2456378]
  retainedCredit := ![61374932176000, 1469808644320, 178794102648, 4379824404]
  lossCap := 270381975538235317
  prefixCap := 272371441941456915
  degCap := 263
  widCap := 4585

private def h1p_dp_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7133, 476, 130, 0],
  ![7133, 476, 130, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![31886, 2022, 586, 0],
  ![31886, 2022, 586, 0],
  ![36773, 2337, 678, 0],
  ![73546, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_dp_hvy_seedTab (i : ℕ) : Mass := h1p_dp_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_dp_hvy.cutWeight 0) i k = h1p_dp_hvy_seedTab i k :=
  running_eq_table_fast 25 (h1p_dp_hvy.cutWeight 0) h1p_dp_hvy_seedTab (by decide) (by decide +kernel)
private theorem h1p_dp_hvy_seedLimit_eq : h1p_dp_hvy.seedLimit = (10516469844953 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_dp_hvy.cutWeight 0) h1p_dp_hvy.history h1p_dp_hvy_seedTab h1p_dp_hvy_seedRun]
  decide +kernel

private def h1p_dp_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7133, 606],
  ![0, 0, 7133, 606],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 31886, 2608],
  ![0, 0, 31886, 2608],
  ![0, 0, 36773, 3015],
  ![0, 0, 73546, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_dp_hvy_pointTab (i : ℕ) : Mass := h1p_dp_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_dp_hvy.cutWeight 2) i k = h1p_dp_hvy_pointTab i k :=
  running_eq_table_fast 25 (h1p_dp_hvy.cutWeight 2) h1p_dp_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_dp_hvy_pointLimit_eq : h1p_dp_hvy.pointLimit = 390007268920 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_dp_hvy.cutWeight 2) (fun _ => h1p_dp_hvy.initialMass) h1p_dp_hvy_pointTab h1p_dp_hvy_pointRun]
  decide +kernel

private def h1p_dp_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2389830091278, 166829049443, 43555013580, 133967470],
  ![2389830091278, 166829049443, 43555013580, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 616220280],
  ![6461623579796, 441279330450, 117764063560, 669588909],
  ![6461623579796, 441279330450, 117764063560, 1111108377],
  ![6461623579796, 441279330450, 117764063560, 1300784940],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1388889970],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 3626395954],
  ![6461623579796, 441279330450, 117764063560, 3936751404],
  ![9697338549668, 833614223546, 178794102648, 4006978644],
  ![17126289965556, 1023132959070, 178794102648, 4379824404],
  ![61374932176000, 1469808644320, 178794102648, 4379824404]
]
private def h1p_dp_hvy_chTab (i : ℕ) : Mass := h1p_dp_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_dp_hvy.chargedWeight i k = h1p_dp_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_dp_hvy.chargedWeight h1p_dp_hvy_chTab (by decide) (by decide +kernel)

private def h1p_dp_hvy_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 166829049443), (132955, 0), (132955, 274450281007), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 392334893096), ((60645992 / 13225 : ℚ), 189518735524), ((60645992 / 13225 : ℚ), 446675685250)], [(922156, 43555013580), (686752, 0), (686752, 74209049980), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_dp_hvy_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_dp_hvy_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨235404, (46416102035935026191 / 2148739527475200 : ℚ), 166829049443⟩,
  ⟨863146, 197107, (1431146474887274659916 / 2753764575 : ℚ)⟩,
  ⟨922156, 197107, (1557943594403586211916 / 2753764575 : ℚ)⟩
]
private theorem h1p_dp_hvy_pointwise : h1p_dp_hvy.Pointwise :=
  pointwise_of_checked h1p_dp_hvy h1p_dp_hvy_chTab h1p_dp_hvy_chRun h1p_dp_hvy_frame h1p_dp_hvy_v0 h1p_dp_hvy_rest 170642608132885391
    (by decide +kernel) (by decide +kernel) (by rw [h1p_dp_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_dp_hvy_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_dp_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_dp_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_dp_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_dp_hvy [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 3, none, none, none, none, some 7, some 43, some 41, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_dp_hvy_valid : h1p_dp_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_dp_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_dp_hvy_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_dp_hvy _ h1p_dp_hvy_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_dp_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_dp_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_dp_hvy

section Prof_h1p_dp_dp
def h1p_dp_dp : Profile where
  helperShape := ![⟨322, 448, 101, 4774⟩, ⟨435, 606, 130, 6207⟩, ⟨507, 706, 159, 7448⟩, ⟨936, 1304, 293, 13653⟩, ⟨2163, 3015, 678, 31503⟩]
  historyTable := [
    ![16578, 203587, 922156, 4882964],
    ![10361, 123926, 686752, 3806401],
    ![10361, 123926, 686752, 2414916],
    ![10346, 118844, 686752, 2414916],
    ![3280, 36652, 298925, 1441201],
    ![2878, 36652, 298925, 1441201],
    ![1991, 19005, 168897, 656318],
    ![1430, 17572, 153871, 656318],
    ![1430, 17572, 153871, 656318],
    ![1306, 17572, 153871, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![732, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![546, 5962, 55769, 260139],
    ![383, 5962, 55769, 260139],
    ![293, 5962, 55769, 260139],
    ![293, (55755432 / 13225 : ℚ), 40822, 197581],
    ![(3488106 / 13225 : ℚ), (55755432 / 13225 : ℚ), 40822, 197581]
  ]
  degreeRates := [319687338, 212577263, 425154526, 420130252, 153331124, 89013063, 52079326, 37243512, 44728013, 87608922, 36243966, 66617847, 72347898, 30104250, 108521847, 108521847, 66617847, 39503154, 26305018, 78897084, 61290518, 64205864, 121949910, 116376320, 153547046]
  heightRates := [1091996, 1759728, 783006, 796805, 2516997, 4474883, 7785458, 10965671, 9098579, 4545845, 11272031, 6044256, 5551644, 13611006, 3637285, 3637285, 6044256, 10326937, 15605875, 5073154, 6584833, 6279434, 3216030, 3372176, 2513399]
  retainedCredit := ![60036894986000, 1480999173270, 165364077960, 4572670656]
  lossCap := 242893031775088197
  prefixCap := 244882498178309795
  degCap := 263
  widCap := 4215

private def h1p_dp_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6207, 476, 130, 0],
  ![6207, 476, 130, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![27306, 2022, 586, 0],
  ![30320, 2022, 586, 0],
  ![32536, 2337, 678, 0],
  ![63006, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_dp_dp_seedTab (i : ℕ) : Mass := h1p_dp_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_dp_dp.cutWeight 0) i k = h1p_dp_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_dp_dp.cutWeight 0) h1p_dp_dp_seedTab (by decide) (by decide +kernel)
private theorem h1p_dp_dp_seedLimit_eq : h1p_dp_dp.seedLimit = (10007239275878 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_dp_dp.cutWeight 0) h1p_dp_dp.history h1p_dp_dp_seedTab h1p_dp_dp_seedRun]
  decide +kernel

private def h1p_dp_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6207, 606],
  ![0, 0, 6207, 606],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 27306, 2608],
  ![0, 0, 30320, 2608],
  ![0, 0, 32536, 3015],
  ![0, 0, 63006, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_dp_dp_pointTab (i : ℕ) : Mass := h1p_dp_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_dp_dp.cutWeight 2) i k = h1p_dp_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_dp_dp.cutWeight 2) h1p_dp_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_dp_dp_pointLimit_eq : h1p_dp_dp.pointLimit = 390007268920 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_dp_dp.cutWeight 2) (fun _ => h1p_dp_dp.initialMass) h1p_dp_dp_pointTab h1p_dp_dp_pointRun]
  decide +kernel

private def h1p_dp_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![1984299306966, 158949192060, 41559353940, 141959480],
  ![1984299306966, 158949192060, 41559353940, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 654419220],
  ![5277868285764, 414467345236, 110540176760, 711506397],
  ![5277868285764, 414467345236, 110540176760, 1237887822],
  ![5277868285764, 414467345236, 110540176760, 1425537230],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1465364030],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3858712138],
  ![5277868285764, 414467345236, 110540176760, 4257456252],
  ![7683576029460, 772623065520, 165364077960, 4360936680],
  ![16410457635840, 1019460201792, 165364077960, 4572670656],
  ![60036894986000, 1480999173270, 165364077960, 4572670656]
]
private def h1p_dp_dp_chTab (i : ℕ) : Mass := h1p_dp_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_dp_dp.chargedWeight i k = h1p_dp_dp_chTab i k :=
  running_eq_table_fast 25 h1p_dp_dp.chargedWeight h1p_dp_dp_chTab (by decide) (by decide +kernel)

private def h1p_dp_dp_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 158949192060), (123926, 0), (123926, 255518153176), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 358155720284), ((55755432 / 13225 : ℚ), 246837136272), ((55755432 / 13225 : ℚ), 461538971478)], [(922156, 41559353940), (686752, 0), (686752, 68980822820), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_dp_dp_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_dp_dp_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨235404, (8514421769161579177 / 268592440934400 : ℚ), 158949192060⟩,
  ⟨866387, 197625, (1436997492620589629516 / 2753764575 : ℚ)⟩,
  ⟨922156, 197625, (1556830547328354058316 / 2753764575 : ℚ)⟩
]
private theorem h1p_dp_dp_pointwise : h1p_dp_dp.Pointwise :=
  pointwise_of_checked h1p_dp_dp h1p_dp_dp_chTab h1p_dp_dp_chRun h1p_dp_dp_frame h1p_dp_dp_v0 h1p_dp_dp_rest 157901507099320122
    (by decide +kernel) (by decide +kernel) (by rw [h1p_dp_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_dp_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_dp_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_dp_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_dp_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_dp_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 2, some 14, some 14, some 2, none, none, none, some 3, none, none, none, none, some 7, some 44, some 43, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_dp_dp_valid : h1p_dp_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_dp_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_dp_dp_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_dp_dp _ h1p_dp_dp_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_dp_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_dp_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_dp_dp

section Prof_h1p_k0_hvy
def h1p_k0_hvy : Profile where
  helperShape := ![⟨435, 606, 130, 8003⟩, ⟨435, 606, 130, 7133⟩, ⟨507, 706, 159, 8713⟩, ⟨936, 1304, 293, 15943⟩, ⟨2163, 3015, 678, 36773⟩]
  historyTable := [
    ![16806, 210958, 964921, 5216879],
    ![10361, 132955, 686752, 3806401],
    ![10361, 132955, 686752, 2771171],
    ![10346, 127899, 686752, 2771171],
    ![3280, 39533, 298925, 1441201],
    ![2878, 39533, 298925, 1441201],
    ![1991, 21019, 182453, 767790],
    ![1430, 19018, 165280, 767790],
    ![1430, 19018, 165280, 767790],
    ![1306, 19018, 165280, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 767790],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![1158, 14797, 137216, 636007],
    ![732, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![728, 7954, 83379, 321057],
    ![546, 6480, 59010, 284623],
    ![383, 6480, 59010, 284623],
    ![293, 6480, 59010, 284623],
    ![293, (60645992 / 13225 : ℚ), 43291, 219237],
    ![(3488106 / 13225 : ℚ), (60645992 / 13225 : ℚ), 43291, 219237]
  ]
  degreeRates := [345732936, 226469353, 452938706, 447911404, 162148396, 94229640, 57855003, 40739158, 49141956, 96123088, 38208874, 73626049, 80001914, 33141466, 120002871, 120002871, 73626049, 44141817, 26305018, 88156090, 65092176, 69236599, 131854058, 121452713, 156969136]
  heightRates := [1001145, 1645260, 706693, 720501, 2370078, 4211251, 6988103, 10006038, 8263994, 4127303, 10683769, 5449838, 4996684, 12345302, 3270577, 3270577, 5449838, 9219655, 15605875, 4518193, 6188389, 5806418, 2954999, 3229959, 2456378]
  retainedCredit := ![61374932176000, 1469808644320, 178794102648, 4379824404]
  lossCap := 275317636882856298
  prefixCap := 277398265196525461
  degCap := 263
  widCap := 4585

private def h1p_k0_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7133, 476, 130, 0],
  ![7133, 476, 130, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![14266, 952, 260, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![17426, 1094, 318, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![26139, 1641, 477, 0],
  ![31886, 2022, 586, 0],
  ![31886, 2022, 586, 0],
  ![36773, 2337, 678, 0],
  ![73546, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_k0_hvy_seedTab (i : ℕ) : Mass := h1p_k0_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_k0_hvy.cutWeight 0) i k = h1p_k0_hvy_seedTab i k :=
  running_eq_table_fast 25 (h1p_k0_hvy.cutWeight 0) h1p_k0_hvy_seedTab (by decide) (by decide +kernel)
private theorem h1p_k0_hvy_seedLimit_eq : h1p_k0_hvy.seedLimit = (10657902888203 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_k0_hvy.cutWeight 0) h1p_k0_hvy.history h1p_k0_hvy_seedTab h1p_k0_hvy_seedRun]
  decide +kernel

private def h1p_k0_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7133, 606],
  ![0, 0, 7133, 606],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 14266, 1212],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 17426, 1412],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 26139, 2118],
  ![0, 0, 31886, 2608],
  ![0, 0, 31886, 2608],
  ![0, 0, 36773, 3015],
  ![0, 0, 73546, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_k0_hvy_pointTab (i : ℕ) : Mass := h1p_k0_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_k0_hvy.cutWeight 2) i k = h1p_k0_hvy_pointTab i k :=
  running_eq_table_fast 25 (h1p_k0_hvy.cutWeight 2) h1p_k0_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_k0_hvy_pointLimit_eq : h1p_k0_hvy.pointLimit = 408741891370 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_k0_hvy.cutWeight 2) (fun _ => h1p_k0_hvy.initialMass) h1p_k0_hvy_pointTab h1p_k0_hvy_pointRun]
  decide +kernel

private def h1p_k0_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2466113032488, 171710044821, 44945281680, 130148850],
  ![2466113032488, 171710044821, 44945281680, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 213883800],
  ![6461623579796, 441279330450, 117764063560, 616220280],
  ![6461623579796, 441279330450, 117764063560, 669588909],
  ![6461623579796, 441279330450, 117764063560, 1111108377],
  ![6461623579796, 441279330450, 117764063560, 1300784940],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1313975046],
  ![6461623579796, 441279330450, 117764063560, 1388889970],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1596802534],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 1604889260],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 2701358915],
  ![6461623579796, 441279330450, 117764063560, 3626395954],
  ![6461623579796, 441279330450, 117764063560, 3936751404],
  ![9697338549668, 833614223546, 178794102648, 4006978644],
  ![17126289965556, 1023132959070, 178794102648, 4379824404],
  ![61374932176000, 1469808644320, 178794102648, 4379824404]
]
private def h1p_k0_hvy_chTab (i : ℕ) : Mass := h1p_k0_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_k0_hvy.chargedWeight i k = h1p_k0_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_k0_hvy.chargedWeight h1p_k0_hvy_chTab (by decide) (by decide +kernel)

private def h1p_k0_hvy_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 210958, 964921, [(210958, 171710044821), (132955, 0), (132955, 269569285629), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 392334893096), ((60645992 / 13225 : ℚ), 189518735524), ((60645992 / 13225 : ℚ), 446675685250)], [(964921, 44945281680), (686752, 0), (686752, 72818781880), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_k0_hvy_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_k0_hvy_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨278169, (124865835765736819841 / 2148739527475200 : ℚ), 171710044821⟩,
  ⟨905911, 204478, (1507198961722731888716 / 2753764575 : ℚ)⟩,
  ⟨964921, 204478, (1633996081239043440716 / 2753764575 : ℚ)⟩
]
private theorem h1p_k0_hvy_pointwise : h1p_k0_hvy.Pointwise :=
  pointwise_of_checked h1p_k0_hvy h1p_k0_hvy_chTab h1p_k0_hvy_chRun h1p_k0_hvy_frame h1p_k0_hvy_v0 h1p_k0_hvy_rest 174502396981657478
    (by decide +kernel) (by decide +kernel) (by rw [h1p_k0_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_k0_hvy_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_k0_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_k0_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_k0_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_k0_hvy [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 3, none, none, none, none, some 7, some 43, some 41, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_k0_hvy_valid : h1p_k0_hvy.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_k0_hvy_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_k0_hvy_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_k0_hvy _ h1p_k0_hvy_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_k0_hvy_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_k0_hvy_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_k0_hvy

section Prof_h1p_k0_dp
def h1p_k0_dp : Profile where
  helperShape := ![⟨435, 606, 130, 8003⟩, ⟨435, 606, 130, 6207⟩, ⟨507, 706, 159, 7448⟩, ⟨936, 1304, 293, 13653⟩, ⟨2163, 3015, 678, 31503⟩]
  historyTable := [
    ![16806, 210958, 964921, 5216879],
    ![10361, 123926, 686752, 3806401],
    ![10361, 123926, 686752, 2414916],
    ![10346, 118844, 686752, 2414916],
    ![3280, 36652, 298925, 1441201],
    ![2878, 36652, 298925, 1441201],
    ![1991, 19005, 168897, 656318],
    ![1430, 17572, 153871, 656318],
    ![1430, 17572, 153871, 656318],
    ![1306, 17572, 153871, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 656318],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![1158, 13629, 126378, 586645],
    ![732, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![728, 7227, 75777, 317935],
    ![546, 5962, 55769, 260139],
    ![383, 5962, 55769, 260139],
    ![293, 5962, 55769, 260139],
    ![293, (55755432 / 13225 : ℚ), 40822, 197581],
    ![(3488106 / 13225 : ℚ), (55755432 / 13225 : ℚ), 40822, 197581]
  ]
  degreeRates := [330170580, 212577263, 425154526, 420130252, 153331124, 89013063, 52079326, 37243512, 44728013, 87608922, 36243966, 66617847, 72347898, 30104250, 108521847, 108521847, 66617847, 39503154, 26305018, 78897084, 61290518, 64205864, 121949910, 116376320, 153547046]
  heightRates := [1043889, 1759728, 783006, 796805, 2516997, 4474883, 7785458, 10965671, 9098579, 4545845, 11272031, 6044256, 5551644, 13611006, 3637285, 3637285, 6044256, 10326937, 15605875, 5073154, 6584833, 6279434, 3216030, 3372176, 2513399]
  retainedCredit := ![60036894986000, 1480999173270, 165364077960, 4572670656]
  lossCap := 247539705122299213
  prefixCap := 249620333435968376
  degCap := 263
  widCap := 4215

private def h1p_k0_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6207, 476, 130, 0],
  ![6207, 476, 130, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![12414, 952, 260, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![14896, 1094, 318, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![22344, 1641, 477, 0],
  ![27306, 2022, 586, 0],
  ![30320, 2022, 586, 0],
  ![32536, 2337, 678, 0],
  ![63006, 4674, 1356, 0],
  ![141012, 4674, 1356, 0],
  ![391000, 4674, 1356, 0]
]
private def h1p_k0_dp_seedTab (i : ℕ) : Mass := h1p_k0_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_k0_dp.cutWeight 0) i k = h1p_k0_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_k0_dp.cutWeight 0) h1p_k0_dp_seedTab (by decide) (by decide +kernel)
private theorem h1p_k0_dp_seedLimit_eq : h1p_k0_dp.seedLimit = (10145880151328 / 13225 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_k0_dp.cutWeight 0) h1p_k0_dp.history h1p_k0_dp_seedTab h1p_k0_dp_seedRun]
  decide +kernel

private def h1p_k0_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6207, 606],
  ![0, 0, 6207, 606],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 12414, 1212],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 14896, 1412],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 22344, 2118],
  ![0, 0, 27306, 2608],
  ![0, 0, 30320, 2608],
  ![0, 0, 32536, 3015],
  ![0, 0, 63006, 6030],
  ![0, 0, 141012, 6030],
  ![0, 0, 391000, 6030]
]
private def h1p_k0_dp_pointTab (i : ℕ) : Mass := h1p_k0_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_k0_dp.cutWeight 2) i k = h1p_k0_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_k0_dp.cutWeight 2) h1p_k0_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_k0_dp_pointLimit_eq : h1p_k0_dp.pointLimit = 408741891370 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_k0_dp.cutWeight 2) (fun _ => h1p_k0_dp.initialMass) h1p_k0_dp_pointTab h1p_k0_dp_pointRun]
  decide +kernel

private def h1p_k0_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2049368790060, 163640615103, 42922175400, 135705570],
  ![2049368790060, 163640615103, 42922175400, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 228764640],
  ![5277868285764, 414467345236, 110540176760, 654419220],
  ![5277868285764, 414467345236, 110540176760, 711506397],
  ![5277868285764, 414467345236, 110540176760, 1237887822],
  ![5277868285764, 414467345236, 110540176760, 1425537230],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1446674061],
  ![5277868285764, 414467345236, 110540176760, 1465364030],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 1770967008],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3025792541],
  ![5277868285764, 414467345236, 110540176760, 3858712138],
  ![5277868285764, 414467345236, 110540176760, 4257456252],
  ![7683576029460, 772623065520, 165364077960, 4360936680],
  ![16410457635840, 1019460201792, 165364077960, 4572670656],
  ![60036894986000, 1480999173270, 165364077960, 4572670656]
]
private def h1p_k0_dp_chTab (i : ℕ) : Mass := h1p_k0_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_k0_dp.chargedWeight i k = h1p_k0_dp_chTab i k :=
  running_eq_table_fast 25 h1p_k0_dp.chargedWeight h1p_k0_dp_chTab (by decide) (by decide +kernel)

private def h1p_k0_dp_frame : Koala6974.Band74U.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 210958, 964921, [(210958, 163640615103), (123926, 0), (123926, 250826730133), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 358155720284), ((55755432 / 13225 : ℚ), 246837136272), ((55755432 / 13225 : ℚ), 461538971478)], [(964921, 42922175400), (686752, 0), (686752, 67618001360), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_k0_dp_v0 : Koala6974.Band74U.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_k0_dp_rest : List Koala6974.Band74U.ExactRank.Vertex := [
  ⟨278169, (147087145463617459691 / 2148739527475200 : ℚ), 163640615103⟩,
  ⟨909152, 204996, (1513049979456046858316 / 2753764575 : ℚ)⟩,
  ⟨964921, 204996, (1632883034163811287116 / 2753764575 : ℚ)⟩
]
private theorem h1p_k0_dp_pointwise : h1p_k0_dp.Pointwise :=
  pointwise_of_checked h1p_k0_dp h1p_k0_dp_chTab h1p_k0_dp_chRun h1p_k0_dp_frame h1p_k0_dp_v0 h1p_k0_dp_rest 161637805978223598
    (by decide +kernel) (by decide +kernel) (by rw [h1p_k0_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_k0_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_k0_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_k0_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_k0_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_k0_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, some 0, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 2, some 14, some 14, some 2, none, none, none, some 3, none, none, none, none, some 7, some 44, some 43, some 7, none, none, none] (by decide +kernel) i k

theorem h1p_k0_dp_valid : h1p_k0_dp.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := h1p_k0_dp_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [h1p_k0_dp_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast h1p_k0_dp _ h1p_k0_dp_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := h1p_k0_dp_pointwise
  fee_bound := by unfold Profile.totalFee; rw [h1p_k0_dp_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_h1p_k0_dp

end
end Koala6974.Band74U.WideProfiles
end Band74U

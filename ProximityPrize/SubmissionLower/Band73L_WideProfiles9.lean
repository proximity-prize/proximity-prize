import ProximityPrize.SubmissionLower.Band73L_WideShrink

namespace LowBand

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6972.Band2283.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Research6970.Height2313.Lower6960.Prefix6969Main (Band)
open Koala6972.Band2283.WideShrink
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
  heightRates := [810421, 1041988, 444247, 452054, 1596294, 3764093, 7769422, 8521167, 9079838, 4536482, 9952129, 6031806, 5540209, 10583644, 3629793, 3629793, 6031806, 10305666, 15573730, 5062705, 6571270, 6266500, 3209405, 3365230, 2508222]
  retainedCredit := ![60036894986000, 1478974966270, 209930666940, 4563251880]
  lossCap := 491544275966409379
  prefixCap := 493534110371909471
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
  ![3915557952835, 234420990686, 65915692377, 128856939],
  ![3915557952835, 234420990686, 65915692377, 165676092],
  ![12470409743700, 730606132850, 209930666940, 165676092],
  ![12470409743700, 730606132850, 209930666940, 165676092],
  ![12470409743700, 730606132850, 209930666940, 507621492],
  ![12470409743700, 730606132850, 209930666940, 598490787],
  ![12470409743700, 730606132850, 209930666940, 1235338098],
  ![12470409743700, 730606132850, 209930666940, 1354865553],
  ![12470409743700, 730606132850, 209930666940, 1443694242],
  ![12470409743700, 730606132850, 209930666940, 1443694242],
  ![12470409743700, 730606132850, 209930666940, 1582388511],
  ![12470409743700, 730606132850, 209930666940, 1767319158],
  ![12470409743700, 730606132850, 209930666940, 1767319158],
  ![12470409743700, 730606132850, 209930666940, 1767319158],
  ![12470409743700, 730606132850, 209930666940, 1767319158],
  ![12470409743700, 730606132850, 209930666940, 1767319158],
  ![12470409743700, 730606132850, 209930666940, 1767319158],
  ![12470409743700, 730606132850, 209930666940, 3019560138],
  ![12470409743700, 730606132850, 209930666940, 3019560138],
  ![12470409743700, 730606132850, 209930666940, 3019560138],
  ![12470409743700, 730606132850, 209930666940, 3850764220],
  ![12470409743700, 730606132850, 209930666940, 4248687000],
  ![12470409743700, 772205650770, 209930666940, 4351953180],
  ![16410457635840, 1018480732440, 209930666940, 4563251880],
  ![60036894986000, 1478974966270, 209930666940, 4563251880]
]
private def pk2_29_29_29_0_chTab (i : ℕ) : Mass := pk2_29_29_29_0_chTabList.getD i (fun _ => 0)
private theorem pk2_29_29_29_0_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running pk2_29_29_29_0.chargedWeight i k = pk2_29_29_29_0_chTab i k :=
  running_eq_table_fast 25 pk2_29_29_29_0.chargedWeight pk2_29_29_29_0_chTab (by decide) (by decide +kernel)

private def pk2_29_29_29_0_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 234420990686), (169641, 0), (169641, 496185142164), (163478, 0), (50594, 0), (50594, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 41599517920), ((55755432 / 13225 : ℚ), 246275081670), ((55755432 / 13225 : ℚ), 460494233830)], [(922156, 65915692377), (759932, 0), (759932, 144014974563), (759932, 0), (323753, 0), (323753, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 0), (40822, 0), (40822, 0)]⟩
private def pk2_29_29_29_0_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def pk2_29_29_29_0_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨162224, 0, (1049952548633921910296 / 8311710353 : ℚ)⟩,
  ⟨598403, 33946, (3653284732239198221848 / 8311710353 : ℚ)⟩,
  ⟨753259, 33946, (4655543643428431001112 / 8311710353 : ℚ)⟩,
  ⟨768285, 33946, (4752794911700434744856 / 8311710353 : ℚ)⟩,
  ⟨795778, 33946, (4930735089964922893848 / 8311710353 : ℚ)⟩,
  ⟨846379, 33946, (5258234852099334010392 / 8311710353 : ℚ)⟩,
  ⟨866387, 33946, (5387730617811183531544 / 8311710353 : ℚ)⟩,
  ⟨881334, 33946, (5484470582330126693912 / 8311710353 : ℚ)⟩,
  ⟨922156, 33946, (5748678706474924832280 / 8311710353 : ℚ)⟩
]
private theorem pk2_29_29_29_0_pointwise : pk2_29_29_29_0.Pointwise :=
  pointwise_of_checked pk2_29_29_29_0 pk2_29_29_29_0_chTab pk2_29_29_29_0_chRun pk2_29_29_29_0_frame pk2_29_29_29_0_v0 pk2_29_29_29_0_rest 305352242142847605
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
  heightRates := [1007471, 1641871, 705238, 719017, 2365196, 4202576, 6973709, 9985428, 8246972, 4118801, 10661762, 5438612, 4986392, 12319873, 3263840, 3263840, 5438612, 9200664, 15573730, 4508886, 6175643, 5794458, 2948913, 3223306, 2451319]
  retainedCredit := ![61374932176000, 1467830575320, 178794102648, 4370802936]
  lossCap := 273885792780451456
  prefixCap := 275947463254896788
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
  ![2444285410518, 170298565339, 44547469980, 130971230],
  ![2444285410518, 170298565339, 44547469980, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 614950960],
  ![6461623579796, 441258573420, 117764063560, 668209584],
  ![6461623579796, 441258573420, 117764063560, 1108819731],
  ![6461623579796, 441258573420, 117764063560, 1298105640],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1386029060],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 3618926798],
  ![6461623579796, 441258573420, 117764063560, 3928642524],
  ![9697338549668, 833166622590, 178794102648, 3998726028],
  ![17126289965556, 1022194806234, 178794102648, 4370802936],
  ![61374932176000, 1467830575320, 178794102648, 4370802936]
]
private def h1p_raw_hvy_chTab (i : ℕ) : Mass := h1p_raw_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_raw_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_raw_hvy.chargedWeight i k = h1p_raw_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_raw_hvy.chargedWeight h1p_raw_hvy_chTab (by decide) (by decide +kernel)

private def h1p_raw_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 210367, 956056, [(210367, 170298565339), (132955, 0), (132955, 270960008081), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 391908049170), ((60645992 / 13225 : ℚ), 189028183644), ((60645992 / 13225 : ℚ), 445635769086)], [(956056, 44547469980), (686752, 0), (686752, 73216593580), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_raw_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_raw_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨269304, (327523312381000475149 / 6472199405830144 : ℚ), 170298565339⟩,
  ⟨657131, (146368971732519092411 / 1618049851457536 : ℚ), 441258573420⟩,
  ⟨773603, 203887, (3687322028914458949144 / 8311710353 : ℚ)⟩,
  ⟨790776, 203887, (3798469109310780012056 / 8311710353 : ℚ)⟩,
  ⟨818840, 203887, (3980104913435997173272 / 8311710353 : ℚ)⟩,
  ⟨872677, 203887, (4328548712847674635800 / 8311710353 : ℚ)⟩,
  ⟨897046, 203887, (4486269740168349414936 / 8311710353 : ℚ)⟩,
  ⟨912765, 203887, (4588006242628593448472 / 8311710353 : ℚ)⟩,
  ⟨956056, 203887, (4868194227106386212376 / 8311710353 : ℚ)⟩
]
private theorem h1p_raw_hvy_pointwise : h1p_raw_hvy.Pointwise :=
  pointwise_of_checked h1p_raw_hvy h1p_raw_hvy_chTab h1p_raw_hvy_chRun h1p_raw_hvy_frame h1p_raw_hvy_v0 h1p_raw_hvy_rest 173773534711809843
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
  heightRates := [1050686, 1756103, 781393, 795164, 2511813, 4465666, 7769422, 10943084, 9079838, 4536482, 11248813, 6031806, 5540209, 13582971, 3629793, 3629793, 6031806, 10305666, 15573730, 5062705, 6571270, 6266500, 3209405, 3365230, 2508222]
  retainedCredit := ![60036894986000, 1478974966270, 165364077960, 4563251880]
  lossCap := 246255316015124409
  prefixCap := 248316986489569741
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
  ![2031685282926, 162326698170, 42551810340, 136589180],
  ![2031685282926, 162326698170, 42551810340, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 653071380],
  ![5277868285764, 414447321454, 110540176760, 710040894],
  ![5277868285764, 414447321454, 110540176760, 1235338098],
  ![5277868285764, 414447321454, 110540176760, 1422600920],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1462345690],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3850764220],
  ![5277868285764, 414447321454, 110540176760, 4248687000],
  ![7683576029460, 772205650770, 165364077960, 4351953180],
  ![16410457635840, 1018480732440, 165364077960, 4563251880],
  ![60036894986000, 1478974966270, 165364077960, 4563251880]
]
private def h1p_raw_dp_chTab (i : ℕ) : Mass := h1p_raw_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_raw_dp.chargedWeight i k = h1p_raw_dp_chTab i k :=
  running_eq_table_fast 25 h1p_raw_dp.chargedWeight h1p_raw_dp_chTab (by decide) (by decide +kernel)

private def h1p_raw_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 210367, 956056, [(210367, 162326698170), (123926, 0), (123926, 252120623284), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 357758329316), ((55755432 / 13225 : ℚ), 246275081670), ((55755432 / 13225 : ℚ), 460494233830)], [(956056, 42551810340), (686752, 0), (686752, 67988366420), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_raw_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_raw_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨269304, (196891581631159287903 / 3236099702915072 : ℚ), 162326698170⟩,
  ⟨657131, (404161623736385086821 / 3236099702915072 : ℚ), 414447321454⟩,
  ⟨787159, 204405, (3771706564767672366616 / 8311710353 : ℚ)⟩,
  ⟨802185, 204405, (3868957833039676110360 / 8311710353 : ℚ)⟩,
  ⟨829678, 204405, (4046898011304164259352 / 8311710353 : ℚ)⟩,
  ⟨880279, 204405, (4374397773438575375896 / 8311710353 : ℚ)⟩,
  ⟨900287, 204405, (4503893539150424897048 / 8311710353 : ℚ)⟩,
  ⟨915234, 204405, (4600633503669368059416 / 8311710353 : ℚ)⟩,
  ⟨956056, 204405, (4864841627814166197784 / 8311710353 : ℚ)⟩
]
private theorem h1p_raw_dp_pointwise : h1p_raw_dp.Pointwise :=
  pointwise_of_checked h1p_raw_dp h1p_raw_dp_chTab h1p_raw_dp_chRun h1p_raw_dp_frame h1p_raw_dp_v0 h1p_raw_dp_rest 160935647397673277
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
  heightRates := [1021767, 1641871, 705238, 719017, 2365196, 4202576, 6973709, 9985428, 8246972, 4118801, 10661762, 5438612, 4986392, 12319873, 3263840, 3263840, 5438612, 9200664, 15573730, 4508886, 6175643, 5794458, 2948913, 3223306, 2451319]
  retainedCredit := ![61374932176000, 1467830575320, 178794102648, 4370802936]
  lossCap := 271466119632858644
  prefixCap := 273478432514904630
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
  ![2407082307462, 167917897875, 43869437820, 132829710],
  ![2407082307462, 167917897875, 43869437820, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 614950960],
  ![6461623579796, 441258573420, 117764063560, 668209584],
  ![6461623579796, 441258573420, 117764063560, 1108819731],
  ![6461623579796, 441258573420, 117764063560, 1298105640],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1386029060],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 3618926798],
  ![6461623579796, 441258573420, 117764063560, 3928642524],
  ![9697338549668, 833166622590, 178794102648, 3998726028],
  ![17126289965556, 1022194806234, 178794102648, 4370802936],
  ![61374932176000, 1467830575320, 178794102648, 4370802936]
]
private def h1p_na_hvy_chTab (i : ℕ) : Mass := h1p_na_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_na_hvy.chargedWeight i k = h1p_na_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_na_hvy.chargedWeight h1p_na_hvy_chTab (by decide) (by decide +kernel)

private def h1p_na_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 205735, 932896, [(205735, 167917897875), (132955, 0), (132955, 273340675545), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 391908049170), ((60645992 / 13225 : ℚ), 189028183644), ((60645992 / 13225 : ℚ), 445635769086)], [(932896, 43869437820), (686752, 0), (686752, 73894625740), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_na_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_na_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨246144, (197414592549553394901 / 6472199405830144 : ℚ), 167917897875⟩,
  ⟨633971, 72780, (3632146528979756971544 / 8311710353 : ℚ)⟩,
  ⟨750443, (297352439471724691643 / 1618049851457536 : ℚ), 441258573420⟩,
  ⟨767616, 199255, (3678552198719559104024 / 8311710353 : ℚ)⟩,
  ⟨795680, 199255, (3860188002844776265240 / 8311710353 : ℚ)⟩,
  ⟨849517, 199255, (4208631802256453727768 / 8311710353 : ℚ)⟩,
  ⟨873886, 199255, (4366352829577128506904 / 8311710353 : ℚ)⟩,
  ⟨889605, 199255, (4468089332037372540440 / 8311710353 : ℚ)⟩,
  ⟨932896, 199255, (4748277316515165304344 / 8311710353 : ℚ)⟩
]
private theorem h1p_na_hvy_pointwise : h1p_na_hvy.Pointwise :=
  pointwise_of_checked h1p_na_hvy h1p_na_hvy_chTab h1p_na_hvy_chRun h1p_na_hvy_frame h1p_na_hvy_v0 h1p_na_hvy_rest 171612833826401835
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
  heightRates := [1077371, 1756103, 781393, 795164, 2511813, 4465666, 7769422, 10943084, 9079838, 4536482, 11248813, 6031806, 5540209, 13582971, 3629793, 3629793, 6031806, 10305666, 15573730, 5062705, 6571270, 6266500, 3209405, 3365230, 2508222]
  retainedCredit := ![60036894986000, 1478974966270, 165364077960, 4563251880]
  lossCap := 243933149733977076
  prefixCap := 245945462616023062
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
  ![1999311855102, 160009691133, 41873778180, 140058230],
  ![1999311855102, 160009691133, 41873778180, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 653071380],
  ![5277868285764, 414447321454, 110540176760, 710040894],
  ![5277868285764, 414447321454, 110540176760, 1235338098],
  ![5277868285764, 414447321454, 110540176760, 1422600920],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1462345690],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3850764220],
  ![5277868285764, 414447321454, 110540176760, 4248687000],
  ![7683576029460, 772205650770, 165364077960, 4351953180],
  ![16410457635840, 1018480732440, 165364077960, 4563251880],
  ![60036894986000, 1478974966270, 165364077960, 4563251880]
]
private def h1p_na_dp_chTab (i : ℕ) : Mass := h1p_na_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_na_dp.chargedWeight i k = h1p_na_dp_chTab i k :=
  running_eq_table_fast 25 h1p_na_dp.chargedWeight h1p_na_dp_chTab (by decide) (by decide +kernel)

private def h1p_na_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 205735, 932896, [(205735, 160009691133), (123926, 0), (123926, 254437630321), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 357758329316), ((55755432 / 13225 : ℚ), 246275081670), ((55755432 / 13225 : ℚ), 460494233830)], [(932896, 41873778180), (686752, 0), (686752, 68666398580), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_na_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_na_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨246144, (263145316400699194827 / 6472199405830144 : ℚ), 160009691133⟩,
  ⟨633971, (329213554616872019301 / 3236099702915072 : ℚ), 414447321454⟩,
  ⟨763999, 199773, (3651789654176451458584 / 8311710353 : ℚ)⟩,
  ⟨779025, 199773, (3749040922448455202328 / 8311710353 : ℚ)⟩,
  ⟨806518, 199773, (3926981100712943351320 / 8311710353 : ℚ)⟩,
  ⟨857119, 199773, (4254480862847354467864 / 8311710353 : ℚ)⟩,
  ⟨877127, 199773, (4383976628559203989016 / 8311710353 : ℚ)⟩,
  ⟨892074, 199773, (4480716593078147151384 / 8311710353 : ℚ)⟩,
  ⟨932896, 199773, (4744924717222945289752 / 8311710353 : ℚ)⟩
]
private theorem h1p_na_dp_pointwise : h1p_na_dp.Pointwise :=
  pointwise_of_checked h1p_na_dp h1p_na_dp_chTab h1p_na_dp_chRun h1p_na_dp_frame h1p_na_dp_v0 h1p_na_dp_rest 158841804627594464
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
  heightRates := [1028396, 1641871, 705238, 719017, 2365196, 4202576, 6973709, 9985428, 8246972, 4118801, 10661762, 5438612, 4986392, 12319873, 3263840, 3263840, 5438612, 9200664, 15573730, 4508886, 6175643, 5794458, 2948913, 3223306, 2451319]
  retainedCredit := ![61374932176000, 1467830575320, 178794102648, 4370802936]
  lossCap := 270361899151132216
  prefixCap := 272351323408723583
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
  ![2389830091278, 166813906084, 43555013580, 133691480],
  ![2389830091278, 166813906084, 43555013580, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 614950960],
  ![6461623579796, 441258573420, 117764063560, 668209584],
  ![6461623579796, 441258573420, 117764063560, 1108819731],
  ![6461623579796, 441258573420, 117764063560, 1298105640],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1386029060],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 3618926798],
  ![6461623579796, 441258573420, 117764063560, 3928642524],
  ![9697338549668, 833166622590, 178794102648, 3998726028],
  ![17126289965556, 1022194806234, 178794102648, 4370802936],
  ![61374932176000, 1467830575320, 178794102648, 4370802936]
]
private def h1p_hvy_hvy_chTab (i : ℕ) : Mass := h1p_hvy_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_hvy_hvy.chargedWeight i k = h1p_hvy_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_hvy_hvy.chargedWeight h1p_hvy_hvy_chTab (by decide) (by decide +kernel)

private def h1p_hvy_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 166813906084), (132955, 0), (132955, 274444667336), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 391908049170), ((60645992 / 13225 : ℚ), 189028183644), ((60645992 / 13225 : ℚ), 445635769086)], [(922156, 43555013580), (686752, 0), (686752, 74209049980), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_hvy_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_hvy_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨235404, (34269807732454840141 / 1618049851457536 : ℚ), 166813906084⟩,
  ⟨623231, 70632, (3576537391684864374296 / 8311710353 : ℚ)⟩,
  ⟨739703, (279974584067070755003 / 1618049851457536 : ℚ), 441258573420⟩,
  ⟨756876, (307761354166151020731 / 1618049851457536 : ℚ), 441258573420⟩,
  ⟨784940, 197107, (3804578865549883667992 / 8311710353 : ℚ)⟩,
  ⟨838777, 197107, (4153022664961561130520 / 8311710353 : ℚ)⟩,
  ⟨863146, 197107, (4310743692282235909656 / 8311710353 : ℚ)⟩,
  ⟨878865, 197107, (4412480194742479943192 / 8311710353 : ℚ)⟩,
  ⟨922156, 197107, (4692668179220272707096 / 8311710353 : ℚ)⟩
]
private theorem h1p_hvy_hvy_pointwise : h1p_hvy_hvy.Pointwise :=
  pointwise_of_checked h1p_hvy_hvy h1p_hvy_hvy_chTab h1p_hvy_hvy_chRun h1p_hvy_hvy_frame h1p_hvy_hvy_v0 h1p_hvy_hvy_rest 170628994547604663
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
  heightRates := [1089746, 1756103, 781393, 795164, 2511813, 4465666, 7769422, 10943084, 9079838, 4536482, 11248813, 6031806, 5540209, 13582971, 3629793, 3629793, 6031806, 10305666, 15573730, 5062705, 6571270, 6266500, 3209405, 3365230, 2508222]
  retainedCredit := ![60036894986000, 1478974966270, 165364077960, 4563251880]
  lossCap := 242873697160164849
  prefixCap := 244863121417756216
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
  ![1984299306966, 158935226310, 41559353940, 141666980],
  ![1984299306966, 158935226310, 41559353940, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 653071380],
  ![5277868285764, 414447321454, 110540176760, 710040894],
  ![5277868285764, 414447321454, 110540176760, 1235338098],
  ![5277868285764, 414447321454, 110540176760, 1422600920],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1462345690],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3850764220],
  ![5277868285764, 414447321454, 110540176760, 4248687000],
  ![7683576029460, 772205650770, 165364077960, 4351953180],
  ![16410457635840, 1018480732440, 165364077960, 4563251880],
  ![60036894986000, 1478974966270, 165364077960, 4563251880]
]
private def h1p_hvy_dp_chTab (i : ℕ) : Mass := h1p_hvy_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_hvy_dp.chargedWeight i k = h1p_hvy_dp_chTab i k :=
  running_eq_table_fast 25 h1p_hvy_dp.chargedWeight h1p_hvy_dp_chTab (by decide) (by decide +kernel)

private def h1p_hvy_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 158935226310), (123926, 0), (123926, 255512095144), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 357758329316), ((55755432 / 13225 : ℚ), 246275081670), ((55755432 / 13225 : ℚ), 460494233830)], [(922156, 41559353940), (686752, 0), (686752, 68980822820), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_hvy_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_hvy_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨235404, (101282267587673430393 / 3236099702915072 : ℚ), 158935226310⟩,
  ⟨623231, (294457843807564146021 / 3236099702915072 : ℚ), 414447321454⟩,
  ⟨753259, 197625, (3596180516881558861336 / 8311710353 : ℚ)⟩,
  ⟨768285, 197625, (3693431785153562605080 / 8311710353 : ℚ)⟩,
  ⟨795778, 197625, (3871371963418050754072 / 8311710353 : ℚ)⟩,
  ⟨846379, 197625, (4198871725552461870616 / 8311710353 : ℚ)⟩,
  ⟨866387, 197625, (4328367491264311391768 / 8311710353 : ℚ)⟩,
  ⟨881334, 197625, (4425107455783254554136 / 8311710353 : ℚ)⟩,
  ⟨922156, 197625, (4689315579928052692504 / 8311710353 : ℚ)⟩
]
private theorem h1p_hvy_dp_pointwise : h1p_hvy_dp.Pointwise :=
  pointwise_of_checked h1p_hvy_dp h1p_hvy_dp_chTab h1p_hvy_dp_chRun h1p_hvy_dp_frame h1p_hvy_dp_v0 h1p_hvy_dp_rest 157888769767329617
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
  heightRates := [1028396, 1641871, 705238, 719017, 2365196, 4202576, 6973709, 9985428, 8246972, 4118801, 10661762, 5438612, 4986392, 12319873, 3263840, 3263840, 5438612, 9200664, 15573730, 4508886, 6175643, 5794458, 2948913, 3223306, 2451319]
  retainedCredit := ![61374932176000, 1467830575320, 178794102648, 4370802936]
  lossCap := 270361899151132216
  prefixCap := 272351323408723583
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
  ![2389830091278, 166813906084, 43555013580, 133691480],
  ![2389830091278, 166813906084, 43555013580, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 614950960],
  ![6461623579796, 441258573420, 117764063560, 668209584],
  ![6461623579796, 441258573420, 117764063560, 1108819731],
  ![6461623579796, 441258573420, 117764063560, 1298105640],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1386029060],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 3618926798],
  ![6461623579796, 441258573420, 117764063560, 3928642524],
  ![9697338549668, 833166622590, 178794102648, 3998726028],
  ![17126289965556, 1022194806234, 178794102648, 4370802936],
  ![61374932176000, 1467830575320, 178794102648, 4370802936]
]
private def h1p_dp_hvy_chTab (i : ℕ) : Mass := h1p_dp_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_dp_hvy.chargedWeight i k = h1p_dp_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_dp_hvy.chargedWeight h1p_dp_hvy_chTab (by decide) (by decide +kernel)

private def h1p_dp_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 166813906084), (132955, 0), (132955, 274444667336), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 391908049170), ((60645992 / 13225 : ℚ), 189028183644), ((60645992 / 13225 : ℚ), 445635769086)], [(922156, 43555013580), (686752, 0), (686752, 74209049980), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_dp_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_dp_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨235404, (34269807732454840141 / 1618049851457536 : ℚ), 166813906084⟩,
  ⟨623231, 70632, (3576537391684864374296 / 8311710353 : ℚ)⟩,
  ⟨739703, (279974584067070755003 / 1618049851457536 : ℚ), 441258573420⟩,
  ⟨756876, (307761354166151020731 / 1618049851457536 : ℚ), 441258573420⟩,
  ⟨784940, 197107, (3804578865549883667992 / 8311710353 : ℚ)⟩,
  ⟨838777, 197107, (4153022664961561130520 / 8311710353 : ℚ)⟩,
  ⟨863146, 197107, (4310743692282235909656 / 8311710353 : ℚ)⟩,
  ⟨878865, 197107, (4412480194742479943192 / 8311710353 : ℚ)⟩,
  ⟨922156, 197107, (4692668179220272707096 / 8311710353 : ℚ)⟩
]
private theorem h1p_dp_hvy_pointwise : h1p_dp_hvy.Pointwise :=
  pointwise_of_checked h1p_dp_hvy h1p_dp_hvy_chTab h1p_dp_hvy_chRun h1p_dp_hvy_frame h1p_dp_hvy_v0 h1p_dp_hvy_rest 170628994547604663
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
  heightRates := [1089746, 1756103, 781393, 795164, 2511813, 4465666, 7769422, 10943084, 9079838, 4536482, 11248813, 6031806, 5540209, 13582971, 3629793, 3629793, 6031806, 10305666, 15573730, 5062705, 6571270, 6266500, 3209405, 3365230, 2508222]
  retainedCredit := ![60036894986000, 1478974966270, 165364077960, 4563251880]
  lossCap := 242873697160164849
  prefixCap := 244863121417756216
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
  ![1984299306966, 158935226310, 41559353940, 141666980],
  ![1984299306966, 158935226310, 41559353940, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 653071380],
  ![5277868285764, 414447321454, 110540176760, 710040894],
  ![5277868285764, 414447321454, 110540176760, 1235338098],
  ![5277868285764, 414447321454, 110540176760, 1422600920],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1462345690],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3850764220],
  ![5277868285764, 414447321454, 110540176760, 4248687000],
  ![7683576029460, 772205650770, 165364077960, 4351953180],
  ![16410457635840, 1018480732440, 165364077960, 4563251880],
  ![60036894986000, 1478974966270, 165364077960, 4563251880]
]
private def h1p_dp_dp_chTab (i : ℕ) : Mass := h1p_dp_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_dp_dp.chargedWeight i k = h1p_dp_dp_chTab i k :=
  running_eq_table_fast 25 h1p_dp_dp.chargedWeight h1p_dp_dp_chTab (by decide) (by decide +kernel)

private def h1p_dp_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 203587, 922156, [(203587, 158935226310), (123926, 0), (123926, 255512095144), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 357758329316), ((55755432 / 13225 : ℚ), 246275081670), ((55755432 / 13225 : ℚ), 460494233830)], [(922156, 41559353940), (686752, 0), (686752, 68980822820), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_dp_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_dp_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨235404, (101282267587673430393 / 3236099702915072 : ℚ), 158935226310⟩,
  ⟨623231, (294457843807564146021 / 3236099702915072 : ℚ), 414447321454⟩,
  ⟨753259, 197625, (3596180516881558861336 / 8311710353 : ℚ)⟩,
  ⟨768285, 197625, (3693431785153562605080 / 8311710353 : ℚ)⟩,
  ⟨795778, 197625, (3871371963418050754072 / 8311710353 : ℚ)⟩,
  ⟨846379, 197625, (4198871725552461870616 / 8311710353 : ℚ)⟩,
  ⟨866387, 197625, (4328367491264311391768 / 8311710353 : ℚ)⟩,
  ⟨881334, 197625, (4425107455783254554136 / 8311710353 : ℚ)⟩,
  ⟨922156, 197625, (4689315579928052692504 / 8311710353 : ℚ)⟩
]
private theorem h1p_dp_dp_pointwise : h1p_dp_dp.Pointwise :=
  pointwise_of_checked h1p_dp_dp h1p_dp_dp_chTab h1p_dp_dp_chRun h1p_dp_dp_frame h1p_dp_dp_v0 h1p_dp_dp_rest 157888769767329617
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
  heightRates := [999083, 1641871, 705238, 719017, 2365196, 4202576, 6973709, 9985428, 8246972, 4118801, 10661762, 5438612, 4986392, 12319873, 3263840, 3263840, 5438612, 9200664, 15573730, 4508886, 6175643, 5794458, 2948913, 3223306, 2451319]
  retainedCredit := ![61374932176000, 1467830575320, 178794102648, 4370802936]
  lossCap := 275297401842063037
  prefixCap := 277377987961666813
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
  ![2466113032488, 171695336575, 44945281680, 129880790],
  ![2466113032488, 171695336575, 44945281680, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 213443230],
  ![6461623579796, 441258573420, 117764063560, 614950960],
  ![6461623579796, 441258573420, 117764063560, 668209584],
  ![6461623579796, 441258573420, 117764063560, 1108819731],
  ![6461623579796, 441258573420, 117764063560, 1298105640],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1311268548],
  ![6461623579796, 441258573420, 117764063560, 1386029060],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1593513316],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 1601583490],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 2695794552],
  ![6461623579796, 441258573420, 117764063560, 3618926798],
  ![6461623579796, 441258573420, 117764063560, 3928642524],
  ![9697338549668, 833166622590, 178794102648, 3998726028],
  ![17126289965556, 1022194806234, 178794102648, 4370802936],
  ![61374932176000, 1467830575320, 178794102648, 4370802936]
]
private def h1p_k0_hvy_chTab (i : ℕ) : Mass := h1p_k0_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_k0_hvy.chargedWeight i k = h1p_k0_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_k0_hvy.chargedWeight h1p_k0_hvy_chTab (by decide) (by decide +kernel)

private def h1p_k0_hvy_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 210958, 964921, [(210958, 171695336575), (132955, 0), (132955, 269563236845), (127899, 0), (39533, 0), (39533, 0), (21019, 0), (19018, 0), (19018, 0), (19018, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (14797, 0), (7954, 0), (7954, 0), (7954, 0), (6480, 0), (6480, 0), (6480, 391908049170), ((60645992 / 13225 : ℚ), 189028183644), ((60645992 / 13225 : ℚ), 445635769086)], [(964921, 44945281680), (686752, 0), (686752, 72818781880), (686752, 0), (298925, 0), (298925, 0), (182453, 0), (165280, 0), (165280, 0), (165280, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (137216, 0), (83379, 0), (83379, 0), (83379, 0), (59010, 0), (59010, 0), (59010, 61030039088), (43291, 0), (43291, 0)]⟩
private def h1p_k0_hvy_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_k0_hvy_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨278169, (373289802170650895401 / 6472199405830144 : ℚ), 171695336575⟩,
  ⟨665996, (160712983665690149051 / 1618049851457536 : ℚ), 441258573420⟩,
  ⟨782468, 204478, (3740873006798297560600 / 8311710353 : ℚ)⟩,
  ⟨799641, 204478, (3852020087194618623512 / 8311710353 : ℚ)⟩,
  ⟨827705, 204478, (4033655891319835784728 / 8311710353 : ℚ)⟩,
  ⟨881542, 204478, (4382099690731513247256 / 8311710353 : ℚ)⟩,
  ⟨905911, 204478, (4539820718052188026392 / 8311710353 : ℚ)⟩,
  ⟨921630, 204478, (4641557220512432059928 / 8311710353 : ℚ)⟩,
  ⟨964921, 204478, (4921745204990224823832 / 8311710353 : ℚ)⟩
]
private theorem h1p_k0_hvy_pointwise : h1p_k0_hvy.Pointwise :=
  pointwise_of_checked h1p_k0_hvy h1p_k0_hvy_chTab h1p_k0_hvy_chRun h1p_k0_hvy_frame h1p_k0_hvy_v0 h1p_k0_hvy_rest 174488705714796900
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
  heightRates := [1041739, 1756103, 781393, 795164, 2511813, 4465666, 7769422, 10943084, 9079838, 4536482, 11248813, 6031806, 5540209, 13582971, 3629793, 3629793, 6031806, 10305666, 15573730, 5062705, 6571270, 6266500, 3209405, 3365230, 2508222]
  retainedCredit := ![60036894986000, 1478974966270, 165364077960, 4563251880]
  lossCap := 247520242252671515
  prefixCap := 249600828372275291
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
  ![2049368790060, 163627270053, 42922175400, 135426070],
  ![2049368790060, 163627270053, 42922175400, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 228293390],
  ![5277868285764, 414447321454, 110540176760, 653071380],
  ![5277868285764, 414447321454, 110540176760, 710040894],
  ![5277868285764, 414447321454, 110540176760, 1235338098],
  ![5277868285764, 414447321454, 110540176760, 1422600920],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1443694242],
  ![5277868285764, 414447321454, 110540176760, 1462345690],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 1767319158],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3019560138],
  ![5277868285764, 414447321454, 110540176760, 3850764220],
  ![5277868285764, 414447321454, 110540176760, 4248687000],
  ![7683576029460, 772205650770, 165364077960, 4351953180],
  ![16410457635840, 1018480732440, 165364077960, 4563251880],
  ![60036894986000, 1478974966270, 165364077960, 4563251880]
]
private def h1p_k0_dp_chTab (i : ℕ) : Mass := h1p_k0_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_k0_dp.chargedWeight i k = h1p_k0_dp_chTab i k :=
  running_eq_table_fast 25 h1p_k0_dp.chargedWeight h1p_k0_dp_chTab (by decide) (by decide +kernel)

private def h1p_k0_dp_frame : Koala6972.Band2283.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 210958, 964921, [(210958, 163627270053), (123926, 0), (123926, 250820051401), (118844, 0), (36652, 0), (36652, 0), (19005, 0), (17572, 0), (17572, 0), (17572, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (13629, 0), (7227, 0), (7227, 0), (7227, 0), (5962, 0), (5962, 0), (5962, 357758329316), ((55755432 / 13225 : ℚ), 246275081670), ((55755432 / 13225 : ℚ), 460494233830)], [(964921, 42922175400), (686752, 0), (686752, 67618001360), (686752, 0), (298925, 0), (298925, 0), (168897, 0), (153871, 0), (153871, 0), (153871, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (126378, 0), (75777, 0), (75777, 0), (75777, 0), (55769, 0), (55769, 0), (55769, 54823901200), (40822, 0), (40822, 0)]⟩
private def h1p_k0_dp_v0 : Koala6972.Band2283.ExactRank.Vertex := ⟨0, 0, (6472222532630040 / 8311710353 : ℚ)⟩
private def h1p_k0_dp_rest : List Koala6972.Band2283.ExactRank.Vertex := [
  ⟨278169, (62907033458607285381 / 924599915118592 : ℚ), 163627270053⟩,
  ⟨665996, (432849647602727200101 / 3236099702915072 : ℚ), 414447321454⟩,
  ⟨796024, 204996, (3825257542651510978072 / 8311710353 : ℚ)⟩,
  ⟨811050, 204996, (3922508810923514721816 / 8311710353 : ℚ)⟩,
  ⟨838543, 204996, (4100448989188002870808 / 8311710353 : ℚ)⟩,
  ⟨889144, 204996, (4427948751322413987352 / 8311710353 : ℚ)⟩,
  ⟨909152, 204996, (4557444517034263508504 / 8311710353 : ℚ)⟩,
  ⟨924099, 204996, (4654184481553206670872 / 8311710353 : ℚ)⟩,
  ⟨964921, 204996, (4918392605698004809240 / 8311710353 : ℚ)⟩
]
private theorem h1p_k0_dp_pointwise : h1p_k0_dp.Pointwise :=
  pointwise_of_checked h1p_k0_dp h1p_k0_dp_chTab h1p_k0_dp_chRun h1p_k0_dp_frame h1p_k0_dp_v0 h1p_k0_dp_rest 161625019725452243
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
end Koala6972.Band2283.WideProfiles

end LowBand

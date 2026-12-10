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

section Prof_h1p_raw_dp
def h1p_raw_dp : Profile where
  helperShape := ![⟨348, 484, 109, 8205⟩, ⟨435, 606, 130, 6543⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 42224⟩]
  historyTable := [
    ![16714, 218623, 1002077, 5609037],
    ![10361, 129575, 712448, 4096576],
    ![10361, 129575, 712448, 2968729],
    ![10361, 123545, 712448, 2968729],
    ![3349, 38154, 307785, 1456849],
    ![2712, 38154, 307785, 1456849],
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
    ![298, (222646008 / 52441 : ℚ), 40887, 210337],
    ![(215629994 / 786615 : ℚ), (222646008 / 52441 : ℚ), 40887, 210337]
  ]
  degreeRates := [343694260, 222087963, 444175926, 438435366, 160171722, 95349927, 60617012, 52715148, 52960602, 97978542, 45552173, 75768304, 82413902, 32798443, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 92432156, 260794392, 210357334, 143777563]
  heightRates := [1006745, 1681362, 730761, 746528, 2403014, 4160006, 6662527, 7686777, 7651720, 4048821, 8928354, 5289711, 4849245, 12477496, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4302091, 1393939, 1778020, 2693006]
  retainedCredit := ![48884371420000, 2702105933136, 732310652736, 4992680160]
  lossCap := 306790585224313041
  prefixCap := 308992358421698267
  degCap := 274
  widCap := 4245

private def h1p_raw_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6543, 476, 130, 0],
  ![6543, 476, 130, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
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
  ![44761, 3228, 936, 0],
  ![126672, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def h1p_raw_dp_seedTab (i : ℕ) : Mass := h1p_raw_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_raw_dp.cutWeight 0) i k = h1p_raw_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_raw_dp.cutWeight 0) h1p_raw_dp_seedTab (by decide) (by decide +kernel)
theorem h1p_raw_dp_seedLimit_eq : h1p_raw_dp.seedLimit = (715438137224437 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_raw_dp.cutWeight 0) h1p_raw_dp.history h1p_raw_dp_seedTab h1p_raw_dp_seedRun]
  decide +kernel

private def h1p_raw_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6543, 606],
  ![0, 0, 6543, 606],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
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
  ![0, 0, 44761, 4164],
  ![0, 0, 126672, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def h1p_raw_dp_pointTab (i : ℕ) : Mass := h1p_raw_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_raw_dp.cutWeight 2) i k = h1p_raw_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_raw_dp.cutWeight 2) h1p_raw_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_raw_dp_pointLimit_eq : h1p_raw_dp.pointLimit = 410774270204 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_raw_dp.cutWeight 2) (fun _ => h1p_raw_dp.initialMass) h1p_raw_dp_pointTab h1p_raw_dp_pointRun]
  decide +kernel

private def h1p_raw_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2248791543180, 170185600295, 44680253800, 130876850],
  ![2248791543180, 170185600295, 44680253800, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 624783640],
  ![5812486167636, 432418219998, 115485740760, 703041014],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1293140680],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 3505267316],
  ![5812486167636, 490936894819, 115485740760, 4026757176],
  ![33035347223424, 2702105933136, 732310652736, 4026757176],
  ![38423239556438, 2702105933136, 732310652736, 4992680160],
  ![48884371420000, 2702105933136, 732310652736, 4992680160]
]
private def h1p_raw_dp_chTab (i : ℕ) : Mass := h1p_raw_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_raw_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_raw_dp.chargedWeight i k = h1p_raw_dp_chTab i k :=
  running_eq_table_fast 25 h1p_raw_dp.chargedWeight h1p_raw_dp_chTab (by decide) (by decide +kernel)

private def h1p_raw_dp_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 218623, 1002077, [(218623, 170185600295), (129575, 0), (129575, 262232619703), (123545, 0), (38154, 0), (38154, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 58518674821), (6252, 2211169038317), ((222646008 / 52441 : ℚ), 0), ((222646008 / 52441 : ℚ), 0)], [(1002077, 44680253800), (712448, 0), (712448, 70805486960), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 616824911976), (40887, 0), (40887, 0)]⟩
private def h1p_raw_dp_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_raw_dp_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨289629, (153688352082854078291 / 2148739527475200 : ℚ), 170185600295⟩,
  ⟨944206, 212371, (1572524940837032919116 / 2753764575 : ℚ)⟩,
  ⟨1002077, 212371, (1696874646031550218316 / 2753764575 : ℚ)⟩
]
private theorem h1p_raw_dp_pointwise : h1p_raw_dp.Pointwise :=
  pointwise_of_checked h1p_raw_dp h1p_raw_dp_chTab h1p_raw_dp_chRun h1p_raw_dp_frame h1p_raw_dp_v0 h1p_raw_dp_rest 216289922516803008
    (by decide +kernel) (by decide +kernel) (by rw [h1p_raw_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_raw_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_raw_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_raw_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_raw_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_raw_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 87, some 87, some 14, none, none, none] (by decide +kernel) i k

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
  helperShape := ![⟨348, 484, 109, 7069⟩, ⟨435, 606, 130, 7528⟩, ⟨537, 748, 169, 9171⟩, ⟨992, 1382, 311, 16705⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 214079, 979357, 5380701],
    ![10361, 139178, 712448, 4096576],
    ![10361, 139178, 712448, 3242686],
    ![10361, 133176, 712448, 3242686],
    ![3349, 41274, 307785, 1456849],
    ![2712, 41274, 307785, 1456849],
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
    ![784, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![549, 6778, 62861, 325797],
    ![404, 6778, 62861, 325797],
    ![298, 6778, 62861, 325797],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [355041006, 236864576, 473729152, 468015248, 169739492, 100785063, 68106839, 55659598, 59150713, 109002032, 47692775, 83843253, 91263754, 36185070, 136895631, 136895631, 83843253, 49885063, 26305018, 99369206, 75525863, 100609432, 286170612, 219995009, 146915440]
  heightRates := [975580, 1559605, 649984, 665284, 2243589, 3930112, 5909024, 7270704, 6831675, 3620579, 8518087, 4764185, 4361139, 11291119, 2844222, 2844222, 4764185, 8135273, 15605875, 3989999, 5306491, 3937541, 1263836, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2957962477512, 803567078496, 4769688456]
  lossCap := 343884509474766167
  prefixCap := 346037862444569265
  degCap := 274
  widCap := 4591

private def h1p_na_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7528, 476, 130, 0],
  ![7528, 476, 130, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![33410, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def h1p_na_hvy_seedTab (i : ℕ) : Mass := h1p_na_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_na_hvy.cutWeight 0) i k = h1p_na_hvy_seedTab i k :=
  running_eq_table_fast 25 (h1p_na_hvy.cutWeight 0) h1p_na_hvy_seedTab (by decide) (by decide +kernel)
theorem h1p_na_hvy_seedLimit_eq : h1p_na_hvy.seedLimit = (752926291930297 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_na_hvy.cutWeight 0) h1p_na_hvy.history h1p_na_hvy_seedTab h1p_na_hvy_seedRun]
  decide +kernel

private def h1p_na_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7528, 606],
  ![0, 0, 7528, 606],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 33410, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def h1p_na_hvy_pointTab (i : ℕ) : Mass := h1p_na_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_na_hvy.cutWeight 2) i k = h1p_na_hvy_pointTab i k :=
  running_eq_table_fast 25 (h1p_na_hvy.cutWeight 2) h1p_na_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_na_hvy_pointLimit_eq : h1p_na_hvy.pointLimit = 400197096892 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_na_hvy.cutWeight 2) (fun _ => h1p_na_hvy.initialMass) h1p_na_hvy_pointTab h1p_na_hvy_pointRun]
  decide +kernel

private def h1p_na_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2672748693168, 176343685096, 46155330780, 126825400],
  ![2672748693168, 176343685096, 46155330780, 202748650],
  ![7132466112512, 460776311808, 123169579520, 202748650],
  ![7132466112512, 460776311808, 123169579520, 202748650],
  ![7132466112512, 460776311808, 123169579520, 583333140],
  ![7132466112512, 460776311808, 123169579520, 664188928],
  ![7132466112512, 460776311808, 123169579520, 998625056],
  ![7132466112512, 460776311808, 123169579520, 998625056],
  ![7132466112512, 460776311808, 123169579520, 1154553075],
  ![7132466112512, 460776311808, 123169579520, 1223755702],
  ![7132466112512, 460776311808, 123169579520, 1223755702],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 3300637402],
  ![7132466112512, 518643890254, 123169579520, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 4769688456],
  ![49951249600000, 2957962477512, 803567078496, 4769688456]
]
private def h1p_na_hvy_chTab (i : ℕ) : Mass := h1p_na_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_na_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_na_hvy.chargedWeight i k = h1p_na_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_na_hvy.chargedWeight h1p_na_hvy_chTab (by decide) (by decide +kernel)

private def h1p_na_hvy_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 214079, 979357, [(214079, 176343685096), (139178, 0), (139178, 284432626712), (133176, 0), (41274, 0), (41274, 0), (23281, 0), (20718, 0), (20718, 0), (20718, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (8486, 0), (8486, 0), (8486, 0), (6778, 0), (6778, 57867578446), (6778, 2439318587258), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(979357, 46155330780), (712448, 0), (712448, 77014248740), (712448, 0), (307785, 0), (307785, 0), (201464, 0), (180259, 0), (180259, 0), (180259, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (89067, 0), (89067, 0), (89067, 0), (62861, 0), (62861, 0), (62861, 680397498976), (43125, 0), (43125, 0)]⟩
private def h1p_na_hvy_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_na_hvy_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨266909, (21977768560944452429 / 537184881868800 : ℚ), 176343685096⟩,
  ⟨916496, 207301, (1523877477934994391116 / 2753764575 : ℚ)⟩,
  ⟨979357, 207301, (1658949393371612938316 / 2753764575 : ℚ)⟩
]
private theorem h1p_na_hvy_pointwise : h1p_na_hvy.Pointwise :=
  pointwise_of_checked h1p_na_hvy h1p_na_hvy_chTab h1p_na_hvy_chRun h1p_na_hvy_frame h1p_na_hvy_v0 h1p_na_hvy_rest 237105832670655794
    (by decide +kernel) (by decide +kernel) (by rw [h1p_na_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_na_hvy_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_na_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_na_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_na_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_na_hvy [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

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
  helperShape := ![⟨348, 484, 109, 7069⟩, ⟨435, 606, 130, 6543⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 42224⟩]
  historyTable := [
    ![16714, 214079, 979357, 5380701],
    ![10361, 129575, 712448, 4096576],
    ![10361, 129575, 712448, 2968729],
    ![10361, 123545, 712448, 2968729],
    ![3349, 38154, 307785, 1456849],
    ![2712, 38154, 307785, 1456849],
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
    ![298, (222646008 / 52441 : ℚ), 40887, 210337],
    ![(215629994 / 786615 : ℚ), (222646008 / 52441 : ℚ), 40887, 210337]
  ]
  degreeRates := [338577716, 222087963, 444175926, 438435366, 160171722, 95349927, 60617012, 52715148, 52960602, 97978542, 45552173, 75768304, 82413902, 32798443, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 92432156, 260794392, 210357334, 143777563]
  heightRates := [1020798, 1681362, 730761, 746528, 2403014, 4160006, 6662527, 7686777, 7651720, 4048821, 8928354, 5289711, 4849245, 12477496, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4302091, 1393939, 1778020, 2693006]
  retainedCredit := ![48884371420000, 2702105933136, 732310652736, 4992680160]
  lossCap := 304386333636666651
  prefixCap := 306539686606469749
  degCap := 274
  widCap := 4245

private def h1p_na_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6543, 476, 130, 0],
  ![6543, 476, 130, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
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
  ![44761, 3228, 936, 0],
  ![126672, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def h1p_na_dp_seedTab (i : ℕ) : Mass := h1p_na_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_na_dp.cutWeight 0) i k = h1p_na_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_na_dp.cutWeight 0) h1p_na_dp_seedTab (by decide) (by decide +kernel)
theorem h1p_na_dp_seedLimit_eq : h1p_na_dp.seedLimit = (711413386965877 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_na_dp.cutWeight 0) h1p_na_dp.history h1p_na_dp_seedTab h1p_na_dp_seedRun]
  decide +kernel

private def h1p_na_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6543, 606],
  ![0, 0, 6543, 606],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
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
  ![0, 0, 44761, 4164],
  ![0, 0, 126672, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def h1p_na_dp_pointTab (i : ℕ) : Mass := h1p_na_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_na_dp.cutWeight 2) i k = h1p_na_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_na_dp.cutWeight 2) h1p_na_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_na_dp_pointLimit_eq : h1p_na_dp.pointLimit = 400197096892 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_na_dp.cutWeight 2) (fun _ => h1p_na_dp.initialMass) h1p_na_dp_pointTab h1p_na_dp_pointRun]
  decide +kernel

private def h1p_na_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2215313995788, 167842074130, 44015103080, 132703740],
  ![2215313995788, 167842074130, 44015103080, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 624783640],
  ![5812486167636, 432418219998, 115485740760, 703041014],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1293140680],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 3505267316],
  ![5812486167636, 490936894819, 115485740760, 4026757176],
  ![33035347223424, 2702105933136, 732310652736, 4026757176],
  ![38423239556438, 2702105933136, 732310652736, 4992680160],
  ![48884371420000, 2702105933136, 732310652736, 4992680160]
]
private def h1p_na_dp_chTab (i : ℕ) : Mass := h1p_na_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_na_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_na_dp.chargedWeight i k = h1p_na_dp_chTab i k :=
  running_eq_table_fast 25 h1p_na_dp.chargedWeight h1p_na_dp_chTab (by decide) (by decide +kernel)

private def h1p_na_dp_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 214079, 979357, [(214079, 167842074130), (129575, 0), (129575, 264576145868), (123545, 0), (38154, 0), (38154, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 58518674821), (6252, 2211169038317), ((222646008 / 52441 : ℚ), 0), ((222646008 / 52441 : ℚ), 0)], [(979357, 44015103080), (712448, 0), (712448, 71470637680), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 616824911976), (40887, 0), (40887, 0)]⟩
private def h1p_na_dp_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_na_dp_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨266909, (55661254676190069583 / 1074369763737600 : ℚ), 167842074130⟩,
  ⟨921486, 207827, (1533469451185643683916 / 2753764575 : ℚ)⟩,
  ⟨979357, 207827, (1657819156380160983116 / 2753764575 : ℚ)⟩
]
private theorem h1p_na_dp_pointwise : h1p_na_dp.Pointwise :=
  pointwise_of_checked h1p_na_dp h1p_na_dp_chTab h1p_na_dp_chRun h1p_na_dp_frame h1p_na_dp_v0 h1p_na_dp_rest 214125891734154888
    (by decide +kernel) (by decide +kernel) (by rw [h1p_na_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_na_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_na_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_na_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_na_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_na_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 87, some 87, some 14, none, none, none] (by decide +kernel) i k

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
  helperShape := ![⟨348, 484, 109, 5783⟩, ⟨435, 606, 130, 7528⟩, ⟨537, 748, 169, 9171⟩, ⟨992, 1382, 311, 16705⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![10361, 139178, 712448, 4096576],
    ![10361, 139178, 712448, 3242686],
    ![10361, 133176, 712448, 3242686],
    ![3349, 41274, 307785, 1456849],
    ![2712, 41274, 307785, 1456849],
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
    ![784, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![549, 6778, 62861, 325797],
    ![404, 6778, 62861, 325797],
    ![298, 6778, 62861, 325797],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [353797902, 236864576, 473729152, 468015248, 169739492, 100785063, 68106839, 55659598, 59150713, 109002032, 47692775, 83843253, 91263754, 36185070, 136895631, 136895631, 83843253, 49885063, 26305018, 99369206, 75525863, 100609432, 286170612, 219995009, 146915440]
  heightRates := [978994, 1559605, 649984, 665284, 2243589, 3930112, 5909024, 7270704, 6831675, 3620579, 8518087, 4764185, 4361139, 11291119, 2844222, 2844222, 4764185, 8135273, 15605875, 3989999, 5306491, 3937541, 1263836, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2957962477512, 803567078496, 4769688456]
  lossCap := 343285094493684179
  prefixCap := 345426683394109929
  degCap := 274
  widCap := 4591

private def h1p_hvy_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7528, 476, 130, 0],
  ![7528, 476, 130, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![33410, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def h1p_hvy_hvy_seedTab (i : ℕ) : Mass := h1p_hvy_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_hvy.cutWeight 0) i k = h1p_hvy_hvy_seedTab i k :=
  running_eq_table_fast 25 (h1p_hvy_hvy.cutWeight 0) h1p_hvy_hvy_seedTab (by decide) (by decide +kernel)
theorem h1p_hvy_hvy_seedLimit_eq : h1p_hvy_hvy.seedLimit = (751948447677337 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_hvy_hvy.cutWeight 0) h1p_hvy_hvy.history h1p_hvy_hvy_seedTab h1p_hvy_hvy_seedRun]
  decide +kernel

private def h1p_hvy_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7528, 606],
  ![0, 0, 7528, 606],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 33410, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def h1p_hvy_hvy_pointTab (i : ℕ) : Mass := h1p_hvy_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_hvy.cutWeight 2) i k = h1p_hvy_hvy_pointTab i k :=
  running_eq_table_fast 25 (h1p_hvy_hvy.cutWeight 2) h1p_hvy_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_hvy_hvy_pointLimit_eq : h1p_hvy_hvy.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_hvy_hvy.cutWeight 2) (fun _ => h1p_hvy_hvy.initialMass) h1p_hvy_hvy_pointTab h1p_hvy_hvy_pointRun]
  decide +kernel

private def h1p_hvy_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2663390606256, 175777668184, 45993727260, 127269220],
  ![2663390606256, 175777668184, 45993727260, 202748650],
  ![7132466112512, 460776311808, 123169579520, 202748650],
  ![7132466112512, 460776311808, 123169579520, 202748650],
  ![7132466112512, 460776311808, 123169579520, 583333140],
  ![7132466112512, 460776311808, 123169579520, 664188928],
  ![7132466112512, 460776311808, 123169579520, 998625056],
  ![7132466112512, 460776311808, 123169579520, 998625056],
  ![7132466112512, 460776311808, 123169579520, 1154553075],
  ![7132466112512, 460776311808, 123169579520, 1223755702],
  ![7132466112512, 460776311808, 123169579520, 1223755702],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 3300637402],
  ![7132466112512, 518643890254, 123169579520, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 4769688456],
  ![49951249600000, 2957962477512, 803567078496, 4769688456]
]
private def h1p_hvy_hvy_chTab (i : ℕ) : Mass := h1p_hvy_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_hvy_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_hvy_hvy.chargedWeight i k = h1p_hvy_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_hvy_hvy.chargedWeight h1p_hvy_hvy_chTab (by decide) (by decide +kernel)

private def h1p_hvy_hvy_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 175777668184), (139178, 0), (139178, 284998643624), (133176, 0), (41274, 0), (41274, 0), (23281, 0), (20718, 0), (20718, 0), (20718, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (8486, 0), (8486, 0), (8486, 0), (6778, 0), (6778, 57867578446), (6778, 2439318587258), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 45993727260), (712448, 0), (712448, 77175852260), (712448, 0), (307785, 0), (307785, 0), (201464, 0), (180259, 0), (180259, 0), (180259, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (89067, 0), (89067, 0), (89067, 0), (62861, 0), (62861, 0), (62861, 680397498976), (43125, 0), (43125, 0)]⟩
private def h1p_hvy_hvy_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_hvy_hvy_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (19402177343307799529 / 537184881868800 : ℚ), 175777668184⟩,
  ⟨910976, 206197, (1514388644181663907916 / 2753764575 : ℚ)⟩,
  ⟨973837, 206197, (1649460559618282455116 / 2753764575 : ℚ)⟩
]
private theorem h1p_hvy_hvy_pointwise : h1p_hvy_hvy.Pointwise :=
  pointwise_of_checked h1p_hvy_hvy h1p_hvy_hvy_chTab h1p_hvy_hvy_chRun h1p_hvy_hvy_frame h1p_hvy_hvy_v0 h1p_hvy_hvy_rest 236572360083860066
    (by decide +kernel) (by decide +kernel) (by rw [h1p_hvy_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_hvy_hvy_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_hvy_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_hvy_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_hvy_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_hvy_hvy [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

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
  helperShape := ![⟨348, 484, 109, 5783⟩, ⟨435, 606, 130, 6543⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 42224⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![10361, 129575, 712448, 4096576],
    ![10361, 129575, 712448, 2968729],
    ![10361, 123545, 712448, 2968729],
    ![3349, 38154, 307785, 1456849],
    ![2712, 38154, 307785, 1456849],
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
    ![298, (222646008 / 52441 : ℚ), 40887, 210337],
    ![(215629994 / 786615 : ℚ), (222646008 / 52441 : ℚ), 40887, 210337]
  ]
  degreeRates := [337334612, 222087963, 444175926, 438435366, 160171722, 95349927, 60617012, 52715148, 52960602, 97978542, 45552173, 75768304, 82413902, 32798443, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 92432156, 260794392, 210357334, 143777563]
  heightRates := [1024212, 1681362, 730761, 746528, 2403014, 4160006, 6662527, 7686777, 7651720, 4048821, 8928354, 5289711, 4849245, 12477496, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4302091, 1393939, 1778020, 2693006]
  retainedCredit := ![48884371420000, 2702105933136, 732310652736, 4992680160]
  lossCap := 303809855445229671
  prefixCap := 305951444345655421
  degCap := 274
  widCap := 4245

private def h1p_hvy_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6543, 476, 130, 0],
  ![6543, 476, 130, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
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
  ![44761, 3228, 936, 0],
  ![126672, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def h1p_hvy_dp_seedTab (i : ℕ) : Mass := h1p_hvy_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_dp.cutWeight 0) i k = h1p_hvy_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_hvy_dp.cutWeight 0) h1p_hvy_dp_seedTab (by decide) (by decide +kernel)
theorem h1p_hvy_dp_seedLimit_eq : h1p_hvy_dp.seedLimit = (710435542712917 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_hvy_dp.cutWeight 0) h1p_hvy_dp.history h1p_hvy_dp_seedTab h1p_hvy_dp_seedRun]
  decide +kernel

private def h1p_hvy_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6543, 606],
  ![0, 0, 6543, 606],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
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
  ![0, 0, 44761, 4164],
  ![0, 0, 126672, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def h1p_hvy_dp_pointTab (i : ℕ) : Mass := h1p_hvy_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_hvy_dp.cutWeight 2) i k = h1p_hvy_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_hvy_dp.cutWeight 2) h1p_hvy_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_hvy_dp_pointLimit_eq : h1p_hvy_dp.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_hvy_dp.cutWeight 2) (fun _ => h1p_hvy_dp.initialMass) h1p_hvy_dp_pointTab h1p_hvy_dp_pointRun]
  decide +kernel

private def h1p_hvy_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2207180366316, 167272694428, 43853499560, 133147560],
  ![2207180366316, 167272694428, 43853499560, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 624783640],
  ![5812486167636, 432418219998, 115485740760, 703041014],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1293140680],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 3505267316],
  ![5812486167636, 490936894819, 115485740760, 4026757176],
  ![33035347223424, 2702105933136, 732310652736, 4026757176],
  ![38423239556438, 2702105933136, 732310652736, 4992680160],
  ![48884371420000, 2702105933136, 732310652736, 4992680160]
]
private def h1p_hvy_dp_chTab (i : ℕ) : Mass := h1p_hvy_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_hvy_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_hvy_dp.chargedWeight i k = h1p_hvy_dp_chTab i k :=
  running_eq_table_fast 25 h1p_hvy_dp.chargedWeight h1p_hvy_dp_chTab (by decide) (by decide +kernel)

private def h1p_hvy_dp_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 167272694428), (129575, 0), (129575, 265145525570), (123545, 0), (38154, 0), (38154, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 58518674821), (6252, 2211169038317), ((222646008 / 52441 : ℚ), 0), ((222646008 / 52441 : ℚ), 0)], [(973837, 43853499560), (712448, 0), (712448, 71632241200), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 616824911976), (40887, 0), (40887, 0)]⟩
private def h1p_hvy_dp_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_hvy_dp_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (12628675601726086477 / 268592440934400 : ℚ), 167272694428⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem h1p_hvy_dp_pointwise : h1p_hvy_dp.Pointwise :=
  pointwise_of_checked h1p_hvy_dp h1p_hvy_dp_chTab h1p_hvy_dp_chRun h1p_hvy_dp_frame h1p_hvy_dp_v0 h1p_hvy_dp_rest 213607903065677688
    (by decide +kernel) (by decide +kernel) (by rw [h1p_hvy_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_hvy_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_hvy_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_hvy_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_hvy_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_hvy_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 87, some 87, some 14, none, none, none] (by decide +kernel) i k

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
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨435, 606, 130, 7528⟩, ⟨537, 748, 169, 9171⟩, ⟨992, 1382, 311, 16705⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![10361, 139178, 712448, 4096576],
    ![10361, 139178, 712448, 3242686],
    ![10361, 133176, 712448, 3242686],
    ![3349, 41274, 307785, 1456849],
    ![2712, 41274, 307785, 1456849],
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
    ![784, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![549, 6778, 62861, 325797],
    ![404, 6778, 62861, 325797],
    ![298, 6778, 62861, 325797],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [353797902, 236864576, 473729152, 468015248, 169739492, 100785063, 68106839, 55659598, 59150713, 109002032, 47692775, 83843253, 91263754, 36185070, 136895631, 136895631, 83843253, 49885063, 26305018, 99369206, 75525863, 100609432, 286170612, 219995009, 146915440]
  heightRates := [978994, 1559605, 649984, 665284, 2243589, 3930112, 5909024, 7270704, 6831675, 3620579, 8518087, 4764185, 4361139, 11291119, 2844222, 2844222, 4764185, 8135273, 15605875, 3989999, 5306491, 3937541, 1263836, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2957962477512, 803567078496, 4769688456]
  lossCap := 343285094493684179
  prefixCap := 345426683394109929
  degCap := 274
  widCap := 4591

private def h1p_dp_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7528, 476, 130, 0],
  ![7528, 476, 130, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![33410, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def h1p_dp_hvy_seedTab (i : ℕ) : Mass := h1p_dp_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_dp_hvy.cutWeight 0) i k = h1p_dp_hvy_seedTab i k :=
  running_eq_table_fast 25 (h1p_dp_hvy.cutWeight 0) h1p_dp_hvy_seedTab (by decide) (by decide +kernel)
theorem h1p_dp_hvy_seedLimit_eq : h1p_dp_hvy.seedLimit = (751948447677337 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_dp_hvy.cutWeight 0) h1p_dp_hvy.history h1p_dp_hvy_seedTab h1p_dp_hvy_seedRun]
  decide +kernel

private def h1p_dp_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7528, 606],
  ![0, 0, 7528, 606],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 33410, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def h1p_dp_hvy_pointTab (i : ℕ) : Mass := h1p_dp_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_dp_hvy.cutWeight 2) i k = h1p_dp_hvy_pointTab i k :=
  running_eq_table_fast 25 (h1p_dp_hvy.cutWeight 2) h1p_dp_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_dp_hvy_pointLimit_eq : h1p_dp_hvy.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_dp_hvy.cutWeight 2) (fun _ => h1p_dp_hvy.initialMass) h1p_dp_hvy_pointTab h1p_dp_hvy_pointRun]
  decide +kernel

private def h1p_dp_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2663390606256, 175777668184, 45993727260, 127269220],
  ![2663390606256, 175777668184, 45993727260, 202748650],
  ![7132466112512, 460776311808, 123169579520, 202748650],
  ![7132466112512, 460776311808, 123169579520, 202748650],
  ![7132466112512, 460776311808, 123169579520, 583333140],
  ![7132466112512, 460776311808, 123169579520, 664188928],
  ![7132466112512, 460776311808, 123169579520, 998625056],
  ![7132466112512, 460776311808, 123169579520, 998625056],
  ![7132466112512, 460776311808, 123169579520, 1154553075],
  ![7132466112512, 460776311808, 123169579520, 1223755702],
  ![7132466112512, 460776311808, 123169579520, 1223755702],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 3300637402],
  ![7132466112512, 518643890254, 123169579520, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 4769688456],
  ![49951249600000, 2957962477512, 803567078496, 4769688456]
]
private def h1p_dp_hvy_chTab (i : ℕ) : Mass := h1p_dp_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_dp_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_dp_hvy.chargedWeight i k = h1p_dp_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_dp_hvy.chargedWeight h1p_dp_hvy_chTab (by decide) (by decide +kernel)

private def h1p_dp_hvy_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 175777668184), (139178, 0), (139178, 284998643624), (133176, 0), (41274, 0), (41274, 0), (23281, 0), (20718, 0), (20718, 0), (20718, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (8486, 0), (8486, 0), (8486, 0), (6778, 0), (6778, 57867578446), (6778, 2439318587258), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(973837, 45993727260), (712448, 0), (712448, 77175852260), (712448, 0), (307785, 0), (307785, 0), (201464, 0), (180259, 0), (180259, 0), (180259, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (89067, 0), (89067, 0), (89067, 0), (62861, 0), (62861, 0), (62861, 680397498976), (43125, 0), (43125, 0)]⟩
private def h1p_dp_hvy_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_dp_hvy_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (19402177343307799529 / 537184881868800 : ℚ), 175777668184⟩,
  ⟨910976, 206197, (1514388644181663907916 / 2753764575 : ℚ)⟩,
  ⟨973837, 206197, (1649460559618282455116 / 2753764575 : ℚ)⟩
]
private theorem h1p_dp_hvy_pointwise : h1p_dp_hvy.Pointwise :=
  pointwise_of_checked h1p_dp_hvy h1p_dp_hvy_chTab h1p_dp_hvy_chRun h1p_dp_hvy_frame h1p_dp_hvy_v0 h1p_dp_hvy_rest 236572360083860066
    (by decide +kernel) (by decide +kernel) (by rw [h1p_dp_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_dp_hvy_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_dp_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_dp_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_dp_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_dp_hvy [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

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
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨435, 606, 130, 6543⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 42224⟩]
  historyTable := [
    ![16714, 212975, 973837, 5325225],
    ![10361, 129575, 712448, 4096576],
    ![10361, 129575, 712448, 2968729],
    ![10361, 123545, 712448, 2968729],
    ![3349, 38154, 307785, 1456849],
    ![2712, 38154, 307785, 1456849],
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
    ![298, (222646008 / 52441 : ℚ), 40887, 210337],
    ![(215629994 / 786615 : ℚ), (222646008 / 52441 : ℚ), 40887, 210337]
  ]
  degreeRates := [337334612, 222087963, 444175926, 438435366, 160171722, 95349927, 60617012, 52715148, 52960602, 97978542, 45552173, 75768304, 82413902, 32798443, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 92432156, 260794392, 210357334, 143777563]
  heightRates := [1024212, 1681362, 730761, 746528, 2403014, 4160006, 6662527, 7686777, 7651720, 4048821, 8928354, 5289711, 4849245, 12477496, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4302091, 1393939, 1778020, 2693006]
  retainedCredit := ![48884371420000, 2702105933136, 732310652736, 4992680160]
  lossCap := 303809855445229671
  prefixCap := 305951444345655421
  degCap := 274
  widCap := 4245

private def h1p_dp_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6543, 476, 130, 0],
  ![6543, 476, 130, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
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
  ![44761, 3228, 936, 0],
  ![126672, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def h1p_dp_dp_seedTab (i : ℕ) : Mass := h1p_dp_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_dp_dp.cutWeight 0) i k = h1p_dp_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_dp_dp.cutWeight 0) h1p_dp_dp_seedTab (by decide) (by decide +kernel)
theorem h1p_dp_dp_seedLimit_eq : h1p_dp_dp.seedLimit = (710435542712917 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_dp_dp.cutWeight 0) h1p_dp_dp.history h1p_dp_dp_seedTab h1p_dp_dp_seedRun]
  decide +kernel

private def h1p_dp_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6543, 606],
  ![0, 0, 6543, 606],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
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
  ![0, 0, 44761, 4164],
  ![0, 0, 126672, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def h1p_dp_dp_pointTab (i : ℕ) : Mass := h1p_dp_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_dp_dp.cutWeight 2) i k = h1p_dp_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_dp_dp.cutWeight 2) h1p_dp_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_dp_dp_pointLimit_eq : h1p_dp_dp.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_dp_dp.cutWeight 2) (fun _ => h1p_dp_dp.initialMass) h1p_dp_dp_pointTab h1p_dp_dp_pointRun]
  decide +kernel

private def h1p_dp_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2207180366316, 167272694428, 43853499560, 133147560],
  ![2207180366316, 167272694428, 43853499560, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 624783640],
  ![5812486167636, 432418219998, 115485740760, 703041014],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1293140680],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 3505267316],
  ![5812486167636, 490936894819, 115485740760, 4026757176],
  ![33035347223424, 2702105933136, 732310652736, 4026757176],
  ![38423239556438, 2702105933136, 732310652736, 4992680160],
  ![48884371420000, 2702105933136, 732310652736, 4992680160]
]
private def h1p_dp_dp_chTab (i : ℕ) : Mass := h1p_dp_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_dp_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_dp_dp.chargedWeight i k = h1p_dp_dp_chTab i k :=
  running_eq_table_fast 25 h1p_dp_dp.chargedWeight h1p_dp_dp_chTab (by decide) (by decide +kernel)

private def h1p_dp_dp_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 167272694428), (129575, 0), (129575, 265145525570), (123545, 0), (38154, 0), (38154, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 58518674821), (6252, 2211169038317), ((222646008 / 52441 : ℚ), 0), ((222646008 / 52441 : ℚ), 0)], [(973837, 43853499560), (712448, 0), (712448, 71632241200), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 616824911976), (40887, 0), (40887, 0)]⟩
private def h1p_dp_dp_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_dp_dp_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨261389, (12628675601726086477 / 268592440934400 : ℚ), 167272694428⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem h1p_dp_dp_pointwise : h1p_dp_dp.Pointwise :=
  pointwise_of_checked h1p_dp_dp h1p_dp_dp_chTab h1p_dp_dp_chRun h1p_dp_dp_frame h1p_dp_dp_v0 h1p_dp_dp_rest 213607903065677688
    (by decide +kernel) (by decide +kernel) (by rw [h1p_dp_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_dp_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_dp_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_dp_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_dp_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_dp_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 87, some 87, some 14, none, none, none] (by decide +kernel) i k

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
  helperShape := ![⟨435, 606, 130, 8205⟩, ⟨435, 606, 130, 7528⟩, ⟨537, 748, 169, 9171⟩, ⟨992, 1382, 311, 16705⟩, ⟨2987, 4164, 936, 49238⟩]
  historyTable := [
    ![16902, 219025, 1009916, 5609037],
    ![10361, 139178, 712448, 4096576],
    ![10361, 139178, 712448, 3242686],
    ![10361, 133176, 712448, 3242686],
    ![3349, 41274, 307785, 1456849],
    ![2712, 41274, 307785, 1456849],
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
    ![784, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![772, 8486, 89067, 344158],
    ![549, 6778, 62861, 325797],
    ![404, 6778, 62861, 325797],
    ![298, 6778, 62861, 325797],
    ![298, (240805254 / 52441 : ℚ), 43125, 232875],
    ![(215629994 / 786615 : ℚ), (240805254 / 52441 : ℚ), 43125, 232875]
  ]
  degreeRates := [362783236, 236864576, 473729152, 468015248, 169739492, 100785063, 68106839, 55659598, 59150713, 109002032, 47692775, 83843253, 91263754, 36185070, 136895631, 136895631, 83843253, 49885063, 26305018, 99369206, 75525863, 100609432, 286170612, 219995009, 146915440]
  heightRates := [954315, 1559605, 649984, 665284, 2243589, 3930112, 5909024, 7270704, 6831675, 3620579, 8518087, 4764185, 4361139, 11291119, 2844222, 2844222, 4764185, 8135273, 15605875, 3989999, 5306491, 3937541, 1263836, 1698607, 2624058]
  retainedCredit := ![49951249600000, 2957962477512, 803567078496, 4769688456]
  lossCap := 347656529624436327
  prefixCap := 349875026415223684
  degCap := 274
  widCap := 4591

private def h1p_k0_hvy_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![7528, 476, 130, 0],
  ![7528, 476, 130, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![15056, 952, 260, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![18342, 1158, 338, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![27513, 1737, 507, 0],
  ![33410, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![49238, 3228, 936, 0],
  ![147714, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def h1p_k0_hvy_seedTab (i : ℕ) : Mass := h1p_k0_hvy_seedTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_k0_hvy.cutWeight 0) i k = h1p_k0_hvy_seedTab i k :=
  running_eq_table_fast 25 (h1p_k0_hvy.cutWeight 0) h1p_k0_hvy_seedTab (by decide) (by decide +kernel)
theorem h1p_k0_hvy_seedLimit_eq : h1p_k0_hvy.seedLimit = (759016446181747 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_k0_hvy.cutWeight 0) h1p_k0_hvy.history h1p_k0_hvy_seedTab h1p_k0_hvy_seedRun]
  decide +kernel

private def h1p_k0_hvy_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 7528, 606],
  ![0, 0, 7528, 606],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 15056, 1212],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 18342, 1496],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 27513, 2244],
  ![0, 0, 33410, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 49238, 4164],
  ![0, 0, 147714, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def h1p_k0_hvy_pointTab (i : ℕ) : Mass := h1p_k0_hvy_pointTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_k0_hvy.cutWeight 2) i k = h1p_k0_hvy_pointTab i k :=
  running_eq_table_fast 25 (h1p_k0_hvy.cutWeight 2) h1p_k0_hvy_pointTab (by decide) (by decide +kernel)
private theorem h1p_k0_hvy_pointLimit_eq : h1p_k0_hvy.pointLimit = 413439530204 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_k0_hvy.cutWeight 2) (fun _ => h1p_k0_hvy.initialMass) h1p_k0_hvy_pointTab h1p_k0_hvy_pointRun]
  decide +kernel

private def h1p_k0_hvy_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2731032200608, 179868903656, 47161820680, 124060950],
  ![2731032200608, 179868903656, 47161820680, 202748650],
  ![7132466112512, 460776311808, 123169579520, 202748650],
  ![7132466112512, 460776311808, 123169579520, 202748650],
  ![7132466112512, 460776311808, 123169579520, 583333140],
  ![7132466112512, 460776311808, 123169579520, 664188928],
  ![7132466112512, 460776311808, 123169579520, 998625056],
  ![7132466112512, 460776311808, 123169579520, 998625056],
  ![7132466112512, 460776311808, 123169579520, 1154553075],
  ![7132466112512, 460776311808, 123169579520, 1223755702],
  ![7132466112512, 460776311808, 123169579520, 1223755702],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 1481661535],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 2530069903],
  ![7132466112512, 460776311808, 123169579520, 3300637402],
  ![7132466112512, 518643890254, 123169579520, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 3685538376],
  ![42271405780968, 2957962477512, 803567078496, 4769688456],
  ![49951249600000, 2957962477512, 803567078496, 4769688456]
]
private def h1p_k0_hvy_chTab (i : ℕ) : Mass := h1p_k0_hvy_chTabList.getD i (fun _ => 0)
private theorem h1p_k0_hvy_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_k0_hvy.chargedWeight i k = h1p_k0_hvy_chTab i k :=
  running_eq_table_fast 25 h1p_k0_hvy.chargedWeight h1p_k0_hvy_chTab (by decide) (by decide +kernel)

private def h1p_k0_hvy_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 219025, 1009916, [(219025, 179868903656), (139178, 0), (139178, 280907408152), (133176, 0), (41274, 0), (41274, 0), (23281, 0), (20718, 0), (20718, 0), (20718, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (15835, 0), (8486, 0), (8486, 0), (8486, 0), (6778, 0), (6778, 57867578446), (6778, 2439318587258), ((240805254 / 52441 : ℚ), 0), ((240805254 / 52441 : ℚ), 0)], [(1009916, 47161820680), (712448, 0), (712448, 76007758840), (712448, 0), (307785, 0), (307785, 0), (201464, 0), (180259, 0), (180259, 0), (180259, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (147113, 0), (89067, 0), (89067, 0), (89067, 0), (62861, 0), (62861, 0), (62861, 680397498976), (43125, 0), (43125, 0)]⟩
private def h1p_k0_hvy_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_k0_hvy_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨297468, (35966695868557983629 / 537184881868800 : ℚ), 179868903656⟩,
  ⟨947055, 212247, (1578913143452216688716 / 2753764575 : ℚ)⟩,
  ⟨1009916, 212247, (1713985058888835235916 / 2753764575 : ℚ)⟩
]
private theorem h1p_k0_hvy_pointwise : h1p_k0_hvy.Pointwise :=
  pointwise_of_checked h1p_k0_hvy h1p_k0_hvy_chTab h1p_k0_hvy_chRun h1p_k0_hvy_frame h1p_k0_hvy_v0 h1p_k0_hvy_rest 239969365954380150
    (by decide +kernel) (by decide +kernel) (by rw [h1p_k0_hvy_seedLimit_eq]; decide +kernel)

private theorem h1p_k0_hvy_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_k0_hvy.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_k0_hvy.movingShape j) (WideData.reserve j) true k) ≤
      h1p_k0_hvy.history (i.val + 1) k :=
  history_step_of_fast h1p_k0_hvy [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 3, none, none, none, none, none, none, none, none, none, none, none, some 3, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 13, some 2, none, none, none, some 4, none, none, none, none, some 14, some 85, some 83, some 14, none, none, none] (by decide +kernel) i k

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
  helperShape := ![⟨435, 606, 130, 8205⟩, ⟨435, 606, 130, 6543⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 42224⟩]
  historyTable := [
    ![16902, 219025, 1009916, 5609037],
    ![10361, 129575, 712448, 4096576],
    ![10361, 129575, 712448, 2968729],
    ![10361, 123545, 712448, 2968729],
    ![3349, 38154, 307785, 1456849],
    ![2712, 38154, 307785, 1456849],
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
    ![298, (222646008 / 52441 : ℚ), 40887, 210337],
    ![(215629994 / 786615 : ℚ), (222646008 / 52441 : ℚ), 40887, 210337]
  ]
  degreeRates := [346134766, 222087963, 444175926, 438435366, 160171722, 95349927, 60617012, 52715148, 52960602, 97978542, 45552173, 75768304, 82413902, 32798443, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 92432156, 260794392, 210357334, 143777563]
  heightRates := [1000042, 1681362, 730761, 746528, 2403014, 4160006, 6662527, 7686777, 7651720, 4048821, 8928354, 5289711, 4849245, 12477496, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4302091, 1393939, 1778020, 2693006]
  retainedCredit := ![48884371420000, 2702105933136, 732310652736, 4992680160]
  lossCap := 307929517107480655
  prefixCap := 310148013898268012
  degCap := 274
  widCap := 4245

private def h1p_k0_dp_seedTabList : List Mass := [
  ![0, 0, 0, 0],
  ![6543, 476, 130, 0],
  ![6543, 476, 130, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
  ![13086, 952, 260, 0],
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
  ![44761, 3228, 936, 0],
  ![126672, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def h1p_k0_dp_seedTab (i : ℕ) : Mass := h1p_k0_dp_seedTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_k0_dp.cutWeight 0) i k = h1p_k0_dp_seedTab i k :=
  running_eq_table_fast 25 (h1p_k0_dp.cutWeight 0) h1p_k0_dp_seedTab (by decide) (by decide +kernel)
theorem h1p_k0_dp_seedLimit_eq : h1p_k0_dp.seedLimit = (717357875851627 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (h1p_k0_dp.cutWeight 0) h1p_k0_dp.history h1p_k0_dp_seedTab h1p_k0_dp_seedRun]
  decide +kernel

private def h1p_k0_dp_pointTabList : List Mass := [
  ![0, 0, 0, 0],
  ![0, 0, 6543, 606],
  ![0, 0, 6543, 606],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
  ![0, 0, 13086, 1212],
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
  ![0, 0, 44761, 4164],
  ![0, 0, 126672, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def h1p_k0_dp_pointTab (i : ℕ) : Mass := h1p_k0_dp_pointTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (h1p_k0_dp.cutWeight 2) i k = h1p_k0_dp_pointTab i k :=
  running_eq_table_fast 25 (h1p_k0_dp.cutWeight 2) h1p_k0_dp_pointTab (by decide) (by decide +kernel)
private theorem h1p_k0_dp_pointLimit_eq : h1p_k0_dp.pointLimit = 413439530204 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (h1p_k0_dp.cutWeight 2) (fun _ => h1p_k0_dp.initialMass) h1p_k0_dp_pointTab h1p_k0_dp_pointRun]
  decide +kernel

private def h1p_k0_dp_chTabList : List Mass := [
  ![0, 0, 0, 0],
  ![2264759773938, 171303423422, 44997519580, 130005460],
  ![2264759773938, 171303423422, 44997519580, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 218577060],
  ![5812486167636, 432418219998, 115485740760, 624783640],
  ![5812486167636, 432418219998, 115485740760, 703041014],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1125967063],
  ![5812486167636, 432418219998, 115485740760, 1293140680],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1368501498],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 1645100121],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 2833369854],
  ![5812486167636, 432418219998, 115485740760, 3505267316],
  ![5812486167636, 490936894819, 115485740760, 4026757176],
  ![33035347223424, 2702105933136, 732310652736, 4026757176],
  ![38423239556438, 2702105933136, 732310652736, 4992680160],
  ![48884371420000, 2702105933136, 732310652736, 4992680160]
]
private def h1p_k0_dp_chTab (i : ℕ) : Mass := h1p_k0_dp_chTabList.getD i (fun _ => 0)
private theorem h1p_k0_dp_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running h1p_k0_dp.chargedWeight i k = h1p_k0_dp_chTab i k :=
  running_eq_table_fast 25 h1p_k0_dp.chargedWeight h1p_k0_dp_chTab (by decide) (by decide +kernel)

private def h1p_k0_dp_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 219025, 1009916, [(219025, 171303423422), (129575, 0), (129575, 261114796576), (123545, 0), (38154, 0), (38154, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 58518674821), (6252, 2211169038317), ((222646008 / 52441 : ℚ), 0), ((222646008 / 52441 : ℚ), 0)], [(1009916, 44997519580), (712448, 0), (712448, 70488221180), (712448, 0), (307785, 0), (307785, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 616824911976), (40887, 0), (40887, 0)]⟩
private def h1p_k0_dp_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def h1p_k0_dp_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨297468, (83727049755241922533 / 1074369763737600 : ℚ), 171303423422⟩,
  ⟨952045, 212773, (1588505116702865981516 / 2753764575 : ℚ)⟩,
  ⟨1009916, 212773, (1712854821897383280716 / 2753764575 : ℚ)⟩
]
private theorem h1p_k0_dp_pointwise : h1p_k0_dp.Pointwise :=
  pointwise_of_checked h1p_k0_dp h1p_k0_dp_chTab h1p_k0_dp_chRun h1p_k0_dp_frame h1p_k0_dp_v0 h1p_k0_dp_rest 216902951333414988
    (by decide +kernel) (by decide +kernel) (by rw [h1p_k0_dp_seedLimit_eq]; decide +kernel)

private theorem h1p_k0_dp_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (h1p_k0_dp.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (h1p_k0_dp.movingShape j) (WideData.reserve j) true k) ≤
      h1p_k0_dp.history (i.val + 1) k :=
  history_step_of_fast h1p_k0_dp [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 87, some 87, some 14, none, none, none] (by decide +kernel) i k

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

section Prof_syn_29_13_13
def syn_29_13_13 : Profile where
  helperShape := ![⟨348, 484, 109, 4943⟩, ⟨406, 565, 127, 9767⟩, ⟨537, 748, 169, 7833⟩, ⟨992, 1382, 311, 14302⟩, ⟨2987, 4164, 936, 59968⟩]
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
    ![784, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![772, 7717, 81005, 332765],
    ![549, 6252, 57871, 291550],
    ![404, 6252, 57871, 291550],
    ![298, 6252, 57871, 291550],
    ![298, (268585224 / 52441 : ℚ), 46345, 266695],
    ![(215629994 / 786615 : ℚ), (268585224 / 52441 : ℚ), 46345, 266695]
  ]
  degreeRates := [380205987, 257035937, 514071874, 508993702, 182592134, 100091399, 60617012, 51504474, 52960602, 97978542, 44592731, 75768304, 82413902, 35917361, 123620853, 123620853, 75768304, 44670230, 26305018, 88997212, 71295391, 98575784, 276657528, 234166748, 151532438]
  heightRates := [906461, 1413209, 605662, 611241, 2084982, 3959452, 6662527, 7876087, 7651720, 4048821, 9126521, 5289711, 4849245, 11377883, 3169218, 3169218, 5289711, 9110514, 15605875, 4475685, 5635478, 4023559, 1312609, 1581835, 2546968]
  retainedCredit := ![51521028920000, 2915295110688, 776854338624, 4441792680]
  lossCap := 381902969946880620
  prefixCap := 384044465696004166
  degCap := 274
  widCap := 5121

private def syn_29_13_13_seedTabList : List Mass := [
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
  ![28604, 2142, 622, 0],
  ![39905, 2142, 622, 0],
  ![59968, 3228, 936, 0],
  ![179904, 9684, 2808, 0],
  ![182657, 9684, 2808, 0],
  ![340000, 9684, 2808, 0]
]
private def syn_29_13_13_seedTab (i : ℕ) : Mass := syn_29_13_13_seedTabList.getD i (fun _ => 0)
private theorem syn_29_13_13_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_13_13.cutWeight 0) i k = syn_29_13_13_seedTab i k :=
  running_eq_table_fast 25 (syn_29_13_13.cutWeight 0) syn_29_13_13_seedTab (by decide) (by decide +kernel)
theorem syn_29_13_13_seedLimit_eq : syn_29_13_13.seedLimit = (768308443635502 / 786615 : ℚ) := by
  unfold Profile.seedLimit
  rw [weightedBill_eq_of_table 25 (syn_29_13_13.cutWeight 0) syn_29_13_13.history syn_29_13_13_seedTab syn_29_13_13_seedRun]
  decide +kernel

private def syn_29_13_13_pointTabList : List Mass := [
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
  ![0, 0, 28604, 2764],
  ![0, 0, 39905, 2764],
  ![0, 0, 59968, 4164],
  ![0, 0, 179904, 12492],
  ![0, 0, 182657, 12492],
  ![0, 0, 340000, 12492]
]
private def syn_29_13_13_pointTab (i : ℕ) : Mass := syn_29_13_13_pointTabList.getD i (fun _ => 0)
private theorem syn_29_13_13_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (syn_29_13_13.cutWeight 2) i k = syn_29_13_13_pointTab i k :=
  running_eq_table_fast 25 (syn_29_13_13.cutWeight 2) syn_29_13_13_pointTab (by decide) (by decide +kernel)
private theorem syn_29_13_13_pointLimit_eq : syn_29_13_13.pointLimit = 397627290700 := by
  unfold Profile.pointLimit
  rw [weightedBill_eq_of_table 25 (syn_29_13_13.cutWeight 2) (fun _ => syn_29_13_13.initialMass) syn_29_13_13_pointTab syn_29_13_13_pointRun]
  decide +kernel

private def syn_29_13_13_chTabList : List Mass := [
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
  ![10041879986716, 462157963132, 130574255996, 1645100121],
  ![10041879986716, 462157963132, 130574255996, 1645100121],
  ![10041879986716, 462157963132, 130574255996, 1645100121],
  ![10041879986716, 462157963132, 130574255996, 1645100121],
  ![10041879986716, 462157963132, 130574255996, 1645100121],
  ![10041879986716, 462157963132, 130574255996, 1645100121],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 2833369854],
  ![10041879986716, 462157963132, 130574255996, 3505267316],
  ![10041879986716, 559487416864, 130574255996, 3766051224],
  ![49771795917312, 2915295110688, 776854338624, 3766051224],
  ![49771795917312, 2915295110688, 776854338624, 4441792680],
  ![51521028920000, 2915295110688, 776854338624, 4441792680]
]
private def syn_29_13_13_chTab (i : ℕ) : Mass := syn_29_13_13_chTabList.getD i (fun _ => 0)
private theorem syn_29_13_13_chRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running syn_29_13_13.chargedWeight i k = syn_29_13_13_chTab i k :=
  running_eq_table_fast 25 syn_29_13_13.chargedWeight syn_29_13_13_chTab (by decide) (by decide +kernel)

private def syn_29_13_13_frame : Koala6974.Band74M.ExactRank.Frame :=
  ⟨Band.near.lambda, Band.near.mu, 212975, 973837, [(212975, 175383626893), (159491, 0), (159491, 286774336239), (153694, 0), (47961, 0), (47961, 0), (21015, 0), (18888, 0), (18888, 0), (18888, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (14568, 0), (7717, 0), (7717, 0), (7717, 0), (6252, 0), (6252, 97329453732), (6252, 2355807693824), ((268585224 / 52441 : ℚ), 0), ((268585224 / 52441 : ℚ), 0)], [(973837, 48286160349), (715638, 0), (715638, 82288095647), (715638, 0), (308360, 0), (308360, 0), (182675, 0), (164310, 0), (164310, 0), (164310, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (135286, 0), (81005, 0), (81005, 0), (81005, 0), (57871, 0), (57871, 0), (57871, 646280082628), (46345, 0), (46345, 0)]⟩
private def syn_29_13_13_v0 : Koala6974.Band74M.ExactRank.Vertex := ⟨0, 0, (2148747219927116 / 2753764575 : ℚ)⟩
private def syn_29_13_13_rest : List Koala6974.Band74M.ExactRank.Vertex := [
  ⟨258199, (71839327228828376441 / 2148739527475200 : ℚ), 175383626893⟩,
  ⟨915966, 206723, (1523980617432313200716 / 2753764575 : ℚ)⟩,
  ⟨973837, 206723, (1648330322626830499916 / 2753764575 : ℚ)⟩
]
private theorem syn_29_13_13_pointwise : syn_29_13_13.Pointwise :=
  pointwise_of_checked syn_29_13_13 syn_29_13_13_chTab syn_29_13_13_chRun syn_29_13_13_frame syn_29_13_13_v0 syn_29_13_13_rest 241739479436503469
    (by decide +kernel) (by decide +kernel) (by rw [syn_29_13_13_seedLimit_eq]; decide +kernel)

private theorem syn_29_13_13_history_step (i : Fin 24) (k : Fin 4) :
    let j : Fin 25 := ⟨i.val + 1, by have := i.isLt; omega⟩
    min (syn_29_13_13.history i.val k)
      (HighCore82258_3.pairedCap (WideData.freeShape j) (syn_29_13_13.movingShape j) (WideData.reserve j) true k) ≤
      syn_29_13_13.history (i.val + 1) k :=
  history_step_of_fast syn_29_13_13 [some 0, some 0, some 0, some 0, none, none, none, some 0, none, some 0, none, none, some 0, some 0, some 1, some 1, some 0, none, none, none, some 0, some 0, some 2, some 2, some 0, some 0, some 2, none, none, none, none, none, some 0, none, none, none, some 0, some 0, some 4, some 4, none, none, none, none, none, none, none, none, none, none, none, some 4, none, none, none, none, none, none, none, none, none, none, none, none, some 0, some 0, some 7, some 6, some 0, none, none, none, none, none, none, none, some 1, some 1, some 14, some 14, some 2, none, none, none, some 4, none, none, none, none, some 14, some 82, some 78, some 14, none, none, none] (by decide +kernel) i k

theorem syn_29_13_13_valid : syn_29_13_13.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := syn_29_13_13_history_step
  rank_guard := by decide +kernel
  seed_limit_small := by rw [syn_29_13_13_seedLimit_eq]; decide +kernel
  rate_spec := rate_spec_of_fast syn_29_13_13 _ syn_29_13_13_seedLimit_eq (by decide +kernel) (by decide +kernel)
  pointwise := syn_29_13_13_pointwise
  fee_bound := by unfold Profile.totalFee; rw [syn_29_13_13_pointLimit_eq, fixedLimit_eq_sumNat]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
end Prof_syn_29_13_13

end
end Koala6974.Band74M.WideProfiles
end Band74M

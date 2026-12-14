import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.WideProfData80
import ProximityPrize.SubmissionLower.Band78A1_WideShrink
import ProximityPrize.SubmissionLower.Permit80


set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Koala6978.Band78A1.WideShrink
  (Profile weightedBill_eq_of_table running_eq_table_fast history_step_of_fast)

section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile := ⟨HS0, ML2, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML0).getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = (73523328323930837473057711 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML1).getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_0_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_0_0_0_0_0

section Prof_p_10_0_0_0_0
def p_10_0_0_0_0 : Profile := ⟨HS1, ML5, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_10_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML3).getD i (fun _ => 0)
private theorem p_10_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 0) i k = p_10_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_seedLimit_eq : p_10_0_0_0_0.seedLimit = (1678301624440601626746717 / 1295500833480490 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0.history p_10_0_0_0_0_seedTab p_10_0_0_0_0_seedRun]; decide +kernel
private def p_10_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML4).getD i (fun _ => 0)
private theorem p_10_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 2) i k = p_10_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 2) p_10_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_pointLimit_eq : p_10_0_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 2) (fun _ => p_10_0_0_0_0.initialMass) p_10_0_0_0_0_pointTab p_10_0_0_0_0_pointRun]; decide +kernel
theorem p_10_0_0_0_0_valid : p_10_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_10_0_0_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_10_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_10_0_0_0_0

section Prof_p_11_0_0_0_0
def p_11_0_0_0_0 : Profile := ⟨HS2, ML6, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_11_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML3).getD i (fun _ => 0)
private theorem p_11_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 0) i k = p_11_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_seedLimit_eq : p_11_0_0_0_0.seedLimit = (1666896061012656062396517 / 1295500833480490 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0.history p_11_0_0_0_0_seedTab p_11_0_0_0_0_seedRun]; decide +kernel
private def p_11_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML4).getD i (fun _ => 0)
private theorem p_11_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 2) i k = p_11_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 2) p_11_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_pointLimit_eq : p_11_0_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 2) (fun _ => p_11_0_0_0_0.initialMass) p_11_0_0_0_0_pointTab p_11_0_0_0_0_pointRun]; decide +kernel
theorem p_11_0_0_0_0_valid : p_11_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_0_0_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_0_0_0_0

section Prof_p_11_11_10_0_0
def p_11_11_10_0_0 : Profile := ⟨HS3, ML9, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_11_11_10_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML7).getD i (fun _ => 0)
private theorem p_11_11_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 0) i k = p_11_11_10_0_0_seedTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_seedLimit_eq : p_11_11_10_0_0.seedLimit = (1644810814831542639182039 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0.history p_11_11_10_0_0_seedTab p_11_11_10_0_0_seedRun]; decide +kernel
private def p_11_11_10_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML8).getD i (fun _ => 0)
private theorem p_11_11_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 2) i k = p_11_11_10_0_0_pointTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 2) p_11_11_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_pointLimit_eq : p_11_11_10_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 2) (fun _ => p_11_11_10_0_0.initialMass) p_11_11_10_0_0_pointTab p_11_11_10_0_0_pointRun]; decide +kernel
theorem p_11_11_10_0_0_valid : p_11_11_10_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_11_10_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_11_10_0_0

section Prof_p_11_1_0_0_0
def p_11_1_0_0_0 : Profile := ⟨HS4, ML10, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_11_1_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML3).getD i (fun _ => 0)
private theorem p_11_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 0) i k = p_11_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_seedLimit_eq : p_11_1_0_0_0.seedLimit = (1657024127017394703874197 / 1295500833480490 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0.history p_11_1_0_0_0_seedTab p_11_1_0_0_0_seedRun]; decide +kernel
private def p_11_1_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML4).getD i (fun _ => 0)
private theorem p_11_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 2) i k = p_11_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 2) p_11_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_pointLimit_eq : p_11_1_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 2) (fun _ => p_11_1_0_0_0.initialMass) p_11_1_0_0_0_pointTab p_11_1_0_0_0_pointRun]; decide +kernel
theorem p_11_1_0_0_0_valid : p_11_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_1_0_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_0_0_0

section Prof_p_11_1_1_0_0
def p_11_1_1_0_0 : Profile := ⟨HS5, ML11, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_11_1_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML3).getD i (fun _ => 0)
private theorem p_11_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 0) i k = p_11_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_seedLimit_eq : p_11_1_1_0_0.seedLimit = (1653093396118498209945597 / 1295500833480490 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0.history p_11_1_1_0_0_seedTab p_11_1_1_0_0_seedRun]; decide +kernel
private def p_11_1_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML4).getD i (fun _ => 0)
private theorem p_11_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 2) i k = p_11_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 2) p_11_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_pointLimit_eq : p_11_1_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 2) (fun _ => p_11_1_1_0_0.initialMass) p_11_1_1_0_0_pointTab p_11_1_1_0_0_pointRun]; decide +kernel
theorem p_11_1_1_0_0_valid : p_11_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_1_1_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_1_0_0

section Prof_p_11_3_1_0_0
def p_11_3_1_0_0 : Profile := ⟨HS6, ML14, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_11_3_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML12).getD i (fun _ => 0)
private theorem p_11_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 0) i k = p_11_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_seedLimit_eq : p_11_3_1_0_0.seedLimit = (1551182582459743532004597 / 1295500833480490 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0.history p_11_3_1_0_0_seedTab p_11_3_1_0_0_seedRun]; decide +kernel
private def p_11_3_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML13).getD i (fun _ => 0)
private theorem p_11_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 2) i k = p_11_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 2) p_11_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_pointLimit_eq : p_11_3_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 2) (fun _ => p_11_3_1_0_0.initialMass) p_11_3_1_0_0_pointTab p_11_3_1_0_0_pointRun]; decide +kernel
theorem p_11_3_1_0_0_valid : p_11_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_3_1_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_3_1_0_0

section Prof_p_11_8_8_0_0
def p_11_8_8_0_0 : Profile := ⟨HS7, ML17, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_11_8_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML15).getD i (fun _ => 0)
private theorem p_11_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 0) i k = p_11_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_seedLimit_eq : p_11_8_8_0_0.seedLimit = (1884145195492793648459039 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0.history p_11_8_8_0_0_seedTab p_11_8_8_0_0_seedRun]; decide +kernel
private def p_11_8_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML16).getD i (fun _ => 0)
private theorem p_11_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 2) i k = p_11_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 2) p_11_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_pointLimit_eq : p_11_8_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 2) (fun _ => p_11_8_8_0_0.initialMass) p_11_8_8_0_0_pointTab p_11_8_8_0_0_pointRun]; decide +kernel
theorem p_11_8_8_0_0_valid : p_11_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_8_8_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_8_8_0_0

section Prof_p_11_9_1_0_0
def p_11_9_1_0_0 : Profile := ⟨HS8, ML18, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_11_9_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML15).getD i (fun _ => 0)
private theorem p_11_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 0) i k = p_11_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_seedLimit_eq : p_11_9_1_0_0.seedLimit = (4839748555568818830752 / 3851072632225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0.history p_11_9_1_0_0_seedTab p_11_9_1_0_0_seedRun]; decide +kernel
private def p_11_9_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML16).getD i (fun _ => 0)
private theorem p_11_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 2) i k = p_11_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 2) p_11_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_pointLimit_eq : p_11_9_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 2) (fun _ => p_11_9_1_0_0.initialMass) p_11_9_1_0_0_pointTab p_11_9_1_0_0_pointRun]; decide +kernel
theorem p_11_9_1_0_0_valid : p_11_9_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_9_1_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_1_0_0

section Prof_p_11_9_8_0_0
def p_11_9_8_0_0 : Profile := ⟨HS9, ML19, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_11_9_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML15).getD i (fun _ => 0)
private theorem p_11_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 0) i k = p_11_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_seedLimit_eq : p_11_9_8_0_0.seedLimit = (1872524250599441989794239 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0.history p_11_9_8_0_0_seedTab p_11_9_8_0_0_seedRun]; decide +kernel
private def p_11_9_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML16).getD i (fun _ => 0)
private theorem p_11_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 2) i k = p_11_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 2) p_11_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_pointLimit_eq : p_11_9_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 2) (fun _ => p_11_9_8_0_0.initialMass) p_11_9_8_0_0_pointTab p_11_9_8_0_0_pointRun]; decide +kernel
theorem p_11_9_8_0_0_valid : p_11_9_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_9_8_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_8_0_0

section Prof_p_11_9_9_0_0
def p_11_9_9_0_0 : Profile := ⟨HS10, ML20, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_11_9_9_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML15).getD i (fun _ => 0)
private theorem p_11_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 0) i k = p_11_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_seedLimit_eq : p_11_9_9_0_0.seedLimit = (1867897111966971681840239 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0.history p_11_9_9_0_0_seedTab p_11_9_9_0_0_seedRun]; decide +kernel
private def p_11_9_9_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML16).getD i (fun _ => 0)
private theorem p_11_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 2) i k = p_11_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 2) p_11_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_pointLimit_eq : p_11_9_9_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 2) (fun _ => p_11_9_9_0_0.initialMass) p_11_9_9_0_0_pointTab p_11_9_9_0_0_pointRun]; decide +kernel
theorem p_11_9_9_0_0_valid : p_11_9_9_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_11_9_9_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_9_0_0

section Prof_p_15_0_0_0_0
def p_15_0_0_0_0 : Profile := ⟨HS11, ML23, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML21).getD i (fun _ => 0)
private theorem p_15_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 0) i k = p_15_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_seedLimit_eq : p_15_0_0_0_0.seedLimit = (33128095782914617737589133 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0.history p_15_0_0_0_0_seedTab p_15_0_0_0_0_seedRun]; decide +kernel
private def p_15_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML22).getD i (fun _ => 0)
private theorem p_15_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 2) i k = p_15_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 2) p_15_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_pointLimit_eq : p_15_0_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 2) (fun _ => p_15_0_0_0_0.initialMass) p_15_0_0_0_0_pointTab p_15_0_0_0_0_pointRun]; decide +kernel
theorem p_15_0_0_0_0_valid : p_15_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_0_0_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_0_0_0_0

section Prof_p_15_11_11_0_0
def p_15_11_11_0_0 : Profile := ⟨HS12, ML26, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_15_11_11_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML24).getD i (fun _ => 0)
private theorem p_15_11_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 0) i k = p_15_11_11_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_seedLimit_eq : p_15_11_11_0_0.seedLimit = (1622245531208143028016341 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0.history p_15_11_11_0_0_seedTab p_15_11_11_0_0_seedRun]; decide +kernel
private def p_15_11_11_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML25).getD i (fun _ => 0)
private theorem p_15_11_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 2) i k = p_15_11_11_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 2) p_15_11_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_pointLimit_eq : p_15_11_11_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 2) (fun _ => p_15_11_11_0_0.initialMass) p_15_11_11_0_0_pointTab p_15_11_11_0_0_pointRun]; decide +kernel
theorem p_15_11_11_0_0_valid : p_15_11_11_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_11_11_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_11_0_0

section Prof_p_15_11_1_0_0
def p_15_11_1_0_0 : Profile := ⟨HS13, ML29, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_11_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML27).getD i (fun _ => 0)
private theorem p_15_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 0) i k = p_15_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_seedLimit_eq : p_15_11_1_0_0.seedLimit = (35998471041277213020213 / 30808581057800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0.history p_15_11_1_0_0_seedTab p_15_11_1_0_0_seedRun]; decide +kernel
private def p_15_11_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML28).getD i (fun _ => 0)
private theorem p_15_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 2) i k = p_15_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 2) p_15_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_pointLimit_eq : p_15_11_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 2) (fun _ => p_15_11_1_0_0.initialMass) p_15_11_1_0_0_pointTab p_15_11_1_0_0_pointRun]; decide +kernel
theorem p_15_11_1_0_0_valid : p_15_11_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_11_1_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_1_0_0

section Prof_p_15_11_8_0_0
def p_15_11_8_0_0 : Profile := ⟨HS14, ML32, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_15_11_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML30).getD i (fun _ => 0)
private theorem p_15_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 0) i k = p_15_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_seedLimit_eq : p_15_11_8_0_0.seedLimit = (1740004051743457259160341 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0.history p_15_11_8_0_0_seedTab p_15_11_8_0_0_seedRun]; decide +kernel
private def p_15_11_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML31).getD i (fun _ => 0)
private theorem p_15_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 2) i k = p_15_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 2) p_15_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_pointLimit_eq : p_15_11_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 2) (fun _ => p_15_11_8_0_0.initialMass) p_15_11_8_0_0_pointTab p_15_11_8_0_0_pointRun]; decide +kernel
theorem p_15_11_8_0_0_valid : p_15_11_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_11_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_8_0_0

section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile := ⟨HS15, ML35, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML33).getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = (868844539862758854456349 / 831831688560600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML34).getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_15_15_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_15_0_0

section Prof_p_15_15_6_0_0
def p_15_15_6_0_0 : Profile := ⟨HS16, ML38, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_15_6_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML36).getD i (fun _ => 0)
private theorem p_15_15_6_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 0) i k = p_15_15_6_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_seedLimit_eq : p_15_15_6_0_0.seedLimit = (898297944571875305236453 / 831831688560600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0.history p_15_15_6_0_0_seedTab p_15_15_6_0_0_seedRun]; decide +kernel
private def p_15_15_6_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML37).getD i (fun _ => 0)
private theorem p_15_15_6_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 2) i k = p_15_15_6_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 2) p_15_15_6_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_pointLimit_eq : p_15_15_6_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 2) (fun _ => p_15_15_6_0_0.initialMass) p_15_15_6_0_0_pointTab p_15_15_6_0_0_pointRun]; decide +kernel
theorem p_15_15_6_0_0_valid : p_15_15_6_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_15_6_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_6_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_6_0_0

section Prof_p_15_3_0_0_0
def p_15_3_0_0_0 : Profile := ⟨HS17, ML41, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_3_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML39).getD i (fun _ => 0)
private theorem p_15_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 0) i k = p_15_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_seedLimit_eq : p_15_3_0_0_0.seedLimit = (30892440829834297008322733 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0.history p_15_3_0_0_0_seedTab p_15_3_0_0_0_seedRun]; decide +kernel
private def p_15_3_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML40).getD i (fun _ => 0)
private theorem p_15_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 2) i k = p_15_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 2) p_15_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_pointLimit_eq : p_15_3_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 2) (fun _ => p_15_3_0_0_0.initialMass) p_15_3_0_0_0_pointTab p_15_3_0_0_0_pointRun]; decide +kernel
theorem p_15_3_0_0_0_valid : p_15_3_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_3_0_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_0_0_0

section Prof_p_15_3_1_0_0
def p_15_3_1_0_0 : Profile := ⟨HS18, ML42, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_3_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML39).getD i (fun _ => 0)
private theorem p_15_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 0) i k = p_15_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_seedLimit_eq : p_15_3_1_0_0.seedLimit = (30813826211856367129750733 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0.history p_15_3_1_0_0_seedTab p_15_3_1_0_0_seedRun]; decide +kernel
private def p_15_3_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML40).getD i (fun _ => 0)
private theorem p_15_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 2) i k = p_15_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 2) p_15_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_pointLimit_eq : p_15_3_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 2) (fun _ => p_15_3_1_0_0.initialMass) p_15_3_1_0_0_pointTab p_15_3_1_0_0_pointRun]; decide +kernel
theorem p_15_3_1_0_0_valid : p_15_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_3_1_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_1_0_0

section Prof_p_15_3_2_0_0
def p_15_3_2_0_0 : Profile := ⟨HS19, ML45, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_3_2_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML43).getD i (fun _ => 0)
private theorem p_15_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 0) i k = p_15_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_seedLimit_eq : p_15_3_2_0_0.seedLimit = (28970350078717292171902733 / 25910016669609800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0.history p_15_3_2_0_0_seedTab p_15_3_2_0_0_seedRun]; decide +kernel
private def p_15_3_2_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML44).getD i (fun _ => 0)
private theorem p_15_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 2) i k = p_15_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 2) p_15_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_pointLimit_eq : p_15_3_2_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 2) (fun _ => p_15_3_2_0_0.initialMass) p_15_3_2_0_0_pointTab p_15_3_2_0_0_pointRun]; decide +kernel
theorem p_15_3_2_0_0_valid : p_15_3_2_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_3_2_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_2_0_0

section Prof_p_15_8_8_0_0
def p_15_8_8_0_0 : Profile := ⟨HS20, ML48, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_15_8_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML46).getD i (fun _ => 0)
private theorem p_15_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 0) i k = p_15_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_seedLimit_eq : p_15_8_8_0_0.seedLimit = (1871591352786829287815141 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0.history p_15_8_8_0_0_seedTab p_15_8_8_0_0_seedRun]; decide +kernel
private def p_15_8_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML47).getD i (fun _ => 0)
private theorem p_15_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 2) i k = p_15_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 2) p_15_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_pointLimit_eq : p_15_8_8_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 2) (fun _ => p_15_8_8_0_0.initialMass) p_15_8_8_0_0_pointTab p_15_8_8_0_0_pointRun]; decide +kernel
theorem p_15_8_8_0_0_valid : p_15_8_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_8_8_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_8_8_0_0

section Prof_p_15_9_8_0_0
def p_15_9_8_0_0 : Profile := ⟨HS21, ML49, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_15_9_8_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML46).getD i (fun _ => 0)
private theorem p_15_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 0) i k = p_15_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_seedLimit_eq : p_15_9_8_0_0.seedLimit = (1859970407893477629150341 / 1525024762361100 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0.history p_15_9_8_0_0_seedTab p_15_9_8_0_0_seedRun]; decide +kernel
private def p_15_9_8_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML47).getD i (fun _ => 0)
private theorem p_15_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 2) i k = p_15_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 2) p_15_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_pointLimit_eq : p_15_9_8_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 2) (fun _ => p_15_9_8_0_0.initialMass) p_15_9_8_0_0_pointTab p_15_9_8_0_0_pointRun]; decide +kernel
theorem p_15_9_8_0_0_valid : p_15_9_8_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_15_9_8_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_9_8_0_0

end
end Koala6978.Band78A1.WideProfiles

set_option Elab.async false
set_option autoImplicit true
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Koala6978.Band78A1.WideProfiles
noncomputable section

open _root_.Lower6960 _root_.Research6969 Research6966
open K1_14 (Shape)
open P1_7_4 (Mass)
open Koala6978.Band78A1.WideShrink
  (Profile weightedBill_eq_of_table running_eq_table_fast history_step_of_fast)

section Prof_p_16_0_0_0_0
def p_16_0_0_0_0 : Profile := ⟨HS22, ML52, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML50).getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = (73430610513657406001617399 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML51).getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0

section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile := ⟨HS23, ML55, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML53).getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = (36688673436545508071870609 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML54).getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS24, ML56, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML50).getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = (72974659214671044677653399 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML51).getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0

section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile := ⟨HS25, ML57, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML53).getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = (36460697787052327409888609 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML54).getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0

section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile := ⟨HS26, ML60, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML58).getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = (36460697787052327409888609 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML59).getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0

section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile := ⟨HS27, ML63, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML61).getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = (34209347969383416092879009 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]; decide +kernel
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML62).getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]; decide +kernel
theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_18_16_16_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_16_0_0

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS28, ML66, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML64).getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = (68016008280346860719670199 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML65).getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile := ⟨HS29, ML69, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML67).getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = (33981372319890235430897009 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML68).getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0

section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile := ⟨HS30, ML70, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML61).getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = (33981372319890235430897009 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML62).getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_16_16_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_16_0_0

section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile := ⟨HS31, ML71, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML67).getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = (33784051023266759287305809 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML68).getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS32, ML72, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML61).getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = (33784051023266759287305809 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML62).getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile := ⟨HS33, ML75, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML73).getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = (31747046531466918459495809 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML74).getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS34, ML78, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML76).getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = (29917522886642124859234009 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML77).getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS35, ML81, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML79).getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = (31668478652263053937569809 / 25894612379080900 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML80).getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile := ⟨HS36, ML82, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML64).getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = (67621365687099908432487799 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML65).getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 523405254733 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_1_0_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_0_0_0

section Prof_p_19_1_1_0_0
def p_19_1_1_0_0 : Profile := ⟨HS37, ML83, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML64).getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = (67464229928692179388635799 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML65).getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
theorem p_19_1_1_0_0_valid : p_19_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_19_1_1_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_1_0_0

section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile := ⟨HS38, ML84, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML0).getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = (73067377024944476149093711 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML1).getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 541311544961 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_1_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_0_0_0_0

section Prof_p_22_16_0_0_0
def p_22_16_0_0_0 : Profile := ⟨HS39, ML87, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_22_16_0_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML85).getD i (fun _ => 0)
private theorem p_22_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 0) i k = p_22_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_seedLimit_eq : p_22_16_0_0_0.seedLimit = (67999294559259074277454131 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0.history p_22_16_0_0_0_seedTab p_22_16_0_0_0_seedRun]; decide +kernel
private def p_22_16_0_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML86).getD i (fun _ => 0)
private theorem p_22_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 2) i k = p_22_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 2) p_22_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_pointLimit_eq : p_22_16_0_0_0.pointLimit = 561999621791 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 2) (fun _ => p_22_16_0_0_0.initialMass) p_22_16_0_0_0_pointTab p_22_16_0_0_0_pointRun]; decide +kernel
theorem p_22_16_0_0_0_valid : p_22_16_0_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_22_16_0_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_16_0_0_0

section Prof_p_23_17_1_0_0
def p_23_17_1_0_0 : Profile := ⟨HS40, ML88, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_23_17_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML85).getD i (fun _ => 0)
private theorem p_23_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 0) i k = p_23_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_seedLimit_eq : p_23_17_1_0_0.seedLimit = (66991564908618031622455731 / 51789224758161800 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0.history p_23_17_1_0_0_seedTab p_23_17_1_0_0_seedRun]; decide +kernel
private def p_23_17_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML86).getD i (fun _ => 0)
private theorem p_23_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 2) i k = p_23_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 2) p_23_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_pointLimit_eq : p_23_17_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 2) (fun _ => p_23_17_1_0_0.initialMass) p_23_17_1_0_0_pointTab p_23_17_1_0_0_pointRun]; decide +kernel
theorem p_23_17_1_0_0_valid : p_23_17_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_23_17_1_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_17_1_0_0

section Prof_p_23_1_1_0_0
def p_23_1_1_0_0 : Profile := ⟨HS41, ML91, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_23_1_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML89).getD i (fun _ => 0)
private theorem p_23_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 0) i k = p_23_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_seedLimit_eq : p_23_1_1_0_0.seedLimit = (8380603568648052685041489 / 6473653094770225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0.history p_23_1_1_0_0_seedTab p_23_1_1_0_0_seedRun]; decide +kernel
private def p_23_1_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML90).getD i (fun _ => 0)
private theorem p_23_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 2) i k = p_23_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 2) p_23_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_pointLimit_eq : p_23_1_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 2) (fun _ => p_23_1_1_0_0.initialMass) p_23_1_1_0_0_pointTab p_23_1_1_0_0_pointRun]; decide +kernel
theorem p_23_1_1_0_0_valid : p_23_1_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_23_1_1_0_0 W31 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_1_1_0_0

section Prof_p_23_23_7_0_0
def p_23_23_7_0_0 : Profile := ⟨HS42, ML94, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_23_23_7_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML92).getD i (fun _ => 0)
private theorem p_23_23_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 0) i k = p_23_23_7_0_0_seedTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_seedLimit_eq : p_23_23_7_0_0.seedLimit = (1573779586090069114856148379 / 1398309068470368600 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0.history p_23_23_7_0_0_seedTab p_23_23_7_0_0_seedRun]; decide +kernel
private def p_23_23_7_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML93).getD i (fun _ => 0)
private theorem p_23_23_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 2) i k = p_23_23_7_0_0_pointTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 2) p_23_23_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_pointLimit_eq : p_23_23_7_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 2) (fun _ => p_23_23_7_0_0.initialMass) p_23_23_7_0_0_pointTab p_23_23_7_0_0_pointRun]; decide +kernel
theorem p_23_23_7_0_0_valid : p_23_23_7_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_23_23_7_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_23_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_23_7_0_0

section Prof_p_23_3_1_0_0
def p_23_3_1_0_0 : Profile := ⟨HS43, ML97, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_23_3_1_0_0_seedTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML95).getD i (fun _ => 0)
private theorem p_23_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 0) i k = p_23_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_seedLimit_eq : p_23_3_1_0_0.seedLimit = (7871352445698092478088989 / 6473653094770225 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0.history p_23_3_1_0_0_seedTab p_23_3_1_0_0_seedRun]; decide +kernel
private def p_23_3_1_0_0_pointTab (i : ℕ) : Mass := ((fun _ => 0 : Mass) :: ML96).getD i (fun _ => 0)
private theorem p_23_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 2) i k = p_23_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 2) p_23_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_pointLimit_eq : p_23_3_1_0_0.pointLimit = 516275465543 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 2) (fun _ => p_23_3_1_0_0.initialMass) p_23_3_1_0_0_pointTab p_23_3_1_0_0_pointRun]; decide +kernel
theorem p_23_3_1_0_0_valid : p_23_3_1_0_0.Valid where
  initial_small k := by fin_cases k <;> decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩
  moving_seed_small i := by fin_cases i <;> decide +kernel
  history_zero k := by fin_cases k <;> decide +kernel
  history_step_le := history_step_of_fast p_23_3_1_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_3_1_0_0

end
end Koala6978.Band78A1.WideProfiles
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace p_0_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571344395556,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1597679311617,15138528203,8852087848,509372338],
![10808249371,88399772087,3759605548,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,199622140779,0,432309952],
![9824681465161,271987680741,86809623556,831106074],
![40839404333521,0,0,137866308],
![0,557288645199,46123522220,0],
![22630721491215,234476909644,3688261903,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2024312406750,131149970987,21358194357,398721217]
  | some i => match i.val with
    | 1 => ![440665876803,119794491253,19166807545,406539177]
    | 3 => ![440665876803,119794491253,19166807545,406539177]
    | 4 => ![440665876803,119794491253,19166807545,406539177]
    | 5 => ![1844718706195,110343053320,19136786825,446824456]
    | 7 => ![1867562852907,110343053320,19136786825,446824456]
    | 9 => ![1690488236633,110343053320,20581329070,480369076]
    | 10 => ![2018624294046,110343053320,19136786825,446824456]
    | 12 => ![1924183363906,111694281131,22344381504,418123660]
    | 13 => ![2435056342688,110343053320,19136786825,446824456]
    | 15 => ![1949398302276,110343053320,19136786825,446824456]
    | 16 => ![2173649185594,115123190212,23071035092,374776816]
    | 17 => ![2103047479282,110343053320,19136786825,446824456]
    | 18 => ![2480945021994,116120942374,26388320709,354975138]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815982,139745719,166454040,187077190],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815982,139745719,166454040,187077190],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815982,139745719,166454040,187077190],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618809,128920451,128920451,195723311,114197338,170456466,170456466,214417546,214417546,114197338,114150349,114150349,114150349,80647816,143815982,139745719,168453964,187077190],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,1925196,3437878,2230374,2230374,1743573,1743573,3437878,3439512,3439512,3439512,4951529,2690632,2780017,2263722,2029626]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920451,128920451,139618808,128920451,128920451,196837270,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81003419,143815982,139745719,168522936,187077190],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,1911742,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4930379,2690632,2780017,2262574,2029626]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482,112229483,112229483,112229483,112229483,125517126,125517126,150160366,125517126,125517126,170456466,116387349,214178052,214178052,214178052,214178052,116387349,116387349,116387349,116387349,78246998,143815982,141448777,167988304,187077190],[3506301,3506301,3506301,3506301,3506301,3114322,3114322,2568370,3114322,3114322,2230374,3369951,1745545,1745545,1745545,1745545,3369951,3369951,3369951,3369951,5115241,2690632,2742617,2271477,2029626]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,204203522,114197338,214417546,170456466,170456466,214417546,114197338,114150348,114150348,114150348,83354902,143815982,139745719,168979027,187077190],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,1827687,3437878,1743573,2230374,2230374,1743573,3437878,3439512,3439512,3439512,4790523,2690632,2780017,2254978,2029626]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223,127744223,127744223,127744223,127744223,138485699,138485699,163023574,138485699,138485699,199598254,123434653,227146624,227146624,227146624,227146624,123434653,123434653,123434653,123434653,81884790,145463802,143526913,168693886,187077190],[3051965,3051965,3051965,3051965,3051965,2807687,2807687,2354156,2807687,2807687,1878394,3172630,1638747,1638747,1638747,1638747,3172630,3172630,3172630,3172630,4877959,2654446,2696980,2259727,2029626]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809,139618809,139618809,139618809,139618809,128920451,128920451,139618809,128920451,128920451,204203522,114197338,214417546,214417546,214417546,214417546,114197338,114150349,114150349,114150349,89837253,143815982,139745719,170236336,187077190],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,1827687,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4430712,2690632,2780017,2234040,2029626]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618809,128920451,128920451,200827831,114197338,214417546,214417546,170456466,214417546,114197338,114150349,114150349,114150349,82277301,143815982,139745719,168770017,187077190],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,1863543,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,4854614,2690632,2780017,2258459,2029626]⟩,
⟨48940,115070622277,10267019777,0,0,0,0,[144305974,144305974,144305974,144305974,144305974,152329454,152329454,168325227,152329454,152329454,170456466,128297037,170456466,240990380,240990380,240990380,128297037,128297037,128297037,128297037,85768079,148588773,144383430,169447084,187077190],[2679872,2679872,2679872,2679872,2679872,2532248,2532248,2265866,2532248,2532248,2230374,3036486,2230374,1524742,1524742,1524742,3036486,3036486,3036486,3036486,4646997,2594543,2678171,2247184,2029626]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,204203522,114197338,214417546,214417546,170456466,214417546,114197338,114150348,114150348,114150348,84669064,143815982,139745719,169233921,187077190],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,1827687,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,4712362,2690632,2780017,2250734,2029626]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982,164706982,164706982,164706982,164706982,160365071,160365071,192528096,160365071,160365071,226747795,140224350,170456466,258043321,258043321,258043321,140224350,140224350,140224350,140224350,90551571,149329403,148293564,170374885,187077190],[2326122,2326122,2326122,2326122,2326122,2398429,2398429,1963789,2398429,2398429,1642032,2769506,2230374,1407244,1407244,1407244,2769506,2769506,2769506,2769506,4394632,2582209,2599459,2231733,2029626]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683,134391683,134391683,134391683,134391683,144042225,144042225,155607660,144042225,144042225,170456466,122029746,229218037,229218037,229218037,229218037,122029746,122029746,122029746,122029746,83443442,146474323,142328823,168996200,187077190],[2897593,2897593,2897593,2897593,2897593,2685664,2685664,2477655,2685664,2685664,2230374,3211967,1621689,1621689,1621689,1621689,3211967,3211967,3211967,3211967,4785257,2632254,2723291,2254692,2029626]⟩]
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg mn ≤ 128771432882658429 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 ![5000000000000,1490000000000,0,0] 128771432882658429 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_0_0_0_0_0 128771432882658429 ≤ 131345225974991865 := by decide +kernel
end p_0_0_0_0_0_v

namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985988110287,11299214864,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![674991923992,82358454863,11486065645,537458917],
![3644033673,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,484656977134,80535863194,1397161281],
![9051343025262,0,0,0],
![41829765473686,0,0,116969599],
![0,799937712206,29200949500,0],
![22635039593066,0,28826455077,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563727006286,133158259901,20980702983,428493204]
  | some i => match i.val with
    | 1 => ![440665607419,123411226343,18350575204,406539117]
    | 3 => ![415912191065,123411226343,18350575204,431079839]
    | 4 => ![415912191065,123411226343,18350575204,431079839]
    | 5 => ![1398256649086,112418996390,18320554484,486228120]
    | 7 => ![1410799202467,112418996390,18320554484,486228120]
    | 9 => ![1294150375772,112422914938,18337173259,522485695]
    | 10 => ![1530204681617,112600236761,19089214964,469355505]
    | 12 => ![1323662819663,112574062635,22094425337,510779808]
    | 13 => ![1821273463731,112418996390,18320554484,486228120]
    | 15 => ![1461830890587,112418996390,18320554484,486228120]
    | 16 => ![1614898133391,113647174897,19555264616,459125720]
    | 17 => ![1578272049244,112418996390,18320554484,486228120]
    | 18 => ![1650967256892,115079186699,24286332423,404119587]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,105361683,105361683,133663588,105361683,105361683,125498240,94994938,142819394,142819394,142819394,142819394,94994938,94994938,94994938,94994938,67388104,133850054,130061845,166528777,187077190],[5498297,5498297,5498297,5498297,5498297,3745099,3745099,2913582,3745099,3745099,3114851,4172648,2712518,2712518,2712518,2712518,4172648,4172648,4172648,4172648,5970905,2909487,2992678,2295783,2029626]⟩,
⟨66736,123354930052,18341244523,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,103988013,103988013,133663588,103988013,103988013,124291168,94081254,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,3792862,3792862,2913582,3792862,3792862,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,123354930052,18341244523,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,103988013,103988013,133663588,103988013,103988013,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,133850055,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,3792862,3792862,2913582,3792862,3792862,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,112367644932,12443495005,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729132,133663588,123729132,123729132,149178449,107168382,169767924,169767924,169767924,169767924,107168382,107168382,107168382,107168382,74947391,133850054,130061845,167994968,187077190],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,2909487,2992678,2271366,2029626]⟩,
⟨49888,112367644932,10353223473,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729132,123729132,133663588,123729132,123729132,149790076,107168382,170463967,170463967,170463967,170463967,107168382,107168382,107168383,107168383,75142637,133850054,130061845,168032837,187077190],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,2574537,3682279,2230284,2230284,2230284,2230284,3682279,3682279,3682279,3682279,5329985,2909487,2992678,2270736,2029626]⟩,
⟨53272,112371561716,13482918576,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841373,144101885,107228136,163990697,163990697,163990697,163990697,107228136,107228136,107228136,107228136,73326831,133854833,130081434,167680646,187077190],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,2684354,3680201,2338050,2338050,2338050,2338050,3680201,3680201,3680201,3680201,5470560,2909382,2992248,2276601,2029626]⟩,
⟨58946,112548803771,15982205689,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,155612677,109932106,177090198,177090198,170456466,177090198,109932106,109932106,109932106,109932106,77001350,134071077,130967877,168393351,187077190],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2150251,2150251,2230374,2150251,3586182,3586182,3586182,3586182,5201409,2904634,2972781,2264732,2029626]⟩,
⟨51784,112522641420,10779217396,0,0,0,0,[105845341,105845341,105845341,105845341,105845341,128170738,128170738,161200531,128170738,128170738,145541009,110166160,165628448,165628448,165628448,165628448,110166160,110166160,110166160,110166160,73786234,134039157,134039157,167769751,187077190],[3728281,3728281,3728281,3728281,3728281,3040022,3040022,2384516,3040022,3040022,2652750,3578044,2310776,2310776,2310776,2310776,3578044,3578044,3578044,3578044,5433989,2905335,2905335,2275117,2029626]⟩,
⟨46746,112367644932,8306100068,0,0,0,0,[133663588,133663588,133663588,133663588,133663588,123729132,123729132,133663588,123729132,123729132,169806158,107168382,193242650,193242650,170456466,193242650,107168382,107168382,107168382,107168382,81532247,133850054,130061845,169272158,187077190],[2913582,2913582,2913582,2913582,2913582,3164385,3164385,2913582,3164385,3164385,2241204,3682279,1955158,1955158,2230374,1955158,3682279,3682279,3682279,3682279,4898927,2909487,2992678,2250097,2029626]⟩,
⟨49416,112367644932,10189367219,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168382,173295900,173295900,173295900,170456466,107168383,107168382,107168382,107168382,75937018,133850055,130061845,168186914,187077190],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2196079,2196079,2196079,2230374,3682279,3682279,3682279,3682279,5275034,2909487,2992678,2268170,2029626]⟩,
⟨48940,113595270945,10573909108,0,0,0,0,[129133696,129133696,129133696,129133696,129133696,132068018,132068018,142672019,132068018,132068018,159742611,111607789,181790142,181790142,170456466,181790142,111607789,111607789,111607789,111607789,78319724,135347815,131517217,168649061,187077190],[3013060,3013060,3013060,3013060,3013060,2948622,2948622,2715754,2948622,2948622,2408795,3527918,2093484,2093484,2230374,2093484,3527918,3527918,3527918,3527918,5110210,2876596,2960717,2260473,2029626]⟩,
⟨54848,112367644932,12982988336,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,157956599,107168382,170456466,179757626,170456466,170456466,107168382,107168383,107168383,107168382,77749586,133850054,130061845,168538478,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2230374,2118033,2230374,2230374,3682279,3682279,3682279,3682279,5149650,2909487,2992678,2262315,2029626]⟩,
⟨50132,115026638559,9750340500,0,0,0,0,[132017925,132017925,132017925,132017925,132017925,146334035,146334035,177192018,146334035,146334035,161501459,122247301,170456466,170456466,183791745,183791745,122247301,122247301,122247301,122247301,78881190,137094151,137094151,168757962,187077190],[2949722,2949722,2949722,2949722,2949722,2635335,2635335,2149021,2635335,2635335,2379504,3205875,2230374,2230374,2069308,2069308,3205875,3205875,3205875,3205875,5071371,2838246,2838246,2258660,2029626]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835,125041835,125041835,125041835,125041835,141492755,141492755,152853488,141492755,141492755,157247331,116625275,170456466,170456466,178950466,170456466,116625275,116625275,116625275,116625275,77523171,137040608,133162100,168494563,187077190],[3127630,3127630,3127630,3127630,3127630,2741651,2741651,2523521,2741651,2741651,2450349,3363289,2230374,2230374,2127782,2230374,3363289,3363289,3363289,3363289,5165312,2839422,2924595,2263046,2029626]⟩]
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg mn ≤ 123232056868904447 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 ![5000000000000,1490000000000,0,0] 123232056868904447 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_10_0_0_0_0 123232056868904447 ≤ 125812316188917190 := by decide +kernel
end p_10_0_0_0_0_v

namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450763032480,0,0,365234402],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969410185501,23160536920,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![691569848777,82358454863,11486065645,0],
![3749408244,0,0,555349512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,223220378367,80535863194,1514130878],
![9051237550883,261436598768,0,0],
![0,0,0,0],
![41829765473686,799937712206,29200949500,0],
![22635039692874,0,28826455077,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627684092,111526199318,19936599126,462261488]
  | some i => match i.val with
    | 1 => ![440665690946,123411226343,18350575204,406539173]
    | 3 => ![437124554592,123411226343,18350575204,410049830]
    | 4 => ![437124554592,123411226343,18350575204,410049830]
    | 5 => ![1398256649087,100557674335,18320554484,482365829]
    | 7 => ![1410799202468,100557674335,18320554484,477587997]
    | 9 => ![1294150375773,100561592881,18337173259,522485695]
    | 10 => ![1530204681618,100738914704,19089214964,451464909]
    | 12 => ![1386487881389,100828038996,21334721062,486848705]
    | 13 => ![1821273463732,100557674335,18320554484,468337524]
    | 15 => ![1461830890588,100557674335,18320554484,468337524]
    | 16 => ![1522193729687,102699001531,20472968925,441229651]
    | 17 => ![1578272049245,100557674335,18320554484,468337524]
    | 18 => ![1746705524556,103449243249,23496916698,386568693]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71282180,71282180,71282180,71282180,71282180,103264565,103264565,133663588,103264565,103264565,124463855,94211968,141642244,141642244,141642244,141642244,94211968,94211968,94211968,94211968,67057904,133850054,130061845,166464732,187077190],[5633327,5633327,5633327,5633327,5633327,3823061,3823061,2913582,3823061,3823061,3143813,4209750,2738368,2738368,2738368,2738368,4209750,4209750,4209750,4209750,6000877,2909487,2992678,2296850,2029626]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,123354930052,18341244523,134854092,2887438,99527849,3981025,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002778,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729133,123729132,133663588,123729132,123729133,149178449,107168382,169767924,169767924,169767924,169767924,107168382,107168382,107168382,107168382,74947391,133850054,130061845,167994968,187077190],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,2909487,2992678,2271366,2029626]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729132,123729132,133663588,123729132,123729132,149790076,107168382,170463967,170463967,170463967,170463967,107168382,107168382,107168382,107168382,75142637,133850055,130061845,168032837,187077190],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,2574537,3682279,2230284,2230284,2230284,2230284,3682279,3682279,3682279,3682279,5329985,2909487,2992678,2270736,2029626]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841373,123841372,144101885,107228136,163990697,163990697,163990697,163990697,107228136,107228136,107228136,107228136,73326831,133854833,130081434,167680646,187077190],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,2684354,3680201,2338050,2338050,2338050,2338050,3680201,3680201,3680201,3680201,5470560,2909382,2992248,2276601,2029626]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920451,155612677,109932106,177090198,170456466,177090198,177090198,109932106,109932106,109932106,109932106,77001350,134071077,130967877,168393351,187077190],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2150251,2230374,2150251,2150251,3586182,3586182,3586182,3586182,5201409,2904634,2972781,2264732,2029626]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098,110869098,110869098,110869098,110869098,129702140,129702140,155657105,129702140,129702140,148604575,112485103,169114845,169114845,169114845,169114845,112485103,112485103,112485103,112485103,74764197,134179764,133615043,167959435,187077190],[3553603,3553603,3553603,3553603,3553603,3000577,3000577,2476832,3000577,3000577,2594279,3497413,2252717,2252717,2252717,2252717,3497413,3497413,3497413,3497413,5356164,2902247,2914648,2271958,2029626]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,123729132,123729132,133663588,123729132,123729132,169806158,107168382,193242650,193242650,193242650,170456466,107168382,107168382,107168382,107168382,81532247,133850054,130061845,169272158,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2241204,3682279,1955158,1955158,1955158,2230374,3682279,3682279,3682279,3682279,4898927,2909487,2992678,2250097,2029626]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168383,170456466,173295900,173295900,170456466,107168382,107168382,107168382,107168382,75937018,133850054,130061845,168186914,187077190],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2230374,2196079,2196079,2230374,3682279,3682279,3682279,3682279,5275034,2909487,2992678,2268170,2029626]⟩,
⟨48940,102652022592,12850225325,0,0,0,0,[121720680,121720680,121720680,121720680,121720680,138267966,138267966,149369773,138267966,138267966,155222039,114908481,170456466,176645644,176645644,176645644,114908481,114908481,114908481,114908481,76876649,136461398,132599283,168369164,187077190],[3220620,3220620,3220620,3220620,3220620,2812469,2812469,2581536,2812469,2812469,2484077,3413151,2230374,2155620,2155620,2155620,3413151,3413151,3413151,3413151,5210035,2852141,2936955,2265135,2029626]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729133,157956599,107168382,179757626,179757626,179757626,179757626,107168382,107168382,107168382,107168382,77749586,133850054,130061845,168538478,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2118033,2118033,2118033,2118033,3682279,3682279,3682279,3682279,5149650,2909487,2992678,2262315,2029626]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,147545180,147545180,171432456,147545180,147545180,166169974,125781098,189104604,170456466,170456466,189104604,125781098,125781098,125781098,125781098,80371491,137376316,136163655,169047019,187077190],[2781602,2781602,2781602,2781602,2781602,2611922,2611922,2218586,2611922,2611922,2301758,3106931,2005138,2230374,2230374,2005138,3106931,3106931,3106931,3106931,4968279,2832049,2858680,2253846,2029626]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,151878527,112882808,172840664,172840664,172840664,172840664,112882808,112882808,112882808,112882808,75809321,135777980,131935207,168162146,187077190],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,2539757,3483585,2201577,2201577,2201577,2201577,3483585,3483585,3483585,3483585,5283867,2867149,2951538,2268582,2029626]⟩]
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg mn ≤ 119922369826190086 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 ![5000000000000,1490000000000,0,0] 119922369826190086 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_0_0_0_0 119922369826190086 ≤ 122419569172413156 := by decide +kernel
end p_11_0_0_0_0_v

namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1474771160418,32309073054,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41472673933,8876803281,626479955],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1931584695669,307993597586,0,540911896],
![7502791111316,1017638072738,76128595060,1052174742],
![892262121675,0,0,0],
![42758863513028,0,35519464801,0],
![22583793450529,0,29713049434,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749769844462,96708616138,18302807019,588432500]
  | some i => match i.val with
    | 1 => ![440665799945,126252641375,17709318717,407046737]
    | 3 => ![440665799945,126252641375,17709318717,407046737]
    | 4 => ![440665799945,126252641375,17709318717,407046737]
    | 5 => ![757384670436,91257938145,17679297824,581930158]
    | 7 => ![914377071025,92693164011,19120488544,509526801]
    | 9 => ![716630066181,91760385436,17845947649,616730798]
    | 10 => ![829016943010,97462285098,19340604874,529344676]
    | 12 => ![663751887922,91257938145,19515687620,668099999]
    | 13 => ![1020172178997,91257938145,17679297824,527816861]
    | 15 => ![825866435598,91257938145,17679297824,531592894]
    | 16 => ![635058259172,92190223352,17679297824,699658583]
    | 17 => ![835597355832,91257938145,17704081084,527817117]
    | 18 => ![652276636746,91257938145,20852731999,679638398]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126195066879,17700276503,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,107967087,107967087,128984990,107967087,107967087,94872825,95481128,107967087,107967087,107967087,107967087,95481128,95481128,95481128,95481128,60353500,113994462,121035499,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,3654507,3654507,3017224,3654507,3654507,4177810,4152095,3654507,3654507,3654507,3654507,4152095,4152095,4152095,4152095,6689122,3444932,3239805,2304774,2035701]⟩,
⟨66736,126195066879,17700276503,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,107967087,107967087,128984990,107967087,107967087,94872825,95481128,107967087,107967087,107967087,107967087,95481128,95481128,95481128,95481128,60353500,113994462,121035499,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,3654507,3654507,3017224,3654507,3654507,4177810,4152095,3654507,3654507,3654507,3654507,4152095,4152095,4152095,4152095,6689122,3444932,3239805,2304774,2035701]⟩,
⟨66736,126195066879,17700276503,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,107967087,107967087,128984990,107967087,107967087,94872825,95481128,107967087,107967087,107967087,107967087,95481128,95481128,95481128,95481128,60353500,113994462,121035499,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,3654507,3654507,3017224,3654507,3654507,4177810,4152095,3654507,3654507,3654507,3654507,4152095,4152095,4152095,4152095,6689122,3444932,3239805,2304774,2035701]⟩,
⟨53888,91216105945,17135632882,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,119398268,119398268,128984990,119398268,119398268,108847265,95481128,123870267,123870267,123870267,123870267,95481128,95481128,95481128,95481128,64814475,116878265,121035499,166854141,186574215],[4247622,4247622,4247622,4247622,4247622,3285647,3285647,3017224,3285647,3285647,3623903,4152095,3160433,3160433,3160433,3160433,4152095,4152095,4152095,4152095,6213383,3356205,3239805,2290365,2035701]⟩,
⟨49888,92650686178,14624865872,0,0,0,0,[112835209,112835209,112835209,112835209,112835209,129133696,129133696,139502095,129133696,129133696,116502729,100664018,132582330,132582330,132582330,132582330,100664018,100664018,100664018,100664018,67258281,118458066,122734606,167328139,186574215],[3485240,3485240,3485240,3485240,3485240,3013060,3013060,2785367,3013060,3013060,3366720,3932995,2937327,2937327,2937327,2937327,3932995,3932995,3932995,3932995,5982689,3311972,3192231,2282471,2035701]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[88433006,88433006,88433006,88433006,88433006,120359971,120359971,130023911,120359971,120359971,106859942,95993115,121608655,121608655,121608655,121608655,95993115,95993115,95993115,95993115,64180074,116468155,121203343,166731093,186574215],[4501638,4501638,4501638,4501638,4501638,3258720,3258720,2993511,3258720,3258720,3693003,4130452,3223757,3223757,3223757,3223757,4130452,4130452,4130452,4130452,6278513,3367688,3235106,2292414,2035701]⟩,
⟨58946,97417661885,19330858185,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,127845393,127845393,140911572,127845393,127845393,112340288,101358617,127845393,127845393,127845393,127845393,101358617,101358617,101358617,101358617,65929531,117599094,122962317,167070416,186574215],[3863766,3863766,3863766,3863766,3863766,3049132,3049132,2754414,3049132,3049132,3502449,3903632,3049132,3049132,3049132,3049132,3903632,3903632,3903632,3903632,6103299,3336023,3185855,2286763,2035701]⟩,
⟨51784,91216105945,15533159345,0,0,0,0,[81907753,81907753,81907753,81907753,81907753,118674247,118674247,142385458,118674247,118674247,104281420,95481128,118674247,118674247,118674247,118674247,95481128,95481128,95481128,95481128,63356948,115936045,123200433,166571441,186574215],[4876593,4876593,4876593,4876593,4876593,3305919,3305919,2722047,3305919,3305919,3782660,4152095,3305919,3305919,3305919,3305919,4152095,4152095,4152095,4152095,6363019,3382587,3179188,2295073,2035701]⟩,
⟨46746,91216105945,12866165380,0,0,0,0,[125890453,125890453,125890453,125890453,125890453,119398268,119398268,128984990,119398268,119398268,121661646,95481128,138453276,138453276,138453276,138453276,95481128,95481128,95481128,95481128,68905130,119522674,121035499,167647560,186574215],[3103869,3103869,3103869,3103869,3103869,3285647,3285647,3017224,3285647,3285647,3222273,4152095,2808399,2808399,2808399,2808399,4152095,4152095,4152095,4152095,5833206,3282163,3239805,2277152,2035701]⟩,
⟨49416,91216105945,14745389688,0,0,0,0,[101912909,101912909,101912909,101912909,101912909,119398268,119398268,128984990,119398268,119398268,112186667,95481128,127670570,127670570,127670570,127670570,95481128,95481128,95481128,95481128,65880491,117567392,121035499,167060904,186574215],[3880200,3880200,3880200,3880200,3880200,3285647,3285647,3017224,3285647,3285647,3507790,4152095,3054027,3054027,3054027,3054027,4152095,4152095,4152095,4152095,6107751,3336910,3239805,2286921,2035701]⟩,
⟨48940,91216105945,15229021976,0,0,0,0,[78366912,78366912,78366912,78366912,78366912,117081931,117081931,128984990,117081931,117081931,102882219,95481128,117081931,117081931,117081931,117081931,95481128,95481128,95481128,95481128,62910290,115647302,121035499,166484808,186574215],[5106946,5106946,5106946,5106946,5106946,3350503,3350503,3017224,3350503,3350503,3839224,4152095,3350503,3350503,3350503,3350503,4152095,4152095,4152095,4152095,6408875,3390672,3239805,2296515,2035701]⟩,
⟨54848,91216105945,17695090734,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,128984990,119398268,119398268,112661181,95481128,128210575,128210575,128210575,128210575,95481128,95481128,95481128,95481128,66031967,117665314,121035499,167090284,186574215],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,3017224,3285647,3285647,3491291,4152095,3038907,3038907,3038907,3038907,4152095,4152095,4152095,4152095,6094001,3334168,3239805,2286432,2035701]⟩,
⟨50132,91216105945,14943617917,0,0,0,0,[80491693,80491693,80491693,80491693,80491693,118037445,118037445,152140519,118037445,118037445,103721849,95481128,118037445,118037445,118037445,118037445,95481128,95481128,95481128,95481128,63178320,115820570,124776427,166536794,186574215],[4960815,4960815,4960815,4960815,4960815,3323749,3323749,2535394,3323749,3323749,3803730,4152095,3323749,3323749,3323749,3323749,4152095,4152095,4152095,4152095,6381358,3385820,3135061,2295649,2035701]⟩,
⟨51867,96664331962,18293519973,0,0,0,0,[92522487,92522487,92522487,92522487,92522487,123447695,123447695,133359554,123447695,123447695,108475944,97636939,123447695,123447695,123447695,123447695,97636939,97636939,97636939,97636939,64695940,116801638,121742238,166831150,186574215],[4295084,4295084,4295084,4295084,4295084,3172265,3172265,2920259,3172265,3172265,3636814,4060961,3172265,3172265,3172265,3172265,4060961,4060961,4060961,4060961,6225552,3358351,3220017,2290748,2035701]⟩]
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg mn ≤ 108758426120711774 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 ![5000000000000,1490000000000,0,0] 108758426120711774 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_11_10_0_0 108758426120711774 ≤ 111194607391006267 := by decide +kernel
end p_11_11_10_0_0_v

namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23204050611,490756659,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847695929069,3658215751,3329640224,0],
![3749408244,78656725422,8156425422,555349512],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,484656977134,0,451451592],
![9051237550884,0,80535863194,936138237],
![41829765473686,0,0,126541053],
![0,565444065075,29202409966,0],
![22635039692874,234493647133,28824994609,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345749460,100599439609,18191475226,460398367]
  | some i => match i.val with
    | 1 => ![440665876802,125585774859,17859818547,406539197]
    | 3 => ![440665876802,125585774859,17859818547,406539197]
    | 4 => ![440665876802,125585774859,17859818547,406539197]
    | 5 => ![1398256649087,100557674335,17829797826,482365829]
    | 7 => ![1471702574645,101029938358,18359011792,456720633]
    | 9 => ![1418351098733,100557674335,17846416602,474711484]
    | 10 => ![1530204681618,100695401012,18625088374,451464908]
    | 12 => ![1385721136471,100826599547,20966562339,487140784]
    | 13 => ![1821860366068,100557674335,17829797826,468337523]
    | 15 => ![1461830890588,100557674335,17829797826,468337523]
    | 16 => ![1605719338551,102105618872,19385975070,434178284]
    | 17 => ![1578272049245,100557674335,17829797826,468337523]
    | 18 => ![1746705524556,103449243249,23376617762,403915585]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125528500352,17850708631,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,125528500352,17850708631,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,125528500352,17850708631,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,149178449,107168382,169767924,169767924,169767924,169767924,107168382,107168382,107168382,107168382,74947391,133850054,130061845,167994968,187077190],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,2584722,3682279,2241841,2241841,2241841,2241841,3682279,3682279,3682279,3682279,5343492,2909487,2992678,2271366,2029626]⟩,
⟨49888,100983710244,12819531725,0,0,0,0,[117683196,117683196,117683196,117683196,117683196,126802032,126802032,137524725,126802032,126802032,152759918,109071173,173843704,173843704,173843704,173843704,109071173,109071173,109071173,109071173,76090682,134425979,130685638,168216719,187077190],[3333668,3333668,3333668,3333668,3333668,3078345,3078345,2828790,3078345,3078345,2525079,3616118,2189462,2189462,2189462,2189462,3616118,3616118,3616118,3616118,5264404,2896840,2978979,2267673,2029626]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841373,133784840,123841373,123841373,150158328,107168382,170883044,170883044,170883044,170883044,107168383,107168383,107168383,107168383,75260192,133850055,130081434,168055638,187077190],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,2568404,3682279,2225222,2225222,2225222,2225222,3682279,3682279,3682279,3682279,5321854,2909487,2992248,2270356,2029626]⟩,
⟨58946,100649323389,18615663559,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,155612677,109876777,177090198,170456466,177090198,177090198,109876777,109876777,109876777,109876777,77001350,134018012,130967877,168393351,187077190],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3588106,2150251,2230374,2150251,2150251,3588106,3588106,3588106,3588106,5201409,2905799,2972781,2264732,2029626]⟩,
⟨51784,100780462904,13399147562,0,0,0,0,[110807775,110807775,110807775,110807775,110807775,122030615,122030615,156551575,122030615,122030615,148567179,112456796,169072287,169072287,169072287,169072287,112456796,112456796,112456796,112456796,74752259,134178008,133759551,167957120,187077190],[3555735,3555735,3555735,3555735,3555735,3211942,3211942,2461936,3211942,3211942,2594902,3498398,2253425,2253425,2253425,2253425,3498398,3498398,3498398,3498398,5357087,2902285,2911475,2271996,2029626]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,123729132,123729132,133663588,123729132,123729132,157956599,107168383,193275212,193275212,193275212,193275212,107168382,107168382,107168382,107168382,81541381,133850054,130061845,169273930,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,1954765,1954765,1954765,1954765,3682279,3682279,3682279,3682279,4898384,2909487,2992678,2250067,2029626]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168382,173295900,173295900,173295900,173295900,107168382,107168382,107168382,107168383,75937018,133850054,130061845,168186914,187077190],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2196079,2196079,2196079,2196079,3682279,3682279,3682279,3682279,5275034,2909487,2992678,2268170,2029626]⟩,
⟨48940,102058906865,12973599931,0,0,0,0,[128399732,128399732,128399732,128399732,128399732,134239113,134239113,145017436,134239113,134239113,159295029,112763624,181280785,181280785,181280785,181280785,112763624,112763624,112763624,112763624,78176845,135737769,131896135,168621348,187077190],[3033611,3033611,3033611,3033611,3033611,2900944,2900944,2664248,2900944,2900944,2416248,3487729,2099636,2099636,2099636,2099636,3487729,3487729,3487729,3487729,5120094,2868033,2952396,2260935,2029626]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,157956599,107168382,170456466,179757626,179757626,170456466,107168382,107168382,107168382,107168382,77749586,133850054,130061845,168538478,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2230374,2118033,2118033,2230374,3682279,3682279,3682279,3682279,5149650,2909487,2992678,2262315,2029626]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,142062932,142062932,174135306,142062932,142062932,166169974,125781098,189104604,189104604,189104604,189104604,125781098,125781098,125781098,125781098,80371491,137376316,136600319,169047019,187077190],[2781602,2781602,2781602,2781602,2781602,2729130,2729130,2185940,2729130,2729130,2301758,3106931,2005138,2005138,2005138,2005138,3106931,3106931,3106931,3106931,4968279,2832049,2849091,2253846,2029626]⟩,
⟨51867,100553405154,17556154050,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171801,136302384,126171801,126171801,152206122,107989697,173213473,173213473,173213473,173213473,107989697,107989697,107989697,107989697,75913897,133900987,130488160,168182430,187077190],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,2534302,3653721,2197075,2197075,2197075,2197075,3653721,3653721,3653721,3653721,5276633,2908369,2983316,2268244,2029626]⟩]
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg mn ≤ 117918370191834612 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 ![5000000000000,1490000000000,0,0] 117918370191834612 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_0_0_0 117918370191834612 ≤ 120343738758769328 := by decide +kernel
end p_11_1_0_0_0_v

namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792956055053,23160536920,500386615,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![868023979226,82358454863,4957759133,555349512],
![3749408244,0,6528306512,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708962,221003159402,0,450085505],
![9051237550885,263653817733,80535863194,1064045375],
![0,0,0,0],
![41829765473686,566076390739,29202438624,0],
![22635039692874,233861321469,28824965951,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314881409104,100557674335,17820167871,514124797]
  | some i => match i.val with
    | 1 => ![440665876801,125628445307,17850188591,406539197]
    | 3 => ![440665876801,125628445307,17850188591,406539197]
    | 4 => ![440665876801,125628445307,17850188591,406539197]
    | 5 => ![1418584601072,100557674335,17820167871,474622531]
    | 7 => ![1483487321848,100669693384,18432836779,457564559]
    | 9 => ![1438679050720,100561592881,17836786647,467972719]
    | 10 => ![1530204681617,100738914704,18615458418,451464909]
    | 12 => ![1386487881388,100828038996,20949881483,486848705]
    | 13 => ![1821871958382,100557674335,17820167871,468337524]
    | 15 => ![1461830890587,100557674335,17820167871,468337524]
    | 16 => ![1615187610053,102016857547,19287111373,436137198]
    | 17 => ![1578272049244,100557674335,17820167871,468337524]
    | 18 => ![1746705524555,103449243249,23370215049,407582010]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,93275975,93275975,126132647,93275975,93275975,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002779,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,124291168,94081255,141445723,141445723,141445723,141445723,94081254,94081255,94081255,94081255,67002779,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,124291168,94081255,141445723,141445723,141445723,141445723,94081255,94081255,94081255,94081255,67002778,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,150169712,107168383,170896000,170896000,170896000,170896000,107168383,107168383,107168383,107168383,75263826,133850055,130061845,168056343,187077190],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,2568215,3682279,2225065,2225065,2225065,2225065,3682279,3682279,3682279,3682279,5321602,2909487,2992678,2270344,2029626]⟩,
⟨49888,100623627325,12897543019,0,0,0,0,[118625571,118625571,118625571,118625571,118625571,126327947,126327947,138133614,126327947,126327947,153334593,109371237,174497695,174497695,174497695,174497695,109371237,109371237,109371237,109371237,76274132,133986661,130784008,168252300,187077190],[3307282,3307282,3307282,3307282,3307282,3091620,3091620,2815419,3091620,3091620,2515509,3605684,2181563,2181563,2181563,2181563,3605684,3605684,3605684,3605684,5251714,2906487,2976819,2267081,2029626]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841372,133784840,123841372,123841372,151149590,107228136,172011120,172011120,172011120,172011120,107228136,107228136,107228136,107228136,75576627,133854833,130081434,168117013,187077190],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,2551897,3680201,2211597,2211597,2211597,2211597,3680201,3680201,3680201,3680201,5299964,2909382,2992248,2269334,2029626]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,155612677,109932106,177090198,170456466,177090198,170456466,109932106,109932106,109932106,109932106,77001350,134071077,130967877,168393351,187077190],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2477572,3586182,2150251,2230374,2150251,2230374,3586182,3586182,3586182,3586182,5201409,2904634,2972781,2264732,2029626]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098,110869098,110869098,110869098,110869098,120945097,120945097,156500132,120945097,120945097,148604575,112485103,169114845,169114845,169114845,169114845,112485103,112485103,112485103,112485103,74764197,134179764,133751240,167959435,187077190],[3553603,3553603,3553603,3553603,3553603,3242336,3242336,2462793,3242336,3242336,2594279,3497413,2252717,2252717,2252717,2252717,3497413,3497413,3497413,3497413,5356164,2902247,2911657,2271958,2029626]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,123729132,123729132,133663588,123729133,123729133,169835332,107168382,170456466,193275851,193275851,170456466,107168382,107168382,107168382,107168382,81541560,133850054,130061845,169273965,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2240718,3682279,2230374,1954757,1954757,2230374,3682279,3682279,3682279,3682279,4898373,2909487,2992678,2250067,2029626]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,152278552,107168382,173295900,170456466,173295900,170456466,107168382,107168382,107168382,107168382,75937018,133850054,130061845,168186914,187077190],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2533096,3682279,2196079,2230374,2196079,2230374,3682279,3682279,3682279,3682279,5275034,2909487,2992678,2268170,2029626]⟩,
⟨48940,101970185469,12992054959,0,0,0,0,[129156840,129156840,129156840,129156840,129156840,133636456,133636456,144366390,133636456,133636456,159756725,112442785,170456466,170456466,181806204,181806204,112442785,112442785,112442785,112442785,78324229,135629525,131790954,168649935,187077190],[3012552,3012552,3012552,3012552,3012552,2914178,2914178,2678545,2914178,2914178,2408560,3498885,2230374,2230374,2093290,2093290,3498885,3498885,3498885,3498885,5109899,2870410,2954706,2260459,2029626]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,157956599,107168382,179757626,179757626,179757626,179757626,107168382,107168382,107168382,107168382,77749586,133850054,130061845,168538478,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2438538,3682279,2118033,2118033,2118033,2118033,3682279,3682279,3682279,3682279,5149650,2909487,2992678,2262315,2029626]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542,139673542,139673542,139673542,139673542,140934856,140934856,174158851,140934856,140934856,166169974,125781098,189104604,189104604,189104604,170456466,125781098,125781098,125781098,125781098,80371491,137376316,136604123,169047019,187077190],[2781602,2781602,2781602,2781602,2781602,2753903,2753903,2185656,2753903,2753903,2301758,3106931,2005138,2005138,2005138,2230374,3106931,3106931,3106931,3106931,4968279,2832049,2849007,2253846,2029626]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163,105143163,105143163,105143163,105143163,116971401,116971401,133663588,116971401,116971401,145112810,107168382,165141149,165141149,165141149,165141149,107168382,107168382,107168382,107168382,73649543,133850054,130061845,167743238,187077190],[3752697,3752697,3752697,3752697,3752697,3353598,3353598,2913582,3353598,3353598,2662153,3682279,2318892,2318892,2318892,2318892,3682279,3682279,3682279,3682279,5444870,2909487,2992678,2275558,2029626]⟩]
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg mn ≤ 117467799096102452 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 ![5000000000000,1490000000000,0,0] 117467799096102452 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_1_0_0 117467799096102452 ≤ 119864566448932267 := by decide +kernel
end p_11_1_1_0_0_v

namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104313912991,31842924400,540528020,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![769894823882,82369162123,3457145843,0],
![3418300861,0,8074330499,495995465],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755451708963,484656977134,80535863194,520157710],
![9051568658266,0,0,993973170],
![0,0,0,0],
![41829765473686,799937712206,28626696972,0],
![22635039692874,0,29400707602,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1067387148860,91864579596,17734615770,527691572]
  | some i => match i.val with
    | 1 => ![440665876801,126007527666,17764636491,407709847]
    | 3 => ![440665876801,126007527666,17764636491,407709847]
    | 4 => ![440665876801,126007527666,17764636491,407709847]
    | 5 => ![1107226622666,91864579596,17734615770,527691572]
    | 7 => ![1204736206452,93656899083,19536166711,488140019]
    | 9 => ![1127321403522,91879205402,17820898867,526329920]
    | 10 => ![1173517109125,94310874135,20038039361,477714257]
    | 12 => ![1029217630801,91864579596,20905191685,548934208]
    | 13 => ![1377326232180,91864579596,17734615770,527691572]
    | 15 => ![1109179430892,91864579596,17734615770,527691572]
    | 16 => ![1138037670512,91864579596,17734615770,527691572]
    | 17 => ![1198454496677,91864579596,17734615770,527691572]
    | 18 => ![1232807566514,92521690790,21569706967,455049351]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125950063434,17755569393,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133332273,98721512,98721512,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2920858,4015112,4015112,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,125950063434,17755569393,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133332273,98721512,98721512,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2920858,4015112,4015112,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,125950063434,17755569393,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,98721512,98721512,133332273,98721512,98721512,124291168,94081254,141445723,141445723,141445723,141445723,94081254,94081254,94081254,94081254,67002779,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4015112,4015112,2920858,4015112,4015112,3148648,4216352,2742684,2742684,2742684,2742684,4216352,4216352,4216352,4216352,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[106416165,106416165,106416165,106416165,106416165,122726252,122726252,133332273,122726252,122726252,145384611,107168382,165450463,165450463,165450463,165450463,107168382,107168383,107168383,107168383,73736308,133850054,130061845,167760067,187077190],[3708434,3708434,3708434,3708434,3708434,3192465,3192465,2920858,3192465,3192465,2656185,3682279,2313740,2313740,2313740,2313740,3682279,3682279,3682279,3682279,5437963,2909487,2992678,2275278,2029626]⟩,
⟨49888,93613987715,14416168387,0,0,0,0,[115787858,115787858,115787858,115787858,115787858,128137401,128137401,146478559,128137401,128137401,150139494,113646948,170861612,170861612,170861612,170861612,113646948,113646948,113646948,113646948,75254180,136035784,132185715,168054472,187077190],[3386736,3386736,3386736,3386736,3386736,3040956,3040956,2632161,3040956,3040956,2568718,3457015,2225481,2225481,2225481,2225481,3457015,3457015,3457015,3457015,5322269,2861488,2946037,2270375,2029626]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[108347467,108347467,108347467,108347467,108347467,123841372,123841373,133784840,123841372,123841372,146364489,107391411,166565583,166565583,166565583,166565583,107391411,107391411,107391411,107391411,74049108,133867891,130134961,167820738,187077190],[3641281,3641281,3641281,3641281,3641281,3161242,3161242,2910920,3161242,3161242,2634666,3674524,2295170,2295170,2295170,2295170,3674524,3674524,3674524,3674524,5413063,2909096,2991072,2274268,2029626]⟩,
⟨58946,94267668578,20027978933,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,126404937,126404937,149943730,126404937,126404937,148617144,112494617,169129148,169129148,169129148,169129148,112494617,112494617,112494617,112494617,74768209,136611911,132745536,167960214,187077190],[3486904,3486904,3486904,3486904,3486904,3089464,3089464,2571978,3089464,3089464,2594070,3497083,2252478,2252478,2252478,2252478,3497083,3497083,3497083,3497083,5355886,2848836,2933743,2271945,2029626]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[98918669,98918669,98918669,98918669,98918669,118397252,118397252,156466946,118397252,118397252,141580632,107168382,161121463,161121463,161121463,161121463,107168382,107168382,107168382,107168382,72521987,133850054,133799405,167524539,187077190],[4006778,4006778,4006778,4006778,4006778,3313675,3313675,2463345,3313675,3313675,2739721,3682279,2385832,2385832,2385832,2385832,3682279,3682279,3682279,3682279,5534631,2909487,2910600,2279200,2029626]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121,115184121,115184121,115184121,115184121,123422442,123422442,133332273,123422442,123422442,158555562,107168382,180439258,170456466,180439258,170456466,107168382,107168382,107168382,107168382,77940789,133850054,130061845,168575563,187077190],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2428563,3682279,2109800,2230374,2109800,2230374,3682279,3682279,3682279,3682279,5136423,2909487,2992678,2261697,2029626]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122834610,122834610,133332273,122834610,122834610,145479827,107168382,165558821,165558821,165558821,165558821,107168383,107168383,107168383,107168383,73766703,133850054,130061845,167765963,187077190],[3701908,3701908,3701908,3701908,3701908,3189431,3189431,2920858,3189431,3189431,2654094,3682279,2311936,2311936,2311936,2311936,3682279,3682279,3682279,3682279,5435544,2909487,2992678,2275180,2029626]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[109377441,109377441,109377441,109377441,109377441,123422442,123422442,133332273,123422442,123422442,146887063,107168383,167160283,167160283,167160283,167160283,107168383,107168383,107168383,107168383,74215926,133850054,130061845,167853093,187077190],[3605468,3605468,3605468,3605468,3605468,3172972,3172972,2920858,3172972,3172972,2623190,3682279,2285266,2285266,2285266,2285266,3682279,3682279,3682279,3682279,5399783,2909487,2992678,2273729,2029626]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,149833178,107168382,170513018,170513018,170513018,170513018,107168382,107168382,107168382,107168382,75156396,133850054,130061845,168035506,187077190],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2573819,3682279,2229691,2229691,2229691,2229691,3682279,3682279,3682279,3682279,5329034,2909487,2992678,2270691,2029626]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,129695169,129695169,161315242,129695169,129695169,151508336,114683083,172419380,172419380,172419380,172419380,114683083,114683083,114683083,114683083,75691147,134651400,134582679,168139225,187077190],[3311195,3311195,3311195,3311195,3311195,3000730,3000730,2382605,3000730,3000730,2545922,3420988,2206666,2206666,2206666,2206666,3420988,3420988,3420988,3420988,5292042,2891890,2893399,2268964,2029626]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[102587170,102587170,102587170,102587170,102587170,120515418,120515418,133332273,120515418,120515418,143441907,107168382,163239629,163239629,163239629,163239629,107168382,107168382,107168382,107168382,73116150,133850054,130061845,167639782,187077190],[3851697,3851697,3851697,3851697,3851697,3254367,3254367,2920858,3254367,3254367,2698847,3682279,2350558,2350558,2350558,2350558,3682279,3682279,3682279,3682279,5487332,2909487,2992678,2277281,2029626]⟩]
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg mn ≤ 114584427227460743 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 ![5000000000000,1490000000000,0,0] 114584427227460743 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_3_1_0_0 114584427227460743 ≤ 116981672474356670 := by decide +kernel
end p_11_3_1_0_0_v

namespace p_11_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![453469838360,0,0,362873798],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969410185501,23160536920,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3580494171,331598787,685959706],
![0,37740979707,7903948008,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2019865963735,301530945163,0,1544527578],
![7504465657601,219030480865,75160990649,0],
![902935194967,0,2702656334,0],
![42745913955822,805070244299,34740233377,0],
![22584395388159,0,28757228934,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627607235,111526199318,19936599126,470241981]
  | some i => match i.val with
    | 1 => ![440665870852,123411226343,18350575204,406539164]
    | 3 => ![434417671855,123411226343,18350575204,412733363]
    | 4 => ![434417671855,123411226343,18350575204,412733363]
    | 5 => ![1398256663766,100557674335,18320554311,483097220]
    | 7 => ![1410799217148,100557674335,18320554311,480185541]
    | 9 => ![1294150390452,100561592881,18337173086,522485695]
    | 10 => ![1530204696297,100738914704,19089214791,460642943]
    | 12 => ![1357593206357,102034714970,21684165632,497855167]
    | 13 => ![1821273478411,100557674335,18320554311,468337348]
    | 15 => ![1461830905267,100557674335,18320554311,468337684]
    | 16 => ![1645097121699,101489272391,19256219218,442964895]
    | 17 => ![1578272063924,100557674335,18320554311,468337348]
    | 18 => ![1732170972512,104017576266,23363145990,405572561]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[71498627,71498627,71498627,71498627,71498627,103414776,103414776,133663588,103414776,103414776,90872619,95481129,103414776,103414776,103414776,103414776,95481129,95481129,95481129,95481129,60450761,114057337,123080630,166007761,186574215],[5616097,5616097,5616097,5616097,5616097,3816711,3816711,2913582,3816711,3816711,4378417,4152095,3816711,3816711,3816711,3816711,4152095,4152095,4152095,4152095,6677908,3442746,3182543,2304460,2035701]⟩,
⟨66736,123354930052,18341244523,134019033,2905777,98911542,4007079,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,90567939,95481129,103068045,103068045,103068045,103068045,95481129,95481129,95481129,95481129,60353501,113994462,123080630,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4393806,4152095,3831369,3831369,3831369,3831369,4152095,4152095,4152095,4152095,6689122,3444932,3182543,2304774,2035701]⟩,
⟨66736,123354930052,18341244523,134019033,2905777,98911542,4007079,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,90567939,95481129,103068045,103068045,103068045,103068045,95481129,95481129,95481129,95481129,60353500,113994462,123080630,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,4393806,4152095,3831369,3831369,3831369,3831369,4152095,4152095,4152095,4152095,6689122,3444932,3182543,2304774,2035701]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729133,123729133,133663588,123729133,123729133,115455220,95481128,131390246,131390246,131390246,131390246,95481129,95481129,95481129,95481129,68298113,119130267,123080630,167529824,186574215],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,3396050,4152095,2963506,2963506,2963506,2963506,4152095,4152095,4152095,4152095,5888304,3293151,3182543,2279112,2035701]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130,112813130,112813130,112813130,112813130,123729133,123729133,133663588,123729133,123729133,116066847,95481128,132086289,132086289,132086289,132086289,95481129,95481129,95481129,95481129,68493359,119256484,123080630,167567693,186574215],[3486008,3486008,3486008,3486008,3486008,3164385,3164385,2913582,3164385,3164385,3378925,4152095,2948220,2948220,2948220,2948220,4152095,4152095,4152095,4152095,5870582,3289617,3182543,2278482,2035701]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406,103485406,103485406,103485406,103485406,123841372,123841373,133784840,123841372,123841372,110378656,95495279,125613018,125613018,125613018,125613018,95495279,95495279,95495279,95495279,66677553,118082654,123100219,167215502,186574215],[3813725,3813725,3813725,3813725,3813725,3161242,3161242,2910920,3161242,3161242,3570656,4151497,3111637,3111637,3111637,3111637,4151497,4151497,4151497,4151497,6035402,3322483,3181994,2284347,2035701]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920451,121889448,96135624,138712520,138712520,138712520,138712520,96135624,96135624,96135624,96135624,70352072,120458051,123986662,167928207,186574215],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3215895,4124427,2802706,2802706,2802706,2802706,4124427,4124427,4124427,4124427,5707370,3255973,3157174,2272478,2035701]⟩,
⟨51784,101988034859,13129712534,0,0,0,0,[108558562,108558562,108558562,108558562,108558562,129133696,129133696,158206649,129133696,129133696,113472345,100815020,129133696,129133696,129133696,129133696,100815020,100815020,100815020,100815020,67665132,118721076,127045723,167407051,186574215],[3633941,3633941,3633941,3633941,3633941,3013060,3013060,2434374,3013060,3013060,3463086,3926612,3013060,3013060,3013060,3013060,3926612,3926612,3926612,3926612,5945760,3304608,3071522,2281157,2035701]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729133,136082929,95481128,154864972,154864972,154864972,154864972,95481128,95481128,95481128,95481128,74882969,123387055,123080630,168807014,186574215],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2860453,4152095,2490023,2490023,2490023,2490023,4152095,4152095,4152095,4152095,5347948,3173963,3182543,2257843,2035701]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729133,133663588,123729133,123729133,118555323,95481129,134918222,134918222,134918222,134918222,95481129,95481129,95481129,95481129,69287740,119770013,123080630,167721770,186574215],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3309249,4152095,2886030,2886030,2886030,2886030,4152095,4152095,4152095,4152095,5798477,3275238,3182543,2275916,2035701]⟩,
⟨48940,101442837646,13101749116,0,0,0,0,[131548526,131548526,131548526,131548526,131548526,130048351,130048351,140490190,130048351,130048351,127491984,98845317,145088312,145088312,145088312,145088312,98845317,98845317,98845317,98845317,72140535,121614205,124183512,168275095,186574215],[2960030,2960030,2960030,2960030,2960030,2992974,2992974,2763668,2992974,2992974,3059027,4009879,2662691,2662691,2662691,2662691,4009879,4009879,4009879,4009879,5564997,3223602,3151663,2266701,2035701]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,124233370,95481128,141379947,141379947,141379947,141379947,95481128,95481128,95481128,95481128,71100308,120941749,123080630,168073334,186574215],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3150267,4152095,2744128,2744128,2744128,2744128,4152095,4152095,4152095,4152095,5647805,3242430,3182543,2270061,2035701]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295,138511295,138511295,138511295,138511295,149920347,149920347,170456466,149920347,149920347,131737988,106705700,149920347,149920347,149920347,149920347,106705700,106705700,106705700,106705700,73495961,122490422,129024762,168537992,186574215],[2807125,2807125,2807125,2807125,2807125,2572367,2572367,2230374,2572367,2572367,2955869,3698366,2572367,2572367,2572367,2572367,3698366,3698366,3698366,3698366,5457097,3199068,3016110,2262323,2035701]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,118155298,101195554,134462985,134462985,134462985,134462985,101195554,101195554,101195554,101195554,69160043,119687462,124953991,167697002,186574215],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,3320449,3910526,2896027,2896027,2896027,2896027,3910526,3910526,3910526,3910526,5810068,3277549,3130090,2276328,2035701]⟩]
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg mn ≤ 115466009972061531 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 ![5000000000000,1490000000000,0,0] 115466009972061531 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_8_8_0_0 115466009972061531 ≤ 117974790836751695 := by decide +kernel
end p_11_8_8_0_0_v

namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792956055053,23160536920,500386615,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305435441264,2307763796,1197654260,0],
![1747861419,61981946596,8786398933,612076538],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151545054221,251605754006,0,448621047],
![8446233568717,246584703043,75649093955,1182832991],
![0,0,0,0],
![42599908295892,804472976764,60727924364,0],
![22638397592364,0,3688261902,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314881409104,100557674335,17820167871,514124797]
  | some i => match i.val with
    | 1 => ![440665876801,126505439488,17850188591,406539197]
    | 3 => ![440665876801,126505438496,17850188591,406539197]
    | 4 => ![440665876801,126505438496,17850188591,406539197]
    | 5 => ![1418584601072,100557674335,17820167871,474623293]
    | 7 => ![1483883779014,100718547907,18422596472,457473498]
    | 9 => ![1438679050720,100561592881,17836786647,467872163]
    | 10 => ![1530204681617,100738914704,18615458418,446824663]
    | 12 => ![1360600235884,101909136178,21007912949,496709743]
    | 13 => ![1821871958382,100557674335,17820167871,468337077]
    | 15 => ![1461830890587,100557674335,17820167871,468337077]
    | 16 => ![1615187610053,101393358143,19287111373,431303021]
    | 17 => ![1578272049244,100557674335,17820167871,468337077]
    | 18 => ![1750384379480,103305403314,23329742619,406918523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,93275975,93275975,126132647,93275975,93275975,96857494,88680763,110225678,110225678,110225678,110225678,88680763,88680763,88680763,88680763,64411047,126100167,122531294,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489124,3575975,3575975,3575975,3575975,4489124,4489124,4489124,4489124,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,126100166,122531294,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,96857494,88680762,110225678,110225678,110225678,110225678,88680762,88680762,88680762,88680762,64411046,126100166,122531294,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4093911,4489125,3575975,3575975,3575975,3575975,4489125,4489125,4489125,4489125,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,122736038,101767890,139675955,139675955,139675955,139675955,101767890,101767890,101767890,101767890,72672094,126100166,122531294,168056343,187077190],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,3192191,3886331,2781549,2781549,2781549,2781549,3886331,3886331,3886331,3886331,5522682,3097997,3197924,2270344,2029626]⟩,
⟨49888,100672459871,12886963539,0,0,0,0,[118657264,118657264,118657264,118657264,118657264,126349942,126349942,138058904,126349942,126349942,125920246,103933927,143299644,143299644,143299644,143299644,103933927,103933927,103933927,103933927,73688569,126830941,123241386,168253497,187077190],[3306394,3306394,3306394,3306394,3306394,3091004,3091004,2817060,3091004,3091004,3103035,3794765,2701971,2701971,2701971,2701971,3794765,3794765,3794765,3794765,5441764,3077536,3178042,2267061,2029626]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841372,133784840,123841373,123841372,123715916,101827644,140791075,140791075,140791075,140791075,101827644,101827644,101827644,101827644,72984895,126117967,122550883,168117013,187077190],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,3164755,3883805,2757060,2757060,2757060,2757060,3883805,3883805,3883805,3883805,5497781,3097499,3197375,2269334,2029626]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920451,128179003,104317418,145870153,145870153,145870153,145870153,104317418,104317418,104317418,104317418,74409618,126923458,123437326,168393351,187077190],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3039791,3781408,2645522,2645522,2645522,2645522,3781408,3781408,3781408,3781408,5384364,3074946,3172555,2264732,2029626]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020,108799020,108799020,108799020,108799020,119508500,119508500,156923530,119508500,119508500,119908534,109785829,136458202,136458202,136458202,136458202,109785829,109785829,109785829,109785829,71769488,129967414,126289091,167881274,187077190],[3625580,3625580,3625580,3625580,3625580,3282560,3282560,2455742,3282560,3282560,3271360,3591269,2852212,2852212,2852212,2852212,3591269,3591269,3591269,3591269,5594535,2994751,3092708,2273260,2029626]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729133,123729132,142401658,101767890,162055806,162055806,162055806,162055806,101767890,101767890,101767890,101767890,78949828,126100166,122531294,169273965,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2721691,3886331,2370273,2370273,2370273,2370273,3886331,3886331,3886331,3886331,5066623,3097997,3197924,2250067,2029626]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729133,133663588,123729133,123729133,124844877,101767890,142075855,142075855,142075855,142075855,101767890,101767890,101767890,101767890,73345286,126100166,122531294,168186914,187077190],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3133145,3886331,2728846,2728846,2728846,2728846,3886331,3886331,3886331,3886331,5469091,3097997,3197924,2268170,2029626]⟩,
⟨48940,101346966545,13121691361,0,0,0,0,[129156840,129156840,129156840,129156840,129156840,133636456,133636456,144366390,133636456,133636456,132323050,107042293,150586159,150586159,150586159,150586159,107042293,107042293,107042293,107042293,75732497,127879637,124260402,168649935,187077190],[3012552,3012552,3012552,3012552,3012552,2914178,2914178,2678545,2914178,2914178,2943021,3686663,2561280,2561280,2561280,2561280,3686663,3686663,3686663,3686663,5289182,3048173,3149510,2260459,2029626]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729133,130522924,101767890,148537580,148537580,148537580,148537580,101767890,101767890,101767890,101767890,75157854,126100166,122531294,168538478,187077190],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2982552,3886331,2595395,2595395,2595395,2595395,3886331,3886331,3886331,3886331,5328933,3097997,3197924,2262315,2029626]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,141138994,141138994,173863568,141138994,141138994,138915679,115838982,158088696,158088696,158088696,158088696,115838982,115838982,115838982,115838982,77837021,131670159,129025866,169058126,187077190],[2775142,2775142,2775142,2775142,2775142,2749420,2749420,2189223,2749420,2749420,2798245,3385305,2436338,2436338,2436338,2436338,3385305,3385305,3385305,3385305,5143601,2957359,3016079,2253661,2029626]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163,105143163,105143163,105143163,105143163,116971401,116971401,133663588,116971401,116971401,117679136,101767890,133921104,133921104,133921104,133921104,101767891,101767891,101767891,101767891,71057811,126100166,122531294,167743238,187077190],[3752697,3752697,3752697,3752697,3752697,3353598,3353598,2913582,3353598,3353598,3333781,3886331,2907927,2907927,2907927,2907927,3886331,3886331,3886331,3886331,5651188,3097997,3197924,2275558,2029626]⟩]
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg mn ≤ 115632870713646089 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 ![5000000000000,1490000000000,0,0] 115632870713646089 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_1_0_0 115632870713646089 ≤ 118036153864180107 := by decide +kernel
end p_11_9_1_0_0_v

namespace p_11_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792956055053,23164455467,499519407,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41317555331,0,685959706],
![0,0,8235546794,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2196320094184,299317568809,0,460423844],
![7504468333863,221245180288,75165945195,1075754931],
![43648849150788,805068921230,2996010972,0],
![0,0,34443410736,0],
![22584392711897,0,28755742391,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1480673716129,100639034755,18182712304,472311553]
  | some i => match i.val with
    | 1 => ![440665799946,125624602697,17851055799,406539197]
    | 3 => ![440665799946,125624602697,17851055799,406539197]
    | 4 => ![440665799946,125624602697,17851055799,406539197]
    | 5 => ![1418584615754,100557674335,17821034905,486726502]
    | 7 => ![1490531489408,100987019709,18252255088,470023100]
    | 9 => ![1438679065401,100557674335,17837653681,482061387]
    | 10 => ![1530204696298,100734996158,18616325625,460811581]
    | 12 => ![1392889884496,100557674335,19641138461,492692474]
    | 13 => ![1821870648228,100557674335,17821034905,468337230]
    | 15 => ![1461830905268,100557674335,17821034905,476686490]
    | 16 => ![1682473725428,102133994238,18621269889,445940802]
    | 17 => ![1578272063925,100557674335,17821034905,468337230]
    | 18 => ![1750384302625,103305403314,23330319247,409693169]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125567310724,17841949825,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,81963453,95481128,93275975,93275975,93275975,93275975,95481128,95481128,95481128,95481128,60353501,113994462,123432251,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4873280,4152095,4257026,4257026,4257026,4257026,4152095,4152095,4152095,4152095,6689122,3444932,3172697,2304774,2035701]⟩,
⟨66736,125567310724,17841949825,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,81963453,95481129,93275975,93275975,93275975,93275975,95481129,95481129,95481129,95481129,60353500,113994462,123432251,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4873280,4152095,4257026,4257026,4257026,4257026,4152095,4152095,4152095,4152095,6689122,3444932,3172697,2304774,2035701]⟩,
⟨66736,125567310724,17841949825,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,81963453,95481128,93275975,93275975,93275975,93275975,95481128,95481128,95481128,95481128,60353500,113994462,123432251,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,4873280,4152095,4257026,4257026,4257026,4257026,4152095,4152095,4152095,4152095,6689122,3444932,3172697,2304774,2035701]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481128,95481128,95481128,68614548,119334827,123432251,167591199,186574215],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5859582,3287423,3172697,2278090,2035701]⟩,
⟨49888,100940810902,12828825788,0,0,0,0,[119188833,119188833,119188833,119188833,119188833,126641469,126641469,136809762,126641469,126641469,111350364,97031581,126718841,126718841,126718841,126718841,97031581,97031581,97031581,97031581,69734502,120058823,123940537,167808424,186574215],[3291511,3291511,3291511,3291511,3291511,3082841,3082841,2844491,3082841,3082841,3536869,4086552,3080675,3080675,3080675,3080675,4086552,4086552,4086552,4086552,5757924,3267151,3158466,2274473,2035701]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841373,133784840,123841373,123841373,108821875,95481128,123841372,123841372,123841372,123841372,95481128,95481128,95481128,95481128,68927349,119537037,123451840,167651869,186574215],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,3624786,4152095,3161242,3161242,3161242,3161242,4152095,4152095,4152095,4152095,5831189,3281761,3172149,2277080,2035701]⟩,
⟨58946,100688900723,18606904752,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,113284962,96121473,128920450,128920450,128920450,128920450,96121473,96121473,96121473,96121473,70352072,120458051,124338283,167928207,186574215],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,3469602,4125025,3019031,3019031,3019031,3019031,4125025,4125025,4125025,4125025,5707370,3255973,3147329,2272478,2035701]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111381021,111381021,111381021,111381021,111381021,121300361,121300361,146945236,121300361,121300361,106589038,95481128,121300361,121300361,121300361,121300361,95481128,95481128,95481128,95481128,68214574,119076263,125577989,167513620,186574215],[3535803,3535803,3535803,3535803,3535803,3232389,3232389,2621913,3232389,3232389,3702423,4152095,3232389,3232389,3232389,3232389,4152095,4152095,4152095,4152095,5895887,3294663,3112618,2279382,2035701]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,127507567,95481128,145106046,145106046,145106046,145106046,95481128,95481128,95481128,95481128,74892266,123393065,123432251,168808817,186574215],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3058591,4152095,2662302,2662302,2662302,2662302,4152095,4152095,4152095,4152095,5347305,3173795,3172697,2257813,2035701]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,109950837,95481128,125126152,125126152,125126152,125126152,95481128,95481128,95481128,95481128,69287740,119770013,123432251,167721770,186574215],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,3585531,4152095,3125269,3125269,3125269,3125269,4152095,4152095,4152095,4152095,5798477,3275238,3172697,2275916,2035701]⟩,
⟨48940,102087269467,12967700197,0,0,0,0,[134537310,134537310,134537310,134537310,134537310,129133696,129133696,139502095,129133696,129133696,120710105,98358378,137370405,137370405,137370405,137370405,98358378,98358378,98358378,98358378,72722355,121990323,124375501,168387944,186574215],[2894395,2894395,2894395,2894395,2894395,3013060,3013060,2785367,3013060,3013060,3248916,4030463,2832179,2832179,2832179,2832179,4030463,4030463,4030463,4030463,5518680,3213071,3146287,2264822,2035701]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,115628884,95481128,131587878,131587878,131587878,131587878,95481128,95481128,95481128,95481128,71100308,120941749,123432251,168073334,186574215],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3391187,4152095,2959166,2959166,2959166,2959166,4152095,4152095,4152095,4152095,5647805,3242430,3172697,2270061,2035701]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,141138994,141138994,173861447,141138994,141138994,124021639,104942525,141138994,141138994,141138994,141138994,104942525,104942525,104942525,104942525,73779475,122673700,129926481,168592982,186574215],[2775142,2775142,2775142,2775142,2775142,2749420,2749420,2189248,2749420,2749420,3156195,3759673,2749420,2749420,2749420,2749420,3759673,3759673,3759673,3759673,5434527,3193936,2995650,2261407,2035701]⟩,
⟨51867,100592982488,17548650212,0,0,0,0,[118400571,118400571,118400571,118400571,118400571,126171801,126171802,136302384,126171802,126171802,110869670,95774937,126171801,126171801,126171801,126171801,95774937,95774937,95774937,95774937,69581053,119959625,123858566,167778661,186574215],[3313582,3313582,3313582,3313582,3313582,3095992,3095992,2855633,3095992,3095992,3553583,4139675,3095992,3095992,3095992,3095992,4139675,4139675,4139675,4139675,5771853,3269929,3160761,2274968,2035701]⟩]
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg mn ≤ 113365790342850140 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 ![5000000000000,1490000000000,0,0] 113365790342850140 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_8_0_0 113365790342850140 ≤ 115802944275218239 := by decide +kernel
end p_11_9_8_0_0_v

namespace p_11_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737870882426,23160536920,500386615,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5451219041,8235546794,20394861],
![0,35870254838,0,665564847],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2251405266811,1325631670324,78612977578,451483334],
![7504468106917,0,0,1072072661],
![990954969056,0,0,0],
![42658141540559,0,33992391906,0],
![22584145580017,0,28755739811,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369966778779,100557674335,17820167696,510637389]
  | some i => match i.val with
    | 1 => ![440665799945,125628445307,17850188591,406539197]
    | 3 => ![440665799945,125628445307,17850188591,406539197]
    | 4 => ![440665799945,125628445307,17850188591,406539197]
    | 5 => ![1473669639538,100557674335,17820167696,486560815]
    | 7 => ![1534816119116,100910066549,18174098011,472364324]
    | 9 => ![1493764420394,100561592881,17836786472,481894875]
    | 10 => ![1585289720082,100738914704,18615458418,460645893]
    | 12 => ![1463002624567,100557674335,20867676205,489037225]
    | 13 => ![1821871973062,100557674335,17820167696,468337785]
    | 15 => ![1461830905267,100557674335,17820167696,489309267]
    | 16 => ![1682514795342,102134703975,18620402680,445941358]
    | 17 => ![1578272063924,100557674335,17820167696,468337785]
    | 18 => ![1750384302624,103305403314,22205846386,422315946]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481129,90219102,90219102,90219102,90219102,95481129,95481129,95481129,95481129,60353501,113994462,123963877,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3444932,3157812,2304774,2035701]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481129,90219102,90219102,90219102,90219102,95481129,95481129,95481129,95481129,60353500,113994462,123963877,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3444932,3157812,2304774,2035701]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,90219102,90219102,121998984,90219102,90219102,79277319,95481129,90219102,90219102,90219102,90219102,95481129,95481129,95481129,95481129,60353500,113994462,123963877,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4411425,4411425,3212828,4411425,4411425,5043969,4152095,4411425,4411425,4411425,4411425,4152095,4152095,4152095,4152095,6689122,3444932,3157812,2304774,2035701]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504,117840504,117840504,117840504,117840504,122726252,122726252,133663588,122726252,122726252,107841997,95481128,122726252,122726252,122726252,122726252,95481128,95481129,95481128,95481128,69472026,119889145,123963877,167757514,186574215],[3329263,3329263,3329263,3329263,3329263,3192465,3192465,2913582,3192465,3192465,3658857,4152095,3192465,3192465,3192465,3192465,4152095,4152095,4152095,4152095,5781749,3271902,3157812,2275321,2035701]⟩,
⟨49888,100863892359,12845490047,0,0,0,0,[122730010,122730010,122730010,122730010,122730010,126119480,126119480,136245862,126119480,126119480,110823694,96753688,126119480,126119480,126119480,126119480,96753688,96753688,96753688,96753688,70423855,120504456,124381060,167942130,186574215],[3192360,3192360,3192360,3192360,3192360,3097457,3097457,2856875,3097457,3097457,3555181,4098299,3097457,3097457,3097457,3097457,4098299,4098299,4098299,4098299,5701655,3254674,3146131,2272246,2035701]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348,119447348,119447348,119447348,119447348,123841372,123841372,133784840,123841372,123841372,108821875,95495279,123841372,123841372,123841372,123841372,95495279,95495279,95495279,95495279,69784827,120091355,123983466,167818185,186574215],[3284272,3284272,3284272,3284272,3284272,3161242,3161242,2910920,3161242,3161242,3624786,4151497,3161242,3161242,3161242,3161242,4151497,4151497,4151497,4151497,5753356,3266241,3157264,2274310,2035701]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[126766096,126766096,126766096,126766096,126766096,128920450,128920451,139271728,128920451,128920451,113284962,96135624,128920450,128920450,128920450,128920450,96135624,96135624,96135624,96135624,71209550,121012369,124869909,168094522,186574215],[3079352,3079352,3079352,3079352,3079352,3019031,3019031,2790426,3019031,3019031,3469602,4124427,3019031,3019031,3019031,3019031,4124427,4124427,4124427,4124427,5639109,3240453,3132444,2269708,2035701]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[116987504,116987504,116987504,116987504,116987504,122134286,122134286,155900365,122134286,122134286,107321825,95481128,122134286,122134286,122134286,122134286,95481128,95481128,95481128,95481128,69305975,119781801,127556375,167725307,186574215],[3353147,3353147,3353147,3353147,3353147,3209040,3209040,2472781,3209040,3209040,3676943,4152095,3209040,3209040,3209040,3209040,4152095,4152095,4152095,4152095,5796821,3274908,3057224,2275857,2035701]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729133,123729133,133663588,123729133,123729133,124821482,95481129,142049231,142049231,142049231,142049231,95481129,95481128,95481128,95481128,74892282,123393076,123963877,168808821,186574215],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3133800,4152095,2729431,2729431,2729431,2729431,4152095,4152095,4152095,4152095,5347304,3173794,3157812,2257813,2035701]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,122069279,122069279,133663588,122069279,122069279,107264702,95481128,122069279,122069279,122069279,122069279,95481128,95481128,95481128,95481128,69287740,119770013,123963877,167721770,186574215],[3355769,3355769,3355769,3355769,3355769,3210860,3210860,2913582,3210860,3210860,3678930,4152095,3210860,3210860,3210860,3210860,4152095,4152095,4152095,4152095,5798477,3275238,3157812,2275916,2035701]⟩,
⟨48940,102087978884,12967552631,0,0,0,0,[134540600,134540600,134540600,134540600,134540600,129133696,129133696,139502095,129133696,129133696,118025976,98358378,134315815,134315815,134315815,134315815,98358378,98358378,98358378,98358378,72722995,121990737,124907126,168388068,186574215],[2894323,2894323,2894323,2894323,2894323,3013060,3013060,2785367,3013060,3013060,3324070,4030463,2899259,2899259,2899259,2899259,4030463,4030463,4030463,4030463,5518629,3213059,3131402,2264820,2035701]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729133,133663588,123729133,123729133,112942749,95481128,128531005,128531005,128531005,128531005,95481128,95481128,95481128,95481128,71100308,120941749,123963877,168073334,186574215],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,3481501,4152095,3029935,3029935,3029935,3029935,4152095,4152095,4152095,4152095,5647805,3242430,3157812,2270061,2035701]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,138082121,138082121,165663634,138082121,138082121,121335504,104942525,138082121,138082121,138082121,138082121,104942525,104942525,104942525,104942525,73779475,122673700,129133696,168592982,186574215],[2775142,2775142,2775142,2775142,2775142,2816550,2816550,2310190,2816550,2816550,3231405,3759673,2816550,2816550,2816550,2816550,3759673,3759673,3759673,3759673,5434527,3193936,3013060,2261407,2035701]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994,109547994,109547994,109547994,109547994,116971401,116971401,133663588,116971401,116971401,102785095,95481128,116971401,116971401,116971401,116971401,95481128,95481128,95481128,95481128,67857743,118845589,123963877,167444410,186574215],[3599538,3599538,3599538,3599538,3599538,3353598,3353598,2913582,3353598,3353598,3843330,4152095,3353598,3353598,3353598,3353598,4152095,4152095,4152095,4152095,5928277,3301121,3157812,2280535,2035701]⟩]
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg mn ≤ 112883260130676350 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 ![5000000000000,1490000000000,0,0] 112883260130676350 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_9_0_0 112883260130676350 ≤ 115292053626389336 := by decide +kernel
end p_11_9_9_0_0_v
end
end Band78A1.Early80
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace p_15_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383177649430,7667197651,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1194784120213,93526478735,11489021682,0],
![3639482253,8716539,0,556226282],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,223015882089,81555204531,1354094880],
![9051347476876,261739378772,0,0],
![41829765473686,0,0,123704252],
![0,799937712206,29203991804,0],
![22635039692874,0,28823412773,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627506231,119627098670,18407587822,480028484]
  | some i => match i.val with
    | 1 => ![440665607419,127941038018,17328277830,406539117]
    | 3 => ![415912191065,127941038018,17328277830,431079839]
    | 4 => ![415912191065,127941038018,17328277830,431079839]
    | 5 => ![1398256649086,104784706007,17298257110,503792502]
    | 7 => ![1406162938974,104784706007,17298257110,503792502]
    | 9 => ![1296463208175,104784706007,17604201238,521414559]
    | 10 => ![1530204681617,105212721302,17625366345,497196335]
    | 12 => ![1365186755902,105158346265,18725078728,494962755]
    | 13 => ![1822495956126,104784706007,17298257110,503792502]
    | 15 => ![1461830890587,104784706007,17298257110,503792502]
    | 16 => ![1565605292488,107082775385,19501101052,455432203]
    | 17 => ![1578272049244,104784706007,17298257110,503792502]
    | 18 => ![1730010814474,106912527321,22470317180,440166731]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87575074,87575074,97239891,87575074,87575074,121449995,91930650,168321974,168321974,168321974,168321974,91930650,91930650,91930650,91930650,67388104,133850054,130061845,166528777,187077190],[5498297,5498297,5498297,5498297,5498297,4544971,4544971,4077746,4544971,4544971,3228199,4324977,2265920,2265920,2265920,2265920,4324977,4324977,4324977,4324977,5970905,2909487,2992678,2295783,2029626]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002778,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204920,115173299,115173299,145130205,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,74947391,133850054,130061845,167994968,187077190],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,2661771,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5343492,2909487,2992678,2271366,2029626]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,115173299,115173299,126204920,115173299,115173299,145515745,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75070465,133850055,130061845,168018839,187077190],[3498899,3498899,3498899,3498899,3498899,3403943,3403943,3095064,3403943,3403943,2653305,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5334978,2909487,2992678,2270969,2029626]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363,103670363,103670363,103670363,103670363,113514862,113514862,126042404,113514862,113514862,140166429,104603362,194261762,194261762,194261762,194261762,104603362,104603362,104603362,104603362,73362836,133850055,130422467,167687629,187077190],[3805906,3805906,3805906,3805906,3805906,3461608,3461608,3099615,3461608,3461608,2770778,3771466,1942849,1942849,1942849,1942849,3771466,3771466,3771466,3771466,5467694,2909487,2984758,2276484,2029626]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593941,128397215,118593941,118593941,151564432,104583712,196447783,196447783,196447783,196447783,104583712,104583712,104583712,104583712,77001350,134214550,130416025,168393351,187077190],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,3033681,3308167,3308167,2544988,3772149,1916446,1916446,1916446,1916446,3772149,3772149,3772149,3772149,5201409,2901483,2984900,2264732,2029626]⟩,
⟨51784,105110260995,12433077372,0,0,0,0,[109165759,109165759,109165759,109165759,109165759,118159382,118159382,131199494,118159382,118159382,143517607,108634561,198906282,198906282,198906282,198906282,108634561,108634561,108634561,108634561,74432612,134305708,131744016,167895122,187077190],[3612829,3612829,3612829,3612829,3612829,3320335,3320335,2967695,3320335,3320335,2697185,3631299,1886752,1886752,1886752,1886752,3631299,3631299,3631299,3631299,5382533,2899481,2955737,2273029,2029626]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,115173299,115173299,126204921,115173299,115173299,165817517,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,81551274,133850054,130061845,169275849,187077190],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2307628,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,4897795,2909487,2992678,2250035,2029626]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204921,115173299,115173299,148230307,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75937018,133850055,130061845,168186914,187077190],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,2600512,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5275034,2909487,2992678,2268170,2029626]⟩,
⟨48940,107033824414,11938762273,0,0,0,0,[125192038,125192038,125192038,125192038,125192038,131704243,131704243,142279036,131704243,131704243,153290682,111424753,209297847,209297847,209297847,209297847,111424753,111424753,111424753,111424753,77552410,136522571,132658725,168500234,187077190],[3123424,3123424,3123424,3123424,3123424,2956610,2956610,2724384,2956610,2956610,2516240,3534282,1785734,1785734,1785734,1785734,3534282,3534282,3534282,3534282,5163289,2850798,2935649,2262952,2029626]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,153908354,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,77749586,133850054,130061845,168538478,187077190],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,2505954,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5149650,2909487,2992678,2262315,2029626]⟩,
⟨50132,106863652937,11530756317,0,0,0,0,[138338550,138338550,138338550,138338550,138338550,130910346,130910346,158576363,130910346,130910346,161307630,122100584,223562123,223562123,202924354,202924354,122100584,122100584,122100584,122100584,80111611,136444928,136158584,168996613,187077190],[2810919,2810919,2810919,2810919,2810919,2974044,2974044,2428217,2974044,2974044,2382732,3209983,1668266,1668266,1838221,1838221,3209983,3209983,3209983,3209983,4986256,2852503,2858791,2254685,2029626]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,124136475,124136475,134103638,124136475,124136476,147830282,107395870,201730079,201730079,201730079,201730079,107395870,107395870,107395870,107395870,75809321,135163312,131337935,168162146,187077190],[3374136,3374136,3374136,3374136,3374136,3152980,3152980,2903919,3152980,3152980,2607174,3674369,1852646,1852646,1852646,1852646,3674369,3674369,3674369,3674369,5283867,2880648,2964654,2268582,2029626]⟩]
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg mn ≤ 117620360047682807 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 ![5000000000000,1490000000000,0,0] 117620360047682807 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_0_0_0_0 117620360047682807 ≤ 120117416106429844 := by decide +kernel
end p_15_0_0_0_0_v

namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003419,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849330201877,20717174012,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![23201581968,52249649745,8486026392,679325415],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,303932127594,77147936397,1543416417],
![7502848034579,1022312738691,0,0],
![43648849150788,0,0,0],
![0,0,61543908140,0],
![22586013011181,0,3688606094,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![780457682563,91521675751,17050733377,564045942]
  | some i => match i.val with
    | 1 => ![440665799946,129037817823,17080754269,407046737]
    | 3 => ![440665799946,129037817823,17080754269,407046737]
    | 4 => ![440665799946,129037817823,17080754269,407046737]
    | 5 => ![757384670436,91570175822,17075103123,581930158]
    | 7 => ![954206277352,92574932113,18047957176,497104593]
    | 9 => ![778797663087,95417470320,17074986953,565232347]
    | 10 => ![829016943010,99745622610,18835282544,529341519]
    | 12 => ![700620784261,91474339176,17567812584,631028248]
    | 13 => ![1033192998166,91633515602,17050733377,524641620]
    | 15 => ![835597355832,91633515602,17050733377,524641876]
    | 16 => ![682247260546,92953087837,17050733377,649502925]
    | 17 => ![835597355832,94079418725,17075516636,524641876]
    | 18 => ![687618145588,92484939645,20045981955,644102423]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128978990422,17071994814,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994463,121035499,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3239805,2304774,2035701]⟩,
⟨66736,128978990422,17071994814,135946601,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994463,121035499,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3239805,2304774,2035701]⟩,
⟨66736,128978990422,17071994814,135946601,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,89218632,89218632,99064832,89218632,89218632,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994462,121035499,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,4461957,4461957,4000599,4461957,4461957,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3239805,2304774,2035701]⟩,
⟨53888,91528203163,17066398998,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,108586317,108586317,120569943,108586317,108586317,79480085,91816083,110154346,110154346,110154346,110154346,91816083,91816083,91816083,91816083,64814475,116878265,121035499,166854141,186574215],[4247622,4247622,4247622,4247622,4247622,3632976,3632976,3252840,3632976,3632976,5029942,4330763,3578455,3578455,3578455,3578455,4330763,4330763,4330763,4330763,6213383,3356205,3239805,2290365,2035701]⟩,
⟨49888,92532507466,14650469069,0,0,0,0,[117750204,117750204,117750204,117750204,117750204,121888086,121888086,131674720,121888086,121888086,89077761,95401603,123456114,123456114,123456114,123456114,95401603,95401603,95401603,95401603,67878281,118858866,122210941,167448393,186574215],[3331792,3331792,3331792,3331792,3331792,3215933,3215933,2957258,3215933,3215933,4469073,4155457,3172029,3172029,3172029,3172029,4155457,4155457,4155457,4155457,5926412,3300750,3206893,2280468,2035701]⟩,
⟨53272,95373766963,17066273102,0,0,0,0,[96104538,96104538,96104538,96104538,96104538,110033461,110033461,122176794,110033461,110033461,80524248,91816083,111601490,111601490,111601490,111601490,91816083,91816083,91816083,91816083,65147796,117093741,121035499,166918792,186574215],[4125741,4125741,4125741,4125741,4125741,3582658,3582658,3207850,3582658,3582658,4958878,4330763,3528137,3528137,3528137,3528137,4330763,4330763,4330763,4330763,6179162,3350172,3239805,2289288,2035701]⟩,
⟨58946,99699972243,18825763174,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,113427425,113427425,125945317,113427425,113427425,82973108,98136689,114995454,114995454,114995454,114995454,98136689,98136689,98136689,98136689,65929531,117599094,123107584,167070416,186574215],[3863766,3863766,3863766,3863766,3863766,3464648,3464648,3102333,3464648,3464648,4813230,4039835,3410127,3410127,3410127,3410127,4039835,4039835,4039835,4039835,6103299,3336023,3181788,2286763,2035701]⟩,
⟨51784,91432409628,15484897386,0,0,0,0,[86457401,86457401,86457401,86457401,86457401,104750039,104750039,116310292,104750039,104750039,76712081,91922780,106318068,106318068,106318068,106318068,91922780,91922780,91922780,91922780,63930862,116307052,121644987,166682757,186574215],[4605999,4605999,4605999,4605999,4605999,3766366,3766366,3372108,3766366,3766366,5221419,4325374,3711844,3711844,3711844,3711844,4325374,4325374,4325374,4325374,6304098,3372199,3222740,2293219,2035701]⟩,
⟨46746,91591514449,12785230971,0,0,0,0,[124398992,124398992,124398992,124398992,124398992,111121767,111121767,124398992,111121767,111121767,92929412,91816083,128794259,128794259,128794259,128794259,91816083,91816083,91816083,91816083,69107820,119653703,121035499,167686873,186574215],[3145629,3145629,3145629,3145629,3145629,3544817,3544817,3145629,3544817,3544817,4274530,4330763,3022564,3022564,3022564,3022564,4330763,4330763,4330763,4330763,5814808,3278495,3239805,2276497,2035701]⟩,
⟨49416,91591514449,14664527034,0,0,0,0,[103113721,103113721,103113721,103113721,103113721,111121767,111121767,124398992,111121767,111121767,83294000,91816082,115440190,115440190,115440190,115440190,91816082,91816082,91816082,91816082,66031967,117665314,121035499,167090284,186574215],[3829438,3829438,3829438,3829438,3829438,3544817,3544817,3145629,3544817,3544817,4794145,4330763,3396471,3396471,3396471,3396471,4330763,4330763,4330763,4330763,6094001,3334168,3239805,2286432,2035701]⟩,
⟨48940,91448941402,15180589636,0,0,0,0,[84190090,84190090,84190090,84190090,84190090,103508307,103508307,114931521,103508307,103508307,75816129,91816082,105076336,105076336,105076336,105076336,91816082,91816082,91816082,91816082,63644853,116122161,121035499,166627283,186574215],[4740849,4740849,4740849,4740849,4740849,3812757,3812757,3412350,3812757,3812757,5283397,4330763,3755020,3755020,3755020,3755020,4330763,4330763,4330763,4330763,6333461,3377376,3239805,2294143,2035701]⟩,
⟨54848,94036317288,17066809045,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,113872162,113872162,124398992,113872162,113872162,83294000,91816082,115440190,115440190,115440190,115440190,91816082,91816082,91816082,91816082,66031967,117665314,121035499,167090284,186574215],[3829438,3829438,3829438,3829438,3829438,3449185,3449185,3145629,3449185,3449185,4794145,4330763,3396471,3396471,3396471,3396471,4330763,4330763,4330763,4330763,6094001,3334168,3239805,2286432,2035701]⟩,
⟨50132,91417742471,14899639295,0,0,0,0,[84852869,84852869,84852869,84852869,84852869,103871289,103871289,115334562,103871289,103871289,76078033,91816082,105439318,105439318,105439318,105439318,91816083,91816083,91816083,91816083,63728459,116176208,124566397,166643499,186574215],[4701430,4701430,4701430,4701430,4701430,3797412,3797412,3399428,3797412,3797412,5265279,4330763,3742399,3742399,3742399,3742399,4330763,4330763,4330763,4330763,6324878,3375863,3140942,2293873,2035701]⟩,
⟨45067,91479724909,14340948170,0,0,0,0,[96309389,96309389,96309389,96309389,96309389,106644891,106644891,122301365,106644891,106644891,80605197,91816083,111713680,111713680,111713680,111713680,91816083,91816083,91816083,91816083,65173637,117110446,121035499,166923804,186574215],[4117082,4117082,4117082,4117082,4117082,3700481,3700481,3204362,3700481,3700481,4954064,4330763,3524236,3524236,3524236,3524236,4330763,4330763,4330763,4330763,6176509,3349704,3239805,2289205,2035701]⟩]
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg mn ≤ 105299793523054207 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 ![5000000000000,1490000000000,0,0] 105299793523054207 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_11_0_0 105299793523054207 ≤ 107707992992247516 := by decide +kernel
end p_15_11_11_0_0_v

namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,16953305015,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698929951986,14757678289,10539133854,609003533],
![1727199818,60681587386,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2220179208898,498359105480,76668435292,437974787],
![8446254130510,0,0,1150406965],
![42599908295892,0,0,0],
![0,804472976764,35018420339,0],
![22638397692172,0,29397765929,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033932059617,95446702525,16746132486,547676859]
  | some i => match i.val with
    | 1 => ![440665876801,130387508713,16776153206,407709847]
    | 3 => ![440665876801,130387508713,16776153206,407709847]
    | 4 => ![440665876801,130387508713,16776153206,407709847]
    | 5 => ![1119084898267,95446702525,16746132486,518062452]
    | 7 => ![1207745902578,95901309537,18017878095,490451929]
    | 9 => ![1135584736705,96568117948,16832415582,512746578]
    | 10 => ![1173517109125,99854837055,18811112444,500038057]
    | 12 => ![1045540524820,95446702525,19764176632,543639675]
    | 13 => ![1378508317079,95446702525,16746132486,514482367]
    | 15 => ![1109179430892,95446702525,16746132486,521506827]
    | 16 => ![1184937526436,95446702525,16746132486,514482367]
    | 17 => ![1198454496677,95446702525,16770915573,514482367]
    | 18 => ![1187099804971,96690637983,21415359766,496234078]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,93510666,85616474,129599840,129599840,129599840,129599840,85616474,85616474,85616474,85616474,64411046,126100166,122531294,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,4245172,4656014,3002824,3002824,3002824,3002824,4656014,4656014,4656014,4656014,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,122176627,112399742,112399742,115182346,98102844,159635411,159635411,159635411,159635411,98102844,98102844,98102844,98102844,71329163,126100166,122531294,167795870,187077190],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3207854,3500381,3500381,3403690,4041266,2410580,2410580,2410580,2410580,4041266,4041266,4041266,4041266,5629587,3097997,3197924,2274682,2029626]⟩,
⟨49888,95857388526,13930139779,0,0,0,0,[116077121,116077121,116077121,116077121,116077121,118391711,118391711,131457463,118391711,118391711,119505754,102676494,165627380,165627380,165627380,165627380,102676494,102676494,102676494,102676494,72709298,127643218,124030674,168063559,187077190],[3378637,3378637,3378637,3378637,3378637,3313830,3313830,2962030,3313830,3313830,3282637,3847921,2310794,2310794,2310794,2310794,3847921,3847921,3847921,3847921,5519720,3054793,3155942,2270224,2029626]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,122629194,113514862,113514862,115986943,98325873,160750531,160750531,160750531,160750531,98325873,98325873,98325873,98325873,71586010,126175411,122604409,167845687,187077190],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3195183,3461608,3461608,3381162,4031837,2392010,2392010,2392010,2392010,4031837,4031837,4031837,4031837,5609141,3095891,3195877,2273852,2029626]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,128888885,116078427,116078427,117836642,105431741,163314096,163314096,163314096,163314096,105431741,105431741,105431741,105431741,72176477,128572780,124933927,167960214,187077190],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3019915,3378600,3378600,3329371,3742663,2349318,2349318,2349318,2349318,3742663,3742663,3742663,3742663,5562136,3028766,3130651,2271945,2029626]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,111596082,98102844,154665077,154665077,154665077,154665077,98102844,98102844,98102844,98102844,70184342,126100166,126089062,167573821,187077190],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,3528325,4041266,2493352,2493352,2493352,2493352,4041266,4041266,4041266,4041266,5720722,3097997,3098308,2278380,2029626]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095931,113095931,122176627,113095931,113095931,127832692,98102844,177167986,177167986,177167986,177167986,98102844,98102844,98102844,98102844,75367455,126100166,122531294,168579132,187077190],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,3049488,4041266,2149311,2149311,2149311,2149311,4041266,4041266,4041266,4041266,5314434,3097997,3197924,2261638,2029626]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,122176627,111730305,111730305,114699324,98102845,158965974,158965974,158965974,158965974,98102845,98102845,98102845,98102845,71174971,126100166,122531294,167765963,187077190],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3207854,3523658,3523658,3420424,4041266,2421728,2421728,2421728,2421728,4041266,4041266,4041266,4041266,5641862,3097997,3197924,2275180,2029626]⟩,
⟨48940,95402986018,14358104794,0,0,0,0,[113885002,113885002,113885002,113885002,113885002,113095931,113095931,122176627,113095931,113095931,118393546,98102844,164085930,164085930,164085930,164085930,98102844,98102844,98102844,98102844,72354255,126100166,122531294,167994695,187077190],[3448738,3448738,3448738,3448738,3448738,3476175,3476175,3207854,3476175,3476175,3313778,4041266,2336464,2336464,2336464,2336464,4041266,4041266,4041266,4041266,5547983,3097997,3197924,2271371,2029626]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,119052676,98102844,164999442,164999442,164999442,164999442,98102844,98102844,98102844,98102844,72564664,126100166,122531294,168035506,187077190],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,3295323,4041266,2321251,2321251,2321251,2321251,4041266,4041266,4041266,4041266,5531234,3097997,3197924,2270691,2029626]⟩,
⟨50132,96646361894,13759233424,0,0,0,0,[114092813,114092813,114092813,114092813,114092813,116996390,116996390,129908154,116996390,116996390,118498983,108495272,164232059,164232059,164232059,164232059,108495272,108495272,108495272,108495272,72387912,129836286,128035336,168001223,187077190],[3441512,3441512,3441512,3441512,3441512,3352898,3352898,2996053,3352898,3352898,3310826,3636142,2334031,2334031,2334031,2334031,3636142,3636142,3636142,3636142,5545304,2997631,3043814,2271262,2029626]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788,99371788,99371788,99371788,99371788,106644891,106644891,118414260,106644891,106644891,111030027,98102844,153880560,153880560,153880560,153880560,98102845,98102845,98102845,98102845,70003644,126100166,122531294,167538773,187077190],[3987623,3987623,3987623,3987623,3987623,3700481,3700481,3313198,3700481,3700481,3548007,4041266,2506417,2506417,2506417,2506417,4041266,4041266,4041266,4041266,5735107,3097997,3197924,2278963,2029626]⟩]
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg mn ≤ 110461521141889404 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 ![5000000000000,1490000000000,0,0] 110461521141889404 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_1_0_0 110461521141889404 ≤ 112865037879489191 := by decide +kernel
end p_15_11_1_0_0_v

namespace p_15_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663917290921,15842355190,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![4763488668,29687779295,8790627456,689484634],
![0,22338702338,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,520666137796,0,1527227078],
![7503464684986,0,77726393743,0],
![767735527051,668696177,0,0],
![42881391006550,572955432430,35325517098,0],
![22585118977962,231954599884,29328539791,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206028201,101904619421,17317647942,537251348]
  | some i => match i.val with
    | 1 => ![440665799944,130387508713,16776153206,407709847]
    | 3 => ![440665799944,130387508713,16776153206,407709847]
    | 4 => ![440665799944,130387508713,16776153206,407709847]
    | 5 => ![1072235731999,96557652349,16746132312,524989126]
    | 7 => ![1123096936590,97310029699,17882319451,511251468]
    | 9 => ![1015723528660,96568117948,16832415582,556445324]
    | 10 => ![1173517218050,96737784526,19500943112,499545401]
    | 12 => ![952042788233,96954001002,17547378378,595498714]
    | 13 => ![1378508331759,96557652349,16746132312,514482921]
    | 15 => ![1109179445573,96557652349,16746132312,514483001]
    | 16 => ![1184937541115,96557652349,16746132312,514482921]
    | 17 => ![1198454511357,96557652349,16746132312,514482921]
    | 18 => ![1178226936707,97776234442,18947074045,498452286]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353501,113994462,121717335,165988896,186574215],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3220714,2304774,2035701]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994462,121717335,165988896,186574215],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3220714,2304774,2035701]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841801,90464731,90464731,100448451,90464731,90464731,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994462,121717335,165988896,186574215],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3220714,2304774,2035701]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,113095932,113095931,122176627,113095932,113095932,84892811,91816083,117656041,117656041,117656041,117656041,91816083,91816083,91816083,91816083,66542346,117995249,121717335,167189277,186574215],[3831998,3831998,3831998,3831998,3831998,3476175,3476175,3207854,3476175,3476175,4699054,4330763,3334428,3334428,3334428,3334428,4330763,4330763,4330763,4330763,6047674,3324930,3220714,2284784,2035701]⟩,
⟨49888,97265474978,13625080471,0,0,0,0,[107941456,107941456,107941456,107941456,107941456,120771452,120771452,130468430,120771452,120771452,87372969,95902331,121093382,121093382,121093382,121093382,95902331,95902331,95902331,95902331,67334071,118507061,123056930,167342839,186574215],[3655398,3655398,3655398,3655398,3655398,3247198,3247198,2983749,3247198,3247198,4555180,4134289,3238184,3238184,3238184,3238184,4134289,4134289,4134289,4134289,5975810,3310600,3183206,2282226,2035701]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749,97621749,97621749,97621749,97621749,113514862,113514862,122629194,113514862,113514862,82137095,91892181,113836793,113836793,113836793,113836793,91892181,91892181,91892181,91892181,65662655,117426572,121790450,167018653,186574215],[4061603,4061603,4061603,4061603,4061603,3461608,3461608,3195183,3461608,3461608,4862953,4326920,3450414,3450414,3450414,3450414,4326920,4326920,4326920,4326920,6127523,3340853,3218667,2287625,2035701]⟩,
⟨58946,96693487228,19491124296,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116198145,116198145,137883425,116198145,116198145,89831621,93125876,124500917,124500917,124500917,124500917,93125876,93125876,93125876,93125876,68118931,119014435,124933082,167495070,186574215],[3486904,3486904,3486904,3486904,3486904,3375248,3375248,2820913,3375248,3375248,4430996,4264607,3142775,3142775,3142775,3142775,4264607,4264607,4264607,4264607,5904569,3296394,3130675,2279691,2035701]⟩,
⟨51784,96909606440,14262818099,0,0,0,0,[91501327,91501327,91501327,91501327,91501327,109211118,109211118,121263696,109211118,109211118,79031797,94698049,109533048,109533048,109533048,109533048,94698049,94698049,94698049,94698049,64671370,116785755,122662130,166826385,186574215],[4346661,4346661,4346661,4346661,4346661,3611252,3611252,3233416,3611252,3611252,5060953,4185199,3600058,3600058,3600058,3600058,4185199,4185199,4185199,4185199,6228074,3358796,3194260,2290827,2035701]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095932,113095932,122176627,113095932,113095932,99827671,91816083,138354808,138354808,138354808,138354808,91816083,91816083,91816083,91816083,71309909,121077246,121717335,168113988,186574215],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,3968351,4330763,2810561,2810561,2810561,2810561,4330763,4330763,4330763,4330763,5631120,3238636,3220714,2269384,2035701]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,113095932,113095932,122176627,113095932,113095932,86694304,91816083,120152795,120152795,120152795,120152795,91816083,91816083,91816083,91816083,67117425,118367010,121717335,167300819,186574215],[3701908,3701908,3701908,3701908,3701908,3476175,3476175,3207854,3476175,3476175,4591909,4330763,3264520,3264520,3264520,3264520,4330763,4330763,4330763,4330763,5995475,3314521,3220714,2282926,2035701]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002,113885002,113885002,113885002,113885002,113095932,113095932,122176627,113095932,113095932,90388526,91816083,125272752,125272752,125272752,125272752,91816083,91816083,91816083,91816083,68296709,119129359,121717335,167529551,186574215],[3448738,3448738,3448738,3448738,3448738,3476175,3476175,3207854,3476175,3476175,4402867,4330763,3121164,3121164,3121164,3121164,4330763,4330763,4330763,4330763,5888432,3293176,3220714,2279117,2035701]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095931,91047655,91816082,126186263,126186263,126186263,126186263,91816082,91816083,91816083,91816083,68507118,119265379,121717335,167570362,186574215],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,4369576,4330763,3095587,3095587,3095587,3095587,4330763,4330763,4330763,4330763,5869333,3289367,3220714,2278437,2035701]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040,113240040,113240040,113240040,113240040,124497299,124497299,138236865,124497299,124497299,90061294,97667300,124819229,124819229,124819229,124819229,97667300,97667300,97667300,97667300,68192248,119061831,124311972,167509290,186574215],[3471164,3471164,3471164,3471164,3471164,3142877,3142877,2813152,3142877,3142877,4419396,4059678,3133863,3133863,3133863,3133863,4059678,4059678,4059678,4059678,5897914,3295067,3148066,2279454,2035701]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,115845291,115845292,126171847,115845292,115845292,83818578,93784950,116167222,116167222,116167222,116167222,93784950,93784950,93784950,93784950,66199425,117773567,122362789,167122764,186574215],[3921503,3921503,3921503,3921503,3921503,3385128,3385128,3095990,3385128,3385128,4762945,4231318,3376114,3376114,3376114,3376114,4231318,4231318,4231318,4231318,6078801,3331137,3202642,2285891,2035701]⟩]
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg mn ≤ 108530842693760447 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 ![5000000000000,1490000000000,0,0] 108530842693760447 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_8_0_0 108530842693760447 ≤ 110967522098589464 := by decide +kernel
end p_15_11_8_0_0_v

namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136698945402,0,0,0],
![0,0,0,0],
![77695305835,22931174423,0,146751476],
![0,0,0,0],
![0,0,0,0],
![570619178338,37501004850,0,0],
![0,13600306360,4045261289,720398862],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2621342426515,520236413879,0,1318371978],
![7502873686431,0,81022463985,0],
![43648849150788,806670377037,0,0],
![0,0,61543908140,0],
![22585987359326,0,3688606095,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761504910317,90399099523,17616970891,611393622]
  | some i => match i.val with
    | 1 => ![440665799945,126528812748,17646991783,407046737]
    | 3 => ![440665799945,126528812748,17646991783,407046737]
    | 4 => ![440665799945,126528812748,17646991783,407046737]
    | 5 => ![757384670436,90270157430,17616970891,617003274]
    | 7 => ![941117560340,93947900422,18357009295,541149594]
    | 9 => ![729975470164,92731498567,17641224467,635016613]
    | 10 => ![829016943010,96865398720,19472700987,566257590]
    | 12 => ![688213659359,89777329696,19321446673,668376168]
    | 13 => ![1039102429031,91537709348,17616970891,561861136]
    | 15 => ![840821184081,91537709348,17616970891,561861136]
    | 16 => ![664703451360,90658212315,17616970891,688922985]
    | 17 => ![835597355832,91537709348,17641754150,561861392]
    | 18 => ![681872350317,89732078911,20047602821,673441527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,64916922,64916922,51418412,73219290,73219290,61237961,74161393,134194540,134194540,134194540,134194540,74161393,74161393,74161393,74161393,60353501,113994462,121035499,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3239805,2304774,2035701]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353500,113994462,121035499,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3239805,2304774,2035701]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,61237961,74161392,134194540,134194540,134194540,134194540,74161392,74161392,74161392,74161392,60353501,113994462,121035499,165988896,186574215],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,6587151,5404124,2901922,2901922,2901922,2901922,5404124,5404124,5404124,5404124,6689122,3444932,3239805,2304774,2035701]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,95083650,95083650,72923522,103842346,103842346,75212401,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64814475,116878265,121035499,166854141,186574215],[4247622,4247622,4247622,4247622,4247622,4168898,4168898,5502666,3798636,3798636,5325159,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6213383,3356205,3239805,2290365,2035701]⟩,
⟨49888,93904858148,14353151850,0,0,0,0,[116135011,116135011,116135011,116135011,116135011,115173299,115173299,86711066,123475667,123475667,84171816,80546012,151295887,151295887,151295887,151295887,80546012,80546012,80546012,80546012,67674533,118727153,121907792,167408875,186574215],[3377016,3377016,3377016,3377016,3377016,3403943,3403943,4590912,3171482,3171482,4741936,4957584,2549460,2549460,2549460,2549460,4957584,4957584,4957584,4957584,5944906,3304438,3215381,2281127,2035701]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828,90079828,90079828,90079828,90079828,92611081,92611081,70866698,100913450,100913450,73875837,77885203,146297880,146297880,146297880,146297880,77885203,77885203,77885203,77885203,64387811,116602448,121035499,166771386,186574215],[4418459,4418459,4418459,4418459,4418459,4290609,4290609,5666402,3922451,3922451,5426856,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6257186,3363928,3239805,2291743,2035701]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,103194455,103194455,78298896,111496824,111496824,78705424,84461740,158651106,158651106,158651106,158651106,84461740,84461740,84461740,84461740,65929531,117599094,123191486,167070416,186574215],[3863766,3863766,3863766,3863766,3863766,3826025,3826025,5111651,3531776,3531776,5083529,4724693,2426972,2426972,2426972,2426972,4724693,4724693,4724693,4724693,6103299,3336023,3179439,2286763,2035701]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367,84926367,84926367,84926367,84926367,88148495,88148496,67732837,96450864,96450864,71839393,84014733,157426114,157426114,157426114,157426114,84014733,84014733,84014733,84014733,63737730,116182202,123044944,166645297,186574215],[4697058,4697058,4697058,4697058,4697058,4516009,4516009,5939614,4111101,4111101,5588970,4751279,2447372,2447372,2447372,2447372,4751279,4751279,4751279,4751279,6323926,3375695,3183542,2293843,2035701]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474,128226474,128226474,128226474,128226474,103897647,103897647,94063983,118977329,118977329,88949885,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,69199807,119713168,121035499,167704715,186574215],[3038462,3038462,3038462,3038462,3038462,3796298,3796298,4217225,3297433,3297433,4475531,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,5806458,3276830,3239805,2276200,2035701]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322,103758322,103758322,103758322,103758322,103897647,103897647,79184701,112758201,112758201,79281038,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66113280,117717879,121035499,167106056,186574215],[3802188,3802188,3802188,3802188,3802188,3796298,3796298,5050375,3487918,3487918,5043711,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6086620,3332697,3239805,2286169,2035701]⟩,
⟨48940,90616649900,15353715437,0,0,0,0,[82025184,82025184,82025184,82025184,82025184,85636245,85636245,65968603,93938614,93938614,70692960,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,63371761,115945621,121035499,166574314,186574215],[4869609,4869609,4869609,4869609,4869609,4654838,4654838,6099753,4223557,4223557,5680233,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6361498,3382319,3239805,2295025,2035701]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103897647,103897647,78792714,112200015,112200015,79026316,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,66031967,117665314,121035499,167090284,186574215],[3829438,3829438,3829438,3829438,3829438,3796298,3796298,5077491,3507326,3507326,5061332,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6094001,3334168,3239805,2286432,2035701]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844,84143844,84143844,84143844,84143844,87470877,87470877,67256978,95773246,95773246,71530171,86625631,156748496,156748496,156748496,156748496,86625631,86625631,86625631,86625631,63639019,116118390,123900875,166626151,186574215],[4743600,4743600,4743600,4743600,4743600,4550234,4550234,5982808,4139746,4139746,5613586,4595993,2458657,2458657,2458657,2458657,4595993,4595993,4595993,4595993,6334060,3377481,3159576,2294161,2035701]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601,93970601,93970601,93970601,93970601,95980257,95980257,73232709,104282625,104282625,75413317,77885202,146297880,146297880,146297880,146297880,77885202,77885202,77885202,77885202,64878612,116919726,121035499,166866581,186574215],[4221941,4221941,4221941,4221941,4221941,4130995,4130995,5478053,3782618,3782618,5311261,5140268,2636129,2636129,2636129,2636129,5140268,5140268,5140268,5140268,6206798,3355044,3239805,2290157,2035701]⟩]
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg mn ≤ 102280641145433482 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 ![5000000000000,1490000000000,0,0] 102280641145433482 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_15_0_0 102280641145433482 ≤ 104688861149105620 := by decide +kernel
end p_15_15_15_0_0_v

namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145800065131,0,0,0],
![0,0,0,0],
![68594186105,21610839571,0,155244436],
![0,0,0,0],
![0,0,0,601411531],
![1116682374505,17923475680,0,0],
![1423914930,58622508168,5795024692,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335939631647,496498203529,80542962880,277657215],
![8446557415397,0,0,1115938842],
![42599908295892,0,0,0],
![0,572318313687,34664922110,0],
![22638397692172,232154663077,29751264159,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749769829782,100206354116,17639638016,613154430]
  | some i => match i.val with
    | 1 => ![440665876801,126534382546,17645734780,407046737]
    | 3 => ![440665876801,126534382546,17645734780,407046737]
    | 4 => ![440665876801,126534382546,17645734780,407046737]
    | 5 => ![757384655756,91543351749,17615714059,608063456]
    | 7 => ![932810161679,93971423928,18393249832,539854637]
    | 9 => ![720874494755,92737461216,17639967463,635016613]
    | 10 => ![829017019867,98667472734,19073886431,560429126]
    | 12 => ![679112785755,91543351749,19124790135,668376168]
    | 13 => ![1032631584241,91543351749,17615714059,561615627]
    | 15 => ![835688092416,91543351749,17615714059,561615627]
    | 16 => ![655602475951,92512207259,17615714059,689370282]
    | 17 => ![835597672361,91543351749,17640497146,561615627]
    | 18 => ![672771533155,91543351749,20584972868,673441527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126476681310,17636721169,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,65889449,65889449,51418412,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,126100166,122531294,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,6106937,6106937,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,126476681310,17636721169,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098201,65889449,65889449,51418412,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,126100166,122531294,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,6106937,6106937,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3097997,3197924,2297028,2029626]⟩,
⟨66736,126476681310,17636721169,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,65889449,65889449,51418411,73219290,73219290,87865806,80448154,158106798,158106798,158106798,158106798,80448154,80448154,80448154,80448154,64411046,126100166,122531294,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,6106937,6106937,7885171,5479121,5479121,4530287,4963404,2436036,2436036,2436036,2436036,4963404,4963404,4963404,4963404,6254800,3097997,3197924,2297028,2029626]⟩,
⟨53888,91501391156,17072346823,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,96512506,96512506,72923522,103842346,103842346,101840245,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,68872021,126100166,122531294,167319285,187077190],[4247622,4247622,4247622,4247622,4247622,4108495,4108495,5502666,3798636,3798636,3883272,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5836211,3097997,3197924,2282618,2029626]⟩,
⟨49888,93928371072,14348057819,0,0,0,0,[115109873,115109873,115109873,115109873,115109873,115258119,115258119,86087671,122587960,122587960,110394566,86967597,163358054,163358054,163358054,163358054,86967597,86967597,86967597,86967597,71602764,127043353,123447787,167848937,187077190],[3406149,3406149,3406149,3406149,3406149,3401568,3401568,4627989,3196337,3196337,3570102,4575654,2348586,2348586,2348586,2348586,4575654,4575654,4575654,4575654,5607807,3071589,3172262,2273798,2029626]⟩,
⟨53272,92694963456,17630999457,0,0,0,0,[88956738,88956738,88956738,88956738,88956738,92611081,92611081,70183738,99940922,99940922,100059880,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,68303686,126100166,122531294,167209052,187077190],[4475185,4475185,4475185,4475185,4475185,4290609,4290609,5720770,3963563,3963563,3958535,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5887799,3097997,3197924,2284454,2029626]⟩,
⟨58946,98622307371,19064259725,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,104166983,104166983,78298896,111496824,111496824,105333268,89319082,167775032,167775032,167775032,167775032,89319082,89319082,89319082,89319082,69987077,127836694,124218674,167535560,187077190],[3863766,3863766,3863766,3863766,3863766,3786639,3786639,5111651,3531776,3531776,3746087,4456884,2275029,2275029,2275029,2275029,4456884,4456884,4456884,4456884,5736426,3049376,3150678,2279017,2029626]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[83803278,83803278,83803278,83803278,83803278,88148495,88148496,67049877,95478336,95478336,98023436,89598937,168300706,168300706,168300706,168300706,89598937,89598937,89598937,89598937,67653604,126100166,124310419,167082963,187077190],[4763855,4763855,4763855,4763855,4763855,4516009,4516009,6001606,4152213,4152213,4044623,4442749,2266275,2266275,2266275,2266275,4442749,4442749,4442749,4442749,5946806,3097997,3148109,2286554,2029626]⟩,
⟨46746,91501391156,12804660674,0,0,0,0,[127427973,127427973,127427973,127427973,127427973,103936882,103936882,93578407,118968840,118968840,115262193,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,73156626,126100166,122531294,168150322,187077190],[3060819,3060819,3060819,3060819,3060819,3794640,3794640,4241750,3297670,3297670,3401454,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5484110,3097997,3197924,2268779,2029626]⟩,
⟨49416,91501391156,14683939510,0,0,0,0,[103124881,103124881,103124881,103124881,103124881,103936882,103936882,78799500,112209679,112209679,105658571,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,70090921,126100166,122531294,167555702,187077190],[3828966,3828966,3828966,3828966,3828966,3794640,3794640,5077022,3506990,3506990,3734776,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5728159,3097997,3197924,2278681,2029626]⟩,
⟨48940,92427107941,14977120219,0,0,0,0,[80902094,80902094,80902094,80902094,80902094,85636245,85636245,65285644,92966086,92966086,96877003,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,67287635,126100166,122531294,167011980,187077190],[4936406,4936406,4936406,4936406,4936406,4654838,4654838,6165010,4272678,4272678,4093086,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5980025,3097997,3197924,2287736,2029626]⟩,
⟨54848,91501391156,17631535400,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103936882,103936882,78792714,112200015,112200015,105654161,84171964,158106798,158106798,158106798,158106798,84171964,84171964,84171964,84171964,70089513,126100166,122531294,167555429,187077190],[3829438,3829438,3829438,3829438,3829438,3794640,3794640,5077491,3507326,3507326,3734929,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5728271,3097997,3197924,2278686,2029626]⟩,
⟨50132,91501391156,14881394813,0,0,0,0,[83020754,83020754,83020754,83020754,83020754,87470877,87470877,66574018,94800718,94800718,97714214,89465158,178162366,178162366,178162366,178162366,89465158,89465158,89465158,89465158,67554893,126100166,126031558,167063817,187077190],[4810396,4810396,4810396,4810396,4810396,4550234,4550234,6044799,4180859,4180859,4057694,4449506,2137301,2137301,2137301,2137301,4449506,4449506,4449506,4449506,5955766,3097997,3099918,2286873,2029626]⟩,
⟨51867,100160496489,17630649295,0,0,0,0,[92522487,92522487,92522487,92522487,92522487,95698805,95698805,72352099,103028646,103028646,101468924,84171965,158106798,158106798,158106798,158106798,84171965,84171965,84171965,84171965,68753486,126100166,122531294,167296294,187077190],[4295084,4295084,4295084,4295084,4295084,4142893,4142893,5548155,3833034,3833034,3898969,4741927,2436036,2436036,2436036,2436036,4741927,4741927,4741927,4741927,5846971,3097997,3197924,2283001,2029626]⟩]
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg mn ≤ 106088177742760253 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 ![5000000000000,1490000000000,0,0] 106088177742760253 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_6_0_0 106088177742760253 ≤ 108520749859553455 := by decide +kernel
end p_15_15_6_0_0_v

namespace p_15_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663917290921,15842355190,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1127273181316,14515056040,4439197228,545535970],
![3273596579,79072034362,7601949081,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,991,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,484755260858,81555204531,467390941],
![9051713362549,0,0,889906676],
![0,0,0,120501517],
![41829765473686,799937712206,28629638646,0],
![22635039692874,0,29397765928,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206013523,101904619421,17317647942,537251348]
  | some i => match i.val with
    | 1 => ![440665876802,130387508713,16776153206,407709847]
    | 3 => ![440665876802,130387508713,16776153206,407709847]
    | 4 => ![440665876802,130387508713,16776153206,407709847]
    | 5 => ![1072235717319,96557652349,16746132486,524989126]
    | 7 => ![1123253494662,97684106484,17878276664,500723182]
    | 9 => ![1015723513981,96568117948,16832415582,556445324]
    | 10 => ![1173517109126,99529247241,18883168283,477710805]
    | 12 => ![1012941860379,96557652349,17507269182,557993848]
    | 13 => ![1378508317080,96557652349,16746132486,514482814]
    | 15 => ![1109179430893,96557652349,16746132486,514482814]
    | 16 => ![1153875753382,96863613868,17053720754,507730545]
    | 17 => ![1198454496678,96557652349,16746132486,514482814]
    | 18 => ![1184162497392,97544144798,19008123051,472840485]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002778,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016966,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002779,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,90464731,90464731,100448451,90464731,90464731,120242924,91016967,166649050,166649050,166649050,166649050,91016967,91016967,91016967,91016967,67002778,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4399018,4399018,3942108,4399018,4399018,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,113095932,113095932,122176627,113095932,113095932,139630090,103503336,193518430,193518430,193518430,193518430,103503337,103503337,103503337,103503337,73191624,133850054,130061845,167654421,187077190],[3831998,3831998,3831998,3831998,3831998,3476175,3476175,3207854,3476175,3476175,2782556,3812967,1951827,1951827,1951827,1951827,3812967,3812967,3812967,3812967,5481324,2909487,2992678,2277037,2029626]⟩,
⟨49888,97639383485,13544073890,0,0,0,0,[107956497,107956497,107956497,107956497,107956497,120744146,120744146,130438931,120744146,120744146,142117879,107575048,196966348,196966348,196966348,196966348,107575048,107575048,107575048,107575048,73985785,135223763,131396675,167808456,187077190],[3654875,3654875,3654875,3654875,3654875,3247963,3247963,2984397,3247963,3247963,2727923,3668139,1910183,1910183,1910183,1910183,3668139,3668139,3668139,3668139,5418104,2879320,2963364,2274472,2029626]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749,97621749,97621749,97621749,97621749,113514862,113514862,122629194,113514862,113514862,136874373,103606016,189699182,189699182,189699182,189699182,103606016,103606016,103606016,103606016,72311933,133862817,130134961,167483797,187077190],[4061603,4061603,4061603,4061603,4061603,3461608,3461608,3195183,3461608,3461608,2843072,3808627,1997957,1997957,1997957,1997957,3808627,3808627,3808627,3808627,5551353,2909207,2991072,2279879,2029626]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,124178987,124178987,137574121,124178987,124178987,144568900,109430329,200363306,200363306,200363306,200363306,109430329,109430329,109430329,109430329,74768209,136410075,132549412,167960214,187077190],[3486904,3486904,3486904,3486904,3486904,3151789,3151789,2827706,3151789,3151789,2674098,3603630,1869154,1869154,1869154,1869154,3603630,3603630,3603630,3603630,5355886,2853268,2938050,2271945,2029626]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388,97354388,97354388,97354388,97354388,113095931,113095931,125833654,113095931,113095931,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,72268631,133850054,130959009,167475398,187077190],[4072906,4072906,4072906,4072906,4072906,3476175,3476175,3105460,3476175,3476175,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5554800,2909487,2972976,2280019,2029626]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095931,113095932,122176627,113095931,113095931,154564950,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77959187,133850054,130061845,168579132,187077190],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,2495020,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5135150,2909487,2992678,2261638,2029626]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,113095931,113095931,122176627,113095931,113095931,141431582,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73766703,133850054,130061845,167765963,187077190],[3701908,3701908,3701908,3701908,3701908,3476175,3476175,3207854,3476175,3476175,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,2909487,2992678,2275180,2029626]⟩,
⟨48940,96819259966,14063504210,0,0,0,0,[110899640,110899640,110899640,110899640,110899640,115173299,115173299,124420790,115173299,115173299,143611132,104609273,196495796,196495796,196495796,196495796,104609273,104609273,104609273,104609273,74462467,134223174,130424405,167900912,187077190],[3552541,3552541,3552541,3552541,3552541,3403943,3403943,3145019,3403943,3403943,2695131,3771260,1915866,1915866,1915866,1915866,3771260,3771260,3771260,3771260,5380157,2901294,2984716,2272932,2029626]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095931,122176627,113095931,113095932,145784934,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503336,103503336,75156396,133850054,130061845,168035506,187077190],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,2909487,2992678,2270691,2029626]⟩,
⟨50132,97499484761,13573160152,0,0,0,0,[113810504,113810504,113810504,113810504,113810504,122642469,122642469,138682273,122642469,122642469,145088006,109823263,201082755,201082755,201082755,201082755,109823263,109823263,109823263,109823263,74933921,135053080,132728442,167992355,187077190],[3451328,3451328,3451328,3451328,3451328,3194811,3194811,2803370,3194811,3194811,2662698,3589967,1860464,1860464,1860464,1860464,3589967,3589967,3589967,3589967,5344423,2883069,2934118,2271410,2029626]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,115845291,115845292,126171847,115845292,115845292,138555856,104878802,192029611,192029611,192029611,192029611,104878802,104878802,104878802,104878802,72848703,134514308,130707300,167587908,187077190],[3921503,3921503,3921503,3921503,3921503,3385128,3385128,3095990,3385128,3385128,2806146,3761889,1969810,1969810,1969810,1969810,3761889,3761889,3761889,3761889,5508622,2894900,2978503,2278145,2029626]⟩]
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg mn ≤ 113151547855340460 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 ![5000000000000,1490000000000,0,0] 113151547855340460 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_0_0_0 113151547855340460 ≤ 115577277481593351 := by decide +kernel
end p_15_3_0_0_0_v

namespace p_15_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007675,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,16953305015,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1247134379990,14515056040,4439197228,545535970],
![3298967853,79072035352,7601949081,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838469973597,484755260858,81555204531,444085430],
![9051687991276,0,0,907299255],
![0,0,0,126414448],
![41829765473686,799937712206,28629638646,0],
![22635039692874,0,29397765928,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033932059617,95446702525,16746132486,547676859]
  | some i => match i.val with
    | 1 => ![440665876802,130387508713,16776153206,407709847]
    | 3 => ![440665876802,130387508713,16776153206,407709847]
    | 4 => ![440665876802,130387508713,16776153206,407709847]
    | 5 => ![1119084898267,95446702525,16746132486,518062464]
    | 7 => ![1198342062278,96953694346,18260838318,493085590]
    | 9 => ![1135584736705,96568117948,16832415582,513121160]
    | 10 => ![1173517109125,99854837055,18811112444,500038057]
    | 12 => ![1045540524820,95446702525,19764177016,543639675]
    | 13 => ![1378508317079,95446702525,16746132486,514482813]
    | 15 => ![1109179430892,95446702525,16746132486,521506827]
    | 16 => ![1172760958992,95566644394,16866712028,511835862]
    | 17 => ![1198454496677,95446702525,16770915573,514482813]
    | 18 => ![1207368122632,95898113415,18741786360,490561704]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841801,64841801,64841801,64841801,64841801,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,130328074157,16767530775,135946601,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,130328074157,16767530775,135946601,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,120242924,91016966,166649050,166649050,166649050,166649050,91016966,91016966,91016966,91016966,67002779,133850054,130061845,166454040,187077190],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,3261997,4371126,2293780,2293780,2293780,2293780,4371126,4371126,4371126,4371126,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,122176627,112399742,112399742,141914604,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73920895,133850054,130061845,167795870,187077190],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3207854,3500381,3500381,2732387,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5423269,2909487,2992678,2274682,2029626]⟩,
⟨49888,96909299921,13702245134,0,0,0,0,[115173299,115173299,115173299,115173299,115173299,117756164,117756164,130751776,117756164,117756164,145779443,108950549,202041043,202041043,202041043,202041043,108950549,108950549,108950549,108950549,75154644,135687828,131847606,168035166,187077190],[3403943,3403943,3403943,3403943,3403943,3331625,3331625,2977527,3331625,3331625,2647514,3620312,1848890,1848890,1848890,1848890,3620312,3620312,3620312,3620312,5329155,2869129,2953462,2270697,2029626]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,122629194,113514862,113514862,142719201,103726365,194837360,194837360,194837360,194837360,103726365,103726365,103726365,103726365,74177742,133925299,130134961,167845687,187077190],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3195183,3461608,3461608,2714718,3803539,1935897,1935897,1935897,1935897,3803539,3803539,3803539,3803539,5402823,2907835,2991072,2273852,2029626]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,128888885,116078427,116078427,144568900,109430329,200363306,200363306,200363306,200363306,109430329,109430329,109430329,109430329,74768209,136322668,132464479,167960214,187077190],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3019915,3378600,3378600,2674098,3603630,1869154,1869154,1869154,1869154,3603630,3603630,3603630,3603630,5355886,2855188,2939915,2271945,2029626]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462,100487462,100487462,100487462,100487462,107429408,107429408,119285357,107429408,107429408,138328340,104706585,191714287,191714287,191714287,191714287,104706585,104706585,104706585,104706585,72776074,133850055,133619614,167573821,187077190],[3940459,3940459,3940459,3940459,3940459,3673203,3673203,3288808,3673203,3673203,2811143,3767877,1973618,1973618,1973618,1973618,3767877,3767877,3767877,3767877,5514404,2909487,2914548,2278380,2029626]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095932,113095932,122176627,113095932,113095932,154564950,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,77959187,133850054,130061845,168579132,187077190],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,2495020,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5135150,2909487,2992678,2261638,2029626]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,122176627,111730305,111730305,141431582,103503336,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,73766703,133850054,130061845,167765963,187077190],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3207854,3523658,3523658,2742994,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5435544,2909487,2992678,2275180,2029626]⟩,
⟨48940,95522873932,14333166787,0,0,0,0,[112714692,112714692,112714692,112714692,112714692,113910293,113910293,123056375,113910293,113910293,144532028,103936882,195232791,195232791,195232791,195232791,103936882,103936882,103936882,103936882,74756439,133996323,130203975,167957931,187077190],[3489430,3489430,3489430,3489430,3489430,3447859,3447859,3183222,3447859,3447859,2674908,3794640,1931121,1931121,1931121,1931121,3794640,3794640,3794640,3794640,5356755,2906275,2989557,2271983,2029626]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,122176627,113095932,113095932,145784934,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,75156396,133850054,130061845,168035506,187077190],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,2647393,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5329034,2909487,2992678,2270691,2029626]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796,116040796,116040796,116040796,116040796,118366168,118366168,131429101,118366168,118366168,146219582,110679800,202651047,202651047,202651047,202651047,110679800,110679800,110679800,110679800,75295147,134400549,132414507,168062418,187077190],[3379654,3379654,3379654,3379654,3379654,3314545,3314545,2962652,3314545,3314545,2637848,3560185,1841522,1841522,1841522,1841522,3560185,3560185,3560185,3560185,5319436,2897398,2941013,2270243,2029626]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788,99371788,99371788,99371788,99371788,106644891,106644891,118414260,106644891,106644891,137762284,103503336,190929770,190929770,190929770,190929770,103503337,103503337,103503337,103503337,72595376,133850054,130061845,167538773,187077190],[3987623,3987623,3987623,3987623,3987623,3700481,3700481,3313198,3700481,3700481,2823574,3812967,1983094,1983094,1983094,1983094,3812967,3812967,3812967,3812967,5528789,2909487,2992678,2278963,2029626]⟩]
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg mn ≤ 112360319426288348 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 ![5000000000000,1490000000000,0,0] 112360319426288348 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_1_0_0 112360319426288348 ≤ 114757429327781910 := by decide +kernel
end p_15_3_1_0_0_v

namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![924045861584,14178160315,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1163456187207,14224921796,12636992099,524827224],
![3255814726,79462700199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1746009401301,484755260858,81555204531,495318608],
![9051731144400,0,0,842106130],
![0,0,0,140374396],
![41829765473686,799937712206,28265552232,0],
![22635039692874,0,29761852343,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749769829783,104773047490,16773795717,588432500]
  | some i => match i.val with
    | 1 => ![440665876802,133027708418,16180307414,407046737]
    | 3 => ![440665876802,133027708418,16180307414,407046737]
    | 4 => ![440665876802,133027708418,16180307414,407046737]
    | 5 => ![757384655757,98121316622,16150286695,581930158]
    | 7 => ![871845486165,99706305666,17743404688,502485309]
    | 9 => ![716630382710,99013315645,16316936347,616730798]
    | 10 => ![829016880866,109257644132,16730189958,529341519]
    | 12 => ![716630463006,98121316622,16868559477,616730798]
    | 13 => ![1028377535927,98121316622,16150286695,535191559]
    | 15 => ![830924313460,98121316622,16150286695,535191559]
    | 16 => ![716630382710,98121316622,16150286695,616730798]
    | 17 => ![835597672362,98121316622,16175069781,535191559]
    | 18 => ![716630463006,98121316622,19128095876,616730798]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,132967086173,16171953023,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,94268128,94268128,104671593,94268128,94268128,124751606,94429780,172897798,172897798,172897798,172897798,94429780,94429780,94429780,94429780,67002779,133850054,130061845,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,4206914,4206914,3769093,4206914,4206914,3135756,4198749,2200887,2200887,2200887,2200887,4198749,4198749,4198749,4198749,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,132967086173,16171953023,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,94268128,94268128,104671593,94268128,94268128,124751606,94429780,172897798,172897798,172897798,172897798,94429780,94429780,94429780,94429780,67002779,133850054,130061845,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,4206914,4206914,3769093,4206914,4206914,3135756,4198749,2200887,2200887,2200887,2200887,4198749,4198749,4198749,4198749,6005881,2909487,2992678,2297028,2029626]⟩,
⟨66736,132967086173,16171953023,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,94268128,94268128,104671593,94268128,94268128,124751606,94429780,172897798,172897798,172897798,172897798,94429780,94429780,94429780,94429780,67002778,133850054,130061845,166454040,187077190],[6952844,6952844,6952844,6952844,6952844,4206914,4206914,3769093,4206914,4206914,3135756,4198749,2200887,2200887,2200887,2200887,4198749,4198749,4198749,4198749,6005881,2909487,2992678,2297028,2029626]⟩,
⟨53888,98076396945,15613784695,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,109071757,109071757,117829344,109071757,109071757,138726046,103503336,192265483,192265483,192265483,192265483,103503336,103503336,103503336,103503336,71463753,133850055,130061845,167319285,187077190],[4247622,4247622,4247622,4247622,4247622,3616097,3616097,3329576,3616097,3616097,2802409,3812967,1966961,1966961,1966961,1966961,3812967,3812967,3812967,3812967,5618873,2909487,2992678,2282618,2029626]⟩,
⟨49888,99660672985,13106165283,0,0,0,0,[107586736,107586736,107586736,107586736,107586736,119833257,119833257,129454905,119833257,119833257,144307521,109232480,200001052,200001052,200001052,200001052,109232480,109232480,109232480,109232480,73245492,135782945,131940032,167664869,187077190],[3667732,3667732,3667732,3667732,3667732,3273467,3273467,3006006,3273467,3273467,2679838,3610509,1873529,1873529,1873529,1873529,3610509,3610509,3610509,3610509,5477035,2867040,2951432,2276863,2029626]⟩,
⟨53272,98967994705,16308563503,0,0,0,0,[88433006,88433006,88433006,88433006,88433006,110033461,110033461,118868265,110033461,110033461,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70829352,134022788,130229690,167196238,187077190],[4501638,4501638,4501638,4501638,4501638,3582658,3582658,3300486,3582658,3582658,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5669375,2905694,2988992,2284668,2029626]⟩,
⟨58946,109207714801,16721617559,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,112808411,112808411,121866020,112808411,112808411,142219069,105492634,197106591,197106591,197106591,197106591,105492634,105492634,105492634,105492634,72578809,134521201,130713997,167535560,187077190],[3863766,3863766,3863766,3863766,3863766,3486172,3486172,3216551,3486172,3486172,2725701,3740545,1908489,1908489,1908489,1908489,3740545,3740545,3740545,3740545,5530108,2894749,2978356,2279017,2029626]⟩,
⟨51784,98076396945,14002482281,0,0,0,0,[88433007,88433007,88433007,88433007,88433007,109071758,109071758,123072046,109071758,109071758,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70829352,133850055,130908839,167196238,187077190],[4501638,4501638,4501638,4501638,4501638,3616097,3616097,3182783,3616097,3616097,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5669375,2909487,2974077,2284668,2029626]⟩,
⟨46746,98076396945,11387153614,0,0,0,0,[117829344,117829344,117829344,117829344,117829344,109071757,109071758,117829344,109071758,109071758,151940553,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,75682138,133850054,130061845,168137478,187077190],[3329576,3329576,3329576,3329576,3329576,3616097,3616097,3329576,3616097,3616097,2538724,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5292665,2909487,2992678,2268993,2029626]⟩,
⟨49416,98076396945,13267689178,0,0,0,0,[102537057,102537057,102537057,102537057,102537057,109071758,109071757,117829344,109071757,109071757,142312087,103503337,194418429,194418429,194418429,194418429,103503337,103503337,103503337,103503337,72608502,133850055,130061845,167541319,187077190],[3853815,3853815,3853815,3853815,3853815,3616097,3616097,3329576,3616097,3616097,2723658,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5527744,2909487,2992678,2278921,2029626]⟩,
⟨48940,98076396945,13802005869,0,0,0,0,[88433007,88433007,88433007,88433007,88433007,109071757,109071757,117829344,109071757,109071757,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70829352,133850054,130061845,167196238,187077190],[4501638,4501638,4501638,4501638,4501638,3616097,3616097,3329576,3616097,3616097,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5669375,2909487,2992678,2284668,2029626]⟩,
⟨54848,98076396945,16166767254,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,109071757,109071757,117829344,109071757,109071757,142539962,103503336,194418429,194418429,194418429,194418429,103503336,103503336,103503336,103503336,72681245,133850054,130061845,167555429,187077190],[3829438,3829438,3829438,3829438,3829438,3616097,3616097,3329576,3616097,3616097,2718654,3812967,1940957,1940957,1940957,1940957,3812967,3812967,3812967,3812967,5521953,2909487,2992678,2278686,2029626]⟩,
⟨50132,98076396945,13447330753,0,0,0,0,[88433007,88433007,88433007,88433007,88433007,109071757,109071757,123118434,109071757,109071757,136738723,103503336,189511180,189511180,189511180,189511180,103503336,103503336,103503336,103503336,70829352,133850055,133572188,167196238,187077190],[4501638,4501638,4501638,4501638,4501638,3616097,3616097,3181484,3616097,3616097,2846051,3812967,2000228,2000228,2000228,2000228,3812967,3812967,3812967,3812967,5669375,2909487,2915589,2284668,2029626]⟩,
⟨51867,104725135546,16765196493,0,0,0,0,[92522487,92522487,92522487,92522487,92522487,113121185,113121185,122203908,113121185,113121185,138354725,104726556,191750855,191750855,191750855,191750855,104726556,104726556,104726556,104726556,71345218,134577379,130768585,167296294,187077190],[4295084,4295084,4295084,4295084,4295084,3475296,3475296,3207090,3475296,3475296,2810563,3767182,1973177,1973177,1973177,1973177,3767182,3767182,3767182,3767182,5628309,2893515,2977158,2283001,2029626]⟩]
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg mn ≤ 111235066570697433 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 ![5000000000000,1490000000000,0,0] 111235066570697433 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_2_0_0 111235066570697433 ≤ 113661012825425958 := by decide +kernel
end p_15_3_2_0_0_v

namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383177649430,7818746545,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![72274427566,25096207324,8238502832,97224551],
![0,26878378194,0,602950395],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,521250005845,79127524187,1494857360],
![7504470803604,0,0,0],
![43648849150788,0,0,0],
![0,804994860439,34498739811,0],
![22584390242155,0,28754186633,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627520912,119627098670,18407587822,505696959]
  | some i => match i.val with
    | 1 => ![440665622100,127941038018,17328277830,406539117]
    | 3 => ![415912114209,127941038018,17328277830,431079839]
    | 4 => ![415912114209,127941038018,17328277830,431079839]
    | 5 => ![1398256663766,104633157114,17298256937,518552198]
    | 7 => ![1406162953654,104633157114,17298256937,516717148]
    | 9 => ![1296463222855,104633157114,17604201965,542186086]
    | 10 => ![1530204696297,105112482234,17647550117,487918257]
    | 12 => ![1366425979762,105029505766,18374968493,525942682]
    | 13 => ![1822495970806,104633157114,17298256937,503789617]
    | 15 => ![1461830905267,104633157114,17298256937,503792662]
    | 16 => ![1677862633817,105762218615,18389772052,466399905]
    | 17 => ![1578272063924,104633157114,17298256937,503789617]
    | 18 => ![1683324135746,108637308761,21391657984,452368409]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87575074,87575074,97239891,87575074,87575074,66712717,80791520,92459585,92459585,92459585,92459585,80791520,80791520,80791520,80791520,60738826,114243557,123368868,166063633,186574215],[5498297,5498297,5498297,5498297,5498297,4544971,4544971,4077746,4544971,4544971,6032210,4942982,4298261,4298261,4298261,4298261,4942982,4942982,4942982,4942982,6644697,3436271,3174472,2303529,2035701]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994462,123368868,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3174472,2304774,2035701]⟩,
⟨66736,127882704001,17319407027,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85902150,85902150,95382342,85902150,85902150,65505645,79329712,90786661,90786661,90786661,90786661,79329712,79329712,79329712,79329712,60353500,113994462,123368868,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4639023,4639023,4156271,4639023,4639023,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3174472,2304774,2035701]⟩,
⟨53888,104585308099,14169884628,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115173299,115173299,126204921,115173299,115173299,90392926,91816082,125278851,125278851,125278851,125278851,91816083,91816083,91816083,91816083,68298113,119130267,123368868,167529824,186574215],[3520882,3520882,3520882,3520882,3520882,3403943,3403943,3095064,3403943,3403943,4402645,4330763,3120994,3120994,3120994,3120994,4330763,4330763,4330763,4330763,5888304,3293151,3174472,2279112,2035701]⟩,
⟨49888,104585308099,12039252256,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,115173299,115173299,126204920,115173299,115173299,90778466,91816082,125813185,125813185,125813185,125813185,91816082,91816082,91816082,91816082,68421187,119209828,123368868,167553695,186574215],[3498899,3498899,3498899,3498899,3498899,3403943,3403943,3095064,3403943,3403943,4383172,4330763,3106033,3106033,3106033,3106033,4330763,4330763,4330763,4330763,5877133,3290923,3174472,2278715,2035701]⟩,
⟨53272,104585308099,15124361336,0,0,0,0,[103670363,103670363,103670363,103670363,103670363,113514862,113514862,126042404,113514862,113514862,85429151,91816082,118399373,118399373,118399373,118399373,91816083,91816083,91816083,91816083,66713558,118105930,123729489,167222485,186574215],[3805906,3805906,3805906,3805906,3805906,3461608,3461608,3099615,3461608,3461608,4667155,4330763,3313615,3313615,3313615,3313615,4330763,4330763,4330763,4330763,6032134,3321831,3164375,2284231,2035701]⟩,
⟨58946,105064417596,17638565046,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,119004002,119004002,128559068,119004002,119004002,96827154,92976220,134196281,134196281,134196281,134196281,92976220,92976220,92976220,92976220,70352072,120458051,123749196,167928207,186574215],[3202684,3202684,3202684,3202684,3202684,3296686,3296686,3029149,3296686,3296686,4095194,4272166,2901884,2901884,2901884,2901884,4272166,4272166,4272166,4272166,5707370,3255973,3163823,2272478,2035701]⟩,
⟨51784,104981478454,12461811500,0,0,0,0,[109264846,109264846,109264846,109264846,109264846,118243127,118243127,131292481,118243127,118243127,88840754,94698049,123127638,123127638,123127638,123127638,94698049,94698049,94698049,94698049,67802623,118809957,124638003,167433719,186574215],[3609383,3609383,3609383,3609383,3609383,3317990,3317990,2965653,3317990,3317990,4481044,4185199,3181226,3181226,3181226,3181226,4185199,4185199,4185199,4185199,5933280,3302119,3138937,2280713,2035701]⟩,
⟨46746,104585308099,9983895913,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,115173299,115173299,126204921,115173299,115173299,111080238,91816083,153950150,153950150,153950150,153950150,91816083,91816083,91816083,91816083,74901996,123399355,123368868,168810705,186574215],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3546261,4330763,2505258,2505258,2505258,2505258,4330763,4330763,4330763,4330763,5346632,3173619,3174472,2257781,2035701]⟩,
⟨49416,104585308099,11865675572,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115173299,115173299,126204921,115173299,115173299,93493029,91816083,129575396,129575396,129575396,129575396,91816083,91816083,91816083,91816083,69287740,119770013,123368868,167721770,186574215],[3355769,3355769,3355769,3355769,3355769,3403943,3403943,3095064,3403943,3403943,4246063,4330763,3003360,3003360,3003360,3003360,4330763,4330763,4330763,4330763,5798477,3275238,3174472,2275916,2035701]⟩,
⟨48940,105713861694,12213329060,0,0,0,0,[134168599,134168599,134168599,134168599,134168599,124196609,124196609,134168599,124196609,124196609,104027451,95740629,144175435,144175435,144175435,144175435,95740629,95740629,95740629,95740629,72650579,121943924,124655453,168374022,186574215],[2902492,2902492,2902492,2902492,2902492,3151296,3151296,2902492,3151296,3151296,3791490,4141125,2682739,2682739,2682739,2682739,4141125,4141125,4141125,4141125,5524394,3214370,3138448,2265054,2035701]⟩,
⟨54848,104585308099,14716723554,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115173299,115173299,126204920,115173299,115173299,99171075,91816082,137444807,137444807,137444807,137444807,91816082,91816082,91816082,91816082,71100308,120941749,123368868,168073334,186574215],[3095064,3095064,3095064,3095064,3095064,3403943,3403943,3095064,3403943,3403943,3996108,4330763,2830545,2830545,2830545,2830545,4330763,4330763,4330763,4330763,5647805,3242430,3174472,2270061,2035701]⟩,
⟨50132,108587658487,11154736207,0,0,0,0,[134605292,134605292,134605292,134605292,134605292,139660002,139660002,155072930,139660002,139660002,104293753,106535005,144544513,144544513,144544513,144544513,106535005,106535005,106535005,106535005,72735589,121998878,128194175,168390511,186574215],[2892902,2892902,2892902,2892902,2892902,2781899,2781899,2486560,2781899,2781899,3782231,3704301,2674633,2674633,2674633,2674633,3704301,3704301,3704301,3704301,5517627,3212831,3039366,2264779,2035701]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,124136475,124136475,134103638,124136476,124136476,93093004,95708616,129020986,129020986,129020986,129020986,95708616,95708616,95708616,95708616,69160043,119687462,124644958,167697002,186574215],[3374136,3374136,3374136,3374136,3374136,3152980,3152980,2903919,3152980,3152980,4266268,4142478,3016216,3016216,3016216,3016216,4142478,4142478,4142478,4142478,5810068,3277549,3138742,2276328,2035701]⟩]
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg mn ≤ 112992186284454302 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 ![5000000000000,1490000000000,0,0] 112992186284454302 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_8_8_0_0 112992186284454302 ≤ 115501134431101011 := by decide +kernel
end p_15_8_8_0_0_v

namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307271521384,11978313866,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148180555613,22711623786,8238502832,99825685],
![0,29178877188,0,603133969],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533824072242,521177329730,78426904987,1507621806],
![7504470803603,0,0,0],
![43648849150788,0,0,0],
![0,805067536555,35199359011,0],
![22584390242156,0,28754186633,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406851868361,100557674335,17573027916,501008067]
  | some i => match i.val with
    | 1 => ![440665799945,127941038018,17328277830,406539197]
    | 3 => ![440665799945,127941038018,17328277830,406539197]
    | 4 => ![440665799945,127941038018,17328277830,406539197]
    | 5 => ![1398256663766,100557674335,17298256937,503411459]
    | 7 => ![1424160850371,100810064194,17808672245,496989259]
    | 9 => ![1372369368819,100557674335,17298256937,512323440]
    | 10 => ![1530204696297,101422423496,18464192013,472368600]
    | 12 => ![1396058910074,100954022987,18441642586,504084421]
    | 13 => ![1822495970806,100557674335,17298256937,501007923]
    | 15 => ![1461830905267,100557674335,17298256937,501007923]
    | 16 => ![1676005544990,102022420576,18408163725,469944429]
    | 17 => ![1578272063924,100557674335,17298256937,501007923]
    | 18 => ![1730902338703,104067188367,21051063484,425773511]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,113994462,122543038,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3197595,2304774,2035701]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,65505645,79329712,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,113994462,122543038,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3197595,2304774,2035701]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,80772198,80772198,89686247,80772198,80772198,65505645,79329713,90786661,90786661,90786661,90786661,79329713,79329713,79329713,79329713,60353500,113994462,122543038,165988896,186574215],[5655870,5655870,5655870,5655870,5655870,4944131,4944131,4438339,4944131,4944131,6142424,5040344,4382758,4382758,4382758,4382758,5040344,5040344,5040344,5040344,6689122,3444932,3197595,2304774,2035701]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,115264388,115264388,126204920,115264388,115264388,90392926,91816082,125278851,125278851,125278851,125278851,91816082,91816082,91816082,91816082,68298113,119130267,122543038,167529824,186574215],[3520882,3520882,3520882,3520882,3520882,3401393,3401393,3095064,3401393,3401393,4402645,4330763,3120994,3120994,3120994,3120994,4330763,4330763,4330763,4330763,5888304,3293151,3197595,2279112,2035701]⟩,
⟨49888,100763934990,12867145625,0,0,0,0,[113881576,113881576,113881576,113881576,113881576,117015078,117015078,129928904,117015078,117015078,91656108,93651283,127029540,127029540,127029540,127029540,93651283,93651283,93651283,93651283,68701351,119390941,123144672,167608035,186574215],[3448857,3448857,3448857,3448857,3448857,3352375,3352375,2995597,3352375,3352375,4338843,4238070,3071975,3071975,3071975,3071975,4238070,4238070,4238070,4238070,5851703,3285852,3180749,2277810,2035701]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122,109740122,109740122,109740122,109740122,113514862,113514862,126042404,113514862,113514862,89130584,91816082,123529325,123529325,123529325,123529325,91816083,91816083,91816083,91816083,67895144,118869767,122543038,167451664,186574215],[3592858,3592858,3592858,3592858,3592858,3461608,3461608,3099615,3461608,3461608,4466405,4330763,3169979,3169979,3169979,3169979,4330763,4330763,4330763,4330763,5924882,3300444,3197595,2280414,2035701]⟩,
⟨58946,101376018823,18454839577,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,122756252,122756252,134517276,122756252,122756252,96827154,95912459,134196281,134196281,134196281,134196281,95912459,95912459,95912459,95912459,70352072,120458051,123885954,167928207,186574215],[3202684,3202684,3202684,3202684,3202684,3191625,3191625,2894835,3191625,3191625,4095194,4133861,2901884,2901884,2901884,2901884,4133861,4133861,4133861,4133861,5707370,3255973,3159994,2272478,2035701]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111634428,111634428,111634428,111634428,111634428,115115865,115115865,127820093,115115865,115115865,90285762,94698049,125130327,125130327,125130327,125130327,94698049,94698049,94698049,94698049,68263904,119108153,123890763,167523188,186574215],[3526992,3526992,3526992,3526992,3526992,3405940,3405940,3049840,3405940,3405940,4408058,4185199,3125152,3125152,3125152,3125152,4185199,4185199,4185199,4185199,5891410,3293770,3159859,2279223,2035701]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204921,115845292,115845292,126204920,115845292,115845292,111080238,91816082,153950150,153950150,153950150,153950150,91816082,91816082,91816082,91816082,74901996,123399355,122543038,168810705,186574215],[3095064,3095064,3095064,3095064,3095064,3385128,3385128,3095064,3385128,3385128,3546261,4330763,2505258,2505258,2505258,2505258,4330763,4330763,4330763,4330763,5346632,3173619,3197595,2257781,2035701]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115845292,115845292,126204920,115845292,115845292,93493029,91816082,129575396,129575396,129575396,129575396,91816082,91816083,91816083,91816083,69287740,119770013,122543038,167721770,186574215],[3355769,3355769,3355769,3355769,3355769,3385128,3385128,3095064,3385128,3385128,4246063,4330763,3003360,3003360,3003360,3003360,4330763,4330763,4330763,4330763,5798477,3275238,3197595,2275916,2035701]⟩,
⟨48940,101975745995,12990898308,0,0,0,0,[134020080,134020080,134020080,134020080,134020080,124320824,124320824,134302788,124320824,124320824,103936882,95806758,144049912,144049912,144049912,144049912,95806758,95806758,95806758,95806758,72621667,121925233,123851302,168368415,186574215],[2905754,2905754,2905754,2905754,2905754,3147818,3147818,2899545,3147818,3147818,3794640,4138330,2685495,2685495,2685495,2685495,4138330,4138330,4138330,4138330,5526696,3214893,3160964,2265147,2035701]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115845291,115845291,126204920,115845291,115845291,99171075,91816082,137444807,137444807,137444807,137444807,91816082,91816082,91816082,91816082,71100308,120941749,122543038,168073334,186574215],[3095064,3095064,3095064,3095064,3095064,3385128,3385128,3095064,3385128,3385128,3996108,4330763,2830545,2830545,2830545,2830545,4330763,4330763,4330763,4330763,5647805,3242430,3197595,2270061,2035701]⟩,
⟨50132,104019593952,12151069501,0,0,0,0,[138409838,138409838,138409838,138409838,138409838,137745522,137745522,152947167,137745522,137745522,106613824,105310397,147759984,147759984,147759984,147759984,105310397,105310397,105310397,105310397,73476210,122477654,126966881,168534161,186574215],[2809353,2809353,2809353,2809353,2809353,2823942,2823942,2521961,2823942,2823942,3701561,3746882,2608345,2608345,2608345,2608345,3746882,3746882,3746882,3746882,5458669,3199426,3073730,2262387,2035701]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485,112497485,112497485,112497485,112497485,115845291,115845291,128035096,115845291,115845291,90812068,91816082,125859754,125859754,125859754,125859754,91816083,91816083,91816083,91816083,68431913,119216762,122838715,167555775,186574215],[3496983,3496983,3496983,3496983,3496983,3385128,3385128,3043820,3385128,3385128,4381475,4330763,3104729,3104729,3104729,3104729,4330763,4330763,4330763,4330763,5876160,3290729,3189316,2278680,2035701]⟩]
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg mn ≤ 110971803813132368 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 ![5000000000000,1490000000000,0,0] 110971803813132368 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_9_8_0_0 110971803813132368 ≤ 113408444557336396 := by decide +kernel
end p_15_9_8_0_0_v
end
end Band78A1.Early80
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace p_16_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571344395556,13556398303,0,0],
![0,0,0,3],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1597679311617,103396527474,7842457153,509372338],
![10712423377,141772816,4769236243,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,416377616743,81326986995,432309952],
![6704204999172,0,0,957358062],
![41635789911779,0,0,131961819],
![0,629756400863,20780037360,0],
![21968076166161,217241358754,28052487097,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2024312334697,131149970987,21358194357,398720894]
  | some i => match i.val with
    | 1 => ![440665755583,119794491253,19166807545,406539177]
    | 3 => ![440665755583,119794491253,19166807545,406539177]
    | 4 => ![440665755583,119794491253,19166807545,406539177]
    | 5 => ![1844718894797,110343053320,19136786552,446824982]
    | 7 => ![1867563041510,110343053320,19136786552,446824982]
    | 9 => ![1690488115412,110343053320,21385899585,480369075]
    | 10 => ![2018624482649,110343053320,19136786552,446824982]
    | 12 => ![1924183242685,111694281131,22344363836,418127296]
    | 13 => ![2103047336676,110343053320,19136786552,446824982]
    | 15 => ![1949398490878,110343053320,19136786552,446824982]
    | 16 => ![2202128675867,115683685944,22788998110,370881480]
    | 17 => ![2103047336676,110343053320,19136786552,446824982]
    | 18 => ![2439752770578,117731644365,26042817434,338380415]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,163422846,101110488,185978320,170456466,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165291,133283254,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,2347507,3914122,2042898,2230374,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,97317394,97317394,116424077,97317394,97317394,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165291,133283254,159592557,179897305],[5098210,5098210,5098210,5098210,5098210,4074469,4074469,3368922,4074469,4074469,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618809,128920451,128920451,195723311,114197338,214417546,214417546,214417546,214417546,114197338,114150349,114150349,114150349,80647816,137165290,133283254,161592482,179897305],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,1925196,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4951529,2836684,2921935,2377988,2116346]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281,123985281,123985280,123985281,123985281,128920451,128920451,139618809,128920451,128920451,196837270,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81003419,137165290,133283254,161661454,179897305],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,1911742,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4930379,2836684,2921935,2376840,2116346]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229483,112229483,112229483,112229482,112229483,125517126,125517126,150160366,125517126,125517126,170456466,116387349,170456466,214178052,170456466,170456466,116387349,116387349,116387349,116387349,78246998,137165290,135934692,161126822,179897305],[3506301,3506301,3506301,3506301,3506301,3114322,3114322,2568370,3114322,3114322,2230374,3369951,2230374,1745545,2230374,2230374,3369951,3369951,3369951,3369951,5115241,2836684,2863708,2385743,2116346]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618809,128920451,128920451,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,83354902,137165290,133283254,162117545,179897305],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4790523,2836684,2921935,2369244,2116346]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223,127744223,127744223,127744223,127744223,138485699,138485699,163023574,138485699,138485699,199598254,123434653,227146624,227146624,227146624,227146624,123434653,123434653,123434653,123434653,81884790,138286294,137064448,161832404,179897305],[3051965,3051965,3051965,3051965,3051965,2807687,2807687,2354156,2807687,2807687,1878394,3172630,1638747,1638747,1638747,1638747,3172630,3172630,3172630,3172630,4877959,2812066,2838898,2373993,2116346]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809,139618809,139618809,139618809,139618809,128920451,128920451,139618809,128920451,128920451,170456466,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,84669064,137165290,133283254,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2230374,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4712362,2836684,2921935,2365000,2116346]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618809,128920451,128920451,196837270,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,82277301,137165290,133283254,161908535,179897305],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,1911742,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4854614,2836684,2921935,2372725,2116346]⟩,
⟨48940,115630865871,10150482937,0,0,0,0,[146196702,146196702,146196702,146196702,146196702,153909889,153909889,166267618,153909889,153909889,213151797,127283035,170456466,170456466,239085700,239085700,127283035,127283035,127283035,127283035,86211404,141595978,137588545,162671588,179897305],[2638351,2638351,2638351,2638351,2638351,2505929,2505929,2300132,2505929,2505929,1753997,3064878,2230374,2230374,1540428,1540428,3064878,3064878,3064878,3064878,4620630,2739384,2827389,2360018,2116346]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,196837270,114197338,214417546,214417546,170456466,214417546,114197338,114150348,114150348,114150348,84669064,137165290,133283254,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,1911742,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,4712362,2836684,2921935,2365000,2116346]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272,161972272,161972272,161972272,161972272,167096486,167096486,190007438,167096486,167096486,170456466,138982155,250671240,255757412,170456466,255757412,138982155,138982155,138982155,138982155,89910354,143295003,141423870,163389032,179897305],[2371664,2371664,2371664,2371664,2371664,2286329,2286329,1994234,2286329,2286329,2230374,2796785,1445019,1418957,2230374,1418957,2796785,2796785,2796785,2796785,4427019,2702073,2743164,2348070,2116346]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683,134391683,134391683,134391683,134391683,144042225,144042225,155607660,144042225,144042225,204480884,122029746,229218037,229218037,229218037,170456466,122029746,122029746,122029746,122029746,83443442,139823631,135866358,162134718,179897305],[2897593,2897593,2897593,2897593,2897593,2685664,2685664,2477655,2685664,2685664,1825403,3211967,1621689,1621689,1621689,2230374,3211967,3211967,3211967,3211967,4785257,2778306,2865209,2368958,2116346]⟩]
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg mn ≤ 125989432692144202 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 ![5000000000000,1490000000000,0,0] 125989432692144202 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_0_0_0_0 125989432692144202 ≤ 128531942993199205 := by decide +kernel
end p_16_0_0_0_0_v

namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571344395556,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1597679311617,103396527474,7842457153,509372338],
![10712584739,141772816,4769236243,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168645,380822276279,78041404246,432309952],
![4976962609066,0,0,1036421282],
![41626062180798,0,0,125019314],
![0,678485127749,19742345236,0],
![21281806372080,204067972333,27133175945,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2024312519334,131149970987,21358194357,398721105]
  | some i => match i.val with
    | 1 => ![440665989387,119794491253,19166807545,406539177]
    | 3 => ![440665989387,119794491253,19166807545,406539177]
    | 4 => ![440665989387,119794491253,19166807545,406539177]
    | 5 => ![1844718760402,110343053320,19136787077,446825192]
    | 7 => ![1867562907115,110343053320,19136787077,446825192]
    | 9 => ![1690487980403,110343053320,21385885897,480369076]
    | 10 => ![2018624348253,110343053320,19136787077,446825192]
    | 12 => ![1924183084585,111694281131,22344350148,418123660]
    | 13 => ![2103047202281,110343053320,19136787077,446825192]
    | 15 => ![1949398356483,110343053320,19136787077,446825192]
    | 16 => ![2202128909672,116706895906,22788987277,370881480]
    | 17 => ![2103047202281,110343053320,19136787077,446825192]
    | 18 => ![2439752609216,117731644365,26042803746,338383971]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,163422846,101110488,185978320,170456466,185978320,185978320,101110488,101063220,101063220,101063220,70336739,133179726,129410489,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,2347507,3914122,2042898,2230374,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,97317394,97317394,116424077,97317394,97317394,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336739,133179726,129410489,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4074469,4074469,3368922,4074469,4074469,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618808,128920451,128920451,195723311,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,80647816,133179726,129410489,156348149,174072210],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,1925196,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4951529,2924208,3006982,2465324,2186703]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281,123985280,123985281,123985281,123985281,128920450,128920450,139618808,128920450,128920450,196837270,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81003419,133179726,129410489,156417121,174072210],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,1911742,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4930379,2924208,3006982,2464175,2186703]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482,112229483,112229483,112229483,112229483,125517126,125517126,150160366,125517126,125517126,170456466,116387349,170456466,214178052,170456466,170456466,116387349,116387349,116387349,116387349,78246998,133179726,132061927,155882489,174072210],[3506301,3506301,3506301,3506301,3506301,3114322,3114322,2568370,3114322,3114322,2230374,3369951,2230374,1745545,2230374,2230374,3369951,3369951,3369951,3369951,5115241,2924208,2948755,2473078,2186703]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,83354902,133179726,129410489,156873212,174072210],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4790523,2924208,3006982,2456580,2186703]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223,127744223,127744223,127744223,127744223,138485699,138485699,163023574,138485699,138485699,199598254,123434653,227146624,227146624,227146624,227146624,123434653,123434653,123434653,123434653,81884790,134120490,133191683,156588071,174072210],[3051965,3051965,3051965,3051965,3051965,2807687,2807687,2354156,2807687,2807687,1878394,3172630,1638747,1638747,1638747,1638747,3172630,3172630,3172630,3172630,4877959,2903549,2923945,2461328,2186703]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,170456466,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,84669064,133179726,129410489,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2230374,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4712362,2924208,3006982,2452335,2186703]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618808,128920451,128920451,196837270,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,82277301,133179726,129410489,156664202,174072210],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,1911742,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4854614,2924208,3006982,2460060,2186703]⟩,
⟨48940,116653615545,9937739738,0,0,0,0,[146196702,146196702,146196702,146196702,146196702,153909889,153909889,166267618,153909889,153909889,213151797,127283035,170456466,170456466,239085700,239085700,127283035,127283035,127283035,127283035,86211404,137610414,133715780,157427256,174072210],[2638351,2638351,2638351,2638351,2638351,2505929,2505929,2300132,2505929,2505929,1753997,3064878,2230374,2230374,1540428,1540428,3064878,3064878,3064878,3064878,4620630,2826909,2912436,2447353,2186703]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,196837270,114197338,214417546,214417546,170456466,214417546,114197338,114150348,114150348,114150348,84669064,133179726,129410489,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,1911742,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,4712362,2924208,3006982,2452335,2186703]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272,161972272,161972272,161972272,161972272,167096486,167096486,190007438,167096486,167096486,170456466,138982155,202924354,255757412,170456466,255757412,138982155,138982155,138982155,138982155,89910354,138323873,137551105,158144700,174072210],[2371664,2371664,2371664,2371664,2371664,2286329,2286329,1994234,2286329,2286329,2230374,2796785,1838221,1418957,2230374,1418957,2796785,2796785,2796785,2796785,4427019,2811241,2828211,2435405,2186703]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683,134391683,134391683,134391683,134391683,144042225,144042225,155607660,144042225,144042225,204480884,122029746,229218037,229218037,229218037,170456466,122029746,122029746,122029746,122029746,83443442,135838067,131993593,156890385,174072210],[2897593,2897593,2897593,2897593,2897593,2685664,2685664,2477655,2685664,2685664,1825403,3211967,1621689,1621689,1621689,2230374,3211967,3211967,3211967,3211967,4785257,2865830,2950256,2456294,2186703]⟩]
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg mn ≤ 123851082394339573 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 ![5000000000000,1490000000000,0,0] 123851082394339573 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_16_0_0_0 123851082394339573 ≤ 126416745348069424 := by decide +kernel
end p_16_16_0_0_0_v

namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,3],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1637685856481,103396527474,8389410095,0],
![10808370591,141772816,4222283301,509372338],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,416377616743,0,432475681],
![6704204999172,0,81326986995,957736219],
![41635789911779,0,0,131417934],
![0,846997759616,20780037360,0],
![21967980218946,0,28052487097,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891699896923,111526199318,19936599126,429854803]
  | some i => match i.val with
    | 1 => ![440665755582,119794491253,19166807545,406539177]
    | 3 => ![440665755582,119794491253,19166807545,406539177]
    | 4 => ![440665755582,119794491253,19166807545,406539177]
    | 5 => ![1844718894796,110343053320,19136786552,446824981]
    | 7 => ![1867563041509,110343053320,19136786552,446824981]
    | 9 => ![1700297328065,110343053320,21268520046,477266901]
    | 10 => ![2018624482648,110343053320,19136786552,446824981]
    | 12 => ![1930597328047,111426420634,22266793757,421604691]
    | 13 => ![2103047336675,110343053320,19136786552,446824981]
    | 15 => ![1949398490877,110343053320,19136786552,446824981]
    | 16 => ![2173649170606,116096047226,23071017536,380248766]
    | 17 => ![2103047336675,110343053320,19136786552,446824981]
    | 18 => ![2480944900772,116120942374,26388303042,354971427]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165291,133283254,159592557,179897305],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920450,128920450,139618809,128920450,128920450,195723311,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,80647816,137165290,133283254,161592482,179897305],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,1925196,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4951529,2836684,2921935,2377988,2116346]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920450,128920450,139618809,128920450,128920450,196837270,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,81003419,137165290,133283254,161661454,179897305],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,1911742,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4930379,2836684,2921935,2376840,2116346]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,188680844,116683158,170456466,214722404,214722404,214722404,116683158,116683158,116683158,116683158,78399693,137165290,135796335,161156438,179897305],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,2010257,3361668,2230374,1741062,1741062,1741062,3361668,3361668,3361668,3361668,5104678,2836684,2866746,2385250,2116346]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618809,128920451,128920451,170456466,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,83354902,137165291,133283254,162117545,179897305],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,2230374,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4790523,2836684,2921935,2369244,2116346]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048,128170048,128170048,128170048,128170048,136621534,136621534,162457621,136621534,136621534,170456466,123628077,170456466,227502566,170456466,227502566,123628077,123628077,123628077,123628077,81984635,138064072,136973015,161851769,179897305],[3040042,3040042,3040042,3040042,3040042,2848625,2848625,2363581,2848625,2848625,2230374,3167214,2230374,1635816,2230374,1635816,3167214,3167214,3167214,3167214,4872021,2816946,2840906,2373670,2116346]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809,139618809,139618809,139618809,139618809,128920450,128920450,139618809,128920450,128920450,170456466,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,84669064,137165291,133283254,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2230374,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4712362,2836684,2921935,2365000,2116346]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920450,128920450,139618809,128920450,128920450,200827831,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,82277301,137165290,133283254,161908535,179897305],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,1863543,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4854614,2836684,2921935,2372725,2116346]⟩,
⟨48940,116043041653,10064745834,0,0,0,0,[144305974,144305974,144305974,144305974,144305974,150109348,150109348,168325227,150109348,150109348,211763036,128297037,240990380,240990380,170456466,240990380,128297037,128297037,128297037,128297037,85768079,141938081,137920965,162585602,179897305],[2679872,2679872,2679872,2679872,2679872,2569220,2569220,2265866,2569220,2569220,1765433,3036486,1524742,1524742,2230374,1524742,3036486,3036486,3036486,3036486,4646997,2731872,2820089,2361450,2116346]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920450,128920450,139618808,128920450,128920450,200827831,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,84669064,137165290,133283254,162372438,179897305],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,1863543,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4712362,2836684,2921935,2365000,2116346]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982,164706982,164706982,164706982,164706982,160365071,160365071,192528096,160365071,160365071,170456466,140224350,250671240,202924354,250671240,202924354,140224350,140224350,140224350,140224350,90551571,141958734,141831099,163513402,179897305],[2326122,2326122,2326122,2326122,2326122,2398429,2398429,1963789,2398429,2398429,2230374,2769506,1445019,1838221,1445019,1838221,2769506,2769506,2769506,2769506,4394632,2731418,2734221,2345999,2116346]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587703,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,198014267,116930007,170456466,170456466,219638797,219638797,116930007,116930007,116930007,116930007,81379144,138103088,134194510,161734329,179897305],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,1897526,3354757,2230374,2230374,1700575,1700575,3354757,3354757,3354757,3354757,4908033,2816089,2901923,2375626,2116346]⟩]
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg mn ≤ 122673556116247517 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 ![5000000000000,1490000000000,0,0] 122673556116247517 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_0_0_0_0 122673556116247517 ≤ 125132990218271057 := by decide +kernel
end p_17_0_0_0_0_v

namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164111,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1637685856481,103396527474,8389410095,0],
![10808136785,141772816,4222283301,509372338],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,380822276279,0,432475681],
![4976962609066,0,78041404246,1161274866],
![41626062180798,0,0,0],
![0,882553100080,19742345236,0],
![21281710820033,0,27133175945,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891700093738,111526199318,19936599126,429855013]
  | some i => match i.val with
    | 1 => ![440665989388,119794491253,19166807545,406539177]
    | 3 => ![440665989388,119794491253,19166807545,406539177]
    | 4 => ![440665989388,119794491253,19166807545,406539177]
    | 5 => ![1844718760402,110343053320,19136787077,446825191]
    | 7 => ![1867562907115,110343053320,19136787077,446825191]
    | 9 => ![1700297561871,110343053320,21268506358,477266902]
    | 10 => ![2018624348253,110343053320,19136787077,446825191]
    | 12 => ![1930597277956,111426420634,22266780070,421600956]
    | 13 => ![2103047202281,110343053320,19136787077,446825191]
    | 15 => ![1949398356483,110343053320,19136787077,446825191]
    | 16 => ![2173649298177,117198261344,23071007015,380248766]
    | 17 => ![2103047202281,110343053320,19136787077,446825191]
    | 18 => ![2480945134578,116120942374,26388289354,354971427]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,119739821943,19157109683,135946601,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336739,133179726,129410489,154348225,174072210],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618808,128920451,128920451,195723311,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,80647816,133179726,129410489,156348149,174072210],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,1925196,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4951529,2924208,3006982,2465324,2186703]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920451,128920451,139618809,128920451,128920451,196837270,114197338,170456466,214417546,214417546,170456466,114197338,114150349,114150349,114150349,81003419,133179727,129410489,156417121,174072210],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,1911742,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4930379,2924208,3006982,2464175,2186703]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,188680844,116683158,170456466,214722404,214722404,214722404,116683158,116683158,116683158,116683158,78399693,133179726,131923570,155912106,174072210],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,2010257,3361668,2230374,1741062,1741062,1741062,3361668,3361668,3361668,3361668,5104678,2924208,2951794,2472585,2186703]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,170456466,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,83354902,133179726,129410489,156873212,174072210],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,2230374,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4790523,2924208,3006982,2456580,2186703]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048,128170048,128170048,128170048,128170048,136621534,136621534,162457621,136621534,136621534,170456466,123628077,170456466,227502566,170456466,227502566,123628077,123628077,123628077,123628077,81984635,133933998,133100250,156607437,174072210],[3040042,3040042,3040042,3040042,3040042,2848625,2848625,2363581,2848625,2848625,2230374,3167214,2230374,1635816,2230374,1635816,3167214,3167214,3167214,3167214,4872021,2907644,2925953,2461006,2186703]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809,139618809,139618809,139618809,139618809,128920451,128920451,139618809,128920451,128920451,170456466,114197338,214417546,214417546,214417546,170456466,114197338,114150349,114150349,114150349,84669064,133179727,129410489,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2230374,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4712362,2924208,3006982,2452335,2186703]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618808,128920451,128920451,200827831,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,82277301,133179726,129410489,156664202,174072210],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,1863543,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4854614,2924208,3006982,2460060,2186703]⟩,
⟨48940,117144759943,9835576292,0,0,0,0,[144305974,144305974,144305974,144305974,144305974,150109348,150109348,168325227,150109348,150109348,211763036,128297037,240990380,240990380,170456466,240990380,128297037,128297037,128297037,128297037,85768079,137952517,134048200,157341269,174072210],[2679872,2679872,2679872,2679872,2679872,2569220,2569220,2265866,2569220,2569220,1765433,3036486,1524742,1524742,2230374,1524742,3036486,3036486,3036486,3036486,4646997,2819396,2905136,2448785,2186703]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,200827831,114197338,170456466,214417546,214417546,214417546,114197338,114150349,114150349,114150349,84669064,133179726,129410489,157128105,174072210],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,1863543,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4712362,2924208,3006982,2452335,2186703]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982,164706982,164706982,164706982,164706982,160365071,160365071,192528096,160365071,160365071,170456466,140224350,250671240,202924354,250671240,202924354,140224350,140224350,140224350,140224350,90551571,137202457,137958334,158269069,174072210],[2326122,2326122,2326122,2326122,2326122,2398429,2398429,1963789,2398429,2398429,2230374,2769506,1445019,1838221,1445019,1838221,2769506,2769506,2769506,2769506,4394632,2835867,2819268,2433334,2186703]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587703,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,198014267,116930007,170456466,170456466,219638797,219638797,116930007,116930007,116930007,116930007,81379144,134003466,130321745,156489997,174072210],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,1897526,3354757,2230374,2230374,1700575,1700575,3354757,3354757,3354757,3354757,4908033,2906118,2986970,2462961,2186703]⟩]
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg mn ≤ 120535205730021171 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 ![5000000000000,1490000000000,0,0] 120535205730021171 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_0_0_0 120535205730021171 ≤ 123017792810268938 := by decide +kernel
end p_17_16_0_0_0_v

namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1637685856481,103396527474,8676762906,509372338],
![10808125738,141772816,3934930489,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,380822276279,78041404246,1472432855],
![4976962609066,0,0,0],
![39537648033386,0,0,121317691],
![0,882553100080,36851346416,0],
![20471975687445,2486957905,3754140240,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891699778514,111526199318,19936599126,429855014]
  | some i => match i.val with
    | 1 => ![440666000434,119794491253,19166807545,406539177]
    | 3 => ![440666000434,119794491253,19166807545,406539177]
    | 4 => ![440666000434,119794491253,19166807545,406539177]
    | 5 => ![1844718776387,110343053320,19136787103,446825192]
    | 7 => ![1867562923098,110343053320,19136787103,446825192]
    | 9 => ![1700297572918,110343053320,20306506030,477266176]
    | 10 => ![2018624364237,110343053320,19136787103,446825192]
    | 12 => ![1930597293941,111426420634,22266763928,421600956]
    | 13 => ![2435056412879,110343053320,19136787103,446825192]
    | 15 => ![1949398372467,110343053320,19136787103,446825192]
    | 16 => ![2213403736498,116512365860,22677336963,374811316]
    | 17 => ![2103047218265,110343053320,19136787103,446825192]
    | 18 => ![2480945145625,116120942374,26388273212,354975061]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063221,101063221,101063221,70336739,133179726,129410489,148042798,167105505],[5098210,5098210,5098210,5098210,5098210,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920451,128920451,139618808,128920451,128920451,195723311,114197338,214417546,170456466,170456466,170456466,114197338,114150349,114150349,114150349,80647816,133179726,129410489,150042722,167105505],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,1925196,3437878,1743573,2230374,2230374,2230374,3437878,3439512,3439512,3439512,4951529,2924208,3006982,2570330,2286179]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920451,128920451,139618808,128920451,128920451,196837270,114197338,214417546,214417546,214417546,214417546,114197338,114150349,114150349,114150349,81003419,133179726,129410489,150111694,167105505],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,1911742,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4930379,2924208,3006982,2569181,2286179]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,170456466,116683158,214722404,214722404,214722404,170456466,116683158,116683158,116683158,116683158,78399693,133179726,130789665,149606679,167105505],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,2230374,3361668,1741062,1741062,1741062,2230374,3361668,3361668,3361668,3361668,5104678,2924208,2976695,2577591,2286179]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,202924354,114197338,214417546,214417546,170456466,214417546,114197338,114150348,114150348,114150348,83354902,133179726,129410489,150567785,167105505],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,1838221,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,4790523,2924208,3006982,2561586,2286179]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048,128170048,128170048,128170048,128170048,136621534,136621534,162457621,136621534,136621534,199911027,123628077,227502566,227502566,227502566,227502566,123628077,123628077,123628077,123628077,81984635,133933998,133100250,150302010,167105505],[3040042,3040042,3040042,3040042,3040042,2848625,2848625,2363581,2848625,2848625,1874616,3167214,1635816,1635816,1635816,1635816,3167214,3167214,3167214,3167214,4872021,2907644,2925953,2566012,2286179]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,170456466,114197338,170456466,214417546,214417546,170456466,114197338,114150349,114150349,114150349,89837253,133179726,129410489,151825094,167105505],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2230374,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4430712,2924208,3006982,2540647,2286179]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618808,128920451,128920451,200827831,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,82277301,133179726,129410489,150358775,167105505],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,1863543,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,4854614,2924208,3006982,2565066,2286179]⟩,
⟨48940,116459173008,9978185928,0,0,0,0,[146945236,146945236,146945236,146945236,146945236,152315473,152315473,165453016,152315473,152315473,213701602,126881595,238331644,170456466,238331644,170456466,126881595,126881595,126881595,126881595,86386915,137474977,133584176,151155871,167105505],[2621913,2621913,2621913,2621913,2621913,2532481,2532481,2313698,2532481,2532481,1749469,3076118,1546637,2230374,1546637,2230374,3076118,3076118,3076118,3076118,4610191,2829883,2915326,2551792,2286179]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,202924354,114197338,214417546,214417546,170456466,170456466,114197338,114150349,114150349,114150349,84669064,133179726,129410489,150822678,167105505],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,1838221,3437878,1743573,1743573,2230374,2230374,3437878,3439512,3439512,3439512,4712362,2924208,3006982,2557341,2286179]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982,164706982,164706982,164706982,164706982,160365071,160365071,192528096,160365071,160365071,226747795,140224350,258043321,250671240,170456466,258043321,140224350,140224350,140224350,140224350,90551571,137202457,137958334,151963642,167105505],[2326122,2326122,2326122,2326122,2326122,2398429,2398429,1963789,2398429,2398429,1642032,2769506,1407244,1445019,2230374,1407244,2769506,2769506,2769506,2769506,4394632,2835867,2819268,2538340,2286179]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587703,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,170456466,116930007,219638797,219638797,219638797,219638797,116930007,116930007,116930007,116930007,81379144,134003466,130321745,150184569,167105505],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,2230374,3354757,1700575,1700575,1700575,1700575,3354757,3354757,3354757,3354757,4908033,2906118,2986970,2567967,2286179]⟩]
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg mn ≤ 118521349332286733 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 ![5000000000000,1490000000000,0,0] 118521349332286733 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_16_0_0 118521349332286733 ≤ 121024913197148488 := by decide +kernel
end p_17_16_16_0_0_v

namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985988110287,11299214864,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1477474050727,103577767843,7712719071,0],
![10360328438,141772816,5715206664,469969160],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,380822276279,0,1499036919],
![4976962609066,0,78041404246,0],
![0,0,0,94713628],
![39537648033386,882553100080,14575857122,0],
![20472423484747,2486958896,26029629535,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563726935591,133158259901,20980702983,428493454]
  | some i => match i.val with
    | 1 => ![440665677614,123411226343,18350575204,406539117]
    | 3 => ![415912314699,123411226343,18350575204,431079839]
    | 4 => ![415912314699,123411226343,18350575204,431079839]
    | 5 => ![1398256388071,112418996390,18320554762,486228370]
    | 7 => ![1431587936359,112418996390,18320554762,486228370]
    | 9 => ![1321868664230,112422914938,18337173537,511463333]
    | 10 => ![1530204751812,112600236761,19089215242,469355756]
    | 12 => ![1323662943297,112574062635,22094465132,510779808]
    | 13 => ![1821273533925,112418996390,18320554762,486228370]
    | 15 => ![1461830960782,112418996390,18320554762,486228370]
    | 16 => ![1548031475020,115723913120,20217083288,444590647]
    | 17 => ![1578272119437,112418996390,18320554762,486228370]
    | 18 => ![1650967380526,115079186699,24756186181,407052973]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,105361683,105361683,133663588,105361683,105361683,164629918,101809692,187351990,187351990,187351990,187351990,101809692,101809692,101809692,101809692,70722064,133179726,129410489,148117535,167105505],[5498297,5498297,5498297,5498297,5498297,3745099,3745099,2913582,3745099,3745099,2327405,3884564,2026307,2026307,2026307,2026307,3884564,3884564,3884564,3884564,5677916,2924208,3006982,2602390,2286179]⟩,
⟨66736,123354930052,18341244523,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,103988013,103988013,133663588,103988013,103988013,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3792862,3792862,2913582,3792862,3792862,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,123354930052,18341244523,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,103988013,103988013,133663588,103988013,103988013,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3792862,3792862,2913582,3792862,3792862,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,112367644932,12443495005,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729133,123729133,133663588,123729133,123729133,188310127,114197338,214300521,214300521,170456466,214300521,114197338,114150348,114150348,114150348,78281351,133179726,129410489,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2014734,3437878,1744537,1744537,2230374,1744537,3437878,3439512,3439512,3439512,5112865,2924208,3006982,2577973,2286179]⟩,
⟨49888,112367644932,10353223473,0,0,0,0,[114475483,114475483,114475483,114475483,114475483,123729132,123729132,133663588,123729132,123729132,189935483,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,78800204,133179726,129410489,149684361,167105505],[3428207,3428207,3428207,3428207,3428207,3164385,3164385,2913582,3164385,3164385,1995103,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5076973,2924208,3006982,2576297,2286179]⟩,
⟨53272,112371561716,13482918576,0,0,0,0,[105701877,105701877,105701877,105701877,105701877,123841372,123841373,133784840,123841373,123841373,170456466,114197338,210061484,170456466,210061484,210061484,114197338,114150348,114150348,114150348,77092266,133182455,129430078,149353092,167105505],[3733270,3733270,3733270,3733270,3733270,3161242,3161242,2910920,3161242,3161242,2230374,3437878,1779446,2230374,1779446,1779446,3437878,3439512,3439512,3439512,5195120,2924148,3006552,2581814,2286179]⟩,
⟨58946,112548803771,15982205689,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920451,170456466,116914072,170456466,170456466,170456466,219608864,116914072,116914072,116914072,116914072,80335310,133305911,130316521,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2230374,3355203,2230374,2230374,2230374,1700822,3355203,3355203,3355203,3355203,4970782,2921437,2987085,2571339,2286179]⟩,
⟨51784,112522641420,10779217396,0,0,0,0,[105845341,105845341,105845341,105845341,105845341,128170738,128170738,161200531,128170738,128170738,184672687,114204451,210161045,210161045,210161045,210161045,114204451,114204451,114204451,114204451,77120194,133287688,133859264,149358509,167105505],[3728281,3728281,3728281,3728281,3728281,3040022,3040022,2384516,3040022,3040022,2058668,3437631,1778626,1778626,1778626,1778626,3437631,3437631,3437631,3437631,5193188,2921837,2909285,2581724,2286179]⟩,
⟨46746,112367644932,8306100068,0,0,0,0,[133663588,133663588,133663588,133663588,133663588,123729133,123729133,133663588,123729133,123729133,189935483,114197338,170456466,170456466,214417546,214417546,114197338,114150348,114150348,114150348,84866207,133179726,129410489,150860916,167105505],[2913582,2913582,2913582,2913582,2913582,3164385,3164385,2913582,3164385,3164385,1995103,3437878,2230374,2230374,1743573,1743573,3437878,3439512,3439512,3439512,4700636,2924208,3006982,2556704,2286179]⟩,
⟨49416,112367644932,10189367219,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729133,133663588,123729133,123729133,170456466,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,79270978,133179726,129410489,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,2230374,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5044407,2924208,3006982,2574777,2286179]⟩,
⟨48940,115671074951,10142119006,0,0,0,0,[123786763,123786763,123786763,123786763,123786763,136539977,136539977,147503040,136539977,136539977,170456466,120970510,222612065,170456466,222612065,222612065,120970510,120970510,120970510,120970510,80612809,135480703,131646344,150035932,167105505],[3162771,3162771,3162771,3162771,3162771,2850416,2850416,2612624,2850416,2850416,2230374,3241625,1676090,2230374,1676090,1676090,3241625,3241625,3241625,3241625,4953611,2873678,2957882,2570443,2286179]⟩,
⟨54848,112367644932,12982988336,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,189935483,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81083546,133179726,129410489,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1995103,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2924208,3006982,2568922,2286179]⟩,
⟨50132,115026638559,9750340500,0,0,0,0,[132017925,132017925,132017925,132017925,132017925,146334035,146334035,180620411,146334035,146334035,200633137,124074641,170456466,228324342,228324342,170456466,124074641,124074641,124074641,124074641,82215150,135031827,136996674,150346720,167105505],[2949722,2949722,2949722,2949722,2949722,2635335,2635335,2107612,2635335,2635335,1865895,3154711,2230374,1629049,1629049,2230374,3154711,3154711,3154711,3154711,4858310,2883535,2840387,2565267,2286179]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835,125041835,125041835,125041835,125041835,141492755,141492755,152853488,141492755,141492755,196379009,121443822,223483063,223483063,223483063,223483063,121443822,121443822,121443822,121443822,80857131,136370280,132510744,150083320,167105505],[3127630,3127630,3127630,3127630,3127630,2741651,2741651,2523521,2741651,2741651,1917277,3228372,1668917,1668917,1668917,1668917,3228372,3228372,3228372,3228372,4939080,2854142,2938899,2569653,2286179]⟩]
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg mn ≤ 118850826545716318 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 ![5000000000000,1490000000000,0,0] 118850826545716318 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_18_16_16_0_0 118850826545716318 ≤ 121438074330753466 := by decide +kernel
end p_18_16_16_0_0_v

namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969410185501,23160536920,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1494051975513,15373264465,13427925735,0],
![10360541237,88346276193,0,487859757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,416377616743,81326986995,1521629830],
![6704204999172,0,0,0],
![0,0,0,0],
![41635789911779,846997759616,20811559448,0],
![21968428048303,0,28020965010,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627694837,111526199318,19936599126,462261488]
  | some i => match i.val with
    | 1 => ![440665755582,123411226343,18350575204,406539197]
    | 3 => ![440665755582,123411226343,18350575204,406539197]
    | 4 => ![440665755582,123411226343,18350575204,406539197]
    | 5 => ![1398256506481,100557674335,18320554212,482365829]
    | 7 => ![1430292365187,100565566562,18354025869,470162819]
    | 9 => ![1321868451431,100561592881,18337172987,511463333]
    | 10 => ![1530204539013,100738914704,19089215592,451464951]
    | 12 => ![1388443840107,100746359567,21311050146,486103638]
    | 13 => ![1821273652335,100557674335,18320554212,468337566]
    | 15 => ![1461831079192,100557674335,18320554212,468337566]
    | 16 => ![1548031630347,103331210270,20217094256,433304335]
    | 17 => ![1578271906639,100557674335,18320554212,468337566]
    | 18 => ![1750377055021,103305687668,23547827012,388047286]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,103068045,103068045,133663588,103068045,103068045,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729133,133663588,123729132,123729132,188310127,114197338,214300521,214300521,170456466,170456466,114197338,114150348,114150348,114150348,78281351,137165290,133283254,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2014734,3437878,1744537,1744537,2230374,2230374,3437878,3439512,3439512,3439512,5112865,2836684,2921935,2385632,2116346]⟩,
⟨49888,100519547345,12920091753,0,0,0,0,[114371885,114371885,114371885,114371885,114371885,123955192,123955192,133907798,123955192,123955192,189872307,114270697,214643605,214643605,214643605,214643605,114270697,114270697,114270697,114270697,78780036,137171838,133322708,161230209,179897305],[3431809,3431809,3431809,3431809,3431809,3158055,3158055,2908219,3158055,3158055,1995866,3435327,1741711,1741711,1741711,1741711,3435327,3435327,3435327,3435327,5078368,2836540,2921068,2384021,2116346]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[105701877,105701877,105701877,105701877,105701877,123841372,123841372,133784840,123841372,123841372,170456466,114197338,210061484,170456466,210061484,170456466,114197338,114150348,114150348,114150348,77092266,137168541,133302843,160902851,179897305],[3733270,3733270,3733270,3733270,3733270,3161242,3161242,2910920,3161242,3161242,2230374,3437878,1779446,2230374,1779446,2230374,3437878,3439512,3439512,3439512,5195120,2836612,2921504,2389473,2116346]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,194744355,116914072,219608864,219608864,219608864,170456466,116914072,116914072,116914072,116914072,80335310,137315651,134189286,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,1937020,3355203,1700822,1700822,1700822,2230374,3355203,3355203,3355203,3355203,4970782,2833382,2902038,2378998,2116346]⟩,
⟨51784,100700259020,13417042757,0,0,0,0,[111025498,111025498,111025498,111025498,111025498,129133696,129133696,155484528,129133696,129133696,187831628,116157989,213755980,213755980,213755980,213755980,116157989,116157989,116157989,116157989,78128603,137321827,136808571,161103858,179897305],[3548165,3548165,3548165,3548165,3548165,3013060,3013060,2479706,3013060,3013060,2020514,3376373,1749021,1749021,1749021,1749021,3376373,3376373,3376373,3376373,5123431,2833246,2844517,2386126,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,123729132,123729132,133663588,123729132,123729132,208937835,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,84866207,137165291,133283254,162410676,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1788699,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4700636,2836684,2921935,2364363,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729133,123729133,191410230,114197338,170456466,170456466,214417546,214417546,114197338,114150348,114150348,114150348,79270978,137165290,133283254,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,1977291,3437878,2230374,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5044407,2836684,2921935,2382436,2116346]⟩,
⟨48940,103283946933,12718778101,0,0,0,0,[123786763,123786763,123786763,123786763,123786763,136539977,136539977,147503040,136539977,136539977,195613646,120970510,222612065,222612065,222612065,170456466,120970510,120970510,120970510,120970510,80612809,139466267,135519109,161585692,179897305],[3162771,3162771,3162771,3162771,3162771,2850416,2850416,2612624,2850416,2850416,1926521,3241625,1676090,1676090,1676090,2230374,3241625,3241625,3241625,3241625,4953611,2786153,2872834,2378101,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,197088276,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81083546,137165290,133283254,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2836684,2921935,2376581,2116346]⟩,
⟨50132,103258435813,12317084493,0,0,0,0,[139967115,139967115,139967115,139967115,139967115,146945236,146945236,171804025,146945236,146945236,205480677,127072435,233840935,233840935,170456466,233840935,127072435,127072435,127072435,127072435,83762600,139445093,139445093,162196621,179897305],[2775155,2775155,2775155,2775155,2775155,2621913,2621913,2214098,2621913,2621913,1817169,3070774,1583619,1583619,2230374,1583619,3070774,3070774,3070774,3070774,4766274,2786618,2786618,2367928,2116346]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,170456466,118123670,217373261,170456466,170456466,217373261,118123670,118123670,118123670,118123670,79143281,139093216,135156615,161300664,179897305],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,2230374,3321335,1719232,2230374,2230374,1719232,3321335,3321335,3321335,3321335,5053241,2794346,2880795,2382848,2116346]⟩]
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg mn ≤ 119692953889371550 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 ![5000000000000,1490000000000,0,0] 119692953889371550 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_0_0_0_0 119692953889371550 ≤ 122153093369386377 := by decide +kernel
end p_19_0_0_0_0_v

namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969410185501,23160536920,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1494051975513,15373264465,13427925735,0],
![10360344422,88346276193,0,487859757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,380822276279,78041404246,1593750546],
![4976962609066,0,0,0],
![0,0,0,0],
![41626062180798,882553100080,19773867324,0],
![21282158612399,0,27101653858,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627796677,111526199318,19936599126,462261488]
  | some i => match i.val with
    | 1 => ![440665989388,123411226343,18350575204,406539197]
    | 3 => ![440665989388,123411226343,18350575204,406539197]
    | 4 => ![440665989388,123411226343,18350575204,406539197]
    | 5 => ![1398256372086,100557674335,18320554737,482365829]
    | 7 => ![1430292562001,100565566562,18354026394,470162819]
    | 9 => ![1321868648246,100561592881,18337173512,511463333]
    | 10 => ![1530204735827,100738914704,19089215217,451465159]
    | 12 => ![1388444073913,100746359567,21311036458,486103638]
    | 13 => ![1821273517941,100557674335,18320554737,468337774]
    | 15 => ![1461830944798,100557674335,18320554737,468337774]
    | 16 => ![1548031463973,103862591063,20217083288,433304335]
    | 17 => ![1578272103454,100557674335,18320554737,468337774]
    | 18 => ![1750376908007,103305687668,23363114701,388047286]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,103068045,103068045,133663588,103068045,103068045,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063221,101063221,101063221,70336739,133179726,129410489,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729132,133663588,123729132,123729132,188310127,114197338,214300521,214300521,170456466,170456466,114197338,114150348,114150348,114150348,78281351,133179727,129410489,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2014734,3437878,1744537,1744537,2230374,2230374,3437878,3439512,3439512,3439512,5112865,2924208,3006982,2472967,2186703]⟩,
⟨49888,100519547345,12920091753,0,0,0,0,[114371885,114371885,114371885,114371885,114371885,123955192,123955192,133907798,123955192,123955192,189872307,114270697,214643605,214643605,214643605,214643605,114270697,114270697,114270697,114270697,78780036,133185221,129449943,155985877,174072210],[3431809,3431809,3431809,3431809,3431809,3158055,3158055,2908219,3158055,3158055,1995866,3435327,1741711,1741711,1741711,1741711,3435327,3435327,3435327,3435327,5078368,2924087,3006115,2471357,2186703]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[105701877,105701877,105701877,105701877,105701877,123841372,123841373,133784840,123841373,123841373,170456466,114197338,210061484,170456466,210061484,170456466,114197338,114150348,114150348,114150348,77092266,133182455,129430078,155658519,174072210],[3733270,3733270,3733270,3733270,3733270,3161242,3161242,2910920,3161242,3161242,2230374,3437878,1779446,2230374,1779446,2230374,3437878,3439512,3439512,3439512,5195120,2924148,3006552,2476808,2186703]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,194744355,116914072,219608864,219608864,219608864,170456466,116914072,116914072,116914072,116914072,80335310,133305911,130316521,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,1937020,3355203,1700822,1700822,1700822,2230374,3355203,3355203,3355203,3355203,4970782,2921437,2987085,2466333,2186703]⟩,
⟨51784,100700259020,13417042757,0,0,0,0,[111025498,111025498,111025498,111025498,111025498,129133696,129133696,155484528,129133696,129133696,187831628,116157989,213755980,213755980,213755980,213755980,116157989,116157989,116157989,116157989,78128603,133311095,132935806,155859525,174072210],[3548165,3548165,3548165,3548165,3548165,3013060,3013060,2479706,3013060,3013060,2020514,3376373,1749021,1749021,1749021,1749021,3376373,3376373,3376373,3376373,5123431,2921323,2929565,2473461,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921,126204921,126204921,126204921,126204921,123729132,123729132,133663588,123729132,123729132,208937835,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,84866207,133179727,129410489,157166343,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1788699,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4700636,2924208,3006982,2451698,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,191410230,114197338,170456466,170456466,214417546,214417546,114197338,114150348,114150348,114150348,79270978,133179726,129410489,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,1977291,3437878,2230374,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5044407,2924208,3006982,2469771,2186703]⟩,
⟨48940,103815088686,12608294765,0,0,0,0,[123786763,123786763,123786763,123786763,123786763,136539977,136539977,147503040,136539977,136539977,195613646,120970510,202924354,222612065,202924354,170456466,120970510,120970510,120970510,120970510,80612809,135480703,131646344,156341359,174072210],[3162771,3162771,3162771,3162771,3162771,2850416,2850416,2612624,2850416,2850416,1926521,3241625,1838221,1676090,1838221,2230374,3241625,3241625,3241625,3241625,4953611,2873678,2957882,2465437,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729133,197088276,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81083546,133179726,129410489,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2924208,3006982,2463916,2186703]⟩,
⟨50132,103258435813,12317084493,0,0,0,0,[139967115,139967115,139967115,139967115,139967115,146945236,146945236,170456466,146945236,146945236,205480677,127072435,233840935,233840935,170456466,233840935,127072435,127072435,127072435,127072435,83762600,135092971,135354621,156952289,174072210],[2775155,2775155,2775155,2775155,2775155,2621913,2621913,2230374,2621913,2621913,1817169,3070774,1583619,1583619,2230374,1583619,3070774,3070774,3070774,3070774,4766274,2882193,2876447,2455263,2186703]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,170456466,118123670,217373261,170456466,170456466,217373261,118123670,118123670,118123670,118123670,79143281,135107652,131283850,156056331,174072210],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,2230374,3321335,1719232,2230374,2230374,1719232,3321335,3321335,3321335,3321335,5053241,2881870,2965842,2470183,2186703]⟩]
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg mn ≤ 117554603514323532 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 ![5000000000000,1490000000000,0,0] 117554603514323532 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_0_0_0 117554603514323532 ≤ 120037895953358756 := by decide +kernel
end p_19_16_0_0_0_v

namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969410185501,23160536920,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1494051975513,103577767843,13427925735,0],
![10360328438,141772815,0,487859757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,380822276279,0,1593750546],
![4976962609066,0,78041404246,0],
![39537648033386,0,0,0],
![0,694882586007,36851346416,0],
![20472423484748,190157472969,3754140240,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453627807725,111526199318,19936599126,462261488]
  | some i => match i.val with
    | 1 => ![440666000435,123411226343,18350575204,406539197]
    | 3 => ![440666000435,123411226343,18350575204,406539197]
    | 4 => ![440666000435,123411226343,18350575204,406539197]
    | 5 => ![1398256388071,100557674335,18320554763,482365829]
    | 7 => ![1430292577985,100565566562,18354026420,470162819]
    | 9 => ![1321868664230,100561592881,18337173538,511463333]
    | 10 => ![1530204751812,100738914704,19089215243,451465159]
    | 12 => ![1388444084961,100746359567,21311020317,486103638]
    | 13 => ![1578272119437,100557674335,18320554763,468337774]
    | 15 => ![1461830960782,100557674335,18320554763,468337774]
    | 16 => ![1548031475020,103862591063,20217083288,433304335]
    | 17 => ![1578272119437,100557674335,18320554763,468337774]
    | 18 => ![1750376923990,103305687668,23662473778,388047286]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,123354930052,18341244523,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,103068045,103068045,133663588,103068045,103068045,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,3831369,3831369,2913582,3831369,3831369,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,123729132,123729132,133663588,123729132,123729132,170456466,114197338,214300521,214300521,170456466,170456466,114197338,114150348,114150348,114150348,78281351,133179726,129410489,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3164385,3164385,2913582,3164385,3164385,2230374,3437878,1744537,1744537,2230374,2230374,3437878,3439512,3439512,3439512,5112865,2924208,3006982,2577973,2286179]⟩,
⟨49888,100519547345,12920091753,0,0,0,0,[114371885,114371885,114371885,114371885,114371885,123955192,123955192,133907798,123955192,123955192,189872307,114270697,170456466,214643605,214643605,170456466,114270697,114270697,114270697,114270697,78780036,133185221,129449943,149680450,167105505],[3431809,3431809,3431809,3431809,3431809,3158055,3158055,2908219,3158055,3158055,1995866,3435327,2230374,1741711,1741711,2230374,3435327,3435327,3435327,3435327,5078368,2924087,3006115,2576363,2286179]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[105701877,105701877,105701877,105701877,105701877,123841372,123841373,133784840,123841373,123841373,184585201,114197338,170456466,210061484,170456466,210061484,114197338,114150348,114150348,114150348,77092266,133182455,129430078,149353092,167105505],[3733270,3733270,3733270,3733270,3733270,3161242,3161242,2910920,3161242,3161242,2059725,3437878,2230374,1779446,2230374,1779446,3437878,3439512,3439512,3439512,5195120,2924148,3006552,2581814,2286179]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920450,128920450,194744355,116914072,219608864,170456466,170456466,219608864,116914072,116914072,116914072,116914072,80335310,133305911,130316521,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,1937020,3355203,1700822,2230374,2230374,1700822,3355203,3355203,3355203,3355203,4970782,2921437,2987085,2571339,2286179]⟩,
⟨51784,100700259020,13417042757,0,0,0,0,[111025498,111025498,111025498,111025498,111025498,129133696,129133696,155484528,129133696,129133696,187831628,116157989,213755980,170456466,213755980,213755980,116157989,116157989,116157989,116157989,78128603,133311095,132935806,149554098,167105505],[3548165,3548165,3548165,3548165,3548165,3013060,3013060,2479706,3013060,3013060,2020514,3376373,1749021,2230374,1749021,1749021,3376373,3376373,3376373,3376373,5123431,2921323,2929565,2578467,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,197088276,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81083546,133179726,129410489,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2924208,3006982,2568922,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729133,123729132,191410230,114197338,214417546,214417546,170456466,170456466,114197338,114150348,114150348,114150348,79270978,133179726,129410489,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,1977291,3437878,1743573,1743573,2230374,2230374,3437878,3439512,3439512,3439512,5044407,2924208,3006982,2574777,2286179]⟩,
⟨48940,103815088686,12608294765,0,0,0,0,[123786763,123786763,123786763,123786763,123786763,136539977,136539977,147503040,136539977,136539977,195613646,120970510,222612065,222612065,170456466,170456466,120970510,120970510,120970510,120970510,80612809,135480703,131646344,150035932,167105505],[3162771,3162771,3162771,3162771,3162771,2850416,2850416,2612624,2850416,2850416,1926521,3241625,1676090,1676090,2230374,2230374,3241625,3241625,3241625,3241625,4953611,2873678,2957882,2570443,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,197088276,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81083546,133179726,129410489,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2924208,3006982,2568922,2286179]⟩,
⟨50132,103258435813,12317084493,0,0,0,0,[139967115,139967115,139967115,139967115,139967115,146945236,146945236,172640700,146945236,146945236,205480677,127072435,233840935,233840935,233840935,233840935,127072435,127072435,127072435,127072435,83762600,135092971,135707499,150646862,167105505],[2775155,2775155,2775155,2775155,2775155,2621913,2621913,2203993,2621913,2621913,1817169,3070774,1583619,1583619,1583619,1583619,3070774,3070774,3070774,3070774,4766274,2882193,2868697,2560269,2286179]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855,116237855,116237855,116237855,116237855,134462985,134462985,145259284,134462985,134462985,191010205,118123670,170456466,217373261,170456466,170456466,118123670,118123670,118123670,118123670,79143281,135107652,131283850,149750904,167105505],[3374136,3374136,3374136,3374136,3374136,2896027,2896027,2658937,2896027,2896027,1982122,3321335,2230374,1719232,2230374,2230374,3321335,3321335,3321335,3321335,5053241,2881870,2965842,2575189,2286179]⟩]
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg mn ≤ 115540748187791878 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 ![5000000000000,1490000000000,0,0] 115540748187791878 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_16_0_0 115540748187791878 ≤ 118045017415883134 := by decide +kernel
end p_19_16_16_0_0_v

namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23245815887,481513643,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1650178055806,11939097380,13427925735,0],
![9794551271,91695164311,0,487859757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168645,380822276279,0,454803644],
![4976962609066,0,78041404246,1029036821],
![0,0,0,109910082],
![41626062180798,882553100080,19169042522,0],
![21282724405549,0,27706478659,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345803669,100557674335,18200718495,460398618]
  | some i => match i.val with
    | 1 => ![440665989387,125544818945,17869061563,406539197]
    | 3 => ![440665989387,125544818945,17869061563,406539197]
    | 4 => ![440665989387,125544818945,17869061563,406539197]
    | 5 => ![1398256372085,100557674335,17839041095,482365829]
    | 7 => ![1468607812016,100573681585,18453930401,457667227]
    | 9 => ![1418351152941,100557674335,17855659871,474711484]
    | 10 => ![1530204735826,100653635738,18634331389,451465159]
    | 12 => ![1391391403274,100557674335,20905062718,484980829]
    | 13 => ![1578272103453,100557674335,17839041095,468337774]
    | 15 => ![1461830944797,100557674335,17839041095,468337774]
    | 16 => ![1605479928657,103265587562,19393248252,434221803]
    | 17 => ![1578272103453,100557674335,17839041095,468337774]
    | 18 => ![1750384194604,103305403314,22881601059,403255822]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,170456466,114197338,214300521,214300521,214300521,214300521,114197338,114150348,114150348,114150348,78281351,133179726,129410489,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,2230374,3437878,1744537,1744537,1744537,1744537,3437878,3439512,3439512,3439512,5112865,2924208,3006982,2472967,2186703]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739,117435739,117435739,117435739,117435739,126630302,126630302,138149816,126630302,126630302,191740693,116361187,218204570,170456466,218204570,218204570,116361187,116361187,116361187,116361187,79376470,133190871,130135269,156101560,174072210],[3340596,3340596,3340596,3340596,3340596,3083154,3083154,2815063,3083154,3083154,1973299,3370683,1712386,2230374,1712386,1712386,3370683,3370683,3370683,3370683,5037110,2923963,2991065,2469430,2186703]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841373,133784840,123841372,123841372,170456466,114210102,214529786,214529786,214529786,214529786,114210102,114210102,114210102,114210102,78594152,133179726,129430078,155949823,174072210],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,2230374,3437434,1742649,1742649,1742649,1742649,3437434,3437434,3437434,3437434,5091227,2924208,3006552,2471957,2186703]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,194744355,116914072,170456466,219608864,219608864,170456466,116914072,116914072,116914072,116914072,80335310,133246538,130316521,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,1937020,3355203,2230374,1700822,1700822,2230374,3355203,3355203,3355203,3355203,4970782,2922741,2987085,2466333,2186703]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206,111261206,111261206,111261206,111261206,122345288,122345288,156035667,122345288,122345288,187975366,116246879,213919557,213919557,170456466,213919557,116246879,116246879,116246879,116246879,78174488,133179726,133024846,155868425,174072210],[3539969,3539969,3539969,3539969,3539969,3203132,3203132,2470527,3203132,3203132,2018778,3373884,1747674,1747674,2230374,1747674,3373884,3373884,3373884,3373884,5120257,2924208,2927609,2473313,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,197088276,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,81083546,133179726,129410489,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2924208,3006982,2463916,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729133,123729133,133663588,123729133,123729133,191410230,114197338,214417546,170456466,214417546,214417546,114197338,114150349,114150349,114150349,79270978,133179726,129410489,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,1977291,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5044407,2924208,3006982,2469771,2186703]⟩,
⟨48940,103218353745,12732422206,0,0,0,0,[128380567,128380567,128380567,128380567,128380567,134225813,134225813,145003068,134225813,134225813,198415019,119738509,224914226,224914226,224914226,224914226,119738509,119738509,119738509,119738509,81507074,135065053,131242457,156514810,174072210],[3034147,3034147,3034147,3034147,3034147,2901236,2901236,2664563,2901236,2901236,1892686,3276120,1657131,1657131,1657131,1657131,3276120,3276120,3276120,3276120,4900424,2882806,2966751,2462548,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,170456466,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81083546,133179726,129410489,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2230374,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2924208,3006982,2463916,2186703]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,142267070,142267070,170456466,142267070,142267070,205481032,127072654,233841338,233841338,233841338,233841338,127072654,127072654,127072654,127072654,83762713,135092773,135354621,156952311,174072210],[2775142,2775142,2775142,2775142,2775142,2724647,2724647,2230374,2724647,2724647,1817166,3070768,1583616,1583616,1583616,1583616,3070768,3070768,3070768,3070768,4766268,2882197,2876447,2455262,2186703]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171802,136302384,126171802,126171802,191337800,115450762,216860215,216860215,216860215,216860215,115450762,115450762,115450762,115450762,79247857,133179726,129836804,156076615,174072210],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,1978165,3396175,1723457,1723457,1723457,1723457,3396175,3396175,3396175,3396175,5046007,2924208,2997620,2469846,2186703]⟩]
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg mn ≤ 115535385943991825 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 ![5000000000000,1490000000000,0,0] 115535385943991825 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_0_0_0 115535385943991825 ≤ 117947353399717962 := by decide +kernel
end p_19_17_0_0_0_v

namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23245815887,481513643,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1650178055806,11939097380,13427925735,0],
![9794535287,91695164311,0,487859757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,184086434102,0,1483840465],
![4976962609066,196735842178,78041404246,0],
![39537648033386,0,0,109910082],
![0,882553100080,14577290081,0],
![20472989277898,2486958895,26028196575,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345819654,100557674335,18200718520,460398618]
  | some i => match i.val with
    | 1 => ![440666000435,125544818945,17869061563,406539197]
    | 3 => ![440666000435,125544818945,17869061563,406539197]
    | 4 => ![440666000435,125544818945,17869061563,406539197]
    | 5 => ![1398256388071,100557674335,17839041120,482365829]
    | 7 => ![1468607828001,100573681585,18453930426,457666496]
    | 9 => ![1418351168927,100557674335,17855659896,474711484]
    | 10 => ![1530204751812,100653635738,18634331389,451465159]
    | 12 => ![1391391419259,100557674335,20905046577,484980829]
    | 13 => ![1821849175156,100557674335,17839041120,468337774]
    | 15 => ![1461830960782,100557674335,17839041120,468337774]
    | 16 => ![1605479944642,103265587562,19393248277,434221803]
    | 17 => ![1578272119437,100557674335,17839041120,468337774]
    | 18 => ![1750384210588,103305403314,21432710265,403255822]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,148042798,167105505],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,188310127,114197338,214300521,214300521,170456466,214300521,114197338,114150348,114150348,114150348,78281351,133179727,129410489,149583725,167105505],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,2014734,3437878,1744537,1744537,2230374,1744537,3437878,3439512,3439512,3439512,5112865,2924208,3006982,2577973,2286179]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739,117435739,117435739,117435739,117435739,126630302,126630302,138149816,126630302,126630302,191740693,116361187,218204570,218204570,218204570,218204570,116361187,116361187,116361187,116361187,79376470,133190871,130135269,149796133,167105505],[3340596,3340596,3340596,3340596,3340596,3083154,3083154,2815063,3083154,3083154,1973299,3370683,1712386,1712386,1712386,1712386,3370683,3370683,3370683,3370683,5037110,2923963,2991065,2574436,2286179]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841373,133784840,123841372,123841372,189290005,114210102,170456466,214529786,214529786,170456466,114210102,114210102,114210102,114210102,78594152,133179727,129430078,149644396,167105505],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,2002899,3437434,2230374,1742649,1742649,2230374,3437434,3437434,3437434,3437434,5091227,2924208,3006552,2576963,2286179]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920451,139271728,128920451,128920451,170456466,116914072,219608864,219608864,219608864,170456466,116914072,116914072,116914072,116914072,80335310,133246538,130316521,149982109,167105505],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2230374,3355203,1700822,1700822,1700822,2230374,3355203,3355203,3355203,3355203,4970782,2922741,2987085,2571339,2286179]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206,111261206,111261206,111261206,111261206,122345288,122345288,156035667,122345288,122345288,187975366,116246879,213919557,213919557,213919557,213919557,116246879,116246879,116246879,116246879,78174488,133179727,133024846,149562998,167105505],[3539969,3539969,3539969,3539969,3539969,3203132,3203132,2470527,3203132,3203132,2018778,3373884,1747674,1747674,1747674,1747674,3373884,3373884,3373884,3373884,5120257,2924208,2927609,2578319,2286179]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,170456466,114197338,170456466,170456466,214417546,170456466,114197338,114150348,114150348,114150348,84875169,133179726,129410489,150862654,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2230374,3437878,2230374,2230374,1743573,2230374,3437878,3439512,3439512,3439512,4700103,2924208,3006982,2556675,2286179]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,191410230,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,79270978,133179726,129410489,149775672,167105505],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,1977291,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5044407,2924208,3006982,2574777,2286179]⟩,
⟨48940,103218353745,12732422206,0,0,0,0,[128380567,128380567,128380567,128380567,128380567,134225813,134225813,145003068,134225813,134225813,170456466,119738509,170456466,224914226,224914226,224914226,119738509,119738509,119738509,119738509,81507074,135065053,131242457,150209383,167105505],[3034147,3034147,3034147,3034147,3034147,2901236,2901236,2664563,2901236,2901236,2230374,3276120,2230374,1657131,1657131,1657131,3276120,3276120,3276120,3276120,4900424,2882806,2966751,2567554,2286179]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,197088276,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,81083546,133179726,129410489,150127236,167105505],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2924208,3006982,2568922,2286179]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,142267070,142267070,159885493,142267070,142267070,170456466,127072654,233841338,170456466,170456466,170456466,127072654,127072654,127072654,127072654,83762713,135092773,133646811,150646884,167105505],[2775142,2775142,2775142,2775142,2775142,2724647,2724647,2406415,2724647,2724647,2230374,3070768,1583616,2230374,2230374,2230374,3070768,3070768,3070768,3070768,4766268,2882197,2913951,2560268,2286179]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171801,136302384,126171802,126171802,191337800,115450762,216860215,216860215,216860215,216860215,115450762,115450762,115450762,115450762,79247857,133179726,129836804,149771188,167105505],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,1978165,3396175,1723457,1723457,1723457,1723457,3396175,3396175,3396175,3396175,5046007,2924208,2997620,2574851,2286179]⟩]
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg mn ≤ 113521530703527234 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 ![5000000000000,1490000000000,0,0] 113521530703527234 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_16_0_0 113521530703527234 ≤ 115954474962297278 := by decide +kernel
end p_19_17_16_0_0_v
end
end Band78A1.Early80
namespace Band78A1.Early80
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 30000
open Band78A1.C10 (totalFee)
open Koala6978.Band78A1.WideData (introIndices)
open Koala6978.Band78A1.WideProfiles

namespace p_19_19_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007675,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1223423609411,31842924400,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1553695569105,11466145597,13473336431,437754861],
![10360542178,92264102320,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1066717853737,380822276279,0,1499742762],
![4976962609066,0,78041404246,0],
![39537648033386,0,0,94007784],
![0,695648164746,36851346416,0],
![20472423271007,189391894230,3754140240,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050206083716,94581240497,18706156153,537251348]
  | some i => match i.val with
    | 1 => ![440666000435,123612441670,18305164509,407709847]
    | 3 => ![440666000435,123612441670,18305164509,407709847]
    | 4 => ![440666000435,123612441670,18305164509,407709847]
    | 5 => ![1072235787512,91864579596,18275144067,524989126]
    | 7 => ![1151565943714,93959412688,19477145104,492050364]
    | 9 => ![1008211432988,91879205402,18337172970,560626801]
    | 10 => ![1173517018360,93170249775,20290469391,477711634]
    | 12 => ![1008211856172,91864579596,21353326344,560626801]
    | 13 => ![1216529966493,91864579596,18275144067,518442670]
    | 15 => ![1109179169877,91864579596,18275144067,518442670]
    | 16 => ![1083660841750,92360281355,18559652252,518849860]
    | 17 => ![1198454566871,91864579596,18275144067,518442670]
    | 18 => ![1232807289967,92521690790,21929047459,463797069]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841801,64841801,64841801,64841801,64841801,105331334,105331334,133332273,105331334,105331334,168320062,104091735,191551446,191551446,191551446,191551446,104091735,104091735,104091735,104091735,70336738,133179726,129410489,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,2265952,3789255,1975585,1975585,1975585,1975585,3789255,3789255,3789255,3789255,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,123556054863,18295854255,135946601,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,168320062,104091735,191551446,191551446,191551446,191551446,104091735,104091735,104091735,104091735,70336738,133179726,129410489,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,2265952,3789255,1975585,1975585,1975585,1975585,3789255,3789255,3789255,3789255,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,123556054863,18295854255,135946601,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,105331334,105331334,133332273,105331334,105331334,168320062,104091735,191551446,170456466,191551446,191551446,104091735,104091735,104091735,104091735,70336738,133179726,129410489,148042798,167105505],[6210577,6210577,6210577,6210577,6210577,3746154,3746154,2920858,3746154,3746154,2265952,3789255,1975585,2230374,1975585,1975585,3789255,3789255,3789255,3789255,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160,103053160,103053160,103053160,103053160,123422442,123422442,133332273,123422442,123422442,187707229,114197338,170456466,213614411,213614411,213614411,114197338,114150348,114150348,114150348,76525584,133179726,129410489,149243179,167105505],[3831998,3831998,3831998,3831998,3831998,3172972,3172972,2920858,3172972,3172972,2022016,3437878,2230374,1750187,1750187,1750187,3437878,3439512,3439512,3439512,5234320,2924208,3006982,2583645,2286179]⟩,
⟨49888,93916365236,14350658861,0,0,0,0,[110677611,110677611,110677611,110677611,110677611,131542640,131542640,142104458,131542640,131542640,191575620,118473332,170456466,218016714,218016714,170456466,118473332,118473332,118473332,118473332,77760466,134638209,130827693,149482695,167105505],[3560261,3560261,3560261,3560261,3560261,2960159,2960159,2728218,2960159,2960159,1975293,3311544,2230374,1713933,1713933,2230374,3311544,3311544,3311544,3311544,5148897,2892179,2975859,2579656,2286179]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764,96899764,96899764,96899764,96899764,123841372,123841373,133784840,123841372,123841373,170456466,114197338,210061484,210061484,210061484,210061484,114197338,114150348,114150348,114150348,75528958,133189909,129483604,149049874,167105505],[4092124,4092124,4092124,4092124,4092124,3161242,3161242,2910920,3161242,3161242,2230374,3437878,1779446,1779446,1779446,1779446,3437878,3439512,3439512,3439512,5303262,2923984,3005376,2586864,2286179]⟩,
⟨58946,93127557326,20280295408,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,133014760,133014760,147841771,133014760,133014760,170456466,119135295,219234871,219234871,219234871,219234871,119135295,119135295,119135295,119135295,78102169,134088771,131754594,149548971,167105505],[3486904,3486904,3486904,3486904,3486904,2927831,2927831,2606983,2927831,2927831,2230374,3293010,1703902,1703902,1703902,1703902,3293010,3293010,3293010,3293010,5125260,2904245,2955504,2578552,2286179]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[96899764,96899764,96899764,96899764,96899764,123422442,123422442,155793190,123422442,123422442,170456466,114197338,210061484,210061484,210061484,170456466,114197338,114150348,114150348,114150348,75528958,133179727,133039199,149049874,167105505],[4092124,4092124,4092124,4092124,4092124,3172972,3172972,2474566,3172972,3172972,2230374,3437878,1779446,1779446,1779446,2230374,3437878,3439512,3439512,3439512,5303262,2924208,2927294,2586864,2286179]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121,115184121,115184121,115184121,115184121,123422442,123422442,133332273,123422442,123422442,194743489,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,78771726,133179726,129410489,149678838,167105505],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,1937031,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5078943,2924208,3006982,2576389,2286179]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,123422442,123422442,133332273,123422442,123422442,170456466,114197338,214417546,170456466,214417546,170456466,114197338,114150348,114150348,114150348,77100663,133179726,129410489,149354720,167105505],[3701908,3701908,3701908,3701908,3701908,3172972,3172972,2920858,3172972,3172972,2230374,3437878,1743573,2230374,1743573,2230374,3437878,3439512,3439512,3439512,5194539,2924208,3006982,2581787,2286179]⟩,
⟨48940,92317953269,14999825593,0,0,0,0,[104151242,104151242,104151242,104151242,104151242,125343930,125343930,135408041,125343930,125343930,188264359,115173299,214248436,214248436,214248436,214248436,115173299,115173299,115173299,115173299,76703433,133524848,129745843,149277674,167105505],[3787186,3787186,3787186,3787186,3787186,3119172,3119172,2875273,3119172,3119172,2015287,3403943,1744966,1744966,1744966,1744966,3403943,3403943,3403943,3403943,5222017,2916629,2999617,2583070,2286179]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,78490356,133179726,129410489,149624264,167105505],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5098407,2924208,3006982,2577298,2286179]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,132319170,132319170,159993644,132319170,132319170,195537230,120923253,222525102,222525102,222525102,222525102,120923253,120923253,120923253,120923253,79025107,133637226,133717810,149727983,167105505],[3311195,3311195,3311195,3311195,3311195,2943106,2943106,2404614,2943106,2943106,1927444,3242948,1676806,1676806,1676806,1676806,3242948,3242948,3242948,3242948,5061415,2914161,2912392,2575571,2286179]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887,100935887,100935887,100935887,100935887,126171801,126171801,136302384,126171801,126171801,186632995,115416736,212391913,212391913,170456466,170456466,115416736,115416736,115416736,115416736,76182663,133673544,129890330,149176666,167105505],[3921503,3921503,3921503,3921503,3921503,3095992,3095992,2855633,3095992,3095992,2034991,3397127,1760254,1760254,2230374,2230374,3397127,3397127,3397127,3397127,5258042,2913364,2996444,2584752,2286179]⟩]
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg mn ≤ 110984927079444204 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 ![5000000000000,1490000000000,0,0] 110984927079444204 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_16_0_0 110984927079444204 ≤ 113417586763547492 := by decide +kernel
end p_19_19_16_0_0_v

namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1474771160418,32309073054,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1593929374424,13415215884,14069182222,404918256],
![10360497146,90455524830,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![978987501667,380822276279,78041404246,532680102],
![4976962609066,0,0,920696050],
![39537648033386,0,0,140374396],
![0,882553100080,13763482294,0],
![20472423316039,2486958896,26842004364,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749769899976,96708616138,18302807019,588432500]
  | some i => match i.val with
    | 1 => ![440666000434,126252641375,17709318717,407046737]
    | 3 => ![440666000434,126252641375,17709318717,407046737]
    | 4 => ![440666000434,126252641375,17709318717,407046737]
    | 5 => ![757384725949,91257938145,17679298274,581930158]
    | 7 => ![908035136727,94054938068,19284307836,516040893]
    | 9 => ![716630121694,91760385436,17845947649,616730798]
    | 10 => ![829017143499,100333565779,18705165639,529345214]
    | 12 => ![716630186457,91257938145,18387436504,616730798]
    | 13 => ![1077804586665,91257938145,17679298274,551279273]
    | 15 => ![871574988284,91257938145,17679298274,551279273]
    | 16 => ![716630121694,91257938145,17679298274,616730798]
    | 17 => ![835597411345,91257938145,17704081084,551279273]
    | 18 => ![716630186457,91257938145,20140610383,616730798]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126195066879,17700276503,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,107967087,107967087,128984990,107967087,107967087,172598084,106737330,196419916,196419916,196419916,196419916,106737330,106737330,106737330,106737330,70336739,133179726,129410489,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3654507,3654507,3017224,3654507,3654507,2204507,3697267,1916783,1916783,1916783,1916783,3697267,3697267,3697267,3697267,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,126195066879,17700276503,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,107967087,107967087,128984990,107967087,107967087,172598084,106737330,196419916,196419916,196419916,196419916,106737330,106737330,106737330,106737330,70336738,133179726,129410489,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3654507,3654507,3017224,3654507,3654507,2204507,3697267,1916783,1916783,1916783,1916783,3697267,3697267,3697267,3697267,5708590,2924208,3006982,2603635,2286179]⟩,
⟨66736,126195066879,17700276503,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,107967087,107967087,128984990,107967087,107967087,172598084,106737330,196419916,196419916,196419916,196419916,106737330,106737330,106737330,106737330,70336739,133179726,129410489,148042798,167105505],[6952844,6952844,6952844,6952844,6952844,3654507,3654507,3017224,3654507,3654507,2204507,3697267,1916783,1916783,1916783,1916783,3697267,3697267,3697267,3697267,5708590,2924208,3006982,2603635,2286179]⟩,
⟨53888,91216105945,17135632882,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,119398268,119398268,128984990,119398268,119398268,186572524,114197338,212323095,170456466,170456466,212323095,114197338,114150348,114150348,114150348,74797713,133179726,129410489,148908043,167105505],[4247622,4247622,4247622,4247622,4247622,3285647,3285647,3017224,3285647,3285647,2035721,3437878,1760821,2230374,2230374,1760821,3437878,3439512,3439512,3439512,5353846,2924208,3006982,2589226,2286179]⟩,
⟨49888,94011847643,14329972775,0,0,0,0,[112052616,112052616,112052616,112052616,112052616,130240274,130240274,140697523,130240274,130240274,193918737,119922352,170456466,220683227,220683227,220683227,119922352,119922352,119922352,119922352,77142799,135127077,131302726,149362893,167105505],[3512451,3512451,3512451,3512451,3512451,2988759,2988759,2759115,2988759,2988759,1946992,3270973,2230374,1691974,1691974,1691974,3270973,3270973,3270973,3270973,5191624,2881444,2965428,2581651,2286179]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[88433006,88433006,88433006,88433006,88433006,120359971,120359971,130023911,120359971,120359971,184585201,114197338,170456466,210061484,210061484,210061484,114197338,114150348,114150348,114150348,74163312,133352460,129578334,148784995,167105505],[4501638,4501638,4501638,4501638,4501638,3258720,3258720,2993511,3258720,3258720,2059725,3437878,2230374,1779446,1779446,1779446,3437878,3439512,3439512,3439512,5403971,2920415,3003296,2591275,2286179]⟩,
⟨58946,100287650926,18695704801,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,126146838,126146838,136275416,126146838,126146838,170456466,117539479,170456466,216298222,216298222,216298222,117539479,117539479,117539479,117539479,75912769,134391848,130588306,149124318,167105505],[3863766,3863766,3863766,3863766,3863766,3096691,3096691,2856226,3096691,3096691,2230374,3337692,2230374,1728085,1728085,1728085,3337692,3337692,3337692,3337692,5276711,2897589,2981116,2585624,2286179]⟩,
⟨51784,91216105945,15533159345,0,0,0,0,[88433007,88433007,88433007,88433007,88433007,119398268,119398268,134154102,119398268,119398268,184585201,114197338,210061484,210061484,170456466,210061484,114197338,114150348,114150348,114150348,74163312,133179726,130245593,148784995,167105505],[4501638,4501638,4501638,4501638,4501638,3285647,3285647,2902810,3285647,3285647,2059725,3437878,1779446,1779446,2230374,1779446,3437878,3439512,3439512,3439512,5403971,2924208,2988643,2591275,2286179]⟩,
⟨46746,91216105945,12866165380,0,0,0,0,[128984990,128984990,128984990,128984990,128984990,119398267,119398268,128984990,119398268,119398268,202197252,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,79785498,133179727,129410489,149875468,167105505],[3017224,3017224,3017224,3017224,3017224,3285647,3285647,3017224,3285647,3285647,1847003,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5008815,2924208,3006982,2573115,2286179]⟩,
⟨49416,91216105945,14745389688,0,0,0,0,[107553393,107553393,107553393,107553393,107553393,119398268,119398268,128984990,119398268,119398268,192140822,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,76575246,133179726,129410489,149252811,167105505],[3668892,3668892,3668892,3668892,3668892,3285647,3285647,3017224,3285647,3285647,1968466,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5230885,2924208,3006982,2583484,2286179]⟩,
⟨48940,91216105945,15229021976,0,0,0,0,[88433007,88433007,88433007,88433007,88433007,119398267,119398267,128984990,119398267,119398267,184585201,114197338,170456466,210061484,210061484,170456466,114197338,114150348,114150348,114150348,74163312,133179726,129410489,148784995,167105505],[4501638,4501638,4501638,4501638,4501638,3285647,3285647,3017224,3285647,3285647,2059725,3437878,2230374,1779446,1779446,2230374,3437878,3439512,3439512,3439512,5403971,2924208,3006982,2591275,2286179]⟩,
⟨54848,91216105945,17695090734,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,119398267,119398268,128984990,119398268,119398268,170456466,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,76015205,133179727,129410489,149144186,167105505],[3829438,3829438,3829438,3829438,3829438,3285647,3285647,3017224,3285647,3285647,2230374,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5269625,2924208,3006982,2585293,2286179]⟩,
⟨50132,91216105945,14943617917,0,0,0,0,[88433007,88433007,88433007,88433007,88433007,119398268,119398268,146945236,119398268,119398268,184585201,114197338,210061484,170456466,210061484,210061484,114197338,114150348,114150348,114150348,74163312,133179726,132312085,148784995,167105505],[4501638,4501638,4501638,4501638,4501638,3285647,3285647,2621913,3285647,3285647,2059725,3437878,1779446,2230374,1779446,1779446,3437878,3439512,3439512,3439512,5403971,2924208,2943262,2591275,2286179]⟩,
⟨51867,96664331962,18293519973,0,0,0,0,[92522487,92522487,92522487,92522487,92522487,123447695,123447695,133359554,123447695,123447695,186201202,115149709,211900524,211900524,170456466,211900524,115149709,115149709,115149709,115149709,74679178,133907051,130117229,148885052,167105505],[4295084,4295084,4295084,4295084,4295084,3172265,3172265,2920259,3172265,3172265,2040206,3404764,1764301,1764301,2230374,1764301,3404764,3404764,3404764,3404764,5362905,2908236,2991462,2589609,2286179]⟩]
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg mn ≤ 108900012443882054 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 ![5000000000000,1490000000000,0,0] 108900012443882054 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_18_0_0 108900012443882054 ≤ 111332877188820706 := by decide +kernel
end p_19_19_18_0_0_v

namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1102900713559,31842924400,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1573790150051,12172769061,8816278955,0],
![10360344422,91557478856,4657057477,461643840],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168645,182806799918,0,1593750546],
![4976962609066,198015476361,78041404246,0],
![0,0,0,0],
![41626062180798,882553100080,19198006211,0],
![21282158612397,0,27677514969,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136737067002,91864579596,18275144042,494553690]
  | some i => match i.val with
    | 1 => ![440665989386,123612441670,18305164509,407709847]
    | 3 => ![440665989386,123612441670,18305164509,407709847]
    | 4 => ![440665989386,123612441670,18305164509,407709847]
    | 5 => ![1108639945650,91864579596,18275144042,507413710]
    | 7 => ![1244417416567,93848696511,19413928622,469556125]
    | 9 => ![1128734395297,91879205402,18337172945,498213720]
    | 10 => ![1174930100900,98525912810,19105214865,477064457]
    | 12 => ![1108639945650,91864579596,19249190515,507413710]
    | 13 => ![1376680097642,91864579596,18275144042,494553690]
    | 15 => ![1109179153892,91864579596,18275144042,507166725]
    | 16 => ![1112391881130,91864579596,18275144042,505695916]
    | 17 => ![1198454550885,91864579596,18275144042,494553690]
    | 18 => ![1232807278919,92521690790,21929063600,463478880]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,98643089,98643089,133332273,98643089,98643089,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336739,133179726,129410489,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4018428,4018428,2920858,4018428,4018428,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,98643089,98643089,133332273,98643089,98643089,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4018428,4018428,2920858,4018428,4018428,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,123556054863,18295854255,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,98643089,98643089,133332273,98643089,98643089,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,133179726,129410489,154348225,174072210],[6210577,6210577,6210577,6210577,6210577,4018428,4018428,2920858,4018428,4018428,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[106551988,106551988,106551988,106551988,106551988,122726252,122726252,133332273,122726252,122726252,184585201,114197338,170456466,170456466,210061484,210061484,114197338,114150348,114150348,114150348,77092266,133179726,129410489,155658519,174072210],[3703711,3703711,3703711,3703711,3703711,3192465,3192465,2920858,3192465,3192465,2059725,3437878,2230374,2230374,1779446,1779446,3437878,3439512,3439512,3439512,5195120,2924208,3006982,2476808,2186703]⟩,
⟨49888,93805698864,14374634524,0,0,0,0,[119601648,119601648,119601648,119601648,119601648,130261033,130261033,141640830,130261033,130261033,191206162,118244854,170456466,217596264,217596264,217596264,118244854,118244854,118244854,118244854,79205835,134561125,130752791,156068464,174072210],[3279952,3279952,3279952,3279952,3279952,2988304,2988304,2738399,2988304,2988304,1979755,3317942,2230374,1717396,1717396,1717396,3317942,3317942,3317942,3317942,5048913,2893872,2977504,2469981,2186703]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[108483291,108483291,108483291,108483291,108483291,123841372,123841372,133784840,123841372,123841372,185565079,114373377,211176604,170456466,211176604,211176604,114373377,114373377,114373377,114373377,77405067,133189909,129483604,155719189,174072210],[3636559,3636559,3636559,3636559,3636559,3161242,3161242,2910920,3161242,3161242,2047890,3431757,1770263,2230374,1770263,1770263,3431757,3431757,3431757,3431757,5173482,2923984,3005376,2475798,2186703]⟩,
⟨58946,98480811127,19095574067,0,0,0,0,[112923188,112923188,112923188,112923188,112923188,126404937,126404937,139194170,126404937,126404937,187817734,116149397,170456466,213740169,170456466,213740169,116149397,116149397,116149397,116149397,78124168,134154338,130357517,155858665,174072210],[3482181,3482181,3482181,3482181,3482181,3089464,3089464,2792129,3089464,3089464,2020682,3376613,2230374,1749151,2230374,1749151,3376613,3376613,3376613,3376613,5123738,2902805,2986185,2473475,2186703]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[106551988,106551988,106551988,106551988,106551988,122726252,122726252,140438904,122726252,122726252,184585201,114197338,210061484,170456466,210061484,210061484,114197338,114150348,114150348,114150348,77092266,133179726,130558612,155658519,174072210],[3703711,3703711,3703711,3703711,3703711,3192465,3192465,2764794,3192465,3192465,2059725,3437878,1779446,2230374,1779446,1779446,3437878,3439512,3439512,3439512,5195120,2924208,2981769,2476808,2186703]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121,115184121,115184121,115184121,115184121,123422441,123422441,133332273,123422441,123422441,197655725,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81264689,133179726,129410489,156467797,174072210],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,1901856,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4914840,2924208,3006982,2463331,2186703]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,122756187,122756187,133332273,122756187,122756187,184611505,114197338,170456466,210091418,210091418,210091418,114197338,114150348,114150348,114150348,77100663,133179726,129410489,155660147,174072210],[3701908,3701908,3701908,3701908,3701908,3191627,3191627,2920858,3191627,3191627,2059407,3437878,2230374,1779199,1779199,1779199,3437878,3439512,3439512,3439512,5194539,2924208,3006982,2476781,2186703]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591,106912591,106912591,106912591,106912591,122934462,122934462,133332273,122934462,122934462,184768159,114197338,210269693,210269693,210269693,210269693,114197338,114150349,114150349,114150349,77150671,133179726,129410489,155669847,174072210],[3691173,3691173,3691173,3691173,3691173,3186635,3186635,2920858,3186635,3186635,2057515,3437878,1777731,1777731,1777731,1777731,3437878,3439512,3439512,3439512,5191080,2924208,3006982,2476620,2186703]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,123422441,123422442,133332273,123422442,123422442,188964856,114197338,202924354,214417546,214417546,214417546,114197338,114150348,114150348,114150348,78490356,133179726,129410489,155929691,174072210],[3403640,3403640,3403640,3403640,3403640,3172972,3172972,2920858,3172972,3172972,2006826,3437878,1838221,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5098407,2924208,3006982,2472292,2186703]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792,118485792,118485792,118485792,118485792,129616746,129616746,159993644,129616746,129616746,190640014,117894739,170456466,216951977,216951977,170456466,117894739,117894739,117894739,117894739,79025107,133637226,133717810,156033410,174072210],[3311195,3311195,3311195,3311195,3311195,3002452,3002452,2404614,3002452,3002452,1986593,3327745,2230374,1722702,1722702,2230374,3327745,3327745,3327745,3327745,5061415,2914161,2912392,2470565,2186703]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[109252438,109252438,109252438,109252438,109252438,123422442,123422442,133332273,123422442,123422442,185955319,114197338,211620704,211620704,211620704,170456466,114197338,114150349,114150349,114150349,77529640,133179726,129410489,155743351,174072210],[3609815,3609815,3609815,3609815,3609815,3172972,3172972,2920858,3172972,3172972,2043176,3437878,1766605,1766605,1766605,2230374,3437878,3439512,3439512,3439512,5164864,2924208,3006982,2475395,2186703]⟩]
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg mn ≤ 112215089130879263 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 ![5000000000000,1490000000000,0,0] 112215089130879263 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_1_0_0 112215089130879263 ≤ 114598171003224461 := by decide +kernel
end p_19_19_1_0_0_v

namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813284105209,23245815887,481513643,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1650178055807,11939097380,13427925735,0],
![9794487614,91695164311,0,487859757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,416377616743,0,454803644],
![6704204999172,0,81326986995,950283749],
![0,0,0,116542439],
![41635789911779,846997759616,20206734648,0],
![21968994101925,0,28625789811,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460345606854,100557674335,18200717969,460398409]
  | some i => match i.val with
    | 1 => ![440665755581,125544818945,17869061563,406539197]
    | 3 => ![440665755581,125544818945,17869061563,406539197]
    | 4 => ![440665755581,125544818945,17869061563,406539197]
    | 5 => ![1398256506480,100557674335,17839040568,482365829]
    | 7 => ![1468607946411,100573681585,18453930776,457667227]
    | 9 => ![1418350956127,100557674335,17855659345,474711484]
    | 10 => ![1530204539012,100653635738,18634331389,451464950]
    | 12 => ![1391391566135,100557674335,18971924794,484980829]
    | 13 => ![1578271906638,100557674335,17839040568,468337565]
    | 15 => ![1461831079191,100557674335,17839040568,468337565]
    | 16 => ![1605479731842,102830195932,19393248626,434221594]
    | 17 => ![1578271906638,100557674335,17839040568,468337565]
    | 18 => ![1750384258260,103305403314,22881614748,403255923]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063221,101063221,101063221,70336739,137165290,133283254,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,125487562862,17859947489,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,94404051,94404051,127658091,94404051,94404051,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4200048,4200048,3054376,4200048,4200048,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,122726252,122726252,133663588,122726252,122726252,170456466,114197338,214300521,214300521,214300521,214300521,114197338,114150348,114150348,114150348,78281351,137165290,133283254,161133485,179897305],[3520882,3520882,3520882,3520882,3520882,3192465,3192465,2913582,3192465,3192465,2230374,3437878,1744537,1744537,1744537,1744537,3437878,3439512,3439512,3439512,5112865,2836684,2921935,2385632,2116346]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739,117435739,117435739,117435739,117435739,126630302,126630302,138149816,126630302,126630302,191740693,116361187,218204570,170456466,218204570,218204570,116361187,116361187,116361187,116361187,79376470,137178570,134008034,161345893,179897305],[3340596,3340596,3340596,3340596,3340596,3083154,3083154,2815063,3083154,3083154,1973299,3370683,1712386,2230374,1712386,1712386,3370683,3370683,3370683,3370683,5037110,2836392,2906018,2382095,2116346]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004,113417004,113417004,113417004,113417004,123841372,123841372,133784840,123841373,123841372,170456466,114210102,214529786,214529786,214529786,214529786,114210102,114210102,114210102,114210102,78594152,137165290,133302843,161194155,179897305],[3465011,3465011,3465011,3465011,3465011,3161242,3161242,2910920,3161242,3161242,2230374,3437434,1742649,1742649,1742649,1742649,3437434,3437434,3437434,3437434,5091227,2836684,2921504,2384622,2116346]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920450,194744355,116914072,170456466,219608864,219608864,170456466,116914072,116914072,116914072,116914072,80335310,137244902,134189286,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,1937020,3355203,2230374,1700822,1700822,2230374,3355203,3355203,3355203,3355203,4970782,2834935,2902038,2378998,2116346]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206,111261206,111261206,111261206,111261206,122345288,122345288,141929096,122345288,122345288,187975366,116246879,213919557,213919557,170456466,213919557,116246879,116246879,116246879,116246879,78174488,137165290,134618601,161112758,179897305],[3539969,3539969,3539969,3539969,3539969,3203132,3203132,2732069,3203132,3203132,2018778,3373884,1747674,1747674,2230374,1747674,3373884,3373884,3373884,3373884,5120257,2836684,2892610,2385977,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,197088276,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,81083546,137165291,133283254,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2836684,2921935,2376581,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,191410230,114197338,214417546,170456466,214417546,214417546,114197338,114150348,114150348,114150348,79270978,137165291,133283254,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,1977291,3437878,1743573,2230374,1743573,1743573,3437878,3439512,3439512,3439512,5044407,2836684,2921935,2382436,2116346]⟩,
⟨48940,102783157975,12822947721,0,0,0,0,[128380567,128380567,128380567,128380567,128380567,134225813,134225813,145003068,134225813,134225813,198415019,119738509,224914226,224914226,224914226,224914226,119738509,119738509,119738509,119738509,81507074,139050617,135115222,161759142,179897305],[3034147,3034147,3034147,3034147,3034147,2901236,2901236,2664563,2901236,2901236,1892686,3276120,1657131,1657131,1657131,1657131,3276120,3276120,3276120,3276120,4900424,2795281,2881704,2375213,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,170456466,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,81083546,137165291,133283254,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2230374,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4925614,2836684,2921935,2376581,2116346]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,142267070,142267070,170456466,142267070,142267070,205481032,127072654,233841338,233841338,233841338,233841338,127072654,127072654,127072654,127072654,83762713,139444857,139227386,162196643,179897305],[2775142,2775142,2775142,2775142,2775142,2724647,2724647,2230374,2724647,2724647,1817166,3070768,1583616,1583616,1583616,1583616,3070768,3070768,3070768,3070768,4766268,2786624,2791399,2367927,2116346]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059,116775059,116775059,116775059,116775059,126171801,126171801,136302384,126171802,126171802,191337800,115450762,216860215,216860215,216860215,216860215,115450762,115450762,115450762,115450762,79247857,137165290,133709569,161320947,179897305],[3359095,3359095,3359095,3359095,3359095,3095992,3095992,2855633,3095992,3095992,1978165,3396175,1723457,1723457,1723457,1723457,3396175,3396175,3396175,3396175,5046007,2836684,2912573,2382510,2116346]⟩]
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg mn ≤ 117673735526827946 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 ![5000000000000,1490000000000,0,0] 117673735526827946 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_0_0_0 117673735526827946 ≤ 120062550270259076 := by decide +kernel
end p_19_1_0_0_0_v

namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447221710269,0,0,368322788],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792956055053,23160536920,500386615,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1670506105962,12024376345,13427925735,487859757],
![10360541237,91695164313,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7743802,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,184002807739,81326986995,1521629830],
![6704204999172,232374809005,0,0],
![0,0,0,0],
![41635789911779,630318998268,44882730133,0],
![21968428048303,216678761350,3949794324,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1321868451430,100557674335,17820167598,511463333]
  | some i => match i.val with
    | 1 => ![440665755581,125628445307,17850188591,406539197]
    | 3 => ![440665755581,125628445307,17850188591,406539197]
    | 4 => ![440665755581,125628445307,17850188591,406539197]
    | 5 => ![1418584458467,100557674335,17820167598,474622531]
    | 7 => ![1483311969686,100648064742,18437370045,457604980]
    | 9 => ![1438679239323,100561592881,17836786374,467972761]
    | 10 => ![1530204539012,100738914704,18615458418,451464951]
    | 12 => ![1392962272714,100557674335,20871568002,484382554]
    | 13 => ![1821871815777,100557674335,17820167598,468337566]
    | 15 => ![1461831079191,100557674335,17820167598,468337566]
    | 16 => ![1615187467447,102702600727,19287111099,436137240]
    | 17 => ![1578271906638,100557674335,17820167598,468337566]
    | 18 => ![1750384258260,103305403314,21413867122,406918523]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999002,70999002,70999002,70999002,70999002,93275975,93275975,126132647,93275975,93275975,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063221,101063221,101063221,70336738,137165291,133283254,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,125571151605,17841083007,135946600,2863447,100334165,3946940,[70999001,70999001,70999001,70999001,70999001,93275975,93275975,126132647,93275975,93275975,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,137165290,133283254,159592557,179897305],[5655870,5655870,5655870,5655870,5655870,4257026,4257026,3097088,4257026,4257026,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673,113435673,113435673,113435673,113435673,122726252,122726252,133663588,122726252,122726252,170456466,114197338,214417546,214417546,214417546,170456466,114197338,114150348,114150348,114150348,78597786,137165290,133283254,161194860,179897305],[3464362,3464362,3464362,3464362,3464362,3192465,3192465,2913582,3192465,3192465,2230374,3437878,1743573,1743573,1743573,2230374,3437878,3439512,3439512,3439512,5090975,2836684,2921935,2384610,2116346]⟩,
⟨49888,100602008413,12902226716,0,0,0,0,[118611540,118611540,118611540,118611540,118611540,126318210,126318210,138166689,126318210,126318210,192457714,116369503,218585957,170456466,218585957,218585957,116369503,116369503,116369503,116369503,79605360,137240280,134010760,161390288,179897305],[3307675,3307675,3307675,3307675,3307675,3091892,3091892,2814693,3091892,3091892,1964639,3370450,1709246,2230374,1709246,1709246,3370450,3370450,3370450,3370450,5021276,2835037,2905958,2381356,2116346]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516,115042516,115042516,115042516,115042516,123841372,123841372,133784840,123841372,123841372,190281268,114210102,214529786,214529786,170456466,170456466,114210102,114210102,114210102,114210102,78910587,137168541,133302843,161255531,179897305],[3408491,3408491,3408491,3408491,3408491,3161242,3161242,2910920,3161242,3161242,1990926,3437434,1742649,1742649,2230374,2230374,3437434,3437434,3437434,3437434,5069337,2836612,2921504,2383600,2116346]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,128920450,128920450,139271728,128920451,128920451,170456466,116914072,170456466,219608864,219608864,219608864,116914072,116914072,116914072,116914072,80335310,137315651,134189286,161531868,179897305],[3202684,3202684,3202684,3202684,3202684,3019031,3019031,2790426,3019031,3019031,2230374,3355203,2230374,1700822,1700822,1700822,3355203,3355203,3355203,3355203,4970782,2833382,2902038,2378998,2116346]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111386791,111386791,111386791,111386791,111386791,121304366,121304366,155928888,121304366,121304366,188051950,116294240,170456466,170456466,214006711,214006711,116294240,116294240,116294240,116294240,78198935,137165290,136880360,161117500,179897305],[3535602,3535602,3535602,3535602,3535602,3232277,3232277,2472306,3232277,3232277,2017853,3372558,2230374,2230374,1746956,1746956,3372558,3372558,3372558,3372558,5118566,2836684,2842941,2385898,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729132,123729132,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,84875520,137165290,133283254,162412482,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4700083,2836684,2921935,2364333,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,123729132,123729132,133663588,123729132,123729132,191410230,114197338,170456466,214417546,214417546,214417546,114197338,114150348,114150348,114150348,79270978,137165290,133283254,161325432,179897305],[3355769,3355769,3355769,3355769,3355769,3164385,3164385,2913582,3164385,3164385,1977291,3437878,2230374,1743573,1743573,1743573,3437878,3439512,3439512,3439512,5044407,2836684,2921935,2382436,2116346]⟩,
⟨48940,102655620169,12849476990,0,0,0,0,[129156840,129156840,129156840,129156840,129156840,133636456,133636456,144366390,133636456,133636456,198888403,119424751,224324870,224324870,224324870,224324870,119424751,119424751,119424751,119424751,81658189,138944761,135012362,161788452,179897305],[3012552,3012552,3012552,3012552,3012552,2914178,2914178,2678545,2914178,2914178,1886968,3284905,1661985,1661985,1661985,1661985,3284905,3284905,3284905,3284905,4891436,2797606,2883963,2374725,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,123729132,123729132,133663588,123729133,123729133,197088276,114197338,170456466,214417546,214417546,170456466,114197338,114150348,114150348,114150348,81083546,137165290,133283254,161676995,179897305],[3095064,3095064,3095064,3095064,3095064,3164385,3164385,2913582,3164385,3164385,1908710,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4925614,2836684,2921935,2376581,2116346]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,141138994,141138994,159885493,141138994,141138994,205481032,127072654,233841338,233841338,233841338,170456466,127072654,127072654,127072654,127072654,83762713,139444857,137519576,162196643,179897305],[2775142,2775142,2775142,2775142,2775142,2749420,2749420,2406415,2749420,2749420,1817166,3070768,1583616,1583616,1583616,2230374,3070768,3070768,3070768,3070768,4766268,2786624,2828903,2367927,2116346]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105701877,105701877,105701877,105701877,105701877,117359139,117359139,133663588,117359139,117359139,184585201,114197338,210061484,210061484,170456466,170456466,114197338,114150348,114150348,114150348,77092266,137165290,133283254,160902851,179897305],[3733270,3733270,3733270,3733270,3733270,3342741,3342741,2913582,3342741,3342741,2059725,3437878,1779446,1779446,2230374,2230374,3437878,3439512,3439512,3439512,5195120,2836684,2921935,2389473,2116346]⟩]
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg mn ≤ 117223860222855697 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 ![5000000000000,1490000000000,0,0] 117223860222855697 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_1_0_0 117223860222855697 ≤ 119583567709440762 := by decide +kernel
end p_19_1_1_0_0_v

namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741660164112,0,0,291922721],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531337850694,13556398303,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1637685856481,103396527474,12611693394,0],
![10808249370,141772816,0,509372338],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7744793,0,0],
![0,0,0,0],
![0,0,0,0],
![1167146168644,199622140779,0,432475681],
![9824681465161,271987680741,86809623556,830940344],
![0,0,0,137866308],
![40839404333521,557214250349,21780169281,0],
![22630721491215,234551304493,28031614845,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891700039529,111526199318,19936599126,429855126]
  | some i => match i.val with
    | 1 => ![440665876802,119794491253,19166807545,406539177]
    | 3 => ![440665876802,119794491253,19166807545,406539177]
    | 4 => ![440665876802,119794491253,19166807545,406539177]
    | 5 => ![1844718706194,110343053320,19136786824,446824456]
    | 7 => ![1867562852906,110343053320,19136786824,446824456]
    | 9 => ![1700297449286,110343053320,21268536865,477266902]
    | 10 => ![2018624294045,110343053320,19136786824,446824456]
    | 12 => ![1930597449268,111426420634,21772479803,421600956]
    | 13 => ![2435056342687,110343053320,19136786824,446824456]
    | 15 => ![1949398302275,110343053320,19136786824,446824456]
    | 16 => ![2220270958301,114286011047,22609362482,373871981]
    | 17 => ![2103047479281,110343053320,19136786824,446824456]
    | 18 => ![2480945021993,116120942374,26388320709,354975138]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493194,78493194,78493194,78493194,78493194,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063221,101063221,101063221,70336739,143815982,139745719,166454040,187077190],[5098210,5098210,5098210,5098210,5098210,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336739,143815982,139745719,166454040,187077190],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨66736,119739821943,19157109683,135946600,2863447,100334165,3946940,[78493193,78493193,78493193,78493193,78493193,95097288,95097288,113768089,95097288,95097288,163422846,101110488,185978320,185978320,185978320,185978320,101110488,101063220,101063220,101063220,70336738,143815982,139745719,166454040,187077190],[5098211,5098211,5098211,5098211,5098211,4168321,4168321,3452803,4168321,4168321,2347507,3914122,2042898,2042898,2042898,2042898,3914122,3916120,3916120,3916120,5708590,2690632,2780017,2297028,2029626]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680,122468680,122468680,122468680,122468680,128920450,128920450,139618808,128920450,128920450,195723311,114197338,214417546,170456466,170456466,214417546,114197338,114150348,114150348,114150348,80647816,143815982,139745719,168453964,187077190],[3199677,3199677,3199677,3199677,3199677,3019031,3019031,2782804,3019031,3019031,1925196,3437878,1743573,2230374,2230374,1743573,3437878,3439512,3439512,3439512,4951529,2690632,2780017,2263722,2029626]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280,123985281,123985281,123985281,123985281,128920451,128920451,139618808,128920451,128920450,170456466,114197338,214417546,214417546,170456466,214417546,114197338,114150348,114150348,114150348,81003419,143815982,139745719,168522936,187077190],[3157213,3157213,3157213,3157213,3157213,3019031,3019031,2782804,3019031,3019031,2230374,3437878,1743573,1743573,2230374,1743573,3437878,3439512,3439512,3439512,4930379,2690632,2780017,2262574,2029626]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710,112880710,112880710,112880710,112880710,123841372,123841372,148155606,123841372,123841372,188680844,116683158,214722404,170456466,214722404,170456466,116683158,116683158,116683158,116683158,78399693,143815982,142258799,168017921,187077190],[3483658,3483658,3483658,3483658,3483658,3161242,3161242,2601756,3161242,3161242,2010257,3361668,1741062,2230374,1741062,2230374,3361668,3361668,3361668,3361668,5104678,2690632,2724829,2270984,2029626]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069,134014069,134014069,134014069,134014069,128920450,128920451,139618808,128920451,128920451,204203522,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,83354902,143815982,139745719,168979027,187077190],[2905886,2905886,2905886,2905886,2905886,3019031,3019031,2782804,3019031,3019031,1827687,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4790523,2690632,2780017,2254978,2029626]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048,128170048,128170048,128170048,128170048,136621534,136621534,158850987,136621534,136621534,199911027,123628077,227502566,227502566,227502566,227502566,123628077,123628077,123628077,123628077,81984635,145137147,142852804,168713252,187077190],[3040042,3040042,3040042,3040042,3040042,2848625,2848625,2423643,2848625,2848625,1874616,3167214,1635816,1635816,1635816,1635816,3167214,3167214,3167214,3167214,4872021,2661619,2711784,2259404,2029626]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,170456466,114197338,170456466,214417546,170456466,170456466,114197338,114150348,114150348,114150348,89837253,143815982,139745719,170236336,187077190],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2230374,3437878,2230374,1743573,2230374,2230374,3437878,3439512,3439512,3439512,4430712,2690632,2780017,2234040,2029626]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232,129418232,129418232,129418232,129418232,128920451,128920451,139618808,128920451,128920451,170456466,114197338,214417546,214417546,214417546,214417546,114197338,114150348,114150348,114150348,82277301,143815982,139745719,168770017,187077190],[3006812,3006812,3006812,3006812,3006812,3019031,3019031,2782804,3019031,3019031,2230374,3437878,1743573,1743573,1743573,1743573,3437878,3439512,3439512,3439512,4854614,2690632,2780017,2258459,2029626]⟩,
⟨48940,114233819716,10441083929,0,0,0,0,[147401144,147401144,147401144,147401144,147401144,152696561,152696561,164956868,152696561,152696561,214036472,126637090,237872372,237872372,237872372,237872372,126637090,126637090,126637090,126637090,86493813,147967336,143839250,169587847,187077190],[2614320,2614320,2614320,2614320,2614320,2526134,2526134,2321960,2526134,2526134,1746711,3082964,1550419,1550419,1550419,1550419,3082964,3082964,3082964,3082964,4603833,2604891,2690121,2244840,2029626]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808,139618808,139618808,139618808,139618808,128920451,128920451,139618808,128920451,128920451,170456466,114197338,170456466,214417546,214417546,170456466,114197338,114150349,114150349,114150349,84669064,143815983,139745719,169233921,187077190],[2782804,2782804,2782804,2782804,2782804,3019031,3019031,2782804,3019031,3019031,2230374,3437878,2230374,1743573,1743573,2230374,3437878,3439512,3439512,3439512,4712362,2690632,2780017,2250734,2029626]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982,164706982,164706982,164706982,164706982,160365071,160365071,192528096,160365071,160365071,226747795,140224350,202924354,258043321,258043321,250671240,140224350,140224350,140224350,140224350,90551571,149329403,148293564,170374885,187077190],[2326122,2326122,2326122,2326122,2326122,2398429,2398429,1963789,2398429,2398429,1642032,2769506,1838221,1407244,1407244,1445019,2769506,2769506,2769506,2769506,4394632,2582209,2599459,2231733,2029626]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704,125587703,125587704,125587704,125587704,134462985,134462985,145259284,134462985,134462985,198014267,116930007,170456466,170456466,219638797,219638797,116930007,116930007,116930007,116930007,81379144,144753780,140656975,168595812,187077190],[3112346,3112346,3112346,3112346,3112346,2896027,2896027,2658937,2896027,2896027,1897526,3354757,2230374,2230374,1700575,1700575,3354757,3354757,3354757,3354757,4908033,2670038,2760005,2261360,2029626]⟩]
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg mn ≤ 125455470853299272 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 ![5000000000000,1490000000000,0,0] 125455470853299272 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_0_0_0_0 125455470853299272 ≤ 127946273509409904 := by decide +kernel
end p_1_0_0_0_0_v

namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471975396006,0,0,346735109],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377095461671,0,0,10841650],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1984752098177,115458963049,9905633345,482016929],
![9581882725,158244123,2915589153,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8272307,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,380235618908,79060745583,1558323123],
![4976962609066,0,0,0],
![41626062180798,0,0,0],
![0,679194274331,19775095313,0],
![21282937074096,203358825751,27100425867,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563726924542,121532602750,23165939011,428490542]
  | some i => match i.val with
    | 1 => ![440665661627,125239630606,17937937106,406539117]
    | 3 => ![415912303649,125239630606,17937937106,431079839]
    | 4 => ![415912303649,125239630606,17937937106,431079839]
    | 5 => ![1398256372084,112423673418,17907916639,498766376]
    | 7 => ![1406162993182,112423673418,17907916639,498766376]
    | 9 => ![1302545584343,112423673418,17907916639,518823819]
    | 10 => ![1530204735825,112879918953,17907916639,498766376]
    | 12 => ![1330955035777,112484631453,18904818094,508002116]
    | 13 => ![1821767019340,112423673418,17907916639,498766376]
    | 15 => ![1461830944796,112423673418,17907916639,498766376]
    | 16 => ![1584896945743,115430326492,19633257165,460886135]
    | 17 => ![1578272103452,112423673418,17907916639,498766376]
    | 18 => ![1673563934495,114198729016,21091679210,435095979]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125182511811,17928792049,135946600,2863447,100334165,3946940,[72978406,72978406,72978406,72978406,72978406,87164023,87164023,96783476,87164023,87164023,159674854,98745404,207533203,207533203,207533203,207533203,98745404,98745404,98745404,98745404,70722064,133179726,129410489,154422962,174072210],[5498297,5498297,5498297,5498297,5498297,4565733,4565733,4097040,4565733,4565733,2409923,4014102,1800266,1800266,1800266,1800266,4014102,4014102,4014102,4014102,5677916,2924208,3006982,2497384,2186703]⟩,
⟨66736,125182511811,17928792049,128310011,3036123,94698049,4185199,[70999001,70999001,70999001,70999001,70999001,85491098,85491098,94925927,85491098,85491098,158467783,98049289,207533203,207533203,207533203,170456466,98049289,97998933,97998933,97998933,70336738,133179726,129410489,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,2430025,4043530,1800266,1800266,1800266,2230374,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,125182511811,17928792049,128310011,3036123,94698049,4185199,[70999002,70999002,70999002,70999002,70999002,85491098,85491098,94925927,85491098,85491098,158467783,98049289,202924354,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,133179726,129410489,154348225,174072210],[5655870,5655870,5655870,5655870,5655870,4663471,4663471,4175566,4663471,4663471,2430025,4043530,1838221,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,112372319856,12442457946,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,114043261,114043261,130652986,114043261,114043261,183355064,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,78281351,133179726,129410489,155889152,174072210],[3520882,3520882,3520882,3520882,3520882,3443235,3443235,2979696,3443235,3443235,2074582,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5112865,2924208,3006982,2472967,2186703]⟩,
⟨49888,112372319856,10352210660,0,0,0,0,[112442384,112442384,112442384,112442384,112442384,114043261,114043261,130652986,114043261,114043261,183740604,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,78404425,133179726,129410489,155913024,174072210],[3498899,3498899,3498899,3498899,3498899,3443235,3443235,2979696,3443235,3443235,2069926,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5104351,2924208,3006982,2472570,2186703]⟩,
⟨53272,112372319856,13482758750,0,0,0,0,[104156719,104156719,104156719,104156719,104156719,113514862,113514862,126042404,113514862,113514862,178687876,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,76791474,133179726,129410489,155600178,174072210],[3786996,3786996,3786996,3786996,3786996,3461608,3461608,3099615,3461608,3461608,2130954,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5215927,2924208,3006982,2477780,2186703]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,118593940,118593941,130652986,118593941,118593941,170456466,110535381,207533203,170456466,207533203,207533203,110485302,110485302,110485302,110485302,80335310,133179726,129410489,156287536,174072210],[3202684,3202684,3202684,3202684,3202684,3308167,3308167,2979696,3308167,3308167,2230374,3565206,1800266,2230374,1800266,1800266,3566948,3566948,3566948,3566948,4970782,2924208,3006982,2466333,2186703]⟩,
⟨51784,112433250468,10799162422,0,0,0,0,[106428454,106428454,106428454,106428454,106428454,115434855,115434855,128174287,115434855,115434855,180073216,111360067,214265996,214265996,214265996,214265996,111360067,111360067,111360067,111360067,77233707,133222167,130585552,155685953,174072210],[3708006,3708006,3708006,3708006,3708006,3396620,3396620,3039923,3396620,3396620,2114221,3536531,1744821,1744821,1744821,1744821,3536531,3536531,3536531,3536531,5185336,2923276,2981177,2476351,2186703]⟩,
⟨46746,112372319856,8305092200,0,0,0,0,[130652986,130652986,130652986,130652986,130652986,114043261,114043261,130652986,114043261,114043261,202924354,110535381,207533203,202924354,202924354,207533203,110485302,110485302,110485302,110485302,84873887,133179726,129410489,157167833,174072210],[2979696,2979696,2979696,2979696,2979696,3443235,3443235,2979696,3443235,3443235,1838221,3565206,1800266,1838221,1838221,1800266,3566948,3566948,3566948,3566948,4700180,2924208,3006982,2451673,2186703]⟩,
⟨49416,112372319856,10188360245,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,114043261,114043261,130652986,114043261,114043261,186455166,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,79270978,133179726,129410489,156081099,174072210],[3355769,3355769,3355769,3355769,3355769,3443235,3443235,2979696,3443235,3443235,2037139,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5044407,2924208,3006982,2469771,2186703]⟩,
⟨48940,115377620392,10203160787,0,0,0,0,[126734677,126734677,126734677,126734677,126734677,132596977,132596977,143243449,132596977,132596977,170456466,116689955,219187888,219187888,219187888,219187888,116689955,116689955,116689955,116689955,81186672,135273044,131444561,156452665,174072210],[3080231,3080231,3080231,3080231,3080231,2937005,2937005,2703205,2937005,2937005,2230374,3361478,1704289,1704289,1704289,1704289,3361478,3361478,3361478,3361478,4919480,2878238,2962313,2463583,2186703]⟩,
⟨54848,112372319856,12981946865,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,114043261,114043261,130652986,114043261,114043261,192133213,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,81083546,133179726,129410489,156432663,174072210],[3095064,3095064,3095064,3095064,3095064,3443235,3443235,2979696,3443235,3443235,1968558,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4925614,2924208,3006982,2463916,2186703]⟩,
⟨50132,114146576949,9942289339,0,0,0,0,[133824830,133824830,133824830,133824830,133824830,129133696,129133696,153884100,129133696,129133696,170456466,121691772,202924354,202924354,202924354,229037679,121691772,121691772,121691772,121691772,82566896,134415571,133163629,156720371,174072210],[2910041,2910041,2910041,2910041,2910041,3013060,3013060,2506358,3013060,3013060,2230374,3221430,1838221,1838221,1838221,1623174,3221430,3221430,3221430,3221430,4837390,2897068,2924562,2459125,2186703]⟩,
⟨65075,121477151554,23154391651,0,0,0,0,[125041835,125041835,125041835,125041835,125041835,131166245,131166245,145641800,131166245,131166246,170456466,118379534,242842133,202924354,242842133,242842133,118379534,118379534,118379534,118379534,80857131,139521622,135572897,156388747,174072210],[3127630,3127630,3127630,3127630,3127630,2968425,2968425,2650537,2968425,2968425,2230374,3314171,1509493,1838221,1509493,1509493,3314171,3314171,3314171,3314171,4939080,2784938,2871653,2464648,2186703]⟩]
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg mn ≤ 118534220324873912 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 ![5000000000000,1490000000000,0,0] 118534220324873912 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_22_16_0_0_0 118534220324873912 ≤ 121101277607076794 := by decide +kernel
end p_22_16_0_0_0_v

namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489608889795,0,0,331356946],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264884341859,11894158908,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,115430803227,8752942936,487817696],
![10180708584,158244120,4677938838,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8273298,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769811,183289852306,79060745583,1456365650],
![4976962609066,196945766603,0,0],
![41626062180798,0,0,101957473],
![0,679198813574,19063541900,0],
![21282338248237,203354286508,27811979279,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1344333938010,100557674335,17298257364,536815433]
  | some i => match i.val with
    | 1 => ![440665989387,127941038018,17328277830,406539099]
    | 3 => ![440665989387,127941038018,17328277830,406539099]
    | 4 => ![440665989387,127941038018,17328277830,406539099]
    | 5 => ![1398256418226,100557674335,17298257364,518061909]
    | 7 => ![1446621542738,100619693598,18049713805,501737269]
    | 9 => ![1414756587874,100557674335,17298257364,512323440]
    | 10 => ![1530204781967,101326510528,18485418381,478332902]
    | 12 => ![1403783486056,100557674335,20640672392,516139708]
    | 13 => ![1578271818384,100557674335,17298257364,503807258]
    | 15 => ![1461830990937,100557674335,17298257364,503807258]
    | 16 => ![1625061827663,103370422689,18912306176,468370357]
    | 17 => ![1578271818384,100557674335,17298257364,503807258]
    | 18 => ![1750384240744,103305403314,22982702030,430772698]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772199,80772199,89686247,80772199,80772199,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,133179726,129410489,154348225,174072210],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,133179726,129410489,154348225,174072210],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,133179726,129410489,154348225,174072210],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,112399742,112399742,124804219,112399742,112399742,181288125,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,77621535,133179726,129410489,155761175,174072210],[3520882,3520882,3520882,3520882,3520882,3500381,3500381,3134283,3500381,3500381,2099547,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5158507,2924208,3006982,2475099,2186703]⟩,
⟨49888,100573650031,12908370507,0,0,0,0,[115677619,115677619,115677619,115677619,115677619,115668386,115668386,128433591,115668386,115668386,170456466,113187170,202924354,212608332,212608332,212608332,113187170,113187170,113187170,113187170,78374405,133222906,130296243,155907201,174072210],[3389823,3389823,3389823,3389823,3389823,3390081,3390081,3032663,3390081,3390081,2230374,3473002,1838221,1758472,1758472,1758472,3473002,3473002,3473002,3473002,5106428,2923260,2987530,2472667,2186703]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570,113129570,113129570,113129570,113129570,113514862,113514862,126042404,113514862,113514862,182092722,110535381,207533203,207533203,207533203,207533203,110485303,110485303,110485303,110485303,77878382,133179726,129410489,155810993,174072210],[3475005,3475005,3475005,3475005,3475005,3461608,3461608,3099615,3461608,3461608,2089829,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5140740,2924208,3006982,2474269,2186703]⟩,
⟨58946,101280149002,18476056397,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,121317173,121317173,134672143,121317173,121317173,187722353,114657999,215371105,215371105,202924354,202924354,114657999,114657999,114657999,114657999,79675494,133715012,130778425,156159559,174072210],[3202684,3202684,3202684,3202684,3202684,3231918,3231918,2891434,3231918,3231918,2021834,3421861,1735720,1735720,1838221,1838221,3421861,3421861,3421861,3421861,5016425,2912453,2976941,2468464,2186703]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[112252109,112252109,112252109,112252109,112252109,112773262,112773262,125218960,112773262,112773262,181557632,112278053,230109174,230109174,230109174,230109174,112278053,112278053,112278053,112278053,77707568,133179726,133350635,155777862,174072210],[3505515,3505515,3505515,3505515,3505515,3487394,3487394,3122671,3487394,3487394,2096292,3504613,1614350,1614350,1614350,1614350,3504613,3504613,3504613,3504613,5152556,2924208,2920455,2474821,2186703]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115170480,115170480,126204920,115170480,115170480,190066274,110535381,170456466,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80423730,133179726,129410489,156304685,174072210],[3095064,3095064,3095064,3095064,3095064,3404041,3404041,3095064,3404041,3404041,1993523,3565206,2230374,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4964857,2924208,3006982,2466047,2186703]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115170480,115170480,126204920,115170480,115170480,170456466,110535381,207533203,207533203,207533203,202924354,110485302,110485302,110485302,110485302,78611162,133179726,129410489,155953122,174072210],[3355769,3355769,3355769,3355769,3355769,3404041,3404041,3095064,3404041,3404041,2230374,3565206,1800266,1800266,1800266,1838221,3566948,3566948,3566948,3566948,5090050,2924208,3006982,2471902,2186703]⟩,
⟨48940,103323141712,12710625155,0,0,0,0,[129946410,129946410,129946410,129946410,129946410,127727878,127727878,137983401,127727878,127727878,170456466,116289805,218436255,202924354,218436255,218436255,116289805,116289805,116289805,116289805,81152077,135138042,131313380,156445955,174072210],[2995213,2995213,2995213,2995213,2995213,3052422,3052422,2818718,3052422,3052422,2230374,3372682,1710478,1838221,1710478,1710478,3372682,3372682,3372682,3372682,4921538,2881203,2965194,2463695,2186703]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115170480,115170480,126204920,115170480,115170480,190066274,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80423730,133179726,129410489,156304685,174072210],[3095064,3095064,3095064,3095064,3095064,3404041,3404041,3095064,3404041,3404041,1993523,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4964857,2924208,3006982,2466047,2186703]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,133800756,133800756,151228333,133800756,133800756,198459029,122730139,245926580,202924354,245926580,245926580,122730139,122730139,122730139,122730139,83102897,135092773,136111220,156824334,174072210],[2775142,2775142,2775142,2775142,2775142,2910570,2910570,2550585,2910570,2910570,1892154,3192356,1484092,1838221,1484092,1484092,3192356,3192356,3192356,3192356,4805511,2882197,2859831,2457394,2186703]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[107498308,107498308,107498308,107498308,107498308,108755513,108755513,120757810,108755513,108755513,178658690,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,76782157,133179726,129410489,155598370,174072210],[3670807,3670807,3670807,3670807,3670807,3627093,3627093,3247580,3627093,3627093,2131306,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5216572,2924208,3006982,2477810,2186703]⟩]
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg mn ≤ 112795633321271402 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 ![5000000000000,1490000000000,0,0] 112795633321271402 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_17_1_0_0 112795633321271402 ≤ 115178702390710585 := by decide +kernel
end p_23_17_1_0_0_v

namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489608889794,0,0,331356946],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264884341859,11894158908,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054576038463,115430803227,8752942936,487817696],
![10180574191,158244120,4677938838,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8273298,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,183289852306,82346328332,1377612578],
![6704204999172,232501107068,0,0],
![41635789911779,0,0,108589831],
![0,630470086690,20101234025,0],
![21968608015349,216527672929,28731290432,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1344334072403,100557674335,17298256837,536815433]
  | some i => match i.val with
    | 1 => ![440665755581,127941038018,17328277830,406539099]
    | 3 => ![440665755581,127941038018,17328277830,406539099]
    | 4 => ![440665755581,127941038018,17328277830,406539099]
    | 5 => ![1398256552619,100557674335,17298256837,518061909]
    | 7 => ![1446621345923,100619693598,18049714178,501737269]
    | 9 => ![1414756391058,100557674335,17298256837,512323440]
    | 10 => ![1530204585152,101326510528,18485418381,478332693]
    | 12 => ![1403783437097,100557674335,20591386623,516139708]
    | 13 => ![1578271952777,100557674335,17298256837,503807049]
    | 15 => ![1461831125331,100557674335,17298256837,503807049]
    | 16 => ![1625061593856,102918175151,18912316697,468370148]
    | 17 => ![1578271952777,100557674335,17298256837,503807049]
    | 18 => ![1750384370049,103305403314,22525329420,430772799]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772199,80772199,89686247,80772199,80772199,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,137165290,133283254,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946600,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772198,80772198,89686247,80772198,80772198,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998932,97998932,97998932,70336738,137165291,133283254,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,127882704001,17319407027,135946601,2863447,100334165,3946940,[74388450,74388450,74388450,74388450,74388450,80772199,80772199,89686247,80772199,80772199,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,137165290,133283254,159592557,179897305],[5386049,5386049,5386049,5386049,5386049,4944131,4944131,4438339,4944131,4944131,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160,111810160,111810160,111810160,111810160,112399742,112399742,124804219,112399742,112399742,181288125,110535381,207533203,207533203,207533203,207533203,110485303,110485303,110485303,110485303,77621535,137165291,133283254,161005508,179897305],[3520882,3520882,3520882,3520882,3520882,3500381,3500381,3134283,3500381,3500381,2099547,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5158507,2836684,2921935,2387763,2116346]⟩,
⟨49888,100573650031,12908370507,0,0,0,0,[115677619,115677619,115677619,115677619,115677619,115668386,115668386,128433591,115668386,115668386,170456466,113187170,202924354,212608332,212608332,212608332,113187170,113187170,113187170,113187170,78374405,137216743,134169008,161151533,179897305],[3389823,3389823,3389823,3389823,3389823,3390081,3390081,3032663,3390081,3390081,2230374,3473002,1838221,1758472,1758472,1758472,3473002,3473002,3473002,3473002,5106428,2835554,2902483,2385332,2116346]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570,113129570,113129570,113129570,113129570,113514862,113514862,126042404,113514862,113514862,182092722,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,77878382,137165290,133283254,161055325,179897305],[3475005,3475005,3475005,3475005,3475005,3461608,3461608,3099615,3461608,3461608,2089829,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5140740,2836684,2921935,2386934,2116346]⟩,
⟨58946,101280149002,18476056397,0,0,0,0,[122361264,122361264,122361264,122361264,122361264,121317173,121317173,134672143,121317173,121317173,187722353,114657999,215371105,215371105,202924354,202924354,114657999,114657999,114657999,114657999,79675494,137803131,134651190,161403891,179897305],[3202684,3202684,3202684,3202684,3202684,3231918,3231918,2891434,3231918,3231918,2021834,3421861,1735720,1735720,1838221,1838221,3421861,3421861,3421861,3421861,5016425,2822676,2891894,2381129,2116346]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[112252109,112252109,112252109,112252109,112252109,112773262,112773262,125218960,112773262,112773262,181557632,112278053,229776223,229776223,229776223,229776223,112278053,112278053,112278053,112278053,77707568,137165290,137165290,161022195,179897305],[3505515,3505515,3505515,3505515,3505515,3487394,3487394,3122671,3487394,3487394,2096292,3504613,1617092,1617092,1617092,1617092,3504613,3504613,3504613,3504613,5152556,2836684,2836684,2387486,2116346]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115170480,115170480,126204920,115170480,115170480,190066274,110535381,170456466,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80423730,137165290,133283254,161549018,179897305],[3095064,3095064,3095064,3095064,3095064,3404041,3404041,3095064,3404041,3404041,1993523,3565206,2230374,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4964857,2836684,2921935,2378712,2116346]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832,116893832,116893832,116893832,116893832,115170480,115170480,126204920,115170480,115170480,170456466,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,78611162,137165291,133283254,161197455,179897305],[3355769,3355769,3355769,3355769,3355769,3404041,3404041,3095064,3404041,3404041,2230374,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5090050,2836684,2921935,2384567,2116346]⟩,
⟨48940,102871097617,12804655307,0,0,0,0,[129946410,129946410,129946410,129946410,129946410,127727878,127727878,137983401,127727878,127727878,170456466,116289805,218436255,202924354,218436255,218436255,116289805,116289805,116289805,116289805,81152077,139123606,135186145,161690287,179897305],[2995213,2995213,2995213,2995213,2995213,3052422,3052422,2818718,3052422,3052422,2230374,3372682,1710478,1838221,1710478,1710478,3372682,3372682,3372682,3372682,4921538,2793678,2880146,2376360,2116346]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920,126204920,126204920,126204920,126204920,115170480,115170480,126204920,115170480,115170480,190066274,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,80423730,137165290,133283254,161549018,179897305],[3095064,3095064,3095064,3095064,3095064,3404041,3404041,3095064,3404041,3404041,1993523,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4964857,2836684,2921935,2378712,2116346]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696,139967696,139967696,139967696,139967696,133800756,133800756,151228333,133800756,133800756,198459029,122730139,242837525,202924354,202924354,242837525,122730139,122730139,122730139,122730139,83102897,139444857,139444857,162068666,179897305],[2775142,2775142,2775142,2775142,2775142,2910570,2910570,2550585,2910570,2910570,1892154,3192356,1509531,1838221,1838221,1509531,3192356,3192356,3192356,3192356,4805511,2786624,2786624,2370058,2116346]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[107498308,107498308,107498308,107498308,107498308,108755513,108755513,120757810,108755513,108755513,178658690,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,76782157,137165291,133283254,160842703,179897305],[3670807,3670807,3670807,3670807,3670807,3627093,3627093,3247580,3627093,3627093,2131306,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5216572,2836684,2921935,2390475,2116346]⟩]
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg mn ≤ 114933984308208748 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 ![5000000000000,1490000000000,0,0] 114933984308208748 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_1_1_0_0 114933984308208748 ≤ 117293900714726358 := by decide +kernel
end p_23_1_1_0_0_v

namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30142003420,0,0,545502254],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136698945402,0,0,0],
![0,0,0,146751476],
![77695305835,22931174423,0,0],
![0,0,0,0],
![0,0,0,0],
![2393146782997,119038675782,6756056145,0],
![9001823800,213257762,2484505712,433070661],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,22885807,0,0],
![0,0,0,0],
![0,0,0,0],
![1440147002277,191308451204,82935273171,338098357],
![4976962609066,185107875060,0,929791393],
![41626062180798,0,0,140374396],
![0,680738350350,43029896149,0],
![21283517133019,201814749733,3842703406,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761504949846,90399099523,17616971317,611393622]
  | some i => match i.val with
    | 1 => ![440665989386,126528812748,17646991783,407046737]
    | 3 => ![440665989386,126528812748,17646991783,407046737]
    | 4 => ![440665989386,126528812748,17646991783,407046737]
    | 5 => ![757384709964,89978698493,17616971317,645834507]
    | 7 => ![894529002832,92882547941,19560335449,529408830]
    | 9 => ![729975509691,92731498567,17641224467,635016613]
    | 10 => ![829017132451,96865398720,19472700987,566257590]
    | 12 => ![688213792358,89777329696,19321415059,668376168]
    | 13 => ![1039102468559,91537709348,17616971317,561861797]
    | 15 => ![840821223608,91537709348,17616971317,561861797]
    | 16 => ![664703490888,90658212315,17616971317,688922985]
    | 17 => ![835597395359,91537709348,17641754150,561861797]
    | 18 => ![681872539759,89732078911,20485646642,673441527]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098202,58098202,58098202,58098202,58098202,64916922,64916922,51418412,73219290,73219290,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830613,92830613,92830613,70336739,133179726,129410489,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨66736,126471114018,17637977607,135946600,2863447,100334165,3946940,[58098201,58098201,58098201,58098201,58098201,64916922,64916922,51418411,73219290,73219290,150110424,92886179,181365739,181365739,181365739,181365739,92886179,92830612,92830612,92830612,70336738,133179726,129410489,154348225,174072210],[6952844,6952844,6952844,6952844,6952844,6202865,6202865,7885171,5479121,5479121,2569202,4276714,2098610,2098610,2098610,2098610,4276714,4279521,4279521,4279521,5708590,2924208,3006982,2498629,2186703]⟩,
⟨53888,89937441756,17419284519,0,0,0,0,[93462160,93462160,93462160,93462160,93462160,91163937,91163937,72923522,103842346,103842346,164084864,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,74797713,133179726,129410489,155213470,174072210],[4247622,4247622,4247622,4247622,4247622,4363702,4363702,5502666,3798636,3798636,2336482,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5353846,2924208,3006982,2484220,2186703]⟩,
⟨49888,92839984914,14583854653,0,0,0,0,[110385909,110385909,110385909,110385909,110385909,110194924,110194924,83214991,118497292,118497292,170772461,103542993,194492918,194492918,194492918,194492918,103542993,103542993,103542993,103542993,76932553,135373172,131701553,155627541,174072210],[3570403,3570403,3570403,3570403,3570403,3577044,3577044,4798844,3310873,3310873,2226558,3811291,1940057,1940057,1940057,1940057,3811291,3811291,3811291,3811291,5206168,2876039,2956669,2477324,2186703]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828,90079828,90079828,90079828,90079828,92611081,92611081,70866698,100913450,100913450,162748300,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,74371049,133179726,129410489,155130715,174072210],[4418459,4418459,4418459,4418459,4418459,4290609,4290609,5666402,3922451,3922451,2358740,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5387434,2924208,3006982,2485598,2186703]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664,102301664,102301664,102301664,102301664,103194455,103194455,78298896,111496824,111496824,167577887,103130960,193718965,193718965,193718965,193718965,103130960,103130960,103130960,103130960,75912769,135398510,131566476,155429745,174072210],[3863766,3863766,3863766,3863766,3863766,3826025,3826025,5111651,3531776,3531776,2278312,3828709,1949405,1949405,1949405,1949405,3828709,3828709,3828709,3828709,5276711,2875483,2959636,2480618,2186703]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367,84926367,84926367,84926367,84926367,88148495,88148496,67732837,96450864,96450864,160711856,99386702,192879317,192879317,192879317,192879317,99386702,99386702,99386702,99386702,73720968,133211231,131419934,155004626,174072210],[4697058,4697058,4697058,4697058,4697058,4516009,4516009,5939614,4111101,4111101,2392654,3986992,1959547,1959547,1959547,1959547,3986992,3986992,3986992,3986992,5439185,2923516,2962854,2487698,2186703]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474,128226474,128226474,128226474,128226474,103897647,103897647,94063983,118977329,118977329,177822348,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,79183045,133179726,129410489,156064044,174072210],[3038462,3038462,3038462,3038462,3038462,3796298,3796298,4217225,3297433,3297433,2141408,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5050490,2924208,3006982,2470055,2186703]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322,103758322,103758322,103758322,103758322,103897647,103897647,79184701,112758201,112758201,168153500,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,76096518,133179726,129410489,155465385,174072210],[3802188,3802188,3802188,3802188,3802188,3796298,3796298,5050375,3487918,3487918,2268726,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5264001,2924208,3006982,2480025,2186703]⟩,
⟨48940,90616649900,15353715437,0,0,0,0,[82025184,82025184,82025184,82025184,82025184,85636245,85636245,65968603,93938614,93938614,159565423,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,73354999,133179726,129410489,154933643,174072210],[4869609,4869609,4869609,4869609,4869609,4654838,4654838,6099753,4223557,4223557,2411746,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5468318,2924208,3006982,2488880,2186703]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720,103113720,103113720,103113720,103113720,103897647,103897647,78792714,112200015,112200015,167898779,96609711,181365739,181365739,181365739,181365739,96609711,96554423,96554423,96554423,76015205,133179726,129410489,155449613,174072210],[3829438,3829438,3829438,3829438,3829438,3796298,3796298,5077491,3507326,3507326,2272968,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5269625,2924208,3006982,2480287,2186703]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844,84143844,84143844,84143844,84143844,87470877,87470877,67256978,95773246,95773246,160402633,99195474,200742204,200742204,200742204,200742204,99195474,99195474,99195474,99195474,73622257,133179726,132792231,154985480,174072210],[4743600,4743600,4743600,4743600,4743600,4550234,4550234,5982808,4139746,4139746,2397803,3995076,1864577,1864577,1864577,1864577,3995076,3995076,3995076,3995076,5447043,2924208,2932718,2488017,2186703]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601,93970601,93970601,93970601,93970601,95980257,95980257,73232709,104282625,104282625,164285780,96609711,181365739,181365739,181365739,181365739,96609711,96554422,96554422,96554422,74861850,133179726,129410489,155225910,174072210],[4221941,4221941,4221941,4221941,4221941,4130995,4130995,5478053,3782618,3782618,2333136,4104386,2098610,2098610,2098610,2098610,4104386,4106723,4106723,4106723,5349409,2924208,3006982,2484013,2186703]⟩]
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg mn ≤ 104012468568771534 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 ![5000000000000,1490000000000,0,0] 104012468568771534 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_23_7_0_0 104012468568771534 ≤ 106396899414539915 := by decide +kernel
end p_23_23_7_0_0_v

namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233993007676,0,0,443147619],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![544056092247,16953305015,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2031020170194,22299601863,13983006396,477141889],
![10180574192,93341271187,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8273298,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268760769812,183289852306,0,447655849],
![6704204999172,232501107068,82346328332,1038546560],
![0,0,0,0],
![41635789911779,846997759616,44882730133,0],
![21968608015348,0,3949794326,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1088718190283,95446702525,16746132213,528622908]
  | some i => match i.val with
    | 1 => ![440665755580,130387508713,16776153206,407709847]
    | 3 => ![440665755580,130387508713,16776153206,407709847]
    | 4 => ![440665755580,130387508713,16776153206,407709847]
    | 5 => ![1119084755661,95446702525,16746132213,518061909]
    | 7 => ![1215744788378,97004485724,17811521177,491096367]
    | 9 => ![1135584925308,96568117948,16832415582,513121202]
    | 10 => ![1173517173686,102199379859,18292244853,500038773]
    | 12 => ![1088718227054,95446702525,17677766007,528622908]
    | 13 => ![1378508174473,95446702525,16746132213,514482855]
    | 15 => ![1109179288287,95446702525,16746132213,521506827]
    | 16 => ![1157016465663,95850978743,17022622292,508413533]
    | 17 => ![1198454354071,95446702525,16770915573,514482855]
    | 18 => ![1207368001411,95898113415,18013973103,490557796]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,137165291,133283254,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946601,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998933,97998933,97998933,70336738,137165290,133283254,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨66736,130328074157,16767530775,135946600,2863447,100334165,3946940,[64841802,64841802,64841802,64841802,64841802,82364171,82364171,91453910,82364171,82364171,158467783,98049289,207533203,207533203,207533203,207533203,98049289,97998932,97998932,97998932,70336738,137165290,133283254,159592557,179897305],[6210577,6210577,6210577,6210577,6210577,4849447,4849447,4349056,4849447,4849447,2430025,4043530,1800266,1800266,1800266,1800266,4043530,4045658,4045658,4045658,5708590,2836684,2921935,2411294,2116346]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850,107555850,107555850,107555850,107555850,112399742,112399742,122176627,112399742,112399742,180139463,110535381,202924354,207533203,207533203,207533203,110485302,110485302,110485302,110485302,77254855,137165290,133283254,160934387,179897305],[3668806,3668806,3668806,3668806,3668806,3500381,3500381,3207854,3500381,3500381,2113421,3565206,1838221,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5183873,2836684,2921935,2388948,2116346]⟩,
⟨49888,96960068451,13691246227,0,0,0,0,[116845898,116845898,116845898,116845898,116845898,118932298,118932298,129949688,118932298,118932298,184852923,114315912,214728537,214728537,214728537,214728537,114315912,114315912,114315912,114315912,78759504,138457656,134539043,161226227,179897305],[3357112,3357112,3357112,3357112,3357112,3298694,3298694,2995141,3298694,3298694,2056491,3433755,1741012,1741012,1741012,1741012,3433755,3433755,3433755,3433755,5079788,2808303,2894357,2384088,2116346]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679,109141679,109141679,109141679,109141679,113514862,113514862,122629194,113514862,113514862,180944060,110708331,207952134,207952134,207952134,170456466,110708331,110708331,110708331,110708331,77511702,137240535,133356369,160984205,179897305],[3613666,3613666,3613666,3613666,3613666,3461608,3461608,3195183,3461608,3461608,2103703,3559193,1796816,1796816,1796816,2230374,3559193,3559193,3559193,3559193,5166105,2835031,2920329,2388118,2116346]⟩,
⟨58946,102152625674,18282969768,0,0,0,0,[112787364,112787364,112787364,112787364,112787364,116078427,116078427,128888885,116078427,116078427,182793759,113042493,202924354,217795359,217795359,217795359,113042493,113042493,113042493,113042493,78102169,139008493,135074291,161098731,179897305],[3486904,3486904,3486904,3486904,3486904,3378600,3378600,3019915,3378600,3378600,2081362,3478033,1838221,1715756,1715756,1715756,3478033,3478033,3478033,3478033,5125260,2796206,2882603,2386211,2116346]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[104637303,104637303,104637303,104637303,104637303,110347485,110347485,122525473,110347485,110347485,170456466,110535381,213825194,213825194,213825194,213825194,110485302,110485302,110485302,110485302,76782157,137165290,134381385,160842703,179897305],[3770286,3770286,3770286,3770286,3770286,3571740,3571740,3198087,3571740,3571740,2230374,3565206,1748451,1748451,1748451,1748451,3566948,3566948,3566948,3566948,5216572,2836684,2897819,2390475,2116346]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627,122176627,122176627,122176627,122176627,113095932,113095932,122176627,113095932,113095932,192789809,110535381,207533203,207533203,207533203,207533203,110485303,110485303,110485303,110485303,81293147,137165291,133283254,161717649,179897305],[3207854,3207854,3207854,3207854,3207854,3476175,3476175,3207854,3476175,3476175,1960628,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,4913147,2836684,2921935,2375904,2116346]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832,106603832,106603832,106603832,106603832,111730305,111730305,122176627,111730305,111730305,170456466,110535381,207533203,207533203,207533203,207533203,110485303,110485303,110485303,110485303,77100663,137165290,133283254,160904480,179897305],[3701908,3701908,3701908,3701908,3701908,3523658,3523658,3207854,3523658,3523658,2230374,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5194539,2836684,2921935,2389446,2116346]⟩,
⟨48940,95807080373,14274048717,0,0,0,0,[111201476,111201476,111201476,111201476,111201476,114963266,114963266,124193893,114963266,114963266,181989132,111479423,209400538,202924354,209400538,209400538,111479423,111479423,111479423,111479423,77845314,137500686,133609157,161048912,179897305],[3542046,3542046,3542046,3542046,3542046,3411246,3411246,3151372,3411246,3411246,2091080,3532381,1784889,1838221,1784889,1784889,3532381,3532381,3532381,3532381,5143028,2829318,2914778,2387041,2116346]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120,115184120,115184120,115184120,115184120,113095931,113095932,122176627,113095932,113095932,184009793,110535381,207533203,207533203,207533203,207533203,110485302,110485302,110485302,110485302,78490356,137165290,133283254,161174023,179897305],[3403640,3403640,3403640,3403640,3403640,3476175,3476175,3207854,3476175,3476175,2066675,3565206,1800266,1800266,1800266,1800266,3566948,3566948,3566948,3566948,5098407,2836684,2921935,2384957,2116346]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796,116040796,116040796,116040796,116040796,118366168,118366168,131429101,118366168,118366168,184444441,114063300,216097993,202924354,202924354,216097993,114063300,114063300,114063300,114063300,78629107,137539789,134778052,161200935,179897305],[3379654,3379654,3379654,3379654,3379654,3314545,3314545,2962652,3314545,3314545,2061425,3442539,1729734,1838221,1838221,1729734,3442539,3442539,3442539,3442539,5088809,2828460,2889108,2384509,2116346]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[104637303,104637303,104637303,104637303,104637303,110347485,110347485,122176627,110347485,110347485,178658690,110535381,207533203,202924354,202924354,207533203,110485302,110485302,110485302,110485302,76782157,137165290,133283254,160842703,179897305],[3770286,3770286,3770286,3770286,3770286,3571740,3571740,3207854,3571740,3571740,2131306,3565206,1800266,1838221,1838221,1800266,3566948,3566948,3566948,3566948,5216572,2836684,2921935,2390475,2116346]⟩]
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg mn ≤ 112068515165286779 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 ![5000000000000,1490000000000,0,0] 112068515165286779 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_3_1_0_0 112068515165286779 ≤ 114428692850629016 := by decide +kernel
end p_23_3_1_0_0_v
end
end Band78A1.Early80

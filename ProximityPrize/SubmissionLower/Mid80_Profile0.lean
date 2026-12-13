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
def p_0_0_0_0_0 : Profile := ⟨HS0, ML0, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = (73011872846133 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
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
def p_10_0_0_0_0 : Profile := ⟨HS1, ML3, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_10_0_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 0) i k = p_10_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_seedLimit_eq : p_10_0_0_0_0.seedLimit = (66606687107886 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0.history p_10_0_0_0_0_seedTab p_10_0_0_0_0_seedRun]; decide +kernel
private def p_10_0_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 2) i k = p_10_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 2) p_10_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_pointLimit_eq : p_10_0_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 2) (fun _ => p_10_0_0_0_0.initialMass) p_10_0_0_0_0_pointTab p_10_0_0_0_0_pointRun]; decide +kernel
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
private def p_11_0_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 0) i k = p_11_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_seedLimit_eq : p_11_0_0_0_0.seedLimit = (66153026822466 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0.history p_11_0_0_0_0_seedTab p_11_0_0_0_0_seedRun]; decide +kernel
private def p_11_0_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 2) i k = p_11_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 2) p_11_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_pointLimit_eq : p_11_0_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 2) (fun _ => p_11_0_0_0_0.initialMass) p_11_0_0_0_0_pointTab p_11_0_0_0_0_pointRun]; decide +kernel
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
def p_11_11_10_0_0 : Profile := ⟨HS3, ML7, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_11_11_10_0_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 0) i k = p_11_11_10_0_0_seedTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_seedLimit_eq : p_11_11_10_0_0.seedLimit = (55426762755542 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0.history p_11_11_10_0_0_seedTab p_11_11_10_0_0_seedRun]; decide +kernel
private def p_11_11_10_0_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 2) i k = p_11_11_10_0_0_pointTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 2) p_11_11_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_pointLimit_eq : p_11_11_10_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 2) (fun _ => p_11_11_10_0_0.initialMass) p_11_11_10_0_0_pointTab p_11_11_10_0_0_pointRun]; decide +kernel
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
private def p_11_1_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 0) i k = p_11_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_seedLimit_eq : p_11_1_0_0_0.seedLimit = (65760367185594 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0.history p_11_1_0_0_0_seedTab p_11_1_0_0_0_seedRun]; decide +kernel
private def p_11_1_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 2) i k = p_11_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 2) p_11_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_pointLimit_eq : p_11_1_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 2) (fun _ => p_11_1_0_0_0.initialMass) p_11_1_0_0_0_pointTab p_11_1_0_0_0_pointRun]; decide +kernel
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
private def p_11_1_1_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 0) i k = p_11_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_seedLimit_eq : p_11_1_1_0_0.seedLimit = (65604020985534 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0.history p_11_1_1_0_0_seedTab p_11_1_1_0_0_seedRun]; decide +kernel
private def p_11_1_1_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 2) i k = p_11_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 2) p_11_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_pointLimit_eq : p_11_1_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 2) (fun _ => p_11_1_1_0_0.initialMass) p_11_1_1_0_0_pointTab p_11_1_1_0_0_pointRun]; decide +kernel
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
def p_11_3_1_0_0 : Profile := ⟨HS6, ML12, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_11_3_1_0_0_seedTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 0) i k = p_11_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_seedLimit_eq : p_11_3_1_0_0.seedLimit = (61550494776984 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0.history p_11_3_1_0_0_seedTab p_11_3_1_0_0_seedRun]; decide +kernel
private def p_11_3_1_0_0_pointTab (i : ℕ) : Mass := ML14.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 2) i k = p_11_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 2) p_11_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_pointLimit_eq : p_11_3_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 2) (fun _ => p_11_3_1_0_0.initialMass) p_11_3_1_0_0_pointTab p_11_3_1_0_0_pointRun]; decide +kernel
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
def p_11_8_8_0_0 : Profile := ⟨HS7, ML15, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_11_8_8_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 0) i k = p_11_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_seedLimit_eq : p_11_8_8_0_0.seedLimit = (63513547786362 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0.history p_11_8_8_0_0_seedTab p_11_8_8_0_0_seedRun]; decide +kernel
private def p_11_8_8_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 2) i k = p_11_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 2) p_11_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_pointLimit_eq : p_11_8_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 2) (fun _ => p_11_8_8_0_0.initialMass) p_11_8_8_0_0_pointTab p_11_8_8_0_0_pointRun]; decide +kernel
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
private def p_11_9_1_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 0) i k = p_11_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_seedLimit_eq : p_11_9_1_0_0.seedLimit = (64612673208032 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0.history p_11_9_1_0_0_seedTab p_11_9_1_0_0_seedRun]; decide +kernel
private def p_11_9_1_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 2) i k = p_11_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 2) p_11_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_pointLimit_eq : p_11_9_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 2) (fun _ => p_11_9_1_0_0.initialMass) p_11_9_1_0_0_pointTab p_11_9_1_0_0_pointRun]; decide +kernel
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
private def p_11_9_8_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 0) i k = p_11_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_seedLimit_eq : p_11_9_8_0_0.seedLimit = (63120888149490 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0.history p_11_9_8_0_0_seedTab p_11_9_8_0_0_seedRun]; decide +kernel
private def p_11_9_8_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 2) i k = p_11_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 2) p_11_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_pointLimit_eq : p_11_9_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 2) (fun _ => p_11_9_8_0_0.initialMass) p_11_9_8_0_0_pointTab p_11_9_8_0_0_pointRun]; decide +kernel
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
private def p_11_9_9_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 0) i k = p_11_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_seedLimit_eq : p_11_9_9_0_0.seedLimit = (62964541949430 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0.history p_11_9_9_0_0_seedTab p_11_9_9_0_0_seedRun]; decide +kernel
private def p_11_9_9_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 2) i k = p_11_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 2) p_11_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_pointLimit_eq : p_11_9_9_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 2) (fun _ => p_11_9_9_0_0.initialMass) p_11_9_9_0_0_pointTab p_11_9_9_0_0_pointRun]; decide +kernel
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
def p_15_0_0_0_0 : Profile := ⟨HS11, ML21, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_0_0_0_0_seedTab (i : ℕ) : Mass := ML22.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 0) i k = p_15_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_seedLimit_eq : p_15_0_0_0_0.seedLimit = (65735935689295 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0.history p_15_0_0_0_0_seedTab p_15_0_0_0_0_seedRun]; decide +kernel
private def p_15_0_0_0_0_pointTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 2) i k = p_15_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 2) p_15_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_pointLimit_eq : p_15_0_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 2) (fun _ => p_15_0_0_0_0.initialMass) p_15_0_0_0_0_pointTab p_15_0_0_0_0_pointRun]; decide +kernel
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
def p_15_11_11_0_0 : Profile := ⟨HS12, ML24, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_15_11_11_0_0_seedTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 0) i k = p_15_11_11_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_seedLimit_eq : p_15_11_11_0_0.seedLimit = (54664497762514 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0.history p_15_11_11_0_0_seedTab p_15_11_11_0_0_seedRun]; decide +kernel
private def p_15_11_11_0_0_pointTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 2) i k = p_15_11_11_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 2) p_15_11_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_pointLimit_eq : p_15_11_11_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 2) (fun _ => p_15_11_11_0_0.initialMass) p_15_11_11_0_0_pointTab p_15_11_11_0_0_pointRun]; decide +kernel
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
def p_15_11_1_0_0 : Profile := ⟨HS13, ML27, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_11_1_0_0_seedTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 0) i k = p_15_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_seedLimit_eq : p_15_11_1_0_0.seedLimit = (60064247385485 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0.history p_15_11_1_0_0_seedTab p_15_11_1_0_0_seedRun]; decide +kernel
private def p_15_11_1_0_0_pointTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 2) i k = p_15_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 2) p_15_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_pointLimit_eq : p_15_11_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 2) (fun _ => p_15_11_1_0_0.initialMass) p_15_11_1_0_0_pointTab p_15_11_1_0_0_pointRun]; decide +kernel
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
def p_15_11_8_0_0 : Profile := ⟨HS14, ML30, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_15_11_8_0_0_seedTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 0) i k = p_15_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_seedLimit_eq : p_15_11_8_0_0.seedLimit = (58643422346024 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0.history p_15_11_8_0_0_seedTab p_15_11_8_0_0_seedRun]; decide +kernel
private def p_15_11_8_0_0_pointTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 2) i k = p_15_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 2) p_15_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_pointLimit_eq : p_15_11_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 2) (fun _ => p_15_11_8_0_0.initialMass) p_15_11_8_0_0_pointTab p_15_11_8_0_0_pointRun]; decide +kernel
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
def p_15_15_15_0_0 : Profile := ⟨HS15, ML33, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = (53672688697404 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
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
def p_15_15_6_0_0 : Profile := ⟨HS16, ML36, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_15_6_0_0_seedTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 0) i k = p_15_15_6_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_seedLimit_eq : p_15_15_6_0_0.seedLimit = (55501626611663 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0.history p_15_15_6_0_0_seedTab p_15_15_6_0_0_seedRun]; decide +kernel
private def p_15_15_6_0_0_pointTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 2) i k = p_15_15_6_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 2) p_15_15_6_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_pointLimit_eq : p_15_15_6_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 2) (fun _ => p_15_15_6_0_0.initialMass) p_15_15_6_0_0_pointTab p_15_15_6_0_0_pointRun]; decide +kernel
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
def p_15_3_0_0_0 : Profile := ⟨HS17, ML39, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_3_0_0_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 0) i k = p_15_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_seedLimit_eq : p_15_3_0_0_0.seedLimit = (61289749843873 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0.history p_15_3_0_0_0_seedTab p_15_3_0_0_0_seedRun]; decide +kernel
private def p_15_3_0_0_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 2) i k = p_15_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 2) p_15_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_pointLimit_eq : p_15_3_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 2) (fun _ => p_15_3_0_0_0.initialMass) p_15_3_0_0_0_pointTab p_15_3_0_0_0_pointRun]; decide +kernel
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
private def p_15_3_1_0_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 0) i k = p_15_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_seedLimit_eq : p_15_3_1_0_0.seedLimit = (61133403643813 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0.history p_15_3_1_0_0_seedTab p_15_3_1_0_0_seedRun]; decide +kernel
private def p_15_3_1_0_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 2) i k = p_15_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 2) p_15_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_pointLimit_eq : p_15_3_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 2) (fun _ => p_15_3_1_0_0.initialMass) p_15_3_1_0_0_pointTab p_15_3_1_0_0_pointRun]; decide +kernel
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
def p_15_3_2_0_0 : Profile := ⟨HS19, ML43, [], [], ![0, 0, 0, 0], 0, 0, 257, 7282⟩
private def p_15_3_2_0_0_seedTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 0) i k = p_15_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_seedLimit_eq : p_15_3_2_0_0.seedLimit = (57467171460423 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0.history p_15_3_2_0_0_seedTab p_15_3_2_0_0_seedRun]; decide +kernel
private def p_15_3_2_0_0_pointTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 2) i k = p_15_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 2) p_15_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_pointLimit_eq : p_15_3_2_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 2) (fun _ => p_15_3_2_0_0.initialMass) p_15_3_2_0_0_pointTab p_15_3_2_0_0_pointRun]; decide +kernel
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
def p_15_8_8_0_0 : Profile := ⟨HS20, ML46, [], [], ![0, 0, 0, 0], 0, 0, 257, 7127⟩
private def p_15_8_8_0_0_seedTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 0) i k = p_15_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_seedLimit_eq : p_15_8_8_0_0.seedLimit = (63089608191446 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0.history p_15_8_8_0_0_seedTab p_15_8_8_0_0_seedRun]; decide +kernel
private def p_15_8_8_0_0_pointTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 2) i k = p_15_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 2) p_15_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_pointLimit_eq : p_15_8_8_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 2) (fun _ => p_15_8_8_0_0.initialMass) p_15_8_8_0_0_pointTab p_15_8_8_0_0_pointRun]; decide +kernel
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
private def p_15_9_8_0_0_seedTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 0) i k = p_15_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_seedLimit_eq : p_15_9_8_0_0.seedLimit = (62696948554574 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0.history p_15_9_8_0_0_seedTab p_15_9_8_0_0_seedRun]; decide +kernel
private def p_15_9_8_0_0_pointTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 2) i k = p_15_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 2) p_15_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_pointLimit_eq : p_15_9_8_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 2) (fun _ => p_15_9_8_0_0.initialMass) p_15_9_8_0_0_pointTab p_15_9_8_0_0_pointRun]; decide +kernel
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
def p_16_0_0_0_0 : Profile := ⟨HS22, ML50, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = (72923258218717 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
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
def p_16_16_0_0_0 : Profile := ⟨HS23, ML53, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = (72870154080245 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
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
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = (72469597933297 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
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
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = (72416493794825 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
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
def p_17_16_16_0_0 : Profile := ⟨HS26, ML58, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = (72416493794825 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ML60.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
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
def p_18_16_16_0_0 : Profile := ⟨HS27, ML61, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = (67936433609267 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]; decide +kernel
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]; decide +kernel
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
def p_19_0_0_0_0 : Profile := ⟨HS28, ML64, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = (67535877462319 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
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
def p_19_16_0_0_0 : Profile := ⟨HS29, ML67, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = (67482773323847 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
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
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = (67482773323847 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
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
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = (67090113686975 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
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
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = (67090113686975 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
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
def p_19_19_16_0_0 : Profile := ⟨HS33, ML73, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = (63036587478425 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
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
def p_19_19_18_0_0 : Profile := ⟨HS34, ML76, [], [], ![0, 0, 0, 0], 0, 0, 257, 4963⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = (59395988293027 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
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
def p_19_19_1_0_0 : Profile := ⟨HS35, ML79, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = (62880241278365 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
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
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = (67143217825447 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 506615298512 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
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
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = (66986871625387 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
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
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = (72558212560713 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 524016146704 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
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
def p_22_16_0_0_0 : Profile := ⟨HS39, ML85, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_22_16_0_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 0) i k = p_22_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_seedLimit_eq : p_22_16_0_0_0.seedLimit = (67519342476096 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0.history p_22_16_0_0_0_seedTab p_22_16_0_0_0_seedRun]; decide +kernel
private def p_22_16_0_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 2) i k = p_22_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 2) p_22_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_pointLimit_eq : p_22_16_0_0_0.pointLimit = 544120259824 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 2) (fun _ => p_22_16_0_0_0.initialMass) p_22_16_0_0_0_pointTab p_22_16_0_0_0_pointRun]; decide +kernel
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
private def p_23_17_1_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 0) i k = p_23_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_seedLimit_eq : p_23_17_1_0_0.seedLimit = (66516676353744 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0.history p_23_17_1_0_0_seedTab p_23_17_1_0_0_seedRun]; decide +kernel
private def p_23_17_1_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 2) i k = p_23_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 2) p_23_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_pointLimit_eq : p_23_17_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 2) (fun _ => p_23_17_1_0_0.initialMass) p_23_17_1_0_0_pointTab p_23_17_1_0_0_pointRun]; decide +kernel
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
def p_23_1_1_0_0 : Profile := ⟨HS41, ML89, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_23_1_1_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 0) i k = p_23_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_seedLimit_eq : p_23_1_1_0_0.seedLimit = (66569780492216 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0.history p_23_1_1_0_0_seedTab p_23_1_1_0_0_seedRun]; decide +kernel
private def p_23_1_1_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 2) i k = p_23_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 2) p_23_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_pointLimit_eq : p_23_1_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 2) (fun _ => p_23_1_1_0_0.initialMass) p_23_1_1_0_0_pointTab p_23_1_1_0_0_pointRun]; decide +kernel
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
def p_23_23_7_0_0 : Profile := ⟨HS42, ML92, [], [], ![0, 0, 0, 0], 0, 0, 257, 5752⟩
private def p_23_23_7_0_0_seedTab (i : ℕ) : Mass := ML93.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 0) i k = p_23_23_7_0_0_seedTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_seedLimit_eq : p_23_23_7_0_0.seedLimit = (57855259908176 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0.history p_23_23_7_0_0_seedTab p_23_23_7_0_0_seedRun]; decide +kernel
private def p_23_23_7_0_0_pointTab (i : ℕ) : Mass := ML94.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 2) i k = p_23_23_7_0_0_pointTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 2) p_23_23_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_pointLimit_eq : p_23_23_7_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 2) (fun _ => p_23_23_7_0_0.initialMass) p_23_23_7_0_0_pointTab p_23_23_7_0_0_pointRun]; decide +kernel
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
def p_23_3_1_0_0 : Profile := ⟨HS43, ML95, [], [], ![0, 0, 0, 0], 0, 0, 257, 6423⟩
private def p_23_3_1_0_0_seedTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 0) i k = p_23_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_seedLimit_eq : p_23_3_1_0_0.seedLimit = (62516254283666 / 51529 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0.history p_23_3_1_0_0_seedTab p_23_3_1_0_0_seedRun]; decide +kernel
private def p_23_3_1_0_0_pointTab (i : ℕ) : Mass := ML97.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 2) i k = p_23_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 2) p_23_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_pointLimit_eq : p_23_3_1_0_0.pointLimit = 499686762352 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 2) (fun _ => p_23_3_1_0_0.initialMass) p_23_3_1_0_0_pointTab p_23_3_1_0_0_pointRun]; decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571087377452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1596960598860,15131718166,8848105753,509143197],
![0,88218296593,3757914296,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,199532341168,0,432115477],
![9768778871604,271865327641,86770572424,830732202],
![40821032811375,0,0,137804288],
![0,557037950045,46102773647,0],
![18052455836401,234371430687,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023401773972,131090973441,21348586416,399472956]
  | some i => match i.val with
    | 1 => ![440467644163,119887693100,19158185395,406637967]
    | 3 => ![440467644163,119887693100,19158185395,406637967]
    | 4 => ![440467644163,119887693100,19158185395,406637967]
    | 5 => ![1843888863273,110400509007,19128178180,447574908]
    | 7 => ![1866722733593,110400509007,19128178180,447574908]
    | 9 => ![1689727773972,110596016922,20572070601,480726496]
    | 10 => ![2017716220053,110400509007,19128178180,447574908]
    | 12 => ![1923317773972,111749613627,22334329929,418104077]
    | 13 => ![2433960937593,110400509007,19128178180,447574908]
    | 15 => ![1948521369453,110400509007,19128178180,447574908]
    | 16 => ![2172671373972,115174560297,23060656633,374759331]
    | 17 => ![2102101427693,110400509007,19128178180,447574908]
    | 18 => ![2479828973972,116171413407,26376449977,355673236]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 195723311, 114150349, 170456466, 170456466, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 80647816, 143815982, 139745719, 168453964, 182896826],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 1925124, 3439383, 2230291, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4951344, 2690532, 2779913, 2263638, 2080039]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 143815982, 139745719, 168522936, 182896826],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4930195, 2690532, 2779913, 2262489, 2080039]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 170456466, 116387349, 214178052, 214178052, 214178052, 214178052, 116387349, 116387349, 116387349, 116387349, 78246998, 143815982, 141448777, 167988304, 184166660],[3506170, 3506170, 3506170, 3506170, 3506170, 3114206, 3114206, 2568274, 3114206, 3114206, 2230291, 3369825, 1745480, 1745480, 1745480, 1745480, 3369825, 3369825, 3369825, 3369825, 5115050, 2690532, 2742514, 2271392, 2064703]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 204203522, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 143815982, 139745719, 168979027, 182896826],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 1827618, 3439383, 1743508, 2230291, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 4790343, 2690532, 2779913, 2254894, 2080039]⟩,
⟨51784,111643255684,10975427087,0,61995776,0,61995776,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 199598254, 123434653, 227146624, 227146624, 227146624, 227146624, 123434653, 123434653, 123434653, 123434653, 81884790, 145463802, 143526913, 168693886, 184750635],[3051850, 3051850, 3051850, 3051850, 3051850, 2807582, 2807582, 2354068, 2807582, 2807582, 1878324, 3172511, 1638686, 1638686, 1638686, 1638686, 3172511, 3172511, 3172511, 3172511, 4877776, 2654346, 2696879, 2259642, 2057649]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 204203522, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 89837253, 143815982, 139745719, 170236336, 182896826],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 1827618, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4430546, 2690532, 2779913, 2233956, 2080039]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 200827831, 114150349, 214417546, 214417546, 170456466, 214417546, 114150349, 114150349, 114150349, 114150349, 82277301, 143815982, 139745719, 168770017, 182896826],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 1863473, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 4854432, 2690532, 2779913, 2258375, 2080039]⟩,
⟨48940,115070622277,10267019777,0,61995776,0,61995776,[144305974, 144305974, 144305974, 144305974, 144305974, 152329454, 152329454, 168325227, 152329454, 152329454, 170456466, 128297037, 170456466, 240990380, 240990380, 240990380, 128297037, 128297037, 128297037, 128297037, 85768079, 148588773, 144383430, 169447084, 185374019],[2679772, 2679772, 2679772, 2679772, 2679772, 2532153, 2532153, 2265781, 2532153, 2532153, 2230291, 3036373, 2230291, 1524685, 1524685, 1524685, 3036373, 3036373, 3036373, 3036373, 4646823, 2594445, 2678071, 2247100, 2050120]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 204203522, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 143815982, 139745719, 169233921, 182896826],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 1827618, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 4712185, 2690532, 2779913, 2250649, 2080039]⟩,
⟨50132,116067925602,9523227038,0,61995776,0,61995776,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 226747795, 140224350, 170456466, 258043321, 258043321, 258043321, 140224350, 140224350, 140224350, 140224350, 90551571, 149329403, 148293564, 170374885, 186141913],[2326035, 2326035, 2326035, 2326035, 2326035, 2398339, 2398339, 1963715, 2398339, 2398339, 1641970, 2769402, 2230291, 1407191, 1407191, 1407191, 2769402, 2769402, 2769402, 2769402, 4394468, 2582112, 2599361, 2231649, 2040846]⟩,
⟨65075,131090193438,21347460207,0,61995776,0,61995776,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 170456466, 122029746, 229218037, 229218037, 229218037, 229218037, 122029746, 122029746, 122029746, 122029746, 83443442, 146474323, 142328823, 168996200, 185000845],[2897485, 2897485, 2897485, 2897485, 2897485, 2685563, 2685563, 2477562, 2685563, 2685563, 2230291, 3211847, 1621628, 1621628, 1621628, 1621628, 3211847, 3211847, 3211847, 3211847, 4785078, 2632156, 2723189, 2254608, 2054628]⟩]
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg mn ≤ 127386051585825981 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 ![5000000000000,1490000000000,0,0] 127386051585825981 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_0_0_0_0_0 127386051585825981 ≤ 129915736428131445 := by decide +kernel
end p_0_0_0_0_0_v

namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985544565560,11294131935,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![674688280260,82321406080,11480898661,537217141],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,484438955187,80499634300,1396532770],
![8992943482885,0,0,0],
![41810948439615,0,0,116916979],
![0,799577861869,29187813512,0],
![18052455836401,0,25126884808,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563023566903,133098358930,20971264856,429301086]
  | some i => match i.val with
    | 1 => ![440467374900,123355710055,18342320235,406659964]
    | 3 => ![415725093819,123355710055,18342320235,431059782]
    | 4 => ![415725093819,123355710055,18342320235,431059782]
    | 5 => ![1397627646203,112484287868,18312313019,487032926]
    | 7 => ![1410164557343,112484287868,18312313019,487032926]
    | 9 => ![1293568204883,112488195218,18328924319,522461361]
    | 10 => ![1529516322183,112665209048,19080627719,470161118]
    | 12 => ![1323067372662,112639079378,22084486204,510756081]
    | 13 => ![1820454167603,112484287868,18312313019,487032926]
    | 15 => ![1461173288963,112484191538,18312313019,487032926]
    | 16 => ![1614171674783,113710507838,19546467719,459930846]
    | 17 => ![1577562066803,112484287868,18312313019,487032926]
    | 18 => ![1650224572662,115140408998,24275407265,404881273]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 125498240, 94994938, 142819394, 142819394, 142819394, 142819394, 94994938, 94994938, 94994938, 94994938, 67388104, 133850054, 130061845, 166528777, 182896826],[5498091, 5498091, 5498091, 5498091, 5498091, 3744958, 3744958, 2913473, 3744958, 3744958, 3114734, 4172492, 2712416, 2712416, 2712416, 2712416, 4172492, 4172492, 4172492, 4172492, 5970682, 2909379, 2992566, 2295697, 2080039]⟩,
⟨66736,123354930052,18341244523,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 3792720, 3792720, 2913473, 3792720, 3792720, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,123354930052,18341244523,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850055, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 3792720, 3792720, 2913473, 3792720, 3792720, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909378, 2992566, 2296942, 2080039]⟩,
⟨53888,112367644932,12443495005,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 133850054, 130061845, 167994968, 182896826],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 2909379, 2992566, 2271281, 2080039]⟩,
⟨49888,112367644932,10353223473,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 149790076, 107168382, 170463967, 170463967, 170463967, 170463967, 107168382, 107168382, 107168383, 107168383, 75142637, 133850054, 130061845, 168032837, 182896826],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 2574441, 3682141, 2230200, 2230200, 2230200, 2230200, 3682141, 3682141, 3682141, 3682141, 5329786, 2909379, 2992566, 2270651, 2080039]⟩,
⟨53272,112371561716,13482918576,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 133854833, 130081434, 167680646, 182915283],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 2684253, 3680063, 2337963, 2337963, 2337963, 2337963, 3680063, 3680063, 3680063, 3680063, 5470356, 2909274, 2992136, 2276515, 2079816]⟩,
⟨58946,112548803771,15982205689,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 177090198, 177090198, 170456466, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 134071077, 130967877, 168393351, 183750509],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2150170, 2150170, 2230291, 2150170, 3586048, 3586048, 3586048, 3586048, 5201214, 2904525, 2972670, 2264647, 2069729]⟩,
⟨51784,112522641420,10779217396,0,61995776,0,61995776,[105845341, 105845341, 105845341, 105845341, 105845341, 128170738, 128170738, 161200531, 128170738, 128170738, 145541009, 110166160, 165628448, 165628448, 165628448, 165628448, 110166160, 110166160, 110166160, 110166160, 73786234, 134039157, 134039157, 167769751, 183985774],[3728142, 3728142, 3728142, 3728142, 3728142, 3039909, 3039909, 2384426, 3039909, 3039909, 2652651, 3577910, 2310690, 2310690, 2310690, 2310690, 3577910, 3577910, 3577910, 3577910, 5433786, 2905226, 2905226, 2275032, 2066887]⟩,
⟨46746,112367644932,8306100068,0,61995776,0,61995776,[133663588, 133663588, 133663588, 133663588, 133663588, 123729132, 123729132, 133663588, 123729132, 123729132, 169806158, 107168382, 193242650, 193242650, 170456466, 193242650, 107168382, 107168382, 107168382, 107168382, 81532247, 133850054, 130061845, 169272158, 182896826],[2913473, 2913473, 2913473, 2913473, 2913473, 3164266, 3164266, 2913473, 3164266, 3164266, 2241120, 3682141, 1955085, 1955085, 2230291, 1955085, 3682141, 3682141, 3682141, 3682141, 4898743, 2909379, 2992566, 2250013, 2080039]⟩,
⟨49416,112367644932,10189367219,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 170456466, 107168383, 107168382, 107168382, 107168382, 75937018, 133850055, 130061845, 168186914, 182896826],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2195997, 2195997, 2195997, 2230291, 3682141, 3682141, 3682141, 3682141, 5274837, 2909378, 2992566, 2268085, 2080039]⟩,
⟨48940,113595270945,10573909108,0,61995776,0,61995776,[129133696, 129133696, 129133696, 129133696, 129133696, 132068018, 132068018, 142672019, 132068018, 132068018, 159742611, 111607789, 181790142, 181790142, 170456466, 181790142, 111607789, 111607789, 111607789, 111607789, 78319724, 135347815, 131517217, 168649061, 184268109],[3012947, 3012947, 3012947, 3012947, 3012947, 2948511, 2948511, 2715652, 2948511, 2948511, 2408705, 3527786, 2093406, 2093406, 2230291, 2093406, 3527786, 3527786, 3527786, 3527786, 5110019, 2876488, 2960606, 2260389, 2063477]⟩,
⟨54848,112367644932,12982988336,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 170456466, 179757626, 170456466, 170456466, 107168382, 107168383, 107168383, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2230291, 2117954, 2230291, 2230291, 3682141, 3682141, 3682141, 3682141, 5149457, 2909379, 2992566, 2262230, 2080039]⟩,
⟨50132,115026638559,9750340500,0,61995776,0,61995776,[132017925, 132017925, 132017925, 132017925, 132017925, 146334035, 146334035, 177192018, 146334035, 146334035, 161501459, 122247301, 170456466, 170456466, 183791745, 183791745, 122247301, 122247301, 122247301, 122247301, 78881190, 137094151, 137094151, 168757962, 184803667],[2949611, 2949611, 2949611, 2949611, 2949611, 2635236, 2635236, 2148940, 2635236, 2635236, 2379415, 3205755, 2230291, 2230291, 2069231, 2069231, 3205755, 3205755, 3205755, 3205755, 5071181, 2838140, 2838140, 2258575, 2057009]⟩,
⟨65075,133097578927,20970138647,0,61995776,0,61995776,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 157247331, 116625275, 170456466, 170456466, 178950466, 170456466, 116625275, 116625275, 116625275, 116625275, 77523171, 137040608, 133162100, 168494563, 184585664],[3127513, 3127513, 3127513, 3127513, 3127513, 2741548, 2741548, 2523427, 2741548, 2741548, 2450258, 3363163, 2230291, 2230291, 2127702, 2230291, 3363163, 3363163, 3363163, 3363163, 5165118, 2839315, 2924486, 2262962, 2059642]⟩]
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg mn ≤ 121832682585410171 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 ![5000000000000,1490000000000,0,0] 121832682585410171 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_10_0_0_0_0 121832682585410171 ≤ 124362367427715635 := by decide +kernel
end p_10_0_0_0_0_v

namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450560257655,0,0,365070101],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![691258747500,82321406080,11480898661,0],
![0,0,0,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,223119963137,80499634300,1513449749],
![8992943482884,261318992050,0,0],
![0,0,0,0],
![41810948439615,799577861869,29187813512,0],
![18052455836401,0,25126884808,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973772663,111476029485,19927630687,462239997]
  | some i => match i.val with
    | 1 => ![440467458389,123355710055,18342320235,406667418]
    | 3 => ![436927915008,123510453416,18342320235,410030684]
    | 4 => ![436927915008,123510452424,18342320235,410030684]
    | 5 => ![1397627646204,100628301604,18312313019,482343377]
    | 7 => ![1410164557344,100628205274,18312313019,477565776]
    | 9 => ![1293568204884,100632208954,18328924319,522461361]
    | 10 => ![1529516322184,100809222784,19080627719,452278570]
    | 12 => ![1385864172663,100898183074,21325123681,486826017]
    | 13 => ![1820454167604,100628301604,18312313019,469150378]
    | 15 => ![1461173288964,100628301604,18312313019,469150378]
    | 16 => ![1521508973964,102766354084,20463759201,441209127]
    | 17 => ![1577562066804,100628301604,18312313019,469150378]
    | 18 => ![1745919772663,103515369724,23486346657,386550639]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 133850054, 130061845, 166464732, 182896826],[5633116, 5633116, 5633116, 5633116, 5633116, 3822918, 3822918, 2913473, 3822918, 3822918, 3143695, 4209593, 2738266, 2738266, 2738266, 2738266, 4209593, 4209593, 4209593, 4209593, 6000653, 2909379, 2992566, 2296764, 2080039]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,123354930052,18341244523,134854092,2887330,99527849,3980876,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729132, 133663588, 123729132, 123729133, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 133850054, 130061845, 167994968, 182896826],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 2909379, 2992566, 2271281, 2080039]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 149790076, 107168382, 170463967, 170463967, 170463967, 170463967, 107168382, 107168382, 107168382, 107168382, 75142637, 133850055, 130061845, 168032837, 182896826],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 2574441, 3682141, 2230200, 2230200, 2230200, 2230200, 3682141, 3682141, 3682141, 3682141, 5329786, 2909378, 2992566, 2270651, 2080039]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841372, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 133854833, 130081434, 167680646, 182915283],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 2684253, 3680063, 2337963, 2337963, 2337963, 2337963, 3680063, 3680063, 3680063, 3680063, 5470356, 2909274, 2992136, 2276515, 2079816]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 155612677, 109932106, 177090198, 170456466, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 134071077, 130967877, 168393351, 183750509],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2150170, 2230291, 2150170, 2150170, 3586048, 3586048, 3586048, 3586048, 5201214, 2904525, 2972670, 2264647, 2069729]⟩,
⟨51784,100781901706,13398826535,0,61995776,0,61995776,[110869098, 110869098, 110869098, 110869098, 110869098, 129702140, 129702140, 155657105, 129702140, 129702140, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 134179764, 133615043, 167959435, 184142766],[3553470, 3553470, 3553470, 3553470, 3553470, 3000465, 3000465, 2476739, 3000465, 3000465, 2594182, 3497282, 2252632, 2252632, 2252632, 2252632, 3497282, 3497282, 3497282, 3497282, 5355964, 2902138, 2914539, 2271873, 2064991]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 169806158, 107168382, 193242650, 193242650, 193242650, 170456466, 107168382, 107168382, 107168382, 107168382, 81532247, 133850054, 130061845, 169272158, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2241120, 3682141, 1955085, 1955085, 1955085, 2230291, 3682141, 3682141, 3682141, 3682141, 4898743, 2909379, 2992566, 2250013, 2080039]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 170456466, 173295900, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 133850054, 130061845, 168186914, 182896826],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2230291, 2195997, 2195997, 2230291, 3682141, 3682141, 3682141, 3682141, 5274837, 2909379, 2992566, 2268085, 2080039]⟩,
⟨48940,102652022592,12850225325,0,61995776,0,61995776,[121720680, 121720680, 121720680, 121720680, 121720680, 138267966, 138267966, 149369773, 138267966, 138267966, 155222039, 114908481, 170456466, 176645644, 176645644, 176645644, 114908481, 114908481, 114908481, 114908481, 76876649, 136461398, 132599283, 168369164, 184481878],[3220500, 3220500, 3220500, 3220500, 3220500, 2812363, 2812363, 2581440, 2812363, 2812363, 2483984, 3413023, 2230291, 2155539, 2155539, 2155539, 3413023, 3413023, 3413023, 3413023, 5209840, 2852035, 2936845, 2265050, 2060895]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 157956599, 107168382, 179757626, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2117954, 2117954, 2117954, 2117954, 3682141, 3682141, 3682141, 3682141, 5149457, 2909379, 2992566, 2262230, 2080039]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 171432456, 147545180, 147545180, 166169974, 125781098, 189104604, 170456466, 170456466, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 137376316, 136163655, 169047019, 185042905],[2781498, 2781498, 2781498, 2781498, 2781498, 2611824, 2611824, 2218503, 2611824, 2611824, 2301672, 3106815, 2005063, 2230291, 2230291, 2005063, 3106815, 3106815, 3106815, 3106815, 4968093, 2831943, 2858573, 2253762, 2054120]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 172840664, 172840664, 172840664, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 135777980, 131935207, 168162146, 184310540],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 2539662, 3483455, 2201495, 2201495, 2201495, 2201495, 3483455, 3483455, 3483455, 3483455, 5283670, 2867042, 2951428, 2268497, 2062965]⟩]
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg mn ≤ 118535846099121651 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 ![5000000000000,1490000000000,0,0] 118535846099121651 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_0_0_0_0 118535846099121651 ≤ 120982541128379325 := by decide +kernel
end p_11_0_0_0_0_v

namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1474107737640,32294538883,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41454017535,8872810068,626198133],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1930715776260,307855047298,0,540668567],
![7447650968460,1017180290341,76094348767,1051701422],
![889585279550,0,0,0],
![42739628526113,0,35503486442,0],
![18005194100537,0,26012736296,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749432562037,96665111965,18294573538,588405078]
  | some i => match i.val with
    | 1 => ![440467567339,126195846882,17701352215,407247638]
    | 3 => ![440467567339,126195846882,17701352215,407247638]
    | 4 => ![440467567339,126195846882,17701352215,407247638]
    | 5 => ![757043962497,91244459990,17671344827,581903058]
    | 7 => ![913965740377,92677535678,19111887231,510398454]
    | 9 => ![716307691617,91719107214,17837919685,616702017]
    | 10 => ![828644011440,97418441888,19331904541,530215654]
    | 12 => ![663453300497,91244459990,19506908527,668068934]
    | 13 => ![1019713256637,91244459990,17671344827,528687758]
    | 15 => ![825494921277,91244459990,17671344827,531568162]
    | 16 => ![634772579517,92314675576,17671344827,699626062]
    | 17 => ![835221464077,91244459990,17696116938,528687958]
    | 18 => ![651983211440,91244459990,20843351439,679606800]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126195066879,17700276503,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 94872825, 95481128, 107967087, 107967087, 107967087, 107967087, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 121035499, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 3654370, 3654370, 3017111, 3654370, 3654370, 4177654, 4151940, 3654370, 3654370, 3654370, 3654370, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3239684, 2304688, 2086116]⟩,
⟨66736,126195066879,17700276503,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 94872825, 95481128, 107967087, 107967087, 107967087, 107967087, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 121035499, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 3654370, 3654370, 3017111, 3654370, 3654370, 4177654, 4151940, 3654370, 3654370, 3654370, 3654370, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3239684, 2304688, 2086116]⟩,
⟨66736,126195066879,17700276503,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 94872825, 95481128, 107967087, 107967087, 107967087, 107967087, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 121035499, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 3654370, 3654370, 3017111, 3654370, 3654370, 4177654, 4151940, 3654370, 3654370, 3654370, 3654370, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3239684, 2304688, 2086116]⟩,
⟨53888,91216105945,17135632882,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 119398268, 119398268, 128984990, 119398268, 119398268, 108847265, 95481128, 123870267, 123870267, 123870267, 123870267, 95481128, 95481128, 95481128, 95481128, 64814475, 116878265, 121035499, 166854141, 182393695],[4247463, 4247463, 4247463, 4247463, 4247463, 3285524, 3285524, 3017111, 3285524, 3285524, 3623767, 4151940, 3160315, 3160315, 3160315, 3160315, 4151940, 4151940, 4151940, 4151940, 6213150, 3356080, 3239684, 2290279, 2086116]⟩,
⟨49888,92650686178,14624865872,0,61995776,0,61995776,[112835209, 112835209, 112835209, 112835209, 112835209, 129133696, 129133696, 139502095, 129133696, 129133696, 116502729, 100664018, 132582330, 132582330, 132582330, 132582330, 100664018, 100664018, 100664018, 100664018, 67258281, 118458066, 122734606, 167328139, 183502119],[3485110, 3485110, 3485110, 3485110, 3485110, 3012947, 3012947, 2785262, 3012947, 3012947, 3366594, 3932848, 2937217, 2937217, 2937217, 2937217, 3932848, 3932848, 3932848, 3932848, 5982465, 3311848, 3192112, 2282386, 2072729]⟩,
⟨53272,91718327211,17836886983,0,61995776,0,61995776,[88433006, 88433006, 88433006, 88433006, 88433006, 120359971, 120359971, 130023911, 120359971, 120359971, 106859942, 95993115, 121608655, 121608655, 121608655, 121608655, 95993115, 95993115, 95993115, 95993115, 64180074, 116468155, 121203343, 166731093, 182551842],[4501470, 4501470, 4501470, 4501470, 4501470, 3258598, 3258598, 2993399, 3258598, 3258598, 3692865, 4130297, 3223636, 3223636, 3223636, 3223636, 4130297, 4130297, 4130297, 4130297, 6278278, 3367562, 3234985, 2292328, 2084206]⟩,
⟨58946,97417661885,19330858185,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 127845393, 127845393, 140911572, 127845393, 127845393, 112340288, 101358617, 127845393, 127845393, 127845393, 127845393, 101358617, 101358617, 101358617, 101358617, 65929531, 117599094, 122962317, 167070416, 183288815],[3863622, 3863622, 3863622, 3863622, 3863622, 3049018, 3049018, 2754311, 3049018, 3049018, 3502318, 3903486, 3049018, 3049018, 3049018, 3049018, 3903486, 3903486, 3903486, 3903486, 6103071, 3335898, 3185736, 2286677, 2075305]⟩,
⟨51784,91216105945,15533159345,0,61995776,0,61995776,[81907753, 81907753, 81907753, 81907753, 81907753, 118674247, 118674247, 142385458, 118674247, 118674247, 104281420, 95481128, 118674247, 118674247, 118674247, 118674247, 95481128, 95481128, 95481128, 95481128, 63356948, 115936045, 123200433, 166571441, 182875838],[4876411, 4876411, 4876411, 4876411, 4876411, 3305795, 3305795, 2721945, 3305795, 3305795, 3782518, 4151940, 3305795, 3305795, 3305795, 3305795, 4151940, 4151940, 4151940, 4151940, 6362781, 3382460, 3179069, 2294987, 2080293]⟩,
⟨46746,91216105945,12866165380,0,61995776,0,61995776,[125890453, 125890453, 125890453, 125890453, 125890453, 119398268, 119398268, 128984990, 119398268, 119398268, 121661646, 95481128, 138453276, 138453276, 138453276, 138453276, 95481128, 95481128, 95481128, 95481128, 68905130, 119522674, 121035499, 167647560, 182393695],[3103753, 3103753, 3103753, 3103753, 3103753, 3285524, 3285524, 3017111, 3285524, 3285524, 3222153, 4151940, 2808294, 2808294, 2808294, 2808294, 4151940, 4151940, 4151940, 4151940, 5832988, 3282041, 3239684, 2277066, 2086116]⟩,
⟨49416,91216105945,14745389688,0,61995776,0,61995776,[101912909, 101912909, 101912909, 101912909, 101912909, 119398268, 119398268, 128984990, 119398268, 119398268, 112186667, 95481128, 127670570, 127670570, 127670570, 127670570, 95481128, 95481128, 95481128, 95481128, 65880491, 117567392, 121035499, 167060904, 182393695],[3880055, 3880055, 3880055, 3880055, 3880055, 3285524, 3285524, 3017111, 3285524, 3285524, 3507659, 4151940, 3053913, 3053913, 3053913, 3053913, 4151940, 4151940, 4151940, 4151940, 6107522, 3336785, 3239684, 2286836, 2086116]⟩,
⟨48940,91216105945,15229021976,0,61995776,0,61995776,[78366912, 78366912, 78366912, 78366912, 78366912, 117081931, 117081931, 128984990, 117081931, 117081931, 102882219, 95481128, 117081931, 117081931, 117081931, 117081931, 95481128, 95481128, 95481128, 95481128, 62910290, 115647302, 121035499, 166484808, 182393695],[5106755, 5106755, 5106755, 5106755, 5106755, 3350377, 3350377, 3017111, 3350377, 3350377, 3839080, 4151940, 3350377, 3350377, 3350377, 3350377, 4151940, 4151940, 4151940, 4151940, 6408635, 3390545, 3239684, 2296429, 2086116]⟩,
⟨54848,91216105945,17695090734,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 128984990, 119398268, 119398268, 112661181, 95481128, 128210575, 128210575, 128210575, 128210575, 95481128, 95481128, 95481128, 95481128, 66031967, 117665314, 121035499, 167090284, 182393695],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 3017111, 3285524, 3285524, 3491160, 4151940, 3038793, 3038793, 3038793, 3038793, 4151940, 4151940, 4151940, 4151940, 6093773, 3334044, 3239684, 2286347, 2086116]⟩,
⟨50132,91216105945,14943617917,0,61995776,0,61995776,[80491693, 80491693, 80491693, 80491693, 80491693, 118037445, 118037445, 152140519, 118037445, 118037445, 103721849, 95481128, 118037445, 118037445, 118037445, 118037445, 95481128, 95481128, 95481128, 95481128, 63178320, 115820570, 124776427, 166536794, 182847163],[4960629, 4960629, 4960629, 4960629, 4960629, 3323625, 3323625, 2535299, 3323625, 3323625, 3803587, 4151940, 3323625, 3323625, 3323625, 3323625, 4151940, 4151940, 4151940, 4151940, 6381119, 3385693, 3134944, 2295564, 2080639]⟩,
⟨51867,96664331962,18293519973,0,61995776,0,61995776,[92522487, 92522487, 92522487, 92522487, 92522487, 123447695, 123447695, 133359554, 123447695, 123447695, 108475944, 97636939, 123447695, 123447695, 123447695, 123447695, 97636939, 97636939, 97636939, 97636939, 64695940, 116801638, 121742238, 166831150, 183059601],[4294923, 4294923, 4294923, 4294923, 4294923, 3172146, 3172146, 2920150, 3172146, 3172146, 3636678, 4060809, 3172146, 3172146, 3172146, 3172146, 4060809, 4060809, 4060809, 4060809, 6225319, 3358225, 3219896, 2290662, 2078073]⟩]
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg mn ≤ 107372797038007222 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 ![5000000000000,1490000000000,0,0] 107372797038007222 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_11_10_0_0 107372797038007222 ≤ 109747661336423532 := by decide +kernel
end p_11_11_10_0_0_v

namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23193612316,490535892,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847314594796,3656570109,3328142391,0],
![0,78621341854,8152756270,555099689],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,484438955187,0,451248507],
![8992943482884,0,80499634300,935717116],
![41810948439615,0,0,126484127],
![0,565189701223,29189273321,0],
![18052455836401,234388160647,25125424999,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688815924,100669950334,18183291827,461211401]
  | some i => match i.val with
    | 1 => ![440467644162,125529280355,17851784343,406668675]
    | 3 => ![440467644162,125529280355,17851784343,406668675]
    | 4 => ![440467644162,125529280355,17851784343,406668675]
    | 5 => ![1397627646204,100815014171,17821777127,482343377]
    | 7 => ![1471040532264,101099750764,18350753027,457534473]
    | 9 => ![1417713056404,100662653571,17838388427,474689324]
    | 10 => ![1529516322184,100765747234,18616709915,452278569]
    | 12 => ![1385097772663,100910037971,20957130573,487118101]
    | 13 => ![1821040805924,100628301604,17821777127,469150377]
    | 15 => ![1461173288964,100628301604,17821777127,469150377]
    | 16 => ![1604997009004,102173820784,19377254327,434992937]
    | 17 => ![1577562066804,100628301604,17821777127,469150377]
    | 18 => ![1745919772663,103515369724,23366101837,403896831]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125528500352,17850708631,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,125528500352,17850708631,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,125528500352,17850708631,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 133850054, 130061845, 167994968, 182896826],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 2584626, 3682141, 2241757, 2241757, 2241757, 2241757, 3682141, 3682141, 3682141, 3682141, 5343292, 2909379, 2992566, 2271281, 2080039]⟩,
⟨49888,100983710244,12819531725,0,61995776,0,61995776,[117683196, 117683196, 117683196, 117683196, 117683196, 126802032, 126802032, 137524725, 126802032, 126802032, 152759918, 109071173, 173843704, 173843704, 173843704, 173843704, 109071173, 109071173, 109071173, 109071173, 76090682, 134425979, 130685638, 168216719, 183484577],[3333543, 3333543, 3333543, 3333543, 3333543, 3078230, 3078230, 2828685, 3078230, 3078230, 2524985, 3615982, 2189381, 2189381, 2189381, 2189381, 3615982, 3615982, 3615982, 3615982, 5264207, 2896731, 2978868, 2267588, 2072941]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 150158328, 107168382, 170883044, 170883044, 170883044, 170883044, 107168383, 107168383, 107168383, 107168383, 75260192, 133850055, 130081434, 168055638, 182915283],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 2568308, 3682141, 2225139, 2225139, 2225139, 2225139, 3682141, 3682141, 3682141, 3682141, 5321654, 2909378, 2992136, 2270271, 2079816]⟩,
⟨58946,100649323389,18615663559,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 155612677, 109876777, 177090198, 170456466, 177090198, 177090198, 109876777, 109876777, 109876777, 109876777, 77001350, 134018012, 130967877, 168393351, 183750509],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3587972, 2150170, 2230291, 2150170, 2150170, 3587972, 3587972, 3587972, 3587972, 5201214, 2905690, 2972670, 2264647, 2069729]⟩,
⟨51784,100780462904,13399147562,0,61995776,0,61995776,[110807775, 110807775, 110807775, 110807775, 110807775, 122030615, 122030615, 156551575, 122030615, 122030615, 148567179, 112456796, 169072287, 169072287, 169072287, 169072287, 112456796, 112456796, 112456796, 112456796, 74752259, 134178008, 133759551, 167957120, 184140850],[3555602, 3555602, 3555602, 3555602, 3555602, 3211822, 3211822, 2461844, 3211822, 3211822, 2594805, 3498267, 2253341, 2253341, 2253341, 2253341, 3498267, 3498267, 3498267, 3498267, 5356887, 2902177, 2911366, 2271911, 2065014]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168383, 193275212, 193275212, 193275212, 193275212, 107168382, 107168382, 107168382, 107168382, 81541381, 133850054, 130061845, 169273930, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 1954692, 1954692, 1954692, 1954692, 3682141, 3682141, 3682141, 3682141, 4898200, 2909379, 2992566, 2249983, 2080039]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168383, 75937018, 133850054, 130061845, 168186914, 182896826],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2195997, 2195997, 2195997, 2195997, 3682141, 3682141, 3682141, 3682141, 5274837, 2909379, 2992566, 2268085, 2080039]⟩,
⟨48940,102058906865,12973599931,0,61995776,0,61995776,[128399732, 128399732, 128399732, 128399732, 128399732, 134239113, 134239113, 145017436, 134239113, 134239113, 159295029, 112763624, 181280785, 181280785, 181280785, 181280785, 112763624, 112763624, 112763624, 112763624, 78176845, 135737769, 131896135, 168621348, 184625134],[3033497, 3033497, 3033497, 3033497, 3033497, 2900835, 2900835, 2664148, 2900835, 2900835, 2416158, 3487599, 2099557, 2099557, 2099557, 2099557, 3487599, 3487599, 3487599, 3487599, 5119902, 2867925, 2952286, 2260850, 2059165]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 170456466, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2230291, 2117954, 2117954, 2230291, 3682141, 3682141, 3682141, 3682141, 5149457, 2909379, 2992566, 2262230, 2080039]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 174135306, 142062932, 142062932, 166169974, 125781098, 189104604, 189104604, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 137376316, 136600319, 169047019, 185042905],[2781498, 2781498, 2781498, 2781498, 2781498, 2729028, 2729028, 2185859, 2729028, 2729028, 2301672, 3106815, 2005063, 2005063, 2005063, 2005063, 3106815, 3106815, 3106815, 3106815, 4968093, 2831943, 2848984, 2253762, 2054120]⟩,
⟨51867,100553405154,17556154050,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171801, 126171801, 152206122, 107989697, 173213473, 173213473, 173213473, 173213473, 107989697, 107989697, 107989697, 107989697, 75913897, 133900987, 130488160, 168182430, 183298509],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 2534207, 3653584, 2196992, 2196992, 2196992, 2196992, 3653584, 3653584, 3653584, 3653584, 5276436, 2908260, 2983204, 2268159, 2075188]⟩]
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg mn ≤ 116528030337727506 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 ![5000000000000,1490000000000,0,0] 116528030337727506 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_0_0_0 116528030337727506 ≤ 118902894636143816 := by decide +kernel
end p_11_1_0_0_0_v

namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![867633500421,82321406080,4955528895,555099689],
![0,0,6525369766,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022616,220903741584,0,449883034],
![8992943482885,263535213603,80499634300,1063566715],
![0,0,0,0],
![41810948439615,565821742436,29189301966,0],
![18052455836401,233756119433,25125396353,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314289912403,100815586478,17812151504,514100799]
  | some i => match i.val with
    | 1 => ![440467644161,125726674969,17842158719,406668675]
    | 3 => ![440467644161,125726674969,17842158719,406668675]
    | 4 => ![440467644161,125726673977,17842158719,406668675]
    | 5 => ![1417946453703,100628205274,17812151504,474600411]
    | 7 => ![1482819978123,100740132604,18424544804,457543279]
    | 9 => ![1438031863903,100632208954,17828762804,468785738]
    | 10 => ![1529516322183,100809222784,18607084291,452278570]
    | 12 => ![1385864172662,100898183074,20940457221,486826017]
    | 13 => ![1821052393023,100628301604,17812151504,469150378]
    | 15 => ![1461173288963,100628301604,17812151504,469150378]
    | 16 => ![1614461021223,102085196194,19278435104,436950970]
    | 17 => ![1577562066803,100628301604,17812151504,469150378]
    | 18 => ![1745919772662,103515369724,23359702005,407563087]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168383, 170896000, 170896000, 170896000, 170896000, 107168383, 107168383, 107168383, 107168383, 75263826, 133850055, 130061845, 168056343, 182896826],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 2568119, 3682141, 2224982, 2224982, 2224982, 2224982, 3682141, 3682141, 3682141, 3682141, 5321403, 2909378, 2992566, 2270259, 2080039]⟩,
⟨49888,100623627325,12897543019,0,61995776,0,61995776,[118625571, 118625571, 118625571, 118625571, 118625571, 126327947, 126327947, 138133614, 126327947, 126327947, 153334593, 109371237, 174497695, 174497695, 174497695, 174497695, 109371237, 109371237, 109371237, 109371237, 76274132, 133986661, 130784008, 168252300, 183577263],[3307158, 3307158, 3307158, 3307158, 3307158, 3091504, 3091504, 2815314, 3091504, 3091504, 2515415, 3605549, 2181482, 2181482, 2181482, 2181482, 3605549, 3605549, 3605549, 3605549, 5251518, 2906379, 2976707, 2266996, 2071821]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 172011120, 172011120, 172011120, 172011120, 107228136, 107228136, 107228136, 107228136, 75576627, 133854833, 130081434, 168117013, 182915283],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 2551801, 3680063, 2211514, 2211514, 2211514, 2211514, 3680063, 3680063, 3680063, 3680063, 5299766, 2909274, 2992136, 2269249, 2079816]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 155612677, 109932106, 177090198, 170456466, 177090198, 170456466, 109932106, 109932106, 109932106, 109932106, 77001350, 134071077, 130967877, 168393351, 183750509],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2477479, 3586048, 2150170, 2230291, 2150170, 2230291, 3586048, 3586048, 3586048, 3586048, 5201214, 2904525, 2972670, 2264647, 2069729]⟩,
⟨51784,100781901706,13398826535,0,61995776,0,61995776,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 156500132, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 134179764, 133751240, 167959435, 184142766],[3553470, 3553470, 3553470, 3553470, 3553470, 3242215, 3242215, 2462700, 3242215, 3242215, 2594182, 3497282, 2252632, 2252632, 2252632, 2252632, 3497282, 3497282, 3497282, 3497282, 5355964, 2902138, 2911548, 2271873, 2064991]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729133, 123729133, 169835332, 107168382, 170456466, 193275851, 193275851, 170456466, 107168382, 107168382, 107168382, 107168382, 81541560, 133850054, 130061845, 169273965, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2240634, 3682141, 2230291, 1954684, 1954684, 2230291, 3682141, 3682141, 3682141, 3682141, 4898190, 2909379, 2992566, 2249982, 2080039]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 170456466, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 133850054, 130061845, 168186914, 182896826],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2533001, 3682141, 2195997, 2230291, 2195997, 2230291, 3682141, 3682141, 3682141, 3682141, 5274837, 2909379, 2992566, 2268085, 2080039]⟩,
⟨48940,101970185469,12992054959,0,61995776,0,61995776,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 170456466, 170456466, 181806204, 181806204, 112442785, 112442785, 112442785, 112442785, 78324229, 135629525, 131790954, 168649935, 184526030],[3012439, 3012439, 3012439, 3012439, 3012439, 2914069, 2914069, 2678445, 2914069, 2914069, 2408470, 3498754, 2230291, 2230291, 2093212, 2093212, 3498754, 3498754, 3498754, 3498754, 5109707, 2870302, 2954595, 2260374, 2060362]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 157956599, 107168382, 179757626, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2438446, 3682141, 2117954, 2117954, 2117954, 2117954, 3682141, 3682141, 3682141, 3682141, 5149457, 2909379, 2992566, 2262230, 2080039]⟩,
⟨50132,103401926816,12285787898,0,61995776,0,61995776,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 174158851, 140934856, 140934856, 166169974, 125781098, 189104604, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 137376316, 136604123, 169047019, 185042905],[2781498, 2781498, 2781498, 2781498, 2781498, 2753800, 2753800, 2185574, 2753800, 2753800, 2301672, 3106815, 2005063, 2005063, 2005063, 2230291, 3106815, 3106815, 3106815, 3106815, 4968093, 2831943, 2848900, 2253762, 2054120]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 133850054, 130061845, 167743238, 182896826],[3752556, 3752556, 3752556, 3752556, 3752556, 3353472, 3353472, 2913473, 3353472, 3353472, 2662054, 3682141, 2318805, 2318805, 2318805, 2318805, 3682141, 3682141, 3682141, 3682141, 5444667, 2909379, 2992566, 2275473, 2080039]⟩]
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg mn ≤ 116096921809761953 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 ![5000000000000,1490000000000,0,0] 116096921809761953 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_1_0_0 116096921809761953 ≤ 118443185099161793 := by decide +kernel
end p_11_1_1_0_0_v

namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1103817139645,31828599925,540284863,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![769548488276,82332108523,3455590652,0],
![0,0,8070698277,495772341],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1754662022617,484438955187,80499634300,519923717],
![8992943482884,0,0,993526032],
![0,0,0,0],
![41810948439615,799577861869,28613819310,0],
![18052455836401,0,25700879010,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1066906986943,91939117435,17726637888,528477726]
  | some i => match i.val with
    | 1 => ![440467644161,125950843437,17756645105,407869623]
    | 3 => ![440467644161,125950843437,17756645105,407869623]
    | 4 => ![440467644161,125950843437,17756645105,407869623]
    | 5 => ![1106728539043,91939117435,17726637888,528477726]
    | 7 => ![1204194258343,93728666095,19527378406,488927854]
    | 9 => ![1126814280303,91953691075,17812882171,527115838]
    | 10 => ![1172989204863,94268448581,20029025289,478502542]
    | 12 => ![1028754639363,91939117435,20895787526,548908663]
    | 13 => ![1376706644803,91939117435,17726637888,528477726]
    | 15 => ![1108680468803,91939117435,17726637888,528477726]
    | 16 => ![1137525726603,91939117435,17726637888,528477726]
    | 17 => ![1197915374383,91939117435,17726637888,528477726]
    | 18 => ![1232252990562,92595146095,21560003878,455437844]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125950063434,17755569393,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2920749, 4014962, 4014962, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,125950063434,17755569393,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2920749, 4014962, 4014962, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,125950063434,17755569393,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4014962, 4014962, 2920749, 4014962, 4014962, 3148530, 4216194, 2742581, 2742581, 2742581, 2742581, 4216194, 4216194, 4216194, 4216194, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133332273, 122726252, 122726252, 145384611, 107168382, 165450463, 165450463, 165450463, 165450463, 107168382, 107168383, 107168383, 107168383, 73736308, 133850054, 130061845, 167760067, 182896826],[3708295, 3708295, 3708295, 3708295, 3708295, 3192346, 3192346, 2920749, 3192346, 3192346, 2656085, 3682141, 2313654, 2313654, 2313654, 2313654, 3682141, 3682141, 3682141, 3682141, 5437760, 2909379, 2992566, 2275193, 2080039]⟩,
⟨49888,93613987715,14416168387,0,61995776,0,61995776,[115787858, 115787858, 115787858, 115787858, 115787858, 128137401, 128137401, 146478559, 128137401, 128137401, 150139494, 113646948, 170861612, 170861612, 170861612, 170861612, 113646948, 113646948, 113646948, 113646948, 75254180, 136035784, 132185715, 168054472, 184221423],[3386609, 3386609, 3386609, 3386609, 3386609, 3040842, 3040842, 2632063, 3040842, 3040842, 2568622, 3456886, 2225397, 2225397, 2225397, 2225397, 3456886, 3456886, 3456886, 3456886, 5322070, 2861381, 2945927, 2270290, 2064041]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 133784840, 123841372, 123841372, 146364489, 107391411, 166565583, 166565583, 166565583, 166565583, 107391411, 107391411, 107391411, 107391411, 74049108, 133867891, 130134961, 167820738, 182965717],[3641145, 3641145, 3641145, 3641145, 3641145, 3161124, 3161124, 2910811, 3161124, 3161124, 2634568, 3674386, 2295084, 2295084, 2295084, 2295084, 3674386, 3674386, 3674386, 3674386, 5412860, 2908987, 2990960, 2274183, 2079207]⟩,
⟨58946,94267668578,20027978933,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 149943730, 126404937, 126404937, 148617144, 112494617, 169129148, 169129148, 169129148, 169129148, 112494617, 112494617, 112494617, 112494617, 74768209, 136611911, 132745536, 167960214, 184143410],[3486773, 3486773, 3486773, 3486773, 3486773, 3089348, 3089348, 2571882, 3089348, 3089348, 2593973, 3496952, 2252394, 2252394, 2252394, 2252394, 3496952, 3496952, 3496952, 3496952, 5355686, 2848729, 2933633, 2271860, 2064983]⟩,
⟨51784,91822474499,15397865604,0,61995776,0,61995776,[98918669, 98918669, 98918669, 98918669, 98918669, 118397252, 118397252, 156466946, 118397252, 118397252, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72521987, 133850054, 133799405, 167524539, 183782824],[4006628, 4006628, 4006628, 4006628, 4006628, 3313551, 3313551, 2463253, 3313551, 3313551, 2739619, 3682141, 2385743, 2385743, 2385743, 2385743, 3682141, 3682141, 3682141, 3682141, 5534424, 2909379, 2910491, 2279115, 2069338]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 158555562, 107168382, 180439258, 170456466, 180439258, 170456466, 107168382, 107168382, 107168382, 107168382, 77940789, 133850054, 130061845, 168575563, 182896826],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2428472, 3682141, 2109721, 2230291, 2109721, 2230291, 3682141, 3682141, 3682141, 3682141, 5136231, 2909379, 2992566, 2261613, 2080039]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133332273, 122834610, 122834610, 145479827, 107168382, 165558821, 165558821, 165558821, 165558821, 107168383, 107168383, 107168383, 107168383, 73766703, 133850054, 130061845, 167765963, 182896826],[3701770, 3701770, 3701770, 3701770, 3701770, 3189312, 3189312, 2920749, 3189312, 3189312, 2653994, 3682141, 2311849, 2311849, 2311849, 2311849, 3682141, 3682141, 3682141, 3682141, 5435340, 2909379, 2992566, 2275095, 2080039]⟩,
⟨48940,91822474499,15102890636,0,61995776,0,61995776,[109377441, 109377441, 109377441, 109377441, 109377441, 123422442, 123422442, 133332273, 123422442, 123422442, 146887063, 107168383, 167160283, 167160283, 167160283, 167160283, 107168383, 107168383, 107168383, 107168383, 74215926, 133850054, 130061845, 167853093, 182896826],[3605334, 3605334, 3605334, 3605334, 3605334, 3172853, 3172853, 2920749, 3172853, 3172853, 2623092, 3682141, 2285181, 2285181, 2285181, 2285181, 3682141, 3682141, 3682141, 3682141, 5399581, 2909379, 2992566, 2273644, 2080039]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 149833178, 107168382, 170513018, 170513018, 170513018, 170513018, 107168382, 107168382, 107168382, 107168382, 75156396, 133850054, 130061845, 168035506, 182896826],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2573723, 3682141, 2229608, 2229608, 2229608, 2229608, 3682141, 3682141, 3682141, 3682141, 5328834, 2909379, 2992566, 2270606, 2080039]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 129695169, 129695169, 161315242, 129695169, 129695169, 151508336, 114683083, 172419380, 172419380, 172419380, 172419380, 114683083, 114683083, 114683083, 114683083, 75691147, 134651400, 134582679, 168139225, 184291570],[3311072, 3311072, 3311072, 3311072, 3311072, 3000618, 3000618, 2382516, 3000618, 3000618, 2545827, 3420860, 2206583, 2206583, 2206583, 2206583, 3420860, 3420860, 3420860, 3420860, 5291844, 2891781, 2893290, 2268879, 2063194]⟩,
⟨45067,91822474499,14275540691,0,61995776,0,61995776,[102587170, 102587170, 102587170, 102587170, 102587170, 120515418, 120515418, 133332273, 120515418, 120515418, 143441907, 107168382, 163239629, 163239629, 163239629, 163239629, 107168382, 107168382, 107168382, 107168382, 73116150, 133850054, 130061845, 167639782, 182896826],[3851553, 3851553, 3851553, 3851553, 3851553, 3254245, 3254245, 2920749, 3254245, 3254245, 2698746, 3682141, 2350470, 2350470, 2350470, 2350470, 3682141, 3682141, 3682141, 3682141, 5487127, 2909379, 2992566, 2277196, 2080039]⟩]
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg mn ≤ 113193355146877699 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 ![5000000000000,1490000000000,0,0] 113193355146877699 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_3_1_0_0 113193355146877699 ≤ 115539618436277539 := by decide +kernel
end p_11_3_1_0_0_v

namespace p_11_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![453265845883,0,0,362710559],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3578883492,331449617,685651127],
![0,37724002004,7900392432,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2018957331180,301395302086,0,1543832775],
![7447650968460,218931950452,75127179630,0],
![902529011424,0,2701440549,0],
![42726684794239,804708085102,34724605553,0],
![18005194100537,0,25057345773,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973695840,111476029485,19927630687,471119770]
  | some i => match i.val with
    | 1 => ![440467638214,123355710055,18342320235,406666587]
    | 3 => ![434222249957,123528152855,18342320235,412714143]
    | 4 => ![434222249957,123528151863,18342320235,412714143]
    | 5 => ![1397627660877,100571812687,18312312846,483974170]
    | 7 => ![1410164572017,100571812687,18312312846,481062154]
    | 9 => ![1293568219557,100576047517,18328924146,522461361]
    | 10 => ![1529516336857,100770105247,19080627546,460898037]
    | 12 => ![1356982495840,102014843727,21674411054,497831912]
    | 13 => ![1820454182277,100638836287,18312312846,469215498]
    | 15 => ![1461173303637,100571812687,18312312846,469215498]
    | 16 => ![1644357078137,101470224815,19247556846,443030106]
    | 17 => ![1577562081477,100571812687,18312312846,469215498]
    | 18 => ![1731391758957,103995258825,23352636126,406453074]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[71498627, 71498627, 71498627, 71498627, 71498627, 103414776, 103414776, 133663588, 103414776, 103414776, 90872619, 95481129, 103414776, 103414776, 103414776, 103414776, 95481129, 95481129, 95481129, 95481129, 60450761, 114057337, 123080630, 166007761, 182393695],[5615887, 5615887, 5615887, 5615887, 5615887, 3816568, 3816568, 2913473, 3816568, 3816568, 4378253, 4151940, 3816568, 3816568, 3816568, 3816568, 4151940, 4151940, 4151940, 4151940, 6677658, 3442617, 3182424, 2304373, 2086116]⟩,
⟨66736,123354930052,18341244523,134019033,2905668,98911542,4006929,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481129, 103068045, 103068045, 103068045, 103068045, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 123080630, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4393641, 4151940, 3831225, 3831225, 3831225, 3831225, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3182424, 2304688, 2086116]⟩,
⟨66736,123354930052,18341244523,134019033,2905668,98911542,4006929,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481129, 103068045, 103068045, 103068045, 103068045, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123080630, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 4393641, 4151940, 3831225, 3831225, 3831225, 3831225, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3182424, 2304688, 2086116]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481129, 95481129, 95481129, 95481129, 68298113, 119130267, 123080630, 167529824, 182393695],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 3395923, 4151940, 2963395, 2963395, 2963395, 2963395, 4151940, 4151940, 4151940, 4151940, 5888084, 3293027, 3182424, 2279027, 2086116]⟩,
⟨49888,100511658668,12921800820,0,61995776,0,61995776,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481128, 132086289, 132086289, 132086289, 132086289, 95481129, 95481129, 95481129, 95481129, 68493359, 119256484, 123080630, 167567693, 182393695],[3485877, 3485877, 3485877, 3485877, 3485877, 3164266, 3164266, 2913473, 3164266, 3164266, 3378798, 4151940, 2948110, 2948110, 2948110, 2948110, 4151940, 4151940, 4151940, 4151940, 5870362, 3289493, 3182424, 2278396, 2086116]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841372, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 118082654, 123100219, 167215502, 182412152],[3813582, 3813582, 3813582, 3813582, 3813582, 3161124, 3161124, 2910811, 3161124, 3161124, 3570522, 4151342, 3111521, 3111521, 3111521, 3111521, 4151342, 4151342, 4151342, 4151342, 6035176, 3322359, 3181875, 2284261, 2085893]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 120458051, 123986662, 167928207, 183247378],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3215775, 4124273, 2802601, 2802601, 2802601, 2802601, 4124273, 4124273, 4124273, 4124273, 5707156, 3255851, 3157056, 2272393, 2075805]⟩,
⟨51784,101988034859,13129712534,0,61995776,0,61995776,[108558562, 108558562, 108558562, 108558562, 108558562, 129133696, 129133696, 158206649, 129133696, 129133696, 113472345, 100815020, 129133696, 129133696, 129133696, 129133696, 100815020, 100815020, 100815020, 100815020, 67665132, 118721076, 127045723, 167407051, 183567431],[3633805, 3633805, 3633805, 3633805, 3633805, 3012947, 3012947, 2434282, 3012947, 3012947, 3462957, 3926465, 3012947, 3012947, 3012947, 3012947, 3926465, 3926465, 3926465, 3926465, 5945537, 3304484, 3071407, 2281071, 2071940]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 136082929, 95481128, 154864972, 154864972, 154864972, 154864972, 95481128, 95481128, 95481128, 95481128, 74882969, 123387055, 123080630, 168807014, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2860346, 4151940, 2489930, 2489930, 2489930, 2489930, 4151940, 4151940, 4151940, 4151940, 5347748, 3173844, 3182424, 2257758, 2086116]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 118555323, 95481129, 134918222, 134918222, 134918222, 134918222, 95481129, 95481129, 95481129, 95481129, 69287740, 119770013, 123080630, 167721770, 182393695],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3309125, 4151940, 2885922, 2885922, 2885922, 2885922, 4151940, 4151940, 4151940, 4151940, 5798260, 3275115, 3182424, 2275831, 2086116]⟩,
⟨48940,101442837646,13101749116,0,61995776,0,61995776,[131548526, 131548526, 131548526, 131548526, 131548526, 130048351, 130048351, 140490190, 130048351, 130048351, 127491984, 98845317, 145088312, 145088312, 145088312, 145088312, 98845317, 98845317, 98845317, 98845317, 72140535, 121614205, 124183512, 168275095, 183432855],[2959919, 2959919, 2959919, 2959919, 2959919, 2992862, 2992862, 2763564, 2992862, 2992862, 3058913, 4009729, 2662592, 2662592, 2662592, 2662592, 4009729, 4009729, 4009729, 4009729, 5564789, 3223481, 3151545, 2266616, 2073565]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481128, 95481128, 95481128, 71100308, 120941749, 123080630, 168073334, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3150149, 4151940, 2744026, 2744026, 2744026, 2744026, 4151940, 4151940, 4151940, 4151940, 5647594, 3242309, 3182424, 2269976, 2086116]⟩,
⟨50132,103970004169,12161885450,0,61995776,0,61995776,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 170456466, 149920347, 149920347, 131737988, 106705700, 149920347, 149920347, 149920347, 149920347, 106705700, 106705700, 106705700, 106705700, 73495961, 122490422, 129024762, 168537992, 184503454],[2807020, 2807020, 2807020, 2807020, 2807020, 2572271, 2572271, 2230291, 2572271, 2572271, 2955758, 3698228, 2572271, 2572271, 2572271, 2572271, 3698228, 3698228, 3698228, 3698228, 5456892, 3198948, 3015997, 2262238, 2060635]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 119687462, 124953991, 167697002, 183807409],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 3320325, 3910379, 2895919, 2895919, 2895919, 2895919, 3910379, 3910379, 3910379, 3910379, 5809850, 3277427, 3129972, 2276243, 2069042]⟩]
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg mn ≤ 114091318441214307 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 ![5000000000000,1490000000000,0,0] 114091318441214307 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_8_8_0_0 114091318441214307 ≤ 116538013470471981 := by decide +kernel
end p_11_8_8_0_0_v

namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305298041757,2306725652,1197115497,0],
![0,61954064144,8782446388,611801195],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2150577186097,251492569674,0,448419235],
![8389567403028,246473777420,75615063364,1182300895],
![0,0,0,0],
![42580744814655,804111086247,60700606031,0],
![18052455836401,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314289912403,100635765641,17812151504,514100799]
  | some i => match i.val with
    | 1 => ![440467644161,126610473939,17842158719,406668675]
    | 3 => ![440467644161,126610472947,17842158719,406668675]
    | 4 => ![440467644161,126610472947,17842158719,406668675]
    | 5 => ![1417946453703,100635765641,17812151504,475028890]
    | 7 => ![1483216256943,100795798841,18414309104,457452111]
    | 9 => ![1438031863903,100639702301,17828762804,468755611]
    | 10 => ![1529516322183,100816085141,18607084291,447709099]
    | 12 => ![1359988172662,101982481781,20998462581,496686592]
    | 13 => ![1821052393023,100635765641,17812151504,469220315]
    | 15 => ![1461173288963,100635765641,17812151504,469220315]
    | 16 => ![1614461021223,101368142952,19278435104,431282899]
    | 17 => ![1577562066803,100635765641,17812151504,469220315]
    | 18 => ![1749596972662,103376668751,23319247781,406899603]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411047, 126100167, 122531294, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488956, 3575841, 3575841, 3575841, 3575841, 4488956, 4488956, 4488956, 4488956, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4093758, 4488957, 3575841, 3575841, 3575841, 3575841, 4488957, 4488957, 4488957, 4488957, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767890, 139675955, 139675955, 139675955, 139675955, 101767890, 101767890, 101767890, 101767890, 72672094, 126100166, 122531294, 168056343, 182896826],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 3192072, 3886185, 2781445, 2781445, 2781445, 2781445, 3886185, 3886185, 3886185, 3886185, 5522475, 3097881, 3197804, 2270259, 2080039]⟩,
⟨49888,100672459871,12886963539,0,61995776,0,61995776,[118657264, 118657264, 118657264, 118657264, 118657264, 126349942, 126349942, 138058904, 126349942, 126349942, 125920246, 103933927, 143299644, 143299644, 143299644, 143299644, 103933927, 103933927, 103933927, 103933927, 73688569, 126830941, 123241386, 168253497, 183565890],[3306271, 3306271, 3306271, 3306271, 3306271, 3090888, 3090888, 2816954, 3090888, 3090888, 3102919, 3794622, 2701870, 2701870, 2701870, 2701870, 3794622, 3794622, 3794622, 3794622, 5441560, 3077421, 3177923, 2266976, 2071959]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841373, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 126117967, 122550883, 168117013, 182915283],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 3164637, 3883659, 2756957, 2756957, 2756957, 2756957, 3883659, 3883659, 3883659, 3883659, 5497575, 3097383, 3197256, 2269249, 2079816]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 126923458, 123437326, 168393351, 183750509],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3039677, 3781267, 2645423, 2645423, 2645423, 2645423, 3781267, 3781267, 3781267, 3781267, 5384162, 3074831, 3172437, 2264647, 2069729]⟩,
⟨51784,101862512558,13157719234,0,61995776,0,61995776,[108799020, 108799020, 108799020, 108799020, 108799020, 119508500, 119508500, 156923530, 119508500, 119508500, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 129967414, 126289091, 167881274, 184078076],[3625445, 3625445, 3625445, 3625445, 3625445, 3282437, 3282437, 2455650, 3282437, 3282437, 3271237, 3591134, 2852105, 2852105, 2852105, 2852105, 3591134, 3591134, 3591134, 3591134, 5594325, 2994639, 3092592, 2273174, 2065772]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729133, 123729132, 142401658, 101767890, 162055806, 162055806, 162055806, 162055806, 101767890, 101767890, 101767890, 101767890, 78949828, 126100166, 122531294, 169273965, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2721589, 3886185, 2370184, 2370184, 2370184, 2370184, 3886185, 3886185, 3886185, 3886185, 5066433, 3097881, 3197804, 2249982, 2080039]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729133, 133663588, 123729133, 123729133, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 126100166, 122531294, 168186914, 182896826],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3133027, 3886185, 2728744, 2728744, 2728744, 2728744, 3886185, 3886185, 3886185, 3886185, 5468887, 3097881, 3197804, 2268085, 2080039]⟩,
⟨48940,101346966545,13121691361,0,61995776,0,61995776,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 127879637, 124260402, 168649935, 184526030],[3012439, 3012439, 3012439, 3012439, 3012439, 2914069, 2914069, 2678445, 2914069, 2914069, 2942911, 3686525, 2561184, 2561184, 2561184, 2561184, 3686525, 3686525, 3686525, 3686525, 5288984, 3048059, 3149392, 2260374, 2060362]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 126100166, 122531294, 168538478, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2982441, 3886185, 2595298, 2595298, 2595298, 2595298, 3886185, 3886185, 3886185, 3886185, 5328733, 3097881, 3197804, 2262230, 2080039]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 173863568, 141138994, 141138994, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 131670159, 129025866, 169058126, 185052098],[2775038, 2775038, 2775038, 2775038, 2775038, 2749317, 2749317, 2189141, 2749317, 2749317, 2798140, 3385178, 2436247, 2436247, 2436247, 2436247, 3385178, 3385178, 3385178, 3385178, 5143409, 2957248, 3015967, 2253577, 2054009]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767890, 133921104, 133921104, 133921104, 133921104, 101767891, 101767891, 101767891, 101767891, 71057811, 126100166, 122531294, 167743238, 182896826],[3752556, 3752556, 3752556, 3752556, 3752556, 3353472, 3353472, 2913473, 3353472, 3353472, 3333657, 3886185, 2907818, 2907818, 2907818, 2907818, 3886185, 3886185, 3886185, 3886185, 5650977, 3097881, 3197804, 2275473, 2080039]⟩]
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg mn ≤ 114270151444319962 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 ![5000000000000,1490000000000,0,0] 114270151444319962 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_1_0_0 114270151444319962 ≤ 116616414733719802 := by decide +kernel
end p_11_9_1_0_0_v

namespace p_11_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23154034983,499294698,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41298968713,0,685651127],
![0,0,8231842049,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2195332084100,299182921414,0,460216722],
![7447650968460,221145653598,75132131948,1075271003],
![43629213805662,804706762628,2994663221,0],
![0,0,34427916438,0],
![18005194100537,0,25055859898,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1480007638098,100621250320,18174532848,473185940]
  | some i => match i.val with
    | 1 => ![440467567340,125740533526,17843025537,406668675]
    | 3 => ![440467567340,125740532534,17843025537,406668675]
    | 4 => ![440467567340,125740532534,17843025537,406668675]
    | 5 => ![1417946468378,100540012712,17813018148,487600172]
    | 7 => ![1489860976878,100968715122,18244044348,470896868]
    | 9 => ![1438031878578,100540012712,17829629448,482934684]
    | 10 => ![1529516336858,100717065058,18607951108,461686196]
    | 12 => ![1392263295841,100540012712,19632302934,493565108]
    | 13 => ![1821051083458,100638856372,17813018148,469211988]
    | 15 => ![1461173303638,100540012712,17813018148,477559732]
    | 16 => ![1681716868078,102101869890,18612893148,446816308]
    | 17 => ![1577562081478,100540012712,17813018148,469211988]
    | 18 => ![1749596895841,103283820728,23319824150,410570180]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125567310724,17841949825,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 81963453, 95481128, 93275975, 93275975, 93275975, 93275975, 95481128, 95481128, 95481128, 95481128, 60353501, 113994462, 123432251, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4873098, 4151940, 4256867, 4256867, 4256867, 4256867, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3172579, 2304688, 2086116]⟩,
⟨66736,125567310724,17841949825,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 81963453, 95481129, 93275975, 93275975, 93275975, 93275975, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123432251, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4873098, 4151940, 4256867, 4256867, 4256867, 4256867, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3172579, 2304688, 2086116]⟩,
⟨66736,125567310724,17841949825,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 81963453, 95481128, 93275975, 93275975, 93275975, 93275975, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 123432251, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 4873098, 4151940, 4256867, 4256867, 4256867, 4256867, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3172579, 2304688, 2086116]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68614548, 119334827, 123432251, 167591199, 182393695],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5859363, 3287300, 3172579, 2278005, 2086116]⟩,
⟨49888,100940810902,12828825788,0,61995776,0,61995776,[119188833, 119188833, 119188833, 119188833, 119188833, 126641469, 126641469, 136809762, 126641469, 126641469, 111350364, 97031581, 126718841, 126718841, 126718841, 126718841, 97031581, 97031581, 97031581, 97031581, 69734502, 120058823, 123940537, 167808424, 182872613],[3291388, 3291388, 3291388, 3291388, 3291388, 3082726, 3082726, 2844385, 3082726, 3082726, 3536736, 4086399, 3080559, 3080559, 3080559, 3080559, 4086399, 4086399, 4086399, 4086399, 5757709, 3267029, 3158347, 2274388, 2080332]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841373, 133784840, 123841373, 123841373, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68927349, 119537037, 123451840, 167651869, 182412152],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4151940, 3161124, 3161124, 3161124, 3161124, 4151940, 4151940, 4151940, 4151940, 5830971, 3281638, 3172030, 2276995, 2085893]⟩,
⟨58946,100688900723,18606904752,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 113284962, 96121473, 128920450, 128920450, 128920450, 128920450, 96121473, 96121473, 96121473, 96121473, 70352072, 120458051, 124338283, 167928207, 183247378],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 3469472, 4124871, 3018918, 3018918, 3018918, 3018918, 4124871, 4124871, 4124871, 4124871, 5707156, 3255851, 3147211, 2272393, 2075805]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[111381021, 111381021, 111381021, 111381021, 111381021, 121300361, 121300361, 146945236, 121300361, 121300361, 106589038, 95481128, 121300361, 121300361, 121300361, 121300361, 95481128, 95481128, 95481128, 95481128, 68214574, 119076263, 125577989, 167513620, 183655633],[3535671, 3535671, 3535671, 3535671, 3535671, 3232268, 3232268, 2621815, 3232268, 3232268, 3702284, 4151940, 3232268, 3232268, 3232268, 3232268, 4151940, 4151940, 4151940, 4151940, 5895667, 3294539, 3112501, 2279297, 2070875]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 127507567, 95481128, 145106046, 145106046, 145106046, 145106046, 95481128, 95481128, 95481128, 95481128, 74892266, 123393065, 123432251, 168808817, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3058476, 4151940, 2662202, 2662202, 2662202, 2662202, 4151940, 4151940, 4151940, 4151940, 5347105, 3173676, 3172579, 2257728, 2086116]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 109950837, 95481128, 125126152, 125126152, 125126152, 125126152, 95481128, 95481128, 95481128, 95481128, 69287740, 119770013, 123432251, 167721770, 182393695],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 3585397, 4151940, 3125152, 3125152, 3125152, 3125152, 4151940, 4151940, 4151940, 4151940, 5798260, 3275115, 3172579, 2275831, 2086116]⟩,
⟨48940,102087269467,12967700197,0,61995776,0,61995776,[134537310, 134537310, 134537310, 134537310, 134537310, 129133696, 129133696, 139502095, 129133696, 129133696, 120710105, 98358378, 137370405, 137370405, 137370405, 137370405, 98358378, 98358378, 98358378, 98358378, 72722355, 121990323, 124375501, 168387944, 183282445],[2894287, 2894287, 2894287, 2894287, 2894287, 3012947, 3012947, 2785262, 3012947, 3012947, 3248794, 4030312, 2832073, 2832073, 2832073, 2832073, 4030312, 4030312, 4030312, 4030312, 5518474, 3212950, 3146169, 2264737, 2075382]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 115628884, 95481128, 131587878, 131587878, 131587878, 131587878, 95481128, 95481128, 95481128, 95481128, 71100308, 120941749, 123432251, 168073334, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3391060, 4151940, 2959055, 2959055, 2959055, 2959055, 4151940, 4151940, 4151940, 4151940, 5647594, 3242309, 3172579, 2269976, 2086116]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 173861447, 141138994, 141138994, 124021639, 104942525, 141138994, 141138994, 141138994, 141138994, 104942525, 104942525, 104942525, 104942525, 73779475, 122673700, 129926481, 168592982, 184548967],[2775038, 2775038, 2775038, 2775038, 2775038, 2749317, 2749317, 2189166, 2749317, 2749317, 3156077, 3759532, 2749317, 2749317, 2749317, 2749317, 3759532, 3759532, 3759532, 3759532, 5434324, 3193817, 2995538, 2261323, 2060085]⟩,
⟨51867,100592982488,17548650212,0,61995776,0,61995776,[118400571, 118400571, 118400571, 118400571, 118400571, 126171801, 126171802, 136302384, 126171802, 126171802, 110869670, 95774937, 126171801, 126171801, 126171801, 126171801, 95774937, 95774937, 95774937, 95774937, 69581053, 119959625, 123858566, 167778661, 182795378],[3313458, 3313458, 3313458, 3313458, 3313458, 3095876, 3095876, 2855527, 3095876, 3095876, 3553450, 4139520, 3095876, 3095876, 3095876, 3095876, 4139520, 4139520, 4139520, 4139520, 5771637, 3269807, 3160643, 2274883, 2081265]⟩]
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg mn ≤ 112003748386651376 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 ![5000000000000,1490000000000,0,0] 112003748386651376 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_8_0_0 112003748386651376 ≤ 114378612685067686 := by decide +kernel
end p_11_9_8_0_0_v

namespace p_11_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737538952724,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5448766820,8231842049,20385685],
![0,35854118677,0,665265443],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250392476776,1325035337639,78577613690,451280234],
![7447650968460,0,0,1071590391],
![990261942447,0,0,0],
![42638951863216,0,33977100497,0],
![18005194100537,0,25055857319,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369350502037,100543438649,17812151329,511504423]
  | some i => match i.val with
    | 1 => ![440467567339,125571931608,17842158719,406668675]
    | 3 => ![440467567339,125571931608,17842158719,406668675]
    | 4 => ![440467567339,125571931608,17842158719,406668675]
    | 5 => ![1473006712277,100540013704,17812151329,487428791]
    | 7 => ![1534125685237,100891874988,18165922429,473232919]
    | 9 => ![1493092453537,100543928756,17828762629,482763303]
    | 10 => ![1584576580757,100720981102,18607084291,461514815]
    | 12 => ![1462344495840,100540012712,20858288923,489904911]
    | 13 => ![1821052407697,100540013704,17812151329,469206607]
    | 15 => ![1461173303637,100540012712,17812151329,490176831]
    | 16 => ![1681757919517,102102569490,18612026329,446811775]
    | 17 => ![1577562081477,100540012712,17812151329,469206607]
    | 18 => ![1749596895840,103283820728,22195857131,423187279]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 123963877, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3157694, 2304688, 2086116]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123963877, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3157694, 2304688, 2086116]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123963877, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4411260, 4411260, 3212708, 4411260, 4411260, 5043780, 4151940, 4411260, 4411260, 4411260, 4411260, 4151940, 4151940, 4151940, 4151940, 6688871, 3444803, 3157694, 2304688, 2086116]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481129, 95481128, 95481128, 69472026, 119889145, 123963877, 167757514, 182393695],[3329139, 3329139, 3329139, 3329139, 3329139, 3192346, 3192346, 2913473, 3192346, 3192346, 3658720, 4151940, 3192346, 3192346, 3192346, 3192346, 4151940, 4151940, 4151940, 4151940, 5781533, 3271780, 3157694, 2275235, 2086116]⟩,
⟨49888,100863892359,12845490047,0,61995776,0,61995776,[122730010, 122730010, 122730010, 122730010, 122730010, 126119480, 126119480, 136245862, 126119480, 126119480, 110823694, 96753688, 126119480, 126119480, 126119480, 126119480, 96753688, 96753688, 96753688, 96753688, 70423855, 120504456, 124381060, 167942130, 182786774],[3192240, 3192240, 3192240, 3192240, 3192240, 3097341, 3097341, 2856768, 3097341, 3097341, 3555048, 4098146, 3097341, 3097341, 3097341, 3097341, 4098146, 4098146, 4098146, 4098146, 5701442, 3254552, 3146014, 2272161, 2081368]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 120091355, 123983466, 167818185, 182412152],[3284150, 3284150, 3284150, 3284150, 3284150, 3161124, 3161124, 2910811, 3161124, 3161124, 3624650, 4151342, 3161124, 3161124, 3161124, 3161124, 4151342, 4151342, 4151342, 4151342, 5753141, 3266118, 3157146, 2274225, 2085893]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920451, 139271728, 128920451, 128920451, 113284962, 96135624, 128920450, 128920450, 128920450, 128920450, 96135624, 96135624, 96135624, 96135624, 71209550, 121012369, 124869909, 168094522, 183247378],[3079236, 3079236, 3079236, 3079236, 3079236, 3018918, 3018918, 2790321, 3018918, 3018918, 3469472, 4124273, 3018918, 3018918, 3018918, 3018918, 4124273, 4124273, 4124273, 4124273, 5638898, 3240331, 3132327, 2269623, 2075805]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[116987504, 116987504, 116987504, 116987504, 116987504, 122134286, 122134286, 155900365, 122134286, 122134286, 107321825, 95481128, 122134286, 122134286, 122134286, 122134286, 95481128, 95481128, 95481128, 95481128, 69305975, 119781801, 127556375, 167725307, 183830836],[3353021, 3353021, 3353021, 3353021, 3353021, 3208920, 3208920, 2472688, 3208920, 3208920, 3676806, 4151940, 3208920, 3208920, 3208920, 3208920, 4151940, 4151940, 4151940, 4151940, 5796604, 3274785, 3057110, 2275772, 2068759]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 124821482, 95481129, 142049231, 142049231, 142049231, 142049231, 95481129, 95481128, 95481128, 95481128, 74892282, 123393076, 123963877, 168808821, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3133682, 4151940, 2729329, 2729329, 2729329, 2729329, 4151940, 4151940, 4151940, 4151940, 5347104, 3173676, 3157694, 2257728, 2086116]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 119770013, 123963877, 167721770, 182393695],[3355644, 3355644, 3355644, 3355644, 3355644, 3210740, 3210740, 2913473, 3210740, 3210740, 3678792, 4151940, 3210740, 3210740, 3210740, 3210740, 4151940, 4151940, 4151940, 4151940, 5798260, 3275115, 3157694, 2275831, 2086116]⟩,
⟨48940,102087978884,12967552631,0,61995776,0,61995776,[134540600, 134540600, 134540600, 134540600, 134540600, 129133696, 129133696, 139502095, 129133696, 129133696, 118025976, 98358378, 134315815, 134315815, 134315815, 134315815, 98358378, 98358378, 98358378, 98358378, 72722995, 121990737, 124907126, 168388068, 183282445],[2894214, 2894214, 2894214, 2894214, 2894214, 3012947, 3012947, 2785262, 3012947, 3012947, 3323946, 4030312, 2899151, 2899151, 2899151, 2899151, 4030312, 4030312, 4030312, 4030312, 5518423, 3212939, 3131285, 2264735, 2075382]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481128, 95481128, 95481128, 71100308, 120941749, 123963877, 168073334, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 3481370, 4151940, 3029822, 3029822, 3029822, 3029822, 4151940, 4151940, 4151940, 4151940, 5647594, 3242309, 3157694, 2269976, 2086116]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 165663634, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 122673700, 129133696, 168592982, 184548967],[2775038, 2775038, 2775038, 2775038, 2775038, 2816444, 2816444, 2310104, 2816444, 2816444, 3231284, 3759532, 2816444, 2816444, 2816444, 2816444, 3759532, 3759532, 3759532, 3759532, 5434324, 3193817, 3012947, 2261323, 2060085]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 118845589, 123963877, 167444410, 182393695],[3599404, 3599404, 3599404, 3599404, 3599404, 3353472, 3353472, 2913473, 3353472, 3353472, 3843186, 4151940, 3353472, 3353472, 3353472, 3353472, 4151940, 4151940, 4151940, 4151940, 5928055, 3300998, 3157694, 2280449, 2086116]⟩]
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg mn ≤ 111497741479293172 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 ![5000000000000,1490000000000,0,0] 111497741479293172 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_9_0_0 111497741479293172 ≤ 113844004768693012 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383005277751,7663748577,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1194246649030,93484406040,11483853369,0],
![0,0,0,555976064],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,222915558851,81518517088,1353485742],
![8992943482885,261621635849,0,0],
![41810948439615,0,0,123648603],
![0,799577861869,29190854447,0],
![18052455836401,0,25123843873,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973594883,119573284664,18399307206,480825903]
  | some i => match i.val with
    | 1 => ![440467374900,127883484004,17320482739,406659964]
    | 3 => ![415725093819,128038226372,17320482739,431059782]
    | 4 => ![415725093819,128038227364,17320482739,431059782]
    | 5 => ![1397627646203,104853431753,17290475523,504589407]
    | 7 => ![1405530379463,104853335423,17290475523,504589407]
    | 9 => ![1295879996863,104853335423,17596282023,521390295]
    | 10 => ![1529516322183,105184356921,17617437609,497993663]
    | 12 => ![1364572629443,105226497773,18716655289,494939705]
    | 13 => ![1821676110063,104853431753,17290475523,504589407]
    | 15 => ![1461173288963,104853335423,17290475523,504589407]
    | 16 => ![1564901008163,107051459149,19492328521,456231359]
    | 17 => ![1577562066803,104853431753,17290475523,504589407]
    | 18 => ![1729232572662,106977932363,22460208953,440916322]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 133850054, 130061845, 166528777, 182896826],[5498091, 5498091, 5498091, 5498091, 5498091, 4544801, 4544801, 4077593, 4544801, 4544801, 3228079, 4324815, 2265836, 2265836, 2265836, 2265836, 4324815, 4324815, 4324815, 4324815, 5970682, 2909379, 2992566, 2295697, 2080039]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,104736788818,14136281002,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 133850054, 130061845, 167994968, 182896826],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 2661672, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5343292, 2909379, 2992566, 2271281, 2080039]⟩,
⟨49888,104736788818,12006434241,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 145515745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75070465, 133850055, 130061845, 168018839, 182896826],[3498768, 3498768, 3498768, 3498768, 3498768, 3403816, 3403816, 3094948, 3403816, 3403816, 2653206, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5334778, 2909378, 2992566, 2270884, 2080039]⟩,
⟨53272,104736788818,15092427246,0,61995776,0,61995776,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 140166429, 104603362, 194261762, 194261762, 194261762, 194261762, 104603362, 104603362, 104603362, 104603362, 73362836, 133850055, 130422467, 167687629, 183236611],[3805764, 3805764, 3805764, 3805764, 3805764, 3461479, 3461479, 3099499, 3461479, 3461479, 2770674, 3771325, 1942777, 1942777, 1942777, 1942777, 3771325, 3771325, 3771325, 3771325, 5467490, 2909378, 2984647, 2276399, 2075935]⟩,
⟨58946,105164611572,17616391253,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 151564432, 104583712, 196447783, 196447783, 196447783, 196447783, 104583712, 104583712, 104583712, 104583712, 77001350, 134214550, 130416025, 168393351, 183230542],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 3033568, 3308044, 3308044, 2544893, 3772008, 1916374, 1916374, 1916374, 1916374, 3772008, 3772008, 3772008, 3772008, 5201214, 2901374, 2984788, 2264647, 2076009]⟩,
⟨51784,105110260995,12433077372,0,61995776,0,61995776,[109165759, 109165759, 109165759, 109165759, 109165759, 118159382, 118159382, 131199494, 118159382, 118159382, 143517607, 108634561, 198906282, 198906282, 198906282, 198906282, 108634561, 108634561, 108634561, 108634561, 74432612, 134305708, 131744016, 167895122, 184089537],[3612694, 3612694, 3612694, 3612694, 3612694, 3320210, 3320210, 2967584, 3320210, 3320210, 2697084, 3631163, 1886681, 1886681, 1886681, 1886681, 3631163, 3631163, 3631163, 3631163, 5382332, 2899373, 2955626, 2272944, 2065634]⟩,
⟨46746,104736788818,9951238149,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 165817517, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 81551274, 133850054, 130061845, 169275849, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2307541, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 4897612, 2909379, 2992566, 2249951, 2080039]⟩,
⟨49416,104736788818,11833046761,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 133850055, 130061845, 168186914, 182896826],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 2600415, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5274837, 2909378, 2992566, 2268085, 2080039]⟩,
⟨48940,107033824414,11938762273,0,61995776,0,61995776,[125192038, 125192038, 125192038, 125192038, 125192038, 131704243, 131704243, 142279036, 131704243, 131704243, 153290682, 111424753, 209297847, 209297847, 209297847, 209297847, 111424753, 111424753, 111424753, 111424753, 77552410, 136522571, 132658725, 168500234, 184590358],[3123307, 3123307, 3123307, 3123307, 3123307, 2956499, 2956499, 2724282, 2956499, 2956499, 2516146, 3534150, 1785668, 1785668, 1785668, 1785668, 3534150, 3534150, 3534150, 3534150, 5163096, 2850691, 2935540, 2262867, 2059585]⟩,
⟨54848,104736788818,14682976947,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 133850054, 130061845, 168538478, 182896826],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 2505860, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5149457, 2909379, 2992566, 2262230, 2080039]⟩,
⟨50132,106863652937,11530756317,0,61995776,0,61995776,[138338550, 138338550, 138338550, 138338550, 138338550, 130910346, 130910346, 158576363, 130910346, 130910346, 161307630, 122100584, 223562123, 223562123, 202924354, 202924354, 122100584, 122100584, 122100584, 122100584, 80111611, 136444928, 136158584, 168996613, 185001187],[2810813, 2810813, 2810813, 2810813, 2810813, 2973933, 2973933, 2428126, 2973933, 2973933, 2382643, 3209863, 1668204, 1668204, 1838152, 1838152, 3209863, 3209863, 3209863, 3209863, 4986070, 2852396, 2858684, 2254601, 2054623]⟩,
⟨57995,119572504661,18398219937,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136476, 147830282, 107395870, 201730079, 201730079, 201730079, 201730079, 107395870, 107395870, 107395870, 107395870, 75809321, 135163312, 131337935, 168162146, 184099186],[3374010, 3374010, 3374010, 3374010, 3374010, 3152862, 3152862, 2903810, 3152862, 3152862, 2607076, 3674231, 1852576, 1852576, 1852576, 1852576, 3674231, 3674231, 3674231, 3674231, 5283670, 2880540, 2964543, 2268497, 2065518]⟩]
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg mn ≤ 116233890326581387 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 ![5000000000000,1490000000000,0,0] 116233890326581387 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_0_0_0_0 116233890326581387 ≤ 118680585355839061 := by decide +kernel
end p_15_0_0_0_0_v

namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444100,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![848948132430,20707854432,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![23191144783,52226145347,8482208969,679019821],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,303795404349,77113231555,1542722113],
![7447650968460,1021852853405,0,0],
![43629213805662,0,0,0],
![0,0,61516222738,0],
![18005194100537,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![780106595277,91501800536,17043063138,564019626]
  | some i => match i.val with
    | 1 => ![440467567340,128979770425,17073070526,407247638]
    | 3 => ![440467567340,128979770425,17073070526,407247638]
    | 4 => ![440467567340,128979770425,17073070526,407247638]
    | 5 => ![757043962497,91549874570,17067421922,581903058]
    | 7 => ![953777029617,92551698731,18039838338,497977714]
    | 9 => ![778447322557,95374546966,17067305804,565206046]
    | 10 => ![828644011440,99700752246,18826809530,529316841]
    | 12 => ![700305611440,91473598712,17559909738,630998789]
    | 13 => ![1032728218417,91612669670,17043063138,525513946]
    | 15 => ![835221464077,91612669670,17043063138,525514146]
    | 16 => ![681940353017,93075270528,17043063138,649472691]
    | 17 => ![835221464077,94037097291,17067835249,525514146]
    | 18 => ![687308821977,92607076084,20036964310,644072425]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128978990422,17071994814,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 121035499, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3239684, 2304688, 2086116]⟩,
⟨66736,128978990422,17071994814,135946601,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 121035499, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3239684, 2304688, 2086116]⟩,
⟨66736,128978990422,17071994814,135946601,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 121035499, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 4461790, 4461790, 4000449, 4461790, 4461790, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3239684, 2304688, 2086116]⟩,
⟨53888,91528203163,17066398998,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586317, 120569943, 108586317, 108586317, 79480085, 91816083, 110154346, 110154346, 110154346, 110154346, 91816083, 91816083, 91816083, 91816083, 64814475, 116878265, 121035499, 166854141, 182393695],[4247463, 4247463, 4247463, 4247463, 4247463, 3632840, 3632840, 3252719, 3632840, 3632840, 5029754, 4330601, 3578321, 3578321, 3578321, 3578321, 4330601, 4330601, 4330601, 4330601, 6213150, 3356080, 3239684, 2290279, 2086116]⟩,
⟨49888,92532507466,14650469069,0,61995776,0,61995776,[117750204, 117750204, 117750204, 117750204, 117750204, 121888086, 121888086, 131674720, 121888086, 121888086, 89077761, 95401603, 123456114, 123456114, 123456114, 123456114, 95401603, 95401603, 95401603, 95401603, 67878281, 118858866, 122210941, 167448393, 183501223],[3331667, 3331667, 3331667, 3331667, 3331667, 3215813, 3215813, 2957148, 3215813, 3215813, 4468905, 4155301, 3171911, 3171911, 3171911, 3171911, 4155301, 4155301, 4155301, 4155301, 5926191, 3300626, 3206773, 2280383, 2072740]⟩,
⟨53272,95373766963,17066273102,0,61995776,0,61995776,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 80524248, 91816083, 111601490, 111601490, 111601490, 111601490, 91816083, 91816083, 91816083, 91816083, 65147796, 117093741, 121035499, 166918792, 182393695],[4125587, 4125587, 4125587, 4125587, 4125587, 3582524, 3582524, 3207729, 3582524, 3582524, 4958693, 4330601, 3528005, 3528005, 3528005, 3528005, 4330601, 4330601, 4330601, 4330601, 6178931, 3350047, 3239684, 2289202, 2086116]⟩,
⟨58946,99699972243,18825763174,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 82973108, 98136689, 114995454, 114995454, 114995454, 114995454, 98136689, 98136689, 98136689, 98136689, 65929531, 117599094, 123107584, 167070416, 183288815],[3863622, 3863622, 3863622, 3863622, 3863622, 3464519, 3464519, 3102217, 3464519, 3464519, 4813050, 4039684, 3410000, 3410000, 3410000, 3410000, 4039684, 4039684, 4039684, 4039684, 6103071, 3335898, 3181669, 2286677, 2075305]⟩,
⟨51784,91432409628,15484897386,0,61995776,0,61995776,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 76712081, 91922780, 106318068, 106318068, 106318068, 106318068, 91922780, 91922780, 91922780, 91922780, 63930862, 116307052, 121644987, 166682757, 182967969],[4605826, 4605826, 4605826, 4605826, 4605826, 3766225, 3766225, 3371982, 3766225, 3766225, 5221224, 4325212, 3711706, 3711706, 3711706, 3711706, 4325212, 4325212, 4325212, 4325212, 6303862, 3372073, 3222619, 2293133, 2079180]⟩,
⟨46746,91591514449,12785230971,0,61995776,0,61995776,[124398992, 124398992, 124398992, 124398992, 124398992, 111121767, 111121767, 124398992, 111121767, 111121767, 92929412, 91816083, 128794259, 128794259, 128794259, 128794259, 91816083, 91816083, 91816083, 91816083, 69107820, 119653703, 121035499, 167686873, 182393695],[3145511, 3145511, 3145511, 3145511, 3145511, 3544685, 3544685, 3145511, 3544685, 3544685, 4274370, 4330601, 3022451, 3022451, 3022451, 3022451, 4330601, 4330601, 4330601, 4330601, 5814590, 3278372, 3239684, 2276412, 2086116]⟩,
⟨49416,91591514449,14664527034,0,61995776,0,61995776,[103113721, 103113721, 103113721, 103113721, 103113721, 111121767, 111121767, 124398992, 111121767, 111121767, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 117665314, 121035499, 167090284, 182393695],[3829294, 3829294, 3829294, 3829294, 3829294, 3544685, 3544685, 3145511, 3544685, 3544685, 4793965, 4330601, 3396343, 3396343, 3396343, 3396343, 4330601, 4330601, 4330601, 4330601, 6093773, 3334044, 3239684, 2286347, 2086116]⟩,
⟨48940,91448941402,15180589636,0,61995776,0,61995776,[84190090, 84190090, 84190090, 84190090, 84190090, 103508307, 103508307, 114931521, 103508307, 103508307, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816082, 91816082, 91816082, 63644853, 116122161, 121035499, 166627283, 182393695],[4740672, 4740672, 4740672, 4740672, 4740672, 3812614, 3812614, 3412222, 3812614, 3812614, 5283199, 4330601, 3754880, 3754880, 3754880, 3754880, 4330601, 4330601, 4330601, 4330601, 6333224, 3377249, 3239684, 2294057, 2086116]⟩,
⟨54848,94036317288,17066809045,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 124398992, 113872162, 113872162, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 117665314, 121035499, 167090284, 182393695],[3829294, 3829294, 3829294, 3829294, 3829294, 3449056, 3449056, 3145511, 3449056, 3449056, 4793965, 4330601, 3396343, 3396343, 3396343, 3396343, 4330601, 4330601, 4330601, 4330601, 6093773, 3334044, 3239684, 2286347, 2086116]⟩,
⟨50132,91417742471,14899639295,0,61995776,0,61995776,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 76078033, 91816082, 105439318, 105439318, 105439318, 105439318, 91816083, 91816083, 91816083, 91816083, 63728459, 116176208, 124566397, 166643499, 182935477],[4701254, 4701254, 4701254, 4701254, 4701254, 3797270, 3797270, 3399301, 3797270, 3797270, 5265082, 4330601, 3742259, 3742259, 3742259, 3742259, 4330601, 4330601, 4330601, 4330601, 6324641, 3375736, 3140824, 2293787, 2079572]⟩,
⟨45067,91479724909,14340948170,0,61995776,0,61995776,[96309389, 96309389, 96309389, 96309389, 96309389, 106644891, 106644891, 122301365, 106644891, 106644891, 80605197, 91816083, 111713680, 111713680, 111713680, 111713680, 91816083, 91816083, 91816083, 91816083, 65173637, 117110446, 121035499, 166923804, 182393695],[4116927, 4116927, 4116927, 4116927, 4116927, 3700342, 3700342, 3204242, 3700342, 3700342, 4953878, 4330601, 3524104, 3524104, 3524104, 3524104, 4330601, 4330601, 4330601, 4330601, 6176278, 3349579, 3239684, 2289119, 2086116]⟩]
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg mn ≤ 103920035985068913 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 ![5000000000000,1490000000000,0,0] 103920035985068913 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_11_0_0 103920035985068913 ≤ 106266299274468753 := by decide +kernel
end p_15_11_11_0_0_v

namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,16945678605,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698615539782,14751039577,10534392845,608729573],
![0,60654289898,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219180465841,498134919659,76633946152,437777764],
![8389567403028,0,0,1149889456],
![42580744814655,0,0,0],
![0,804111086247,35002667373,0],
![18052455836401,0,25697938658,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033466947403,95527092991,16738599272,547793909]
  | some i => match i.val with
    | 1 => ![440467644161,130328854160,16768606487,407869623]
    | 3 => ![440467644161,130328854160,16768606487,407869623]
    | 4 => ![440467644161,130328854160,16768606487,407869623]
    | 5 => ![1118581480223,95527092991,16738599272,518460461]
    | 7 => ![1207202600563,95877165903,18009772789,490429175]
    | 9 => ![1135073896243,96524676977,16824843553,513608991]
    | 10 => ![1172989204863,99809917560,18802650302,500014839]
    | 12 => ![1045070190562,95527092991,19755285757,543795157]
    | 13 => ![1377888197943,95527092991,16738599272,515344847]
    | 15 => ![1108680468803,95527092991,16738599272,521872911]
    | 16 => ![1184404484723,95527092991,16738599272,515344847]
    | 17 => ![1197915374383,95527092991,16763371210,515344847]
    | 18 => ![1186565790562,96766495531,21405726109,496210943]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 4245013, 4655839, 3002711, 3002711, 3002711, 3002711, 4655839, 4655839, 4655839, 4655839, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,95402986018,16206839067,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102844, 98102844, 98102844, 98102844, 71329163, 126100166, 122531294, 167795870, 182896826],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3207734, 3500250, 3500250, 3403563, 4041114, 2410490, 2410490, 2410490, 2410490, 4041114, 4041114, 4041114, 4041114, 5629376, 3097881, 3197804, 2274597, 2080039]⟩,
⟨49888,95857388526,13930139779,0,61995776,0,61995776,[116077121, 116077121, 116077121, 116077121, 116077121, 118391711, 118391711, 131457463, 118391711, 118391711, 119505754, 102676494, 165627380, 165627380, 165627380, 165627380, 102676494, 102676494, 102676494, 102676494, 72709298, 127643218, 124030674, 168063559, 184228944],[3378510, 3378510, 3378510, 3378510, 3378510, 3313706, 3313706, 2961919, 3313706, 3313706, 3282514, 3847777, 2310708, 2310708, 2310708, 2310708, 3847777, 3847777, 3847777, 3847777, 5519513, 3054678, 3155824, 2270139, 2063950]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 115986943, 98325873, 160750531, 160750531, 160750531, 160750531, 98325873, 98325873, 98325873, 98325873, 71586010, 126175411, 122604409, 167845687, 182965717],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3195063, 3461479, 3461479, 3381035, 4031686, 2391920, 2391920, 2391920, 2391920, 4031686, 4031686, 4031686, 4031686, 5608931, 3095775, 3195757, 2273767, 2079207]⟩,
⟨58946,99809137557,18801603946,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 117836642, 105431741, 163314096, 163314096, 163314096, 163314096, 105431741, 105431741, 105431741, 105431741, 72176477, 128572780, 124933927, 167960214, 184143410],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3019802, 3378474, 3378474, 3329247, 3742522, 2349230, 2349230, 2349230, 2349230, 3742522, 3742522, 3742522, 3742522, 5561928, 3028652, 3130534, 2271860, 2064983]⟩,
⟨51784,95402986018,14598977210,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102844, 98102844, 98102844, 98102844, 70184342, 126100166, 126089062, 167573821, 183823613],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 3528193, 4041114, 2493259, 2493259, 2493259, 2493259, 4041114, 4041114, 4041114, 4041114, 5720508, 3097881, 3098192, 2278294, 2068846]⟩,
⟨46746,95402986018,11963514911,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 127832692, 98102844, 177167986, 177167986, 177167986, 177167986, 98102844, 98102844, 98102844, 98102844, 75367455, 126100166, 122531294, 168579132, 182896826],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 3049373, 4041114, 2149231, 2149231, 2149231, 2149231, 4041114, 4041114, 4041114, 4041114, 5314235, 3097881, 3197804, 2261553, 2080039]⟩,
⟨49416,95402986018,13843539487,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 114699324, 98102845, 158965974, 158965974, 158965974, 158965974, 98102845, 98102845, 98102845, 98102845, 71174971, 126100166, 122531294, 167765963, 182896826],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3207734, 3523526, 3523526, 3420296, 4041114, 2421638, 2421638, 2421638, 2421638, 4041114, 4041114, 4041114, 4041114, 5641651, 3097881, 3197804, 2275095, 2080039]⟩,
⟨48940,95402986018,14358104794,0,61995776,0,61995776,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 118393546, 98102844, 164085930, 164085930, 164085930, 164085930, 98102844, 98102844, 98102844, 98102844, 72354255, 126100166, 122531294, 167994695, 182896826],[3448609, 3448609, 3448609, 3448609, 3448609, 3476044, 3476044, 3207734, 3476044, 3476044, 3313654, 4041114, 2336377, 2336377, 2336377, 2336377, 4041114, 4041114, 4041114, 4041114, 5547776, 3097881, 3197804, 2271286, 2080039]⟩,
⟨54848,95402986018,16762345006,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 126100166, 122531294, 168035506, 182896826],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 3295200, 4041114, 2321165, 2321165, 2321165, 2321165, 4041114, 4041114, 4041114, 4041114, 5531027, 3097881, 3197804, 2270606, 2080039]⟩,
⟨50132,96646361894,13759233424,0,61995776,0,61995776,[114092813, 114092813, 114092813, 114092813, 114092813, 116996390, 116996390, 129908154, 116996390, 116996390, 118498983, 108495272, 164232059, 164232059, 164232059, 164232059, 108495272, 108495272, 108495272, 108495272, 72387912, 129836286, 128035336, 168001223, 184177352],[3441384, 3441384, 3441384, 3441384, 3441384, 3352772, 3352772, 2995941, 3352772, 3352772, 3310702, 3636006, 2333943, 2333943, 2333943, 2333943, 3636006, 3636006, 3636006, 3636006, 5545097, 2997519, 3043700, 2271177, 2064573]⟩,
⟨45067,95402986018,13592265668,0,61995776,0,61995776,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 111030027, 98102844, 153880560, 153880560, 153880560, 153880560, 98102845, 98102845, 98102845, 98102845, 70003644, 126100166, 122531294, 167538773, 182896826],[3987474, 3987474, 3987474, 3987474, 3987474, 3700342, 3700342, 3313074, 3700342, 3700342, 3547874, 4041114, 2506323, 2506323, 2506323, 2506323, 4041114, 4041114, 4041114, 4041114, 5734892, 3097881, 3197804, 2278878, 2080039]⟩]
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg mn ≤ 109077552110343038 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 ![5000000000000,1490000000000,0,0] 109077552110343038 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_1_0_0 109077552110343038 ≤ 111423815399742878 := by decide +kernel
end p_15_11_1_0_0_v

namespace p_15_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663618629091,15835228538,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![4761345822,29674424308,8786673009,689174470],
![0,22328653318,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,520431917202,0,1526540057],
![7447650968460,0,77691428684,0],
![767112904770,668395365,0,0],
![42862100900893,572697689605,35309625985,0],
![18005194100537,231850255583,25628399624,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733595176,101858777836,17309857633,537226399]
  | some i => match i.val with
    | 1 => ![440467567338,130328854160,16768606487,407869623]
    | 3 => ![440467567338,130328854160,16768606487,407869623]
    | 4 => ![440467567338,130328854160,16768606487,407869623]
    | 5 => ![1071753388956,96543001690,16738599098,524964625]
    | 7 => ![1122591713739,97284853459,17874275125,512121521]
    | 9 => ![1015266607516,96732315004,16824843553,556419414]
    | 10 => ![1172989313739,96818956409,19492170652,500415777]
    | 12 => ![951614513739,97215565124,17539484725,595470990]
    | 13 => ![1377888212616,96643212584,16738599098,515353033]
    | 15 => ![1108680483476,96543001690,16738599098,515353033]
    | 16 => ![1184404499396,96543001690,16738599098,515353033]
    | 17 => ![1197915389056,96543001690,16738599098,515353033]
    | 18 => ![1177696913739,97759193504,18938550741,499322329]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 113994462, 121717335, 165988896, 182393695],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3220594, 2304688, 2086116]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 121717335, 165988896, 182393695],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3220594, 2304688, 2086116]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841801, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 121717335, 165988896, 182393695],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3220594, 2304688, 2086116]⟩,
⟨53888,96513436084,15960503100,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095931, 122176627, 113095932, 113095932, 84892811, 91816083, 117656041, 117656041, 117656041, 117656041, 91816083, 91816083, 91816083, 91816083, 66542346, 117995249, 121717335, 167189277, 182393695],[3831854, 3831854, 3831854, 3831854, 3831854, 3476044, 3476044, 3207734, 3476044, 3476044, 4698878, 4330601, 3334303, 3334303, 3334303, 3334303, 4330601, 4330601, 4330601, 4330601, 6047448, 3324806, 3220594, 2284698, 2086116]⟩,
⟨49888,97265474978,13625080471,0,61995776,0,61995776,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 87372969, 95902331, 121093382, 121093382, 121093382, 121093382, 95902331, 95902331, 95902331, 95902331, 67334071, 118507061, 123056930, 167342839, 183514286],[3655262, 3655262, 3655262, 3655262, 3655262, 3247077, 3247077, 2983637, 3247077, 3247077, 4555009, 4134135, 3238063, 3238063, 3238063, 3238063, 4134135, 4134135, 4134135, 4134135, 5975586, 3310476, 3183087, 2282141, 2072582]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 82137095, 91892181, 113836793, 113836793, 113836793, 113836793, 91892181, 91892181, 91892181, 91892181, 65662655, 117426572, 121790450, 167018653, 182462586],[4061451, 4061451, 4061451, 4061451, 4061451, 3461479, 3461479, 3195063, 3461479, 3461479, 4862771, 4326758, 3450285, 3450285, 3450285, 3450285, 4326758, 4326758, 4326758, 4326758, 6127294, 3340728, 3218546, 2287539, 2085284]⟩,
⟨58946,96693487228,19491124296,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116198145, 116198145, 137883425, 116198145, 116198145, 89831621, 93125876, 124500917, 124500917, 124500917, 124500917, 93125876, 93125876, 93125876, 93125876, 68118931, 119014435, 124933082, 167495070, 183640280],[3486773, 3486773, 3486773, 3486773, 3486773, 3375122, 3375122, 2820808, 3375122, 3375122, 4430830, 4264448, 3142658, 3142658, 3142658, 3142658, 4264448, 4264448, 4264448, 4264448, 5904348, 3296270, 3130558, 2279606, 2071060]⟩,
⟨51784,96909606440,14262818099,0,61995776,0,61995776,[91501327, 91501327, 91501327, 91501327, 91501327, 109211118, 109211118, 121263696, 109211118, 109211118, 79031797, 94698049, 109533048, 109533048, 109533048, 109533048, 94698049, 94698049, 94698049, 94698049, 64671370, 116785755, 122662130, 166826385, 183086843],[4346499, 4346499, 4346499, 4346499, 4346499, 3611116, 3611116, 3233295, 3611116, 3611116, 5060763, 4185042, 3599923, 3599923, 3599923, 3599923, 4185042, 4185042, 4185042, 4185042, 6227841, 3358670, 3194141, 2290741, 2077744]⟩,
⟨46746,96513436084,11724112718,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 99827671, 91816083, 138354808, 138354808, 138354808, 138354808, 91816083, 91816083, 91816083, 91816083, 71309909, 121077246, 121717335, 168113988, 182393695],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 3968202, 4330601, 2810456, 2810456, 2810456, 2810456, 4330601, 4330601, 4330601, 4330601, 5630909, 3238515, 3220594, 2269299, 2086116]⟩,
⟨49416,96513436084,13604349542,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 113095932, 113095932, 122176627, 113095932, 113095932, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 118367010, 121717335, 167300819, 182393695],[3701770, 3701770, 3701770, 3701770, 3701770, 3476044, 3476044, 3207734, 3476044, 3476044, 4591737, 4330601, 3264398, 3264398, 3264398, 3264398, 4330601, 4330601, 4330601, 4330601, 5995250, 3314397, 3220594, 2282841, 2086116]⟩,
⟨48940,96513436084,14127118947,0,61995776,0,61995776,[113885002, 113885002, 113885002, 113885002, 113885002, 113095932, 113095932, 122176627, 113095932, 113095932, 90388526, 91816083, 125272752, 125272752, 125272752, 125272752, 91816083, 91816083, 91816083, 91816083, 68296709, 119129359, 121717335, 167529551, 182393695],[3448609, 3448609, 3448609, 3448609, 3448609, 3476044, 3476044, 3207734, 3476044, 3476044, 4402703, 4330601, 3121048, 3121048, 3121048, 3121048, 4330601, 4330601, 4330601, 4330601, 5888211, 3293053, 3220594, 2279032, 2086116]⟩,
⟨54848,96513436084,16514960907,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816083, 91816083, 91816083, 68507118, 119265379, 121717335, 167570362, 182393695],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 4369412, 4330601, 3095471, 3095471, 3095471, 3095471, 4330601, 4330601, 4330601, 4330601, 5869114, 3289244, 3220594, 2278352, 2086116]⟩,
⟨50132,97731469999,13522562220,0,61995776,0,61995776,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 90061294, 97667300, 124819229, 124819229, 124819229, 124819229, 97667300, 97667300, 97667300, 97667300, 68192248, 119061831, 124311972, 167509290, 183652049],[3471034, 3471034, 3471034, 3471034, 3471034, 3142759, 3142759, 2813046, 3142759, 3142759, 4419230, 4059526, 3133746, 3133746, 3133746, 3133746, 4059526, 4059526, 4059526, 4059526, 5897693, 3294943, 3147948, 2279369, 2070918]⟩,
⟨51867,101857997833,17308804068,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 83818578, 93784950, 116167222, 116167222, 116167222, 116167222, 93784950, 93784950, 93784950, 93784950, 66199425, 117773567, 122362789, 167122764, 183001856],[3921356, 3921356, 3921356, 3921356, 3921356, 3385001, 3385001, 3095874, 3385001, 3385001, 4762767, 4231160, 3375988, 3375988, 3375988, 3375988, 4231160, 4231160, 4231160, 4231160, 6078574, 3331013, 3202522, 2285806, 2078771]⟩]
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg mn ≤ 107149285500429244 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 ![5000000000000,1490000000000,0,0] 107149285500429244 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_8_0_0 107149285500429244 ≤ 109524149798845554 := by decide +kernel
end p_15_11_8_0_0_v

namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136637451661,0,0,0],
![0,0,0,0],
![77660354760,22920858880,0,146685459],
![0,0,0,0],
![0,0,0,0],
![570362486472,37484135099,0,0],
![0,13594188289,4043441536,720074792],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620163221008,520002386596,0,1317778911],
![7447650968460,0,80986016195,0],
![43629213805662,806307498024,0,0],
![0,0,61516222738,0],
![18005194100537,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761162348897,90373245776,17609045931,611365155]
  | some i => match i.val with
    | 1 => ![440467567339,126471894021,17639053319,407247638]
    | 3 => ![440467567339,126471894021,17639053319,407247638]
    | 4 => ![440467567339,126471894021,17639053319,407247638]
    | 5 => ![757043962497,90263865484,17609045931,616974503]
    | 7 => ![940694200537,93917703564,18348751431,542006014]
    | 9 => ![729647092197,92689783491,17633288597,634986991]
    | 10 => ![828644011440,96821824019,19463941232,566231075]
    | 12 => ![687904067857,89840209576,19312754959,668345007]
    | 13 => ![1038634990937,91510075496,17609045931,562716718]
    | 15 => ![840442942397,91510075496,17609045931,562716718]
    | 16 => ![664404435877,90663606871,17609045931,688949956]
    | 17 => ![835221464077,91510075496,17633818042,562716918]
    | 18 => ![681565611440,89826276286,20038584447,673410159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353501, 113994462, 121035499, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3239684, 2304688, 2086116]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 121035499, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3239684, 2304688, 2086116]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 113994462, 121035499, 165988896, 182393695],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 6586904, 5403922, 2901814, 2901814, 2901814, 2901814, 5403922, 5403922, 5403922, 5403922, 6688871, 3444803, 3239684, 2304688, 2086116]⟩,
⟨53888,90228769582,17354658001,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 116878265, 121035499, 166854141, 182393695],[4247463, 4247463, 4247463, 4247463, 4247463, 4168742, 4168742, 5502460, 3798494, 3798494, 5324960, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6213150, 3356080, 3239684, 2290279, 2086116]⟩,
⟨49888,93904858148,14353151850,0,61995776,0,61995776,[116135011, 116135011, 116135011, 116135011, 116135011, 115173299, 115173299, 86711066, 123475667, 123475667, 84171816, 80546012, 151295887, 151295887, 151295887, 151295887, 80546012, 80546012, 80546012, 80546012, 67674533, 118727153, 121907792, 167408875, 183215590],[3376890, 3376890, 3376890, 3376890, 3376890, 3403816, 3403816, 4590740, 3171363, 3171363, 4741759, 4957398, 2549365, 2549365, 2549365, 2549365, 4957398, 4957398, 4957398, 4957398, 5944684, 3304314, 3215261, 2281041, 2076189]⟩,
⟨53272,92689003488,17632255895,0,61995776,0,61995776,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 64387811, 116602448, 121035499, 166771386, 182393695],[4418294, 4418294, 4418294, 4418294, 4418294, 4290448, 4290448, 5666190, 3922304, 3922304, 5426653, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6256952, 3363802, 3239684, 2291657, 2086116]⟩,
⟨58946,96821044016,19462894876,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 117599094, 123191486, 167070416, 183288815],[3863622, 3863622, 3863622, 3863622, 3863622, 3825881, 3825881, 5111460, 3531644, 3531644, 5083339, 4724516, 2426881, 2426881, 2426881, 2426881, 4724516, 4724516, 4724516, 4724516, 6103071, 3335898, 3179320, 2286677, 2075305]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 116182202, 123044944, 166645297, 182936965],[4696883, 4696883, 4696883, 4696883, 4696883, 4515840, 4515840, 5939392, 4110947, 4110947, 5588760, 4751101, 2447280, 2447280, 2447280, 2447280, 4751101, 4751101, 4751101, 4751101, 6323689, 3375568, 3183423, 2293757, 2079555]⟩,
⟨46746,91495751294,12805876573,0,61995776,0,61995776,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 119713168, 121035499, 167704715, 182393695],[3038348, 3038348, 3038348, 3038348, 3038348, 3796156, 3796156, 4217067, 3297309, 3297309, 4475364, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 5806241, 3276707, 3239684, 2276115, 2086116]⟩,
⟨49416,91495751294,14685154331,0,61995776,0,61995776,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 117717879, 121035499, 167106056, 182393695],[3802046, 3802046, 3802046, 3802046, 3802046, 3796156, 3796156, 5050186, 3487787, 3487787, 5043522, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6086393, 3332572, 3239684, 2286084, 2086116]⟩,
⟨48940,90616649900,15353715437,0,61995776,0,61995776,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 115945621, 121035499, 166574314, 182393695],[4869427, 4869427, 4869427, 4869427, 4869427, 4654664, 4654664, 6099524, 4223399, 4223399, 5680020, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6361260, 3382192, 3239684, 2294939, 2086116]⟩,
⟨54848,91495751294,17632791838,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 117665314, 121035499, 167090284, 182393695],[3829294, 3829294, 3829294, 3829294, 3829294, 3796156, 3796156, 5077301, 3507195, 3507195, 5061142, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6093773, 3334044, 3239684, 2286347, 2086116]⟩,
⟨50132,89690933115,15276270938,0,61995776,0,61995776,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 116118390, 123900875, 166626151, 182921119],[4743422, 4743422, 4743422, 4743422, 4743422, 4550064, 4550064, 5982584, 4139591, 4139591, 5613376, 4595821, 2458565, 2458565, 2458565, 2458565, 4595821, 4595821, 4595821, 4595821, 6333823, 3377355, 3159458, 2294076, 2079746]⟩,
⟨45067,90357653669,14555074908,0,61995776,0,61995776,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 75413317, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64878612, 116919726, 121035499, 166866581, 182393695],[4221783, 4221783, 4221783, 4221783, 4221783, 4130841, 4130841, 5477848, 3782476, 3782476, 5311062, 5140076, 2636030, 2636030, 2636030, 2636030, 5140076, 5140076, 5140076, 5140076, 6206566, 3354919, 3239684, 2290072, 2086116]⟩]
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg mn ≤ 100902103627407627 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 ![5000000000000,1490000000000,0,0] 100902103627407627 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_15_0_0 100902103627407627 ≤ 103248366916807467 := by decide +kernel
end p_15_15_15_0_0_v

namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145734477270,0,0,0],
![0,0,0,0],
![68563329151,21601117978,0,155174599],
![0,0,0,0],
![0,0,0,601140987],
![1116180037232,17915412840,0,0],
![0,58596136952,5792417811,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2334888814001,496274854831,80506730792,277532311],
![8389567403028,0,0,1115436839],
![42580744814655,0,0,0],
![0,572060857469,34649328165,0],
![18052455836401,232050228778,26051277867,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749432547363,100161276492,17631702860,613125911]
  | some i => match i.val with
    | 1 => ![440467644161,126477461313,17637796881,407247638]
    | 3 => ![440467644161,126477461313,17637796881,407247638]
    | 4 => ![440467644161,126477461313,17637796881,407247638]
    | 5 => ![757043947823,91625498129,17607789665,608035155]
    | 7 => ![932390538943,93941205794,18384975665,540697224]
    | 9 => ![720550210843,92695743459,17632032159,634986991]
    | 10 => ![828644088262,98623087374,19065306081,560820031]
    | 12 => ![678807288262,91758608010,19116186887,668345007]
    | 13 => ![1032167057043,91625498129,17607789665,562456904]
    | 15 => ![835312159843,91625498129,17607789665,562456904]
    | 16 => ![655307554523,92503704352,17607789665,689400751]
    | 17 => ![835221780463,91625498129,17632561604,562456904]
    | 18 => ![672468888262,91806778150,20575712759,673410159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126476681310,17636721169,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 65889449, 65889449, 51418412, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 6106709, 6106709, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,126476681310,17636721169,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098201, 65889449, 65889449, 51418412, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 6106709, 6106709, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨66736,126476681310,17636721169,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 65889449, 65889449, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 6106709, 6106709, 7884876, 5478916, 5478916, 4530117, 4963218, 2435945, 2435945, 2435945, 2435945, 4963218, 4963218, 4963218, 4963218, 6254566, 3097881, 3197804, 2296942, 2080039]⟩,
⟨53888,91501391156,17072346823,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 96512506, 96512506, 72923522, 103842346, 103842346, 101840245, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68872021, 126100166, 122531294, 167319285, 182896826],[4247463, 4247463, 4247463, 4247463, 4247463, 4108341, 4108341, 5502460, 3798494, 3798494, 3883127, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5835993, 3097881, 3197804, 2282533, 2080039]⟩,
⟨49888,93928371072,14348057819,0,61995776,0,61995776,[115109873, 115109873, 115109873, 115109873, 115109873, 115258119, 115258119, 86087671, 122587960, 122587960, 110394566, 86967597, 163358054, 163358054, 163358054, 163358054, 86967597, 86967597, 86967597, 86967597, 71602764, 127043353, 123447787, 167848937, 183760366],[3406021, 3406021, 3406021, 3406021, 3406021, 3401441, 3401441, 4627816, 3196217, 3196217, 3569969, 4575483, 2348498, 2348498, 2348498, 2348498, 4575483, 4575483, 4575483, 4575483, 5607597, 3071474, 3172144, 2273713, 2069610]⟩,
⟨53272,92694963456,17630999457,0,61995776,0,61995776,[88956738, 88956738, 88956738, 88956738, 88956738, 92611081, 92611081, 70183738, 99940922, 99940922, 100059880, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68303686, 126100166, 122531294, 167209052, 182896826],[4475018, 4475018, 4475018, 4475018, 4475018, 4290448, 4290448, 5720556, 3963415, 3963415, 3958386, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5887578, 3097881, 3197804, 2284369, 2080039]⟩,
⟨58946,98622307371,19064259725,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 104166983, 104166983, 78298896, 111496824, 111496824, 105333268, 89319082, 167775032, 167775032, 167775032, 167775032, 89319082, 89319082, 89319082, 89319082, 69987077, 127836694, 124218674, 167535560, 183791946],[3863622, 3863622, 3863622, 3863622, 3863622, 3786497, 3786497, 5111460, 3531644, 3531644, 3745946, 4456717, 2274944, 2274944, 2274944, 2274944, 4456717, 4456717, 4456717, 4456717, 5736211, 3049261, 3150560, 2278931, 2069228]⟩,
⟨51784,91501391156,15469506137,0,61995776,0,61995776,[83803278, 83803278, 83803278, 83803278, 83803278, 88148495, 88148496, 67049877, 95478336, 95478336, 98023436, 89598937, 168300706, 168300706, 168300706, 168300706, 89598937, 89598937, 89598937, 89598937, 67653604, 126100166, 124310419, 167082963, 183417354],[4763677, 4763677, 4763677, 4763677, 4763677, 4515840, 4515840, 6001381, 4152058, 4152058, 4044471, 4442582, 2266190, 2266190, 2266190, 2266190, 4442582, 4442582, 4442582, 4442582, 5946584, 3097881, 3147991, 2286468, 2073753]⟩,
⟨46746,91501391156,12804660674,0,61995776,0,61995776,[127427973, 127427973, 127427973, 127427973, 127427973, 103936882, 103936882, 93578407, 118968840, 118968840, 115262193, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73156626, 126100166, 122531294, 168150322, 182896826],[3060705, 3060705, 3060705, 3060705, 3060705, 3794498, 3794498, 4241592, 3297547, 3297547, 3401327, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5483904, 3097881, 3197804, 2268694, 2080039]⟩,
⟨49416,91501391156,14683939510,0,61995776,0,61995776,[103124881, 103124881, 103124881, 103124881, 103124881, 103936882, 103936882, 78799500, 112209679, 112209679, 105658571, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70090921, 126100166, 122531294, 167555702, 182896826],[3828823, 3828823, 3828823, 3828823, 3828823, 3794498, 3794498, 5076832, 3506859, 3506859, 3734636, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5727945, 3097881, 3197804, 2278596, 2080039]⟩,
⟨48940,92427107941,14977120219,0,61995776,0,61995776,[80902094, 80902094, 80902094, 80902094, 80902094, 85636245, 85636245, 65285644, 92966086, 92966086, 96877003, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67287635, 126100166, 122531294, 167011980, 182896826],[4936221, 4936221, 4936221, 4936221, 4936221, 4654664, 4654664, 6164779, 4272518, 4272518, 4092933, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5979801, 3097881, 3197804, 2287650, 2080039]⟩,
⟨54848,91501391156,17631535400,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 78792714, 112200015, 112200015, 105654161, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70089513, 126100166, 122531294, 167555429, 182896826],[3829294, 3829294, 3829294, 3829294, 3829294, 3794498, 3794498, 5077301, 3507195, 3507195, 3734789, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5728057, 3097881, 3197804, 2278601, 2080039]⟩,
⟨50132,91501391156,14881394813,0,61995776,0,61995776,[83020754, 83020754, 83020754, 83020754, 83020754, 87470877, 87470877, 66574018, 94800718, 94800718, 97714214, 89465158, 178162366, 178162366, 178162366, 178162366, 89465158, 89465158, 89465158, 89465158, 67554893, 126100166, 126031558, 167063817, 183401508],[4810216, 4810216, 4810216, 4810216, 4810216, 4550064, 4550064, 6044573, 4180702, 4180702, 4057543, 4449339, 2137221, 2137221, 2137221, 2137221, 4449339, 4449339, 4449339, 4449339, 5955543, 3097881, 3099802, 2286787, 2073944]⟩,
⟨51867,100160496489,17630649295,0,61995776,0,61995776,[92522487, 92522487, 92522487, 92522487, 92522487, 95698805, 95698805, 72352099, 103028646, 103028646, 101468924, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68753486, 126100166, 122531294, 167296294, 182896826],[4294923, 4294923, 4294923, 4294923, 4294923, 4142738, 4142738, 5547947, 3832891, 3832891, 3898823, 4741750, 2435945, 2435945, 2435945, 2435945, 4741750, 4741750, 4741750, 4741750, 5846752, 3097881, 3197804, 2282916, 2080039]⟩]
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg mn ≤ 104705649781892680 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 ![5000000000000,1490000000000,0,0] 104705649781892680 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_6_0_0 104705649781892680 ≤ 107080514080308990 := by decide +kernel
end p_15_15_6_0_0_v

namespace p_15_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663618629091,15835228538,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1126766079790,14508526471,4437200263,545290561],
![0,79027752341,7598529358,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,484537194699,81518517088,467180685],
![8992943482884,0,0,889506352],
![0,0,0,120447308],
![41810948439615,799577861869,28616759661,0],
![18052455836401,0,25697938658,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733580504,101858777836,17309857633,537226399]
  | some i => match i.val with
    | 1 => ![440467644162,130328854160,16768606487,407869623]
    | 3 => ![440467644162,130328854160,16768606487,407869623]
    | 4 => ![440467644162,130328854160,16768606487,407869623]
    | 5 => ![1071753374284,96630079021,16738599272,524964625]
    | 7 => ![1122748201384,97754817241,17870234157,500699870]
    | 9 => ![1015266592844,96640456291,16824843553,556419414]
    | 10 => ![1172989204864,99484474213,18874673728,477688528]
    | 12 => ![1012486190563,96630079021,17499393572,557967788]
    | 13 => ![1377888197944,96630079021,16738599272,515274910]
    | 15 => ![1108680468804,96630079021,16738599272,515274910]
    | 16 => ![1153356684744,96935529001,17046049172,508523134]
    | 17 => ![1197915374384,96630079021,16738599272,515274910]
    | 18 => ![1183629804324,97615057081,18999572285,473586090]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4398854, 4398854, 3941961, 4398854, 4398854, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,96513436084,15960503100,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095932, 122176627, 113095932, 113095932, 139630090, 103503336, 193518430, 193518430, 193518430, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 133850054, 130061845, 167654421, 182896826],[3831854, 3831854, 3831854, 3831854, 3831854, 3476044, 3476044, 3207734, 3476044, 3476044, 2782452, 3812824, 1951754, 1951754, 1951754, 1951754, 3812824, 3812824, 3812824, 3812824, 5481119, 2909379, 2992566, 2276952, 2080039]⟩,
⟨49888,97639383485,13544073890,0,61995776,0,61995776,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 135223763, 131396675, 167808456, 184017808],[3654739, 3654739, 3654739, 3654739, 3654739, 3247841, 3247841, 2984285, 3247841, 3247841, 2727821, 3668001, 1910111, 1910111, 1910111, 1910111, 3668001, 3668001, 3668001, 3668001, 5417901, 2879213, 2963254, 2274387, 2066500]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 133862817, 130134961, 167483797, 182965717],[4061451, 4061451, 4061451, 4061451, 4061451, 3461479, 3461479, 3195063, 3461479, 3461479, 2842966, 3808484, 1997882, 1997882, 1997882, 1997882, 3808484, 3808484, 3808484, 3808484, 5551145, 2909098, 2990960, 2279793, 2079207]⟩,
⟨58946,99483694210,18873627372,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 136410075, 132549412, 167960214, 184143410],[3486773, 3486773, 3486773, 3486773, 3486773, 3151671, 3151671, 2827600, 3151671, 3151671, 2673998, 3603495, 1869084, 1869084, 1869084, 1869084, 3603495, 3603495, 3603495, 3603495, 5355686, 2853162, 2937940, 2271860, 2064983]⟩,
⟨51784,96513436084,14351212144,0,61995776,0,61995776,[97354388, 97354388, 97354388, 97354388, 97354388, 113095931, 113095931, 125833654, 113095931, 113095931, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 133850054, 130959009, 167475398, 183742153],[4072753, 4072753, 4072753, 4072753, 4072753, 3476044, 3476044, 3105343, 3476044, 3476044, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5554592, 2909379, 2972864, 2279933, 2069830]⟩,
⟨46746,96513436084,11724112718,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095932, 122176627, 113095931, 113095931, 154564950, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 133850054, 130061845, 168579132, 182896826],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 2494926, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5134958, 2909379, 2992566, 2261553, 2080039]⟩,
⟨49416,96513436084,13604349542,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 133850054, 130061845, 167765963, 182896826],[3701770, 3701770, 3701770, 3701770, 3701770, 3476044, 3476044, 3207734, 3476044, 3476044, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 2909379, 2992566, 2275095, 2080039]⟩,
⟨48940,96819259966,14063504210,0,61995776,0,61995776,[110899640, 110899640, 110899640, 110899640, 110899640, 115173299, 115173299, 124420790, 115173299, 115173299, 143611132, 104609273, 196495796, 196495796, 196495796, 196495796, 104609273, 104609273, 104609273, 104609273, 74462467, 134223174, 130424405, 167900912, 183238437],[3552408, 3552408, 3552408, 3552408, 3552408, 3403816, 3403816, 3144901, 3403816, 3403816, 2695030, 3771119, 1915795, 1915795, 1915795, 1915795, 3771119, 3771119, 3771119, 3771119, 5379955, 2901185, 2984604, 2272847, 2075913]⟩,
⟨54848,96513436084,16514960907,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503336, 103503336, 75156396, 133850054, 130061845, 168035506, 182896826],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 2909379, 2992566, 2270606, 2080039]⟩,
⟨50132,97499484761,13573160152,0,61995776,0,61995776,[113810504, 113810504, 113810504, 113810504, 113810504, 122642469, 122642469, 138682273, 122642469, 122642469, 145088006, 109823263, 201082755, 201082755, 201082755, 201082755, 109823263, 109823263, 109823263, 109823263, 74933921, 135053080, 132728442, 167992355, 184170012],[3451199, 3451199, 3451199, 3451199, 3451199, 3194691, 3194691, 2803265, 3194691, 3194691, 2662599, 3589833, 1860394, 1860394, 1860394, 1860394, 3589833, 3589833, 3589833, 3589833, 5344223, 2882961, 2934009, 2271325, 2064662]⟩,
⟨51867,101857997833,17308804068,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 134514308, 130707300, 167587908, 183504987],[3921356, 3921356, 3921356, 3921356, 3921356, 3385001, 3385001, 3095874, 3385001, 3385001, 2806041, 3761748, 1969736, 1969736, 1969736, 1969736, 3761748, 3761748, 3761748, 3761748, 5508416, 2894792, 2978392, 2278060, 2072694]⟩]
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg mn ≤ 111757631691593764 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 ![5000000000000,1490000000000,0,0] 111757631691593764 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_0_0_0 111757631691593764 ≤ 114132495990010074 := by decide +kernel
end p_15_3_0_0_0_v

namespace p_15_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746400,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,16945678605,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246573359150,14508526471,4437200263,545290561],
![0,79027752341,7598529358,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1837642941656,484537194699,81518517088,443885658],
![8992943482885,0,0,906891108],
![0,0,0,126357580],
![41810948439615,799577861869,28616759661,0],
![18052455836401,0,25697938658,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033466947403,95519628954,16738599272,547770847]
  | some i => match i.val with
    | 1 => ![440467644162,130328854160,16768606487,407869623]
    | 3 => ![440467644162,130328854160,16768606487,407869623]
    | 4 => ![440467644162,130328854160,16768606487,407869623]
    | 5 => ![1118581480223,95519628954,16738599272,518437399]
    | 7 => ![1197802990562,97024290144,18252623717,493062687]
    | 9 => ![1135073896243,96524676977,16824843553,513913021]
    | 10 => ![1172989204863,99809917560,18802650302,500014839]
    | 12 => ![1045070190562,95519532624,19755286141,543772095]
    | 13 => ![1377888197943,95519628954,16738599272,515274909]
    | 15 => ![1108680468803,95519628954,16738599272,521849571]
    | 16 => ![1172233394883,95639387994,16859124572,512628301]
    | 17 => ![1197915374383,95519628954,16763371210,515274909]
    | 18 => ![1206824990562,95970313584,18733355405,491303457]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841801, 64841801, 64841801, 64841801, 64841801, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,130328074157,16767530775,135946601,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,130328074157,16767530775,135946601,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 3261875, 4370962, 2293694, 2293694, 2293694, 2293694, 4370962, 4370962, 4370962, 4370962, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,95402986018,16206839067,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73920895, 133850054, 130061845, 167795870, 182896826],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3207734, 3500250, 3500250, 2732285, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5423066, 2909379, 2992566, 2274597, 2080039]⟩,
⟨49888,96909299921,13702245134,0,61995776,0,61995776,[115173299, 115173299, 115173299, 115173299, 115173299, 117756164, 117756164, 130751776, 117756164, 117756164, 145779443, 108950549, 202041043, 202041043, 202041043, 202041043, 108950549, 108950549, 108950549, 108950549, 75154644, 135687828, 131847606, 168035166, 184205445],[3403816, 3403816, 3403816, 3403816, 3403816, 3331500, 3331500, 2977415, 3331500, 3331500, 2647415, 3620176, 1848821, 1848821, 1848821, 1848821, 3620176, 3620176, 3620176, 3620176, 5328955, 2869022, 2953351, 2270612, 2064234]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 133925299, 130134961, 167845687, 182965717],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3195063, 3461479, 3461479, 2714616, 3803397, 1935825, 1935825, 1935825, 1935825, 3803397, 3803397, 3803397, 3803397, 5402620, 2907726, 2990960, 2273767, 2079207]⟩,
⟨58946,99809137557,18801603946,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 136322668, 132464479, 167960214, 184143410],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3019802, 3378474, 3378474, 2673998, 3603495, 1869084, 1869084, 1869084, 1869084, 3603495, 3603495, 3603495, 3603495, 5355686, 2855081, 2939805, 2271860, 2064983]⟩,
⟨51784,95402986018,14598977210,0,61995776,0,61995776,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 133850055, 133619614, 167573821, 183823613],[3940312, 3940312, 3940312, 3940312, 3940312, 3673065, 3673065, 3288685, 3673065, 3673065, 2811038, 3767736, 1973544, 1973544, 1973544, 1973544, 3767736, 3767736, 3767736, 3767736, 5514198, 2909378, 2914439, 2278294, 2068846]⟩,
⟨46746,95402986018,11963514911,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 133850054, 130061845, 168579132, 182896826],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 2494926, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5134958, 2909379, 2992566, 2261553, 2080039]⟩,
⟨49416,95402986018,13843539487,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 133850054, 130061845, 167765963, 182896826],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3207734, 3523526, 3523526, 2742892, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5435340, 2909379, 2992566, 2275095, 2080039]⟩,
⟨48940,95522873932,14333166787,0,61995776,0,61995776,[112714692, 112714692, 112714692, 112714692, 112714692, 113910293, 113910293, 123056375, 113910293, 113910293, 144532028, 103936882, 195232791, 195232791, 195232791, 195232791, 103936882, 103936882, 103936882, 103936882, 74756439, 133996323, 130203975, 167957931, 183030743],[3489300, 3489300, 3489300, 3489300, 3489300, 3447730, 3447730, 3183103, 3447730, 3447730, 2674808, 3794498, 1931049, 1931049, 1931049, 1931049, 3794498, 3794498, 3794498, 3794498, 5356554, 2906167, 2989445, 2271898, 2078422]⟩,
⟨54848,95402986018,16762345006,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 122176627, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 133850054, 130061845, 168035506, 182896826],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 2647294, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5328834, 2909379, 2992566, 2270606, 2080039]⟩,
⟨50132,95854193842,13932011939,0,61995776,0,61995776,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 134400549, 132414507, 168062418, 184228000],[3379527, 3379527, 3379527, 3379527, 3379527, 3314421, 3314421, 2962541, 3314421, 3314421, 2637750, 3560051, 1841453, 1841453, 1841453, 1841453, 3560051, 3560051, 3560051, 3560051, 5319236, 2897290, 2940902, 2270158, 2063962]⟩,
⟨45067,95402986018,13592265668,0,61995776,0,61995776,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503336, 190929770, 190929770, 190929770, 190929770, 103503337, 103503337, 103503337, 103503337, 72595376, 133850054, 130061845, 167538773, 182896826],[3987474, 3987474, 3987474, 3987474, 3987474, 3700342, 3700342, 3313074, 3700342, 3700342, 2823468, 3812824, 1983020, 1983020, 1983020, 1983020, 3812824, 3812824, 3812824, 3812824, 5528582, 2909379, 2992566, 2278878, 2080039]⟩]
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg mn ≤ 110969344366674591 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 ![5000000000000,1490000000000,0,0] 110969344366674591 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_1_0_0 110969344366674591 ≤ 113315607656074431 := by decide +kernel
end p_15_3_1_0_0_v

namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![923630181450,14171782298,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1162932808830,14218522743,12631307373,524591131],
![0,79418241449,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1745223962557,484537194699,81518517088,495095789],
![8992943482884,0,0,841727309],
![0,0,0,140311248],
![41810948439615,799577861869,28252837031,0],
![18052455836401,0,26061861288,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749432547364,104725915549,16766250058,588405078]
  | some i => match i.val with
    | 1 => ![440467644162,132967866176,16173028735,407247638]
    | 3 => ![440467644162,132967866176,16173028735,407247638]
    | 4 => ![440467644162,132967866176,16173028735,407247638]
    | 5 => ![757043947824,98192943551,16143021520,581903058]
    | 7 => ![871453288263,99775551701,17735422853,502873090]
    | 9 => ![716308008004,98968774708,16309596205,616702017]
    | 10 => ![828643949324,109208494804,16722663915,529316841]
    | 12 => ![716308088263,98192943551,16860971189,616702017]
    | 13 => ![1027914922404,98193039881,16143021520,535974339]
    | 15 => ![830550523864,98192943551,16143021520,535974339]
    | 16 => ![716308008004,98193039881,16143021520,616702017]
    | 17 => ![835221780464,98193039881,16167793458,535974339]
    | 18 => ![716308088263,98192943551,19119491141,616702017]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,132967086173,16171953023,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 94268128, 94268128, 104671593, 94268128, 94268128, 124751606, 94429780, 172897798, 172897798, 172897798, 172897798, 94429780, 94429780, 94429780, 94429780, 67002779, 133850054, 130061845, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 4206756, 4206756, 3768952, 4206756, 4206756, 3135639, 4198592, 2200805, 2200805, 2200805, 2200805, 4198592, 4198592, 4198592, 4198592, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,132967086173,16171953023,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 94268128, 94268128, 104671593, 94268128, 94268128, 124751606, 94429780, 172897798, 172897798, 172897798, 172897798, 94429780, 94429780, 94429780, 94429780, 67002779, 133850054, 130061845, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 4206756, 4206756, 3768952, 4206756, 4206756, 3135639, 4198592, 2200805, 2200805, 2200805, 2200805, 4198592, 4198592, 4198592, 4198592, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨66736,132967086173,16171953023,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 94268128, 94268128, 104671593, 94268128, 94268128, 124751606, 94429780, 172897798, 172897798, 172897798, 172897798, 94429780, 94429780, 94429780, 94429780, 67002778, 133850054, 130061845, 166454040, 182896826],[6952583, 6952583, 6952583, 6952583, 6952583, 4206756, 4206756, 3768952, 4206756, 4206756, 3135639, 4198592, 2200805, 2200805, 2200805, 2200805, 4198592, 4198592, 4198592, 4198592, 6005656, 2909379, 2992566, 2296942, 2080039]⟩,
⟨53888,98076396945,15613784695,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 109071757, 109071757, 117829344, 109071757, 109071757, 138726046, 103503336, 192265483, 192265483, 192265483, 192265483, 103503336, 103503336, 103503336, 103503336, 71463753, 133850055, 130061845, 167319285, 182896826],[4247463, 4247463, 4247463, 4247463, 4247463, 3615962, 3615962, 3329451, 3615962, 3615962, 2802304, 3812824, 1966887, 1966887, 1966887, 1966887, 3812824, 3812824, 3812824, 3812824, 5618663, 2909378, 2992566, 2282533, 2080039]⟩,
⟨49888,99660672985,13106165283,0,61995776,0,61995776,[107586736, 107586736, 107586736, 107586736, 107586736, 119833257, 119833257, 129454905, 119833257, 119833257, 144307521, 109232480, 200001052, 200001052, 200001052, 200001052, 109232480, 109232480, 109232480, 109232480, 73245492, 135782945, 131940032, 167664869, 183898969],[3667595, 3667595, 3667595, 3667595, 3667595, 3273345, 3273345, 3005894, 3273345, 3273345, 2679738, 3610374, 1873459, 1873459, 1873459, 1873459, 3610374, 3610374, 3610374, 3610374, 5476830, 2866933, 2951322, 2276778, 2067936]⟩,
⟨53272,98967994705,16308563503,0,61995776,0,61995776,[88433006, 88433006, 88433006, 88433006, 88433006, 110033461, 110033461, 118868265, 110033461, 110033461, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 134022788, 130229690, 167196238, 183054973],[4501470, 4501470, 4501470, 4501470, 4501470, 3582524, 3582524, 3300363, 3582524, 3582524, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5669163, 2905585, 2988880, 2284582, 2078129]⟩,
⟨58946,109207714801,16721617559,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 112808411, 112808411, 121866020, 112808411, 112808411, 142219069, 105492634, 197106591, 197106591, 197106591, 197106591, 105492634, 105492634, 105492634, 105492634, 72578809, 134521201, 130713997, 167535560, 183511298],[3863622, 3863622, 3863622, 3863622, 3863622, 3486041, 3486041, 3216431, 3486041, 3486041, 2725599, 3740405, 1908418, 1908418, 1908418, 1908418, 3740405, 3740405, 3740405, 3740405, 5529901, 2894640, 2978245, 2278931, 2072618]⟩,
⟨51784,98076396945,14002482281,0,61995776,0,61995776,[88433007, 88433007, 88433007, 88433007, 88433007, 109071758, 109071758, 123072046, 109071758, 109071758, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 133850055, 130908839, 167196238, 183511106],[4501470, 4501470, 4501470, 4501470, 4501470, 3615962, 3615962, 3182664, 3615962, 3615962, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5669163, 2909378, 2973966, 2284582, 2072620]⟩,
⟨46746,98076396945,11387153614,0,61995776,0,61995776,[117829344, 117829344, 117829344, 117829344, 117829344, 109071757, 109071758, 117829344, 109071758, 109071758, 151940553, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75682138, 133850054, 130061845, 168137478, 182896826],[3329451, 3329451, 3329451, 3329451, 3329451, 3615962, 3615962, 3329451, 3615962, 3615962, 2538629, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5292467, 2909379, 2992566, 2268908, 2080039]⟩,
⟨49416,98076396945,13267689178,0,61995776,0,61995776,[102537057, 102537057, 102537057, 102537057, 102537057, 109071758, 109071757, 117829344, 109071757, 109071757, 142312087, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72608502, 133850055, 130061845, 167541319, 182896826],[3853671, 3853671, 3853671, 3853671, 3853671, 3615962, 3615962, 3329451, 3615962, 3615962, 2723556, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5527537, 2909378, 2992566, 2278836, 2080039]⟩,
⟨48940,98076396945,13802005869,0,61995776,0,61995776,[88433007, 88433007, 88433007, 88433007, 88433007, 109071757, 109071757, 117829344, 109071757, 109071757, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 133850054, 130061845, 167196238, 182896826],[4501470, 4501470, 4501470, 4501470, 4501470, 3615962, 3615962, 3329451, 3615962, 3615962, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5669163, 2909379, 2992566, 2284582, 2080039]⟩,
⟨54848,98076396945,16166767254,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 117829344, 109071757, 109071757, 142539962, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 133850054, 130061845, 167555429, 182896826],[3829294, 3829294, 3829294, 3829294, 3829294, 3615962, 3615962, 3329451, 3615962, 3615962, 2718552, 3812824, 1940884, 1940884, 1940884, 1940884, 3812824, 3812824, 3812824, 3812824, 5521746, 2909379, 2992566, 2278601, 2080039]⟩,
⟨50132,98076396945,13447330753,0,61995776,0,61995776,[88433007, 88433007, 88433007, 88433007, 88433007, 109071757, 109071757, 123118434, 109071757, 109071757, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 133850055, 133572188, 167196238, 183511106],[4501470, 4501470, 4501470, 4501470, 4501470, 3615962, 3615962, 3181365, 3615962, 3615962, 2845945, 3812824, 2000153, 2000153, 2000153, 2000153, 3812824, 3812824, 3812824, 3812824, 5669163, 2909378, 2915480, 2284582, 2072620]⟩,
⟨51867,104725135546,16765196493,0,61995776,0,61995776,[92522487, 92522487, 92522487, 92522487, 92522487, 113121185, 113121185, 122203908, 113121185, 113121185, 138354725, 104726556, 191750855, 191750855, 191750855, 191750855, 104726556, 104726556, 104726556, 104726556, 71345218, 134577379, 130768585, 167296294, 183562732],[4294923, 4294923, 4294923, 4294923, 4294923, 3475166, 3475166, 3206970, 3475166, 3475166, 2810458, 3767041, 1973103, 1973103, 1973103, 1973103, 3767041, 3767041, 3767041, 3767041, 5628098, 2893407, 2977046, 2282916, 2071997]⟩]
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg mn ≤ 109841899593187046 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 ![5000000000000,1490000000000,0,0] 109841899593187046 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_2_0_0 109841899593187046 ≤ 112216763891603356 := by decide +kernel
end p_15_3_2_0_0_v

namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383005277751,7815229296,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![72241915062,25084917845,8234796757,97180814],
![0,26866287010,0,602679159],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,521015522600,79091928832,1494184900],
![7447650968460,0,0,0],
![43629213805662,0,0,0],
![0,804632735154,34483220623,0],
![18005194100537,0,25054304838,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973609557,119573284664,18399307206,506558799]
  | some i => match i.val with
    | 1 => ![440467389574,127883484004,17320482739,406659964]
    | 3 => ![415725016997,127883484004,17320482739,431059782]
    | 4 => ![415725016997,127883484004,17320482739,431059782]
    | 5 => ![1397627660877,104633133739,17290475350,519413199]
    | 7 => ![1405530394137,104633133739,17290475350,517578151]
    | 9 => ![1295880011537,104712061729,17596282750,543045519]
    | 10 => ![1529516336857,105084080301,17639611402,488780815]
    | 12 => ![1365811295840,105010052341,18366702550,526802831]
    | 13 => ![1821676124737,104639866249,17290475350,504048375]
    | 15 => ![1461173303637,104633133739,17290475350,504653711]
    | 16 => ![1677107850757,105732666114,18381499450,467263663]
    | 17 => ![1577562081477,104633133739,17290475350,504048375]
    | 18 => ![1682566895840,108612954739,21382034989,453232815]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 114243557, 123368868, 166063633, 182393695],[5498091, 5498091, 5498091, 5498091, 5498091, 4544801, 4544801, 4077593, 4544801, 4544801, 6031984, 4942797, 4298100, 4298100, 4298100, 4298100, 4942797, 4942797, 4942797, 4942797, 6644448, 3436142, 3174353, 2303443, 2086116]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 123368868, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3174353, 2304688, 2086116]⟩,
⟨66736,127882704001,17319407027,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 123368868, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4638849, 4638849, 4156116, 4638849, 4638849, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3174353, 2304688, 2086116]⟩,
⟨53888,104585308099,14169884628,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204921, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816083, 91816083, 91816083, 68298113, 119130267, 123368868, 167529824, 182393695],[3520750, 3520750, 3520750, 3520750, 3520750, 3403816, 3403816, 3094948, 3403816, 3403816, 4402480, 4330601, 3120877, 3120877, 3120877, 3120877, 4330601, 4330601, 4330601, 4330601, 5888084, 3293027, 3174353, 2279027, 2086116]⟩,
⟨49888,104585308099,12039252256,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 119209828, 123368868, 167553695, 182393695],[3498768, 3498768, 3498768, 3498768, 3498768, 3403816, 3403816, 3094948, 3403816, 3403816, 4383008, 4330601, 3105916, 3105916, 3105916, 3105916, 4330601, 4330601, 4330601, 4330601, 5876913, 3290800, 3174353, 2278629, 2086116]⟩,
⟨53272,104585308099,15124361336,0,61995776,0,61995776,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 85429151, 91816082, 118399373, 118399373, 118399373, 118399373, 91816083, 91816083, 91816083, 91816083, 66713558, 118105930, 123729489, 167222485, 182733481],[3805764, 3805764, 3805764, 3805764, 3805764, 3461479, 3461479, 3099499, 3461479, 3461479, 4666980, 4330601, 3313491, 3313491, 3313491, 3313491, 4330601, 4330601, 4330601, 4330601, 6031908, 3321707, 3164256, 2284145, 2082012]⟩,
⟨58946,105064417596,17638565046,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 119004002, 119004002, 128559068, 119004002, 119004002, 96827154, 92976220, 134196281, 134196281, 134196281, 134196281, 92976220, 92976220, 92976220, 92976220, 70352072, 120458051, 123749196, 167928207, 182752049],[3202565, 3202565, 3202565, 3202565, 3202565, 3296562, 3296562, 3029036, 3296562, 3296562, 4095040, 4272006, 2901776, 2901776, 2901776, 2901776, 4272006, 4272006, 4272006, 4272006, 5707156, 3255851, 3163705, 2272393, 2081788]⟩,
⟨51784,104981478454,12461811500,0,61995776,0,61995776,[109264846, 109264846, 109264846, 109264846, 109264846, 118243127, 118243127, 131292481, 118243127, 118243127, 88840754, 94698049, 123127638, 123127638, 123127638, 123127638, 94698049, 94698049, 94698049, 94698049, 67802623, 118809957, 124638003, 167433719, 183589503],[3609248, 3609248, 3609248, 3609248, 3609248, 3317866, 3317866, 2965542, 3317866, 3317866, 4480876, 4185042, 3181107, 3181107, 3181107, 3181107, 4185042, 4185042, 4185042, 4185042, 5933058, 3301995, 3138820, 2280627, 2071673]⟩,
⟨46746,104585308099,9983895913,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 123399355, 123368868, 168810705, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3546129, 4330601, 2505164, 2505164, 2505164, 2505164, 4330601, 4330601, 4330601, 4330601, 5346432, 3173500, 3174353, 2257697, 2086116]⟩,
⟨49416,104585308099,11865675572,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 93493029, 91816083, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 119770013, 123368868, 167721770, 182393695],[3355644, 3355644, 3355644, 3355644, 3355644, 3403816, 3403816, 3094948, 3403816, 3403816, 4245904, 4330601, 3003248, 3003248, 3003248, 3003248, 4330601, 4330601, 4330601, 4330601, 5798260, 3275115, 3174353, 2275831, 2086116]⟩,
⟨48940,105713861694,12213329060,0,61995776,0,61995776,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 104027451, 95740629, 144175435, 144175435, 144175435, 144175435, 95740629, 95740629, 95740629, 95740629, 72650579, 121943924, 124655453, 168374022, 183605944],[2902383, 2902383, 2902383, 2902383, 2902383, 3151178, 3151178, 2902383, 3151178, 3151178, 3791349, 4140970, 2682638, 2682638, 2682638, 2682638, 4140970, 4140970, 4140970, 4140970, 5524187, 3214249, 3138331, 2264969, 2071475]⟩,
⟨54848,104585308099,14716723554,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 120941749, 123368868, 168073334, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3403816, 3403816, 3094948, 3403816, 3403816, 3995958, 4330601, 2830439, 2830439, 2830439, 2830439, 4330601, 4330601, 4330601, 4330601, 5647594, 3242309, 3174353, 2269976, 2086116]⟩,
⟨50132,108587658487,11154736207,0,61995776,0,61995776,[134605292, 134605292, 134605292, 134605292, 134605292, 139660002, 139660002, 155072930, 139660002, 139660002, 104293753, 106535005, 144544513, 144544513, 144544513, 144544513, 106535005, 106535005, 106535005, 106535005, 72735589, 121998878, 128194175, 168390511, 184381392],[2892794, 2892794, 2892794, 2892794, 2892794, 2781795, 2781795, 2486467, 2781795, 2781795, 3782089, 3704163, 2674533, 2674533, 2674533, 2674533, 3704163, 3704163, 3704163, 3704163, 5517420, 3212711, 3039253, 2264694, 2062109]⟩,
⟨57995,119572504661,18398219937,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136476, 124136476, 93093004, 95708616, 129020986, 129020986, 129020986, 129020986, 95708616, 95708616, 95708616, 95708616, 69160043, 119687462, 124644958, 167697002, 183596055],[3374010, 3374010, 3374010, 3374010, 3374010, 3152862, 3152862, 2903810, 3152862, 3152862, 4266108, 4142323, 3016103, 3016103, 3016103, 3016103, 4142323, 4142323, 4142323, 4142323, 5809850, 3277427, 3138625, 2276243, 2071594]⟩]
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg mn ≤ 111606159678824281 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 ![5000000000000,1490000000000,0,0] 111606159678824281 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_8_8_0_0 111606159678824281 ≤ 114052854708081955 := by decide +kernel
end p_15_8_8_0_0_v

namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307133295920,11972925445,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148113896893,22701407008,8234796757,99780778],
![0,29165751129,0,602862649],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2532684236688,520942879177,78391624804,1506943604],
![7447650968460,0,0,0],
![43629213805662,0,0,0],
![0,804705378577,35183524651,0],
![18005194100537,0,25054304838,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406218998937,100541224272,17565122724,501876137]
  | some i => match i.val with
    | 1 => ![440467567339,127883484004,17320482739,406668675]
    | 3 => ![440467567339,127883484004,17320482739,406668675]
    | 4 => ![440467567339,127883484004,17320482739,406668675]
    | 5 => ![1397627660877,100541223280,17290475350,503871041]
    | 7 => ![1423520194537,100792871732,17800661050,497857489]
    | 9 => ![1371752011277,100548580223,17290475350,512299579]
    | 10 => ![1529516336857,101395068662,18455885933,473238017]
    | 12 => ![1395430895840,100936402910,18433346650,504381097]
    | 13 => ![1821676124737,100638860241,17290475350,501875617]
    | 15 => ![1461173303637,100541224272,17290475350,501875617]
    | 16 => ![1675251597337,101990402190,18399882850,470814225]
    | 17 => ![1577562081477,100541223280,17290475350,501875617]
    | 18 => ![1730123695840,104045186326,21041593705,426644937]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 122543038, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3197475, 2304688, 2086116]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 122543038, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3197475, 2304688, 2086116]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 122543038, 165988896, 182393695],[5655658, 5655658, 5655658, 5655658, 5655658, 4943946, 4943946, 4438173, 4943946, 4943946, 6142194, 5040156, 4382594, 4382594, 4382594, 4382594, 5040156, 5040156, 5040156, 5040156, 6688871, 3444803, 3197475, 2304688, 2086116]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204920, 115264388, 115264388, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 119130267, 122543038, 167529824, 182393695],[3520750, 3520750, 3520750, 3520750, 3520750, 3401266, 3401266, 3094948, 3401266, 3401266, 4402480, 4330601, 3120877, 3120877, 3120877, 3120877, 4330601, 4330601, 4330601, 4330601, 5888084, 3293027, 3197475, 2279027, 2086116]⟩,
⟨49888,100763934990,12867145625,0,61995776,0,61995776,[113881576, 113881576, 113881576, 113881576, 113881576, 117015078, 117015078, 129928904, 117015078, 117015078, 91656108, 93651283, 127029540, 127029540, 127029540, 127029540, 93651283, 93651283, 93651283, 93651283, 68701351, 119390941, 123144672, 167608035, 182960568],[3448728, 3448728, 3448728, 3448728, 3448728, 3352249, 3352249, 2995485, 3352249, 3352249, 4338681, 4237911, 3071860, 3071860, 3071860, 3071860, 4237911, 4237911, 4237911, 4237911, 5851484, 3285729, 3180630, 2277725, 2079269]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816083, 91816083, 91816083, 91816083, 67895144, 118869767, 122543038, 167451664, 182393695],[3592723, 3592723, 3592723, 3592723, 3592723, 3461479, 3461479, 3099499, 3461479, 3461479, 4466237, 4330601, 3169861, 3169861, 3169861, 3169861, 4330601, 4330601, 4330601, 4330601, 5924660, 3300321, 3197475, 2280329, 2086116]⟩,
⟨58946,101376018823,18454839577,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 122756252, 122756252, 134517276, 122756252, 122756252, 96827154, 95912459, 134196281, 134196281, 134196281, 134196281, 95912459, 95912459, 95912459, 95912459, 70352072, 120458051, 123885954, 167928207, 183659020],[3202565, 3202565, 3202565, 3202565, 3202565, 3191506, 3191506, 2894727, 3191506, 3191506, 4095040, 4133706, 2901776, 2901776, 2901776, 2901776, 4133706, 4133706, 4133706, 4133706, 5707156, 3255851, 3159876, 2272393, 2070834]⟩,
⟨51784,100907829023,13370729468,0,61995776,0,61995776,[111634428, 111634428, 111634428, 111634428, 111634428, 115115865, 115115865, 127820093, 115115865, 115115865, 90285762, 94698049, 125130327, 125130327, 125130327, 125130327, 94698049, 94698049, 94698049, 94698049, 68263904, 119108153, 123890763, 167523188, 183663552],[3526860, 3526860, 3526860, 3526860, 3526860, 3405813, 3405813, 3049726, 3405813, 3405813, 4407893, 4185042, 3125035, 3125035, 3125035, 3125035, 4185042, 4185042, 4185042, 4185042, 5891189, 3293646, 3159741, 2279138, 2070779]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204921, 115845292, 115845292, 126204920, 115845292, 115845292, 111080238, 91816082, 153950150, 153950150, 153950150, 153950150, 91816082, 91816082, 91816082, 91816082, 74901996, 123399355, 122543038, 168810705, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3385001, 3385001, 3094948, 3385001, 3385001, 3546129, 4330601, 2505164, 2505164, 2505164, 2505164, 4330601, 4330601, 4330601, 4330601, 5346432, 3173500, 3197475, 2257697, 2086116]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115845292, 115845292, 126204920, 115845292, 115845292, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816082, 91816083, 91816083, 91816083, 69287740, 119770013, 122543038, 167721770, 182393695],[3355644, 3355644, 3355644, 3355644, 3355644, 3385001, 3385001, 3094948, 3385001, 3385001, 4245904, 4330601, 3003248, 3003248, 3003248, 3003248, 4330601, 4330601, 4330601, 4330601, 5798260, 3275115, 3197475, 2275831, 2086116]⟩,
⟨48940,101975745995,12990898308,0,61995776,0,61995776,[134020080, 134020080, 134020080, 134020080, 134020080, 124320824, 124320824, 134302788, 124320824, 124320824, 103936882, 95806758, 144049912, 144049912, 144049912, 144049912, 95806758, 95806758, 95806758, 95806758, 72621667, 121925233, 123851302, 168368415, 183626370],[2905645, 2905645, 2905645, 2905645, 2905645, 3147700, 3147700, 2899437, 3147700, 3147700, 3794498, 4138175, 2685395, 2685395, 2685395, 2685395, 4138175, 4138175, 4138175, 4138175, 5526489, 3214773, 3160846, 2265062, 2071228]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 120941749, 122543038, 168073334, 182393695],[3094948, 3094948, 3094948, 3094948, 3094948, 3385001, 3385001, 3094948, 3385001, 3385001, 3995958, 4330601, 2830439, 2830439, 2830439, 2830439, 4330601, 4330601, 4330601, 4330601, 5647594, 3242309, 3197475, 2269976, 2086116]⟩,
⟨50132,104019593952,12151069501,0,61995776,0,61995776,[138409838, 138409838, 138409838, 138409838, 138409838, 137745522, 137745522, 152947167, 137745522, 137745522, 106613824, 105310397, 147759984, 147759984, 147759984, 147759984, 105310397, 105310397, 105310397, 105310397, 73476210, 122477654, 126966881, 168534161, 184500284],[2809248, 2809248, 2809248, 2809248, 2809248, 2823836, 2823836, 2521867, 2823836, 2823836, 3701422, 3746742, 2608247, 2608247, 2608247, 2608247, 3746742, 3746742, 3746742, 3746742, 5458465, 3199306, 3073615, 2262302, 2060673]⟩,
⟨51867,100511658668,17564069159,0,61995776,0,61995776,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 128035096, 115845291, 115845291, 90812068, 91816082, 125859754, 125859754, 125859754, 125859754, 91816083, 91816083, 91816083, 91816083, 68431913, 119216762, 122838715, 167555775, 182672288],[3496852, 3496852, 3496852, 3496852, 3496852, 3385001, 3385001, 3043706, 3385001, 3385001, 4381311, 4330601, 3104613, 3104613, 3104613, 3104613, 4330601, 4330601, 4330601, 4330601, 5875940, 3290606, 3189197, 2278595, 2082751]⟩]
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg mn ≤ 109586863056307934 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 ![5000000000000,1490000000000,0,0] 109586863056307934 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_9_8_0_0 109586863056307934 ≤ 111961727354724244 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571087377452,13550299985,0,0],
![0,0,0,1],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1596960598860,103350014758,7838929238,509143197],
![0,0,4767090811,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,416190310126,81290402216,432115477],
![6701189126324,0,0,956927396],
![41617060137217,0,0,131902455],
![0,629473106239,20770689502,0],
![17337171977006,217143633174,24091850226,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023401701951,131090973441,21348586416,399520970]
  | some i => match i.val with
    | 1 => ![440467522997,119740601946,19158185395,406637967]
    | 3 => ![440467522997,119740601946,19158185395,406637967]
    | 4 => ![440467522997,119740601946,19158185395,406637967]
    | 5 => ![1843889051791,110386270127,19128177907,447622922]
    | 7 => ![1866722922111,110386270127,19128177907,447622922]
    | 9 => ![1689727652805,110611351132,21376279181,480726495]
    | 10 => ![2017716408571,110386270127,19128177907,447622922]
    | 12 => ![1923317652805,111736054633,22334312269,418873617]
    | 13 => ![2102101285151,110386270127,19128177907,447622922]
    | 15 => ![1948521557971,110386270127,19128177907,447622922]
    | 16 => ![2201138052805,115721272655,22778746525,370864267]
    | 17 => ![2102101285151,110386270127,19128177907,447622922]
    | 18 => ![2438655252805,117767061235,26031102125,338364651]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 170456466, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165291, 133283254, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 2347419, 3915973, 2042822, 2230291, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165291, 133283254, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 195723311, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 80647816, 137165290, 133283254, 161592482, 175429710],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 1925124, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4951344, 2836578, 2921825, 2377899, 2170225]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985281, 123985281, 123985280, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 137165290, 133283254, 161661454, 175429710],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4930195, 2836578, 2921825, 2376751, 2170225]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112229483, 112229483, 112229483, 112229482, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 170456466, 116387349, 170456466, 214178052, 170456466, 170456466, 116387349, 116387349, 116387349, 116387349, 78246998, 137165290, 135934692, 161126822, 176699544],[3506170, 3506170, 3506170, 3506170, 3506170, 3114206, 3114206, 2568274, 3114206, 3114206, 2230291, 3369825, 2230291, 1745480, 2230291, 2230291, 3369825, 3369825, 3369825, 3369825, 5115050, 2836578, 2863601, 2385654, 2154888]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 137165290, 133283254, 162117545, 175429710],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4790343, 2836578, 2921825, 2369156, 2170225]⟩,
⟨51784,111643255684,10975427087,0,61995776,0,61995776,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 199598254, 123434653, 227146624, 227146624, 227146624, 227146624, 123434653, 123434653, 123434653, 123434653, 81884790, 138286294, 137064448, 161832404, 177283519],[3051850, 3051850, 3051850, 3051850, 3051850, 2807582, 2807582, 2354068, 2807582, 2807582, 1878324, 3172511, 1638686, 1638686, 1638686, 1638686, 3172511, 3172511, 3172511, 3172511, 4877776, 2811961, 2838792, 2373904, 2147835]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84669064, 137165290, 133283254, 162372438, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4712185, 2836578, 2921825, 2364911, 2170225]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 137165290, 133283254, 161908535, 175429710],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4854432, 2836578, 2921825, 2372636, 2170225]⟩,
⟨48940,115630865871,10150482937,0,61995776,0,61995776,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 213151797, 127283035, 170456466, 170456466, 239085700, 239085700, 127283035, 127283035, 127283035, 127283035, 86211404, 141595978, 137588545, 162671588, 177978070],[2638252, 2638252, 2638252, 2638252, 2638252, 2505835, 2505835, 2300046, 2505835, 2505835, 1753931, 3064763, 2230291, 2230291, 1540370, 1540370, 3064763, 3064763, 3064763, 3064763, 4620457, 2739282, 2827283, 2359929, 2139447]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 137165290, 133283254, 162372438, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 4712185, 2836578, 2921825, 2364911, 2170225]⟩,
⟨50132,117677903023,9172077422,0,61995776,0,61995776,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 190007438, 167096486, 167096486, 170456466, 138982155, 250671240, 255757412, 170456466, 255757412, 138982155, 138982155, 138982155, 138982155, 89910354, 143295003, 141423870, 163389032, 178571863],[2371575, 2371575, 2371575, 2371575, 2371575, 2286243, 2286243, 1994159, 2286243, 2286243, 2230291, 2796680, 1444965, 1418904, 2230291, 1418904, 2796680, 2796680, 2796680, 2796680, 4426854, 2701972, 2743061, 2347982, 2132275]⟩,
⟨65075,131090193438,21347460207,0,61995776,0,61995776,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 204480884, 122029746, 229218037, 229218037, 229218037, 170456466, 122029746, 122029746, 122029746, 122029746, 83443442, 139823631, 135866358, 162134718, 177533729],[2897485, 2897485, 2897485, 2897485, 2897485, 2685563, 2685563, 2477562, 2685563, 2685563, 1825334, 3211847, 1621628, 1621628, 1621628, 2230291, 3211847, 3211847, 3211847, 3211847, 4785078, 2778202, 2865101, 2368870, 2144813]⟩]
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg mn ≤ 124585019352084460 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 ![5000000000000,1490000000000,0,0] 124585019352084460 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_0_0_0_0 124585019352084460 ≤ 127114704194389924 := by decide +kernel
end p_16_0_0_0_0_v

namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571087377452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1596960598860,103350014758,7838929238,509143197],
![0,0,4767090811,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130337,380650964159,78006297480,432115477],
![4974723732660,0,0,1035955049],
![41607336782235,0,0,124963073],
![0,678179912607,19733464181,0],
![16790647291951,203976172774,23277075058,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023401886505,131090973441,21348586416,399550012]
  | some i => match i.val with
    | 1 => ![440467756696,119740601946,19158185395,406637967]
    | 3 => ![440467756696,119740601946,19158185395,406637967]
    | 4 => ![440467756696,119740601946,19158185395,406637967]
    | 5 => ![1843888917456,110376741432,19128178432,447651964]
    | 7 => ![1866722787776,110376741432,19128178432,447651964]
    | 9 => ![1689727517856,110623023651,21376265499,480726496]
    | 10 => ![2017716274236,110376741432,19128178432,447651964]
    | 12 => ![1923317494776,111726749138,22334298587,418104077]
    | 13 => ![2102101150816,110376741432,19128178432,447651964]
    | 15 => ![1948521423636,110376741432,19128178432,447651964]
    | 16 => ![2201138286505,116734908696,22778735697,370864267]
    | 17 => ![2102101150816,110376741432,19128178432,447651964]
    | 18 => ![2438655091516,117758761274,26031088443,339166165]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 170456466, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 2347419, 3915973, 2042822, 2230291, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4074317, 4074317, 3368796, 4074317, 4074317, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 195723311, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 80647816, 133179726, 129410489, 156348149, 169722927],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 1925124, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4951344, 2924099, 3006869, 2465231, 2242506]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985281, 123985280, 123985281, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 133179726, 129410489, 156417121, 169722927],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4930195, 2924099, 3006869, 2464083, 2242506]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 170456466, 116387349, 170456466, 214178052, 170456466, 170456466, 116387349, 116387349, 116387349, 116387349, 78246998, 133179726, 132061927, 155882489, 170992760],[3506170, 3506170, 3506170, 3506170, 3506170, 3114206, 3114206, 2568274, 3114206, 3114206, 2230291, 3369825, 2230291, 1745480, 2230291, 2230291, 3369825, 3369825, 3369825, 3369825, 5115050, 2924099, 2948645, 2472986, 2223813]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 133179726, 129410489, 156873212, 169722927],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4790343, 2924099, 3006869, 2456488, 2242506]⟩,
⟨51784,111643255684,10975427087,0,61995776,0,61995776,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 199598254, 123434653, 227146624, 227146624, 227146624, 227146624, 123434653, 123434653, 123434653, 123434653, 81884790, 134120490, 133191683, 156588071, 171576735],[3051850, 3051850, 3051850, 3051850, 3051850, 2807582, 2807582, 2354068, 2807582, 2807582, 1878324, 3172511, 1638686, 1638686, 1638686, 1638686, 3172511, 3172511, 3172511, 3172511, 4877776, 2903440, 2923836, 2461236, 2216760]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84669064, 133179726, 129410489, 157128105, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4712185, 2924099, 3006869, 2452243, 2242506]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 133179726, 129410489, 156664202, 169722927],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4854432, 2924099, 3006869, 2459968, 2242506]⟩,
⟨48940,116653615545,9937739738,0,61995776,0,61995776,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 213151797, 127283035, 170456466, 170456466, 239085700, 239085700, 127283035, 127283035, 127283035, 127283035, 86211404, 137610414, 133715780, 157427256, 172271287],[2638252, 2638252, 2638252, 2638252, 2638252, 2505835, 2505835, 2300046, 2505835, 2505835, 1753931, 3064763, 2230291, 2230291, 1540370, 1540370, 3064763, 3064763, 3064763, 3064763, 4620457, 2826803, 2912327, 2447261, 2208372]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 133179726, 129410489, 157128105, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 4712185, 2924099, 3006869, 2452243, 2242506]⟩,
⟨50132,117677903023,9172077422,0,61995776,0,61995776,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 190007438, 167096486, 167096486, 170456466, 138982155, 202924354, 255757412, 170456466, 255757412, 138982155, 138982155, 138982155, 138982155, 89910354, 138323873, 137551105, 158144700, 172865079],[2371575, 2371575, 2371575, 2371575, 2371575, 2286243, 2286243, 1994159, 2286243, 2286243, 2230291, 2796680, 1838152, 1418904, 2230291, 1418904, 2796680, 2796680, 2796680, 2796680, 4426854, 2811136, 2828105, 2435314, 2201200]⟩,
⟨65075,131090193438,21347460207,0,61995776,0,61995776,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 204480884, 122029746, 229218037, 229218037, 229218037, 170456466, 122029746, 122029746, 122029746, 122029746, 83443442, 135838067, 131993593, 156890385, 171826946],[2897485, 2897485, 2897485, 2897485, 2897485, 2685563, 2685563, 2477562, 2685563, 2685563, 1825334, 3211847, 1621628, 1621628, 1621628, 2230291, 3211847, 3211847, 3211847, 3211847, 4785078, 2865723, 2950145, 2456202, 2213738]⟩]
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg mn ≤ 122509000028257418 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 ![5000000000000,1490000000000,0,0] 122509000028257418 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_16_0_0_0 122509000028257418 ≤ 125038684870562882 := by decide +kernel
end p_16_16_0_0_0_v

namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,1],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1636949146861,103350014758,8385636135,0],
![0,0,4220383914,509143197],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,416190310126,0,432281132],
![6701189126324,0,81290402216,957305382],
![41617060137217,0,0,131358815],
![0,846616739413,20770689502,0],
![17337171977006,0,24091850226,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890848919610,111515445619,19927630687,430653593]
  | some i => match i.val with
    | 1 => ![440467522996,119740601946,19158185395,406637967]
    | 3 => ![440467522996,119740601946,19158185395,406637967]
    | 4 => ![440467522996,119740601946,19158185395,406637967]
    | 5 => ![1843889051790,110386270127,19128177907,447622921]
    | 7 => ![1866722922110,110386270127,19128177907,447622921]
    | 9 => ![1699532452804,110386270127,21258952445,477624326]
    | 10 => ![2017716408570,110386191345,19128177907,447622921]
    | 12 => ![1929728852804,111468484793,22256777085,422351096]
    | 13 => ![2102101285150,110386191345,19128177907,447622921]
    | 15 => ![1948521557970,110386270127,19128177907,447622921]
    | 16 => ![2172671358990,116133153489,23060639085,380231039]
    | 17 => ![2102101285150,110386270127,19128177907,447622921]
    | 18 => ![2479828852804,116158065243,26376432317,354954859]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165291, 133283254, 159592557, 175429710],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618809, 128920450, 128920450, 195723311, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 80647816, 137165290, 133283254, 161592482, 175429710],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 1925124, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4951344, 2836578, 2921825, 2377899, 2170225]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920450, 139618809, 128920450, 128920450, 196837270, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 81003419, 137165290, 133283254, 161661454, 175429710],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4930195, 2836578, 2921825, 2376751, 2170225]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 188680844, 116683158, 170456466, 214722404, 214722404, 214722404, 116683158, 116683158, 116683158, 116683158, 78399693, 137165290, 135796335, 161156438, 176724056],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 2010181, 3361542, 2230291, 1740997, 1740997, 1740997, 3361542, 3361542, 3361542, 3361542, 5104487, 2836578, 2866639, 2385161, 2154592]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 137165291, 133283254, 162117545, 175429710],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4790343, 2836577, 2921825, 2369156, 2170225]⟩,
⟨51784,111375515684,11035165585,0,61995776,0,61995776,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 162457621, 136621534, 136621534, 170456466, 123628077, 170456466, 227502566, 170456466, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 138064072, 136973015, 161851769, 177299547],[3039928, 3039928, 3039928, 3039928, 3039928, 2848518, 2848518, 2363493, 2848518, 2848518, 2230291, 3167096, 2230291, 1635755, 2230291, 1635755, 3167096, 3167096, 3167096, 3167096, 4871838, 2816841, 2840800, 2373582, 2147642]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618809, 139618809, 139618809, 139618809, 139618809, 128920450, 128920450, 139618809, 128920450, 128920450, 170456466, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84669064, 137165291, 133283254, 162372438, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4712185, 2836577, 2921825, 2364911, 2170225]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618809, 128920450, 128920450, 200827831, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 137165290, 133283254, 161908535, 175429710],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 1863473, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4854432, 2836578, 2921825, 2372636, 2170225]⟩,
⟨48940,116043041653,10064745834,0,61995776,0,61995776,[144305974, 144305974, 144305974, 144305974, 144305974, 150109348, 150109348, 168325227, 150109348, 150109348, 211763036, 128297037, 240990380, 240990380, 170456466, 240990380, 128297037, 128297037, 128297037, 128297037, 85768079, 141938081, 137920965, 162585602, 177906903],[2679772, 2679772, 2679772, 2679772, 2679772, 2569124, 2569124, 2265781, 2569124, 2569124, 1765367, 3036373, 1524685, 1524685, 2230291, 1524685, 3036373, 3036373, 3036373, 3036373, 4646823, 2731769, 2819983, 2361361, 2140306]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 200827831, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 137165290, 133283254, 162372438, 175429710],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 1863473, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4712185, 2836578, 2921825, 2364911, 2170225]⟩,
⟨50132,116067925602,9523227038,0,61995776,0,61995776,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 170456466, 140224350, 250671240, 202924354, 250671240, 202924354, 140224350, 140224350, 140224350, 140224350, 90551571, 141958734, 141831099, 163513402, 178674797],[2326035, 2326035, 2326035, 2326035, 2326035, 2398339, 2398339, 1963715, 2398339, 2398339, 2230291, 2769402, 1444965, 1838152, 1444965, 1838152, 2769402, 2769402, 2769402, 2769402, 4394468, 2731316, 2734119, 2345911, 2131032]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 198014267, 116930007, 170456466, 170456466, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 138103088, 134194510, 161734329, 176288316],[3112229, 3112230, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 1897455, 3354631, 2230291, 2230291, 1700512, 1700512, 3354631, 3354631, 3354631, 3354631, 4907849, 2815984, 2901814, 2375537, 2159855]⟩]
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg mn ≤ 121271003499119063 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 ![5000000000000,1490000000000,0,0] 121271003499119063 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_0_0_0_0 121271003499119063 ≤ 123717698528376737 := by decide +kernel
end p_17_0_0_0_0_v

namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529808,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1636949146861,103350014758,8385636135,0],
![0,0,4220383914,509143197],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,380650964159,0,432281132],
![4974723732660,0,78006297480,1160752468],
![41607336782235,0,0,0],
![0,882156085380,19733464181,0],
![16790647291951,0,23277075058,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890849116336,111558830758,19927630687,430682635]
  | some i => match i.val with
    | 1 => ![440467756697,119740601946,19158185395,406637967]
    | 3 => ![440467756697,119740601946,19158185395,406637967]
    | 4 => ![440467756697,119740601946,19158185395,406637967]
    | 5 => ![1843888917456,110376741432,19128178432,447651963]
    | 7 => ![1866722787776,110376744432,19128178432,447651963]
    | 9 => ![1699532686505,110376741432,21258938763,477624327]
    | 10 => ![2017716274236,110376741432,19128178432,447651963]
    | 12 => ![1929728802736,111459107408,22256763403,421581351]
    | 13 => ![2102101150816,110376744432,19128178432,447651963]
    | 15 => ![1948521423636,110376741432,19128178432,447651963]
    | 16 => ![2172671486505,117225796238,23060628569,380231039]
    | 17 => ![2102101150816,110376741432,19128178432,447651963]
    | 18 => ![2479829086505,116149438524,26376418635,354954859]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,119739821943,19157109683,135946601,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 195723311, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 80647816, 133179726, 129410489, 156348149, 169722927],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 1925124, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4951344, 2924099, 3006869, 2465231, 2242506]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 196837270, 114150349, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 81003419, 133179727, 129410489, 156417121, 169722927],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4930195, 2924099, 3006869, 2464083, 2242506]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 188680844, 116683158, 170456466, 214722404, 214722404, 214722404, 116683158, 116683158, 116683158, 116683158, 78399693, 133179726, 131923570, 155912106, 171017273],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 2010181, 3361542, 2230291, 1740997, 1740997, 1740997, 3361542, 3361542, 3361542, 3361542, 5104487, 2924099, 2951683, 2472493, 2223517]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 133179726, 129410489, 156873212, 169722927],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4790343, 2924099, 3006869, 2456488, 2242506]⟩,
⟨51784,111375515684,11035165585,0,61995776,0,61995776,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 162457621, 136621534, 136621534, 170456466, 123628077, 170456466, 227502566, 170456466, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 133933998, 133100250, 156607437, 171592763],[3039928, 3039928, 3039928, 3039928, 3039928, 2848518, 2848518, 2363493, 2848518, 2848518, 2230291, 3167096, 2230291, 1635755, 2230291, 1635755, 3167096, 3167096, 3167096, 3167096, 4871838, 2907535, 2925844, 2460914, 2216567]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 170456466, 114150349, 214417546, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 84669064, 133179727, 129410489, 157128105, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4712185, 2924099, 3006869, 2452243, 2242506]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 200827831, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 133179726, 129410489, 156664202, 169722927],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 1863473, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4854432, 2924099, 3006869, 2459968, 2242506]⟩,
⟨48940,117144759943,9835576292,0,61995776,0,61995776,[144305974, 144305974, 144305974, 144305974, 144305974, 150109348, 150109348, 168325227, 150109348, 150109348, 211763036, 128297037, 240990380, 240990380, 170456466, 240990380, 128297037, 128297037, 128297037, 128297037, 85768079, 137952517, 134048200, 157341269, 172200120],[2679772, 2679772, 2679772, 2679772, 2679772, 2569124, 2569124, 2265781, 2569124, 2569124, 1765367, 3036373, 1524685, 1524685, 2230291, 1524685, 3036373, 3036373, 3036373, 3036373, 4646823, 2819290, 2905027, 2448693, 2209231]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 200827831, 114150349, 170456466, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 84669064, 133179726, 129410489, 157128105, 169722927],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 1863473, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4712185, 2924099, 3006869, 2452243, 2242506]⟩,
⟨50132,116067925602,9523227038,0,61995776,0,61995776,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 170456466, 140224350, 250671240, 202924354, 250671240, 202924354, 140224350, 140224350, 140224350, 140224350, 90551571, 137202457, 137958334, 158269069, 172968014],[2326035, 2326035, 2326035, 2326035, 2326035, 2398339, 2398339, 1963715, 2398339, 2398339, 2230291, 2769402, 1444965, 1838152, 1444965, 1838152, 2769402, 2769402, 2769402, 2769402, 4394468, 2835761, 2819163, 2433243, 2199957]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 198014267, 116930007, 170456466, 170456466, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 134003466, 130321745, 156489997, 170581532],[3112229, 3112230, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 1897455, 3354631, 2230291, 2230291, 1700512, 1700512, 3354631, 3354631, 3354631, 3354631, 4907849, 2906010, 2986858, 2462869, 2228780]⟩]
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg mn ≤ 119196441119151141 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 ![5000000000000,1490000000000,0,0] 119196441119151141 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_0_0_0 119196441119151141 ≤ 121643136148408815 := by decide +kernel
end p_17_16_0_0_0_v

namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1636949146861,103350014758,8672859681,509143197],
![0,0,3933160368,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,380650964159,78006297480,1471770484],
![4974723732660,0,0,0],
![39519862103638,0,0,121263115],
![0,882156085380,36834768913,0],
![16133335159506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890848801253,111558830758,19927630687,430682636]
  | some i => match i.val with
    | 1 => ![440467767738,119740601946,19158185395,406637967]
    | 3 => ![440467767738,119740601946,19158185395,406637967]
    | 4 => ![440467767738,119740601946,19158185395,406637967]
    | 5 => ![1843888933433,110376741432,19128178458,447651964]
    | 7 => ![1866722803753,110376741432,19128178458,447651964]
    | 9 => ![1699532697547,110376741432,20297371189,477243963]
    | 10 => ![2017716290213,110376741432,19128178458,447651964]
    | 12 => ![1929728818713,111459107408,22256747269,421581351]
    | 13 => ![2433961007753,110376741432,19128178458,447651964]
    | 15 => ![1948521439613,110376741432,19128178458,447651964]
    | 16 => ![2212408041373,116540542780,22667135609,374793815]
    | 17 => ![2102101166793,110376741432,19128178458,447651964]
    | 18 => ![2479829097547,116149438524,26376402501,355757207]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 133179726, 129410489, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 195723311, 114150349, 214417546, 170456466, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 80647816, 133179726, 129410489, 150042722, 162860960],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 1925124, 3439383, 1743508, 2230291, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 4951344, 2924099, 3006869, 2570233, 2356776]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 81003419, 133179726, 129410489, 150111694, 162860960],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 1911670, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4930195, 2924099, 3006869, 2569085, 2356776]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 170456466, 116683158, 214722404, 214722404, 214722404, 170456466, 116683158, 116683158, 116683158, 116683158, 78399693, 133179726, 130789665, 149606679, 164155306],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 2230291, 3361542, 1740997, 1740997, 1740997, 2230291, 3361542, 3361542, 3361542, 3361542, 5104487, 2924099, 2976583, 2577495, 2335222]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 202924354, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 133179726, 129410489, 150567785, 162860960],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 1838152, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 4790343, 2924099, 3006869, 2561490, 2356776]⟩,
⟨51784,111375515684,11035165585,0,61995776,0,61995776,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 162457621, 136621534, 136621534, 199911027, 123628077, 227502566, 227502566, 227502566, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 133933998, 133100250, 150302010, 164730796],[3039928, 3039928, 3039928, 3039928, 3039928, 2848518, 2848518, 2363493, 2848518, 2848518, 1874546, 3167096, 1635755, 1635755, 1635755, 1635755, 3167096, 3167096, 3167096, 3167096, 4871838, 2907535, 2925844, 2565916, 2325638]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150349, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 89837253, 133179726, 129410489, 151825094, 162860960],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4430546, 2924099, 3006869, 2540552, 2356776]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 200827831, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 133179726, 129410489, 150358775, 162860960],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 1863473, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4854432, 2924099, 3006869, 2564970, 2356776]⟩,
⟨48940,116459173008,9978185928,0,61995776,0,61995776,[146945236, 146945236, 146945236, 146945236, 146945236, 152315473, 152315473, 165453016, 152315473, 152315473, 213701602, 126881595, 238331644, 170456466, 238331644, 170456466, 126881595, 126881595, 126881595, 126881595, 86386915, 137474977, 133584176, 151155871, 165437494],[2621815, 2621815, 2621815, 2621815, 2621815, 2532386, 2532386, 2313611, 2532386, 2532386, 1749403, 3076003, 1546579, 2230291, 1546579, 2230291, 3076003, 3076003, 3076003, 3076003, 4610018, 2829777, 2915217, 2551696, 2313870]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 202924354, 114150349, 214417546, 214417546, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 84669064, 133179726, 129410489, 150822678, 162860960],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 1838152, 3439383, 1743508, 1743508, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 4712185, 2924099, 3006869, 2557245, 2356776]⟩,
⟨50132,116067925602,9523227038,0,61995776,0,61995776,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 226747795, 140224350, 258043321, 250671240, 170456466, 258043321, 140224350, 140224350, 140224350, 140224350, 90551571, 137202457, 137958334, 151963642, 166106047],[2326035, 2326035, 2326035, 2326035, 2326035, 2398339, 2398339, 1963715, 2398339, 2398339, 1641970, 2769402, 1407191, 1444965, 2230291, 1407191, 2769402, 2769402, 2769402, 2769402, 4394468, 2835761, 2819163, 2538245, 2302737]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 170456466, 116930007, 219638797, 219638797, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 134003466, 130321745, 150184569, 163719565],[3112229, 3112230, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 2230291, 3354631, 1700512, 1700512, 1700512, 1700512, 3354631, 3354631, 3354631, 3354631, 4907849, 2906010, 2986858, 2567871, 2342478]⟩]
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg mn ≤ 117238718921722194 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 ![5000000000000,1490000000000,0,0] 117238718921722194 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_16_0_0 117238718921722194 ≤ 119685413950979868 := by decide +kernel
end p_17_16_16_0_0_v

namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985544565560,11294131935,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1476809412060,103531173596,7709249520,0],
![0,0,5712635689,469757745],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,380650964159,0,1498362579],
![4974723732660,0,78006297480,0],
![0,0,0,94671020],
![39519862103638,882156085380,14569300201,0],
![16133335159506,0,22265468713,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563023496240,133098358930,20971264856,429305576]
  | some i => match i.val with
    | 1 => ![440467445063,123355710055,18342320235,406659964]
    | 3 => ![415725217397,123355710055,18342320235,431059782]
    | 4 => ![415725217397,123355710055,18342320235,431059782]
    | 5 => ![1397627385306,112451750644,18312313297,487037416]
    | 7 => ![1430943939466,112451750644,18312313297,487037416]
    | 9 => ![1321274024326,112455661684,18328924597,511439437]
    | 10 => ![1529516392346,112632827558,19080627997,470165608]
    | 12 => ![1323067496240,112606664958,22084525981,510756081]
    | 13 => ![1820454237766,112451750644,18312313297,487037416]
    | 15 => ![1461173359126,112451750644,18312313297,487037416]
    | 16 => ![1547335096240,115753681930,20207988673,445402312]
    | 17 => ![1577562136966,112451750644,18312313297,487037416]
    | 18 => ![1650224696240,115109522892,24745049661,407827348]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 164629918, 101809692, 187351990, 187351990, 187351990, 187351990, 101809692, 101809692, 101809692, 101809692, 70722064, 133179726, 129410489, 148117535, 162860960],[5498091, 5498091, 5498091, 5498091, 5498091, 3744958, 3744958, 2913473, 3744958, 3744958, 2327318, 3884418, 2026231, 2026231, 2026231, 2026231, 3884418, 3884418, 3884418, 3884418, 5677703, 2924099, 3006869, 2602293, 2356776]⟩,
⟨66736,123354930052,18341244523,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3792720, 3792720, 2913473, 3792720, 3792720, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,123354930052,18341244523,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3792720, 3792720, 2913473, 3792720, 3792720, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,112367644932,12443495005,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 188310127, 114150348, 214300521, 214300521, 170456466, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 133179726, 129410489, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2014659, 3439383, 1744471, 1744471, 2230291, 1744471, 3439383, 3439383, 3439383, 3439383, 5112673, 2924099, 3006869, 2577877, 2356776]⟩,
⟨49888,112367644932,10353223473,0,61995776,0,61995776,[114475483, 114475483, 114475483, 114475483, 114475483, 123729132, 123729132, 133663588, 123729132, 123729132, 189935483, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78800204, 133179726, 129410489, 149684361, 162860960],[3428079, 3428079, 3428079, 3428079, 3428079, 3164266, 3164266, 2913473, 3164266, 3164266, 1995028, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5076783, 2924099, 3006869, 2576201, 2356776]⟩,
⟨53272,112371561716,13482918576,0,61995776,0,61995776,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841373, 133784840, 123841373, 123841373, 170456466, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133182455, 129430078, 149353092, 162879417],[3733130, 3733130, 3733130, 3733130, 3733130, 3161124, 3161124, 2910811, 3161124, 3161124, 2230291, 3439383, 1779379, 2230291, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5194925, 2924039, 3006439, 2581717, 2356469]⟩,
⟨58946,112548803771,15982205689,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 170456466, 116914072, 170456466, 170456466, 170456466, 219608864, 116914072, 116914072, 116914072, 116914072, 80335310, 133305911, 130316521, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2230291, 3355077, 2230291, 2230291, 2230291, 1700758, 3355077, 3355077, 3355077, 3355077, 4970596, 2921328, 2986973, 2571243, 2342560]⟩,
⟨51784,112522641420,10779217396,0,61995776,0,61995776,[105845341, 105845341, 105845341, 105845341, 105845341, 128170738, 128170738, 161200531, 128170738, 128170738, 184672687, 114204451, 210161045, 210161045, 210161045, 210161045, 114204451, 114204451, 114204451, 114204451, 77120194, 133287688, 133859264, 149358509, 163949908],[3728142, 3728142, 3728142, 3728142, 3728142, 3039909, 3039909, 2384426, 3039909, 3039909, 2058591, 3437502, 1778559, 1778559, 1778559, 1778559, 3437502, 3437502, 3437502, 3437502, 5192993, 2921728, 2909176, 2581627, 2338642]⟩,
⟨46746,112367644932,8306100068,0,61995776,0,61995776,[133663588, 133663588, 133663588, 133663588, 133663588, 123729133, 123729133, 133663588, 123729133, 123729133, 189935483, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84866207, 133179726, 129410489, 150860916, 162860960],[2913473, 2913473, 2913473, 2913473, 2913473, 3164266, 3164266, 2913473, 3164266, 3164266, 1995028, 3439383, 2230291, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4700461, 2924099, 3006869, 2556608, 2356776]⟩,
⟨49416,112367644932,10189367219,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 2230291, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5044218, 2924099, 3006869, 2574680, 2356776]⟩,
⟨48940,115671074951,10142119006,0,61995776,0,61995776,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 170456466, 120970510, 222612065, 170456466, 222612065, 222612065, 120970510, 120970510, 120970510, 120970510, 80612809, 135480703, 131646344, 150035932, 164510577],[3162653, 3162653, 3162653, 3162653, 3162653, 2850309, 2850309, 2612526, 2850309, 2850309, 2230291, 3241503, 1676027, 2230291, 1676027, 1676027, 3241503, 3241503, 3241503, 3241503, 4953426, 2873570, 2957771, 2570346, 2329305]⟩,
⟨54848,112367644932,12982988336,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 189935483, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1995028, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2924099, 3006869, 2568826, 2356776]⟩,
⟨50132,115026638559,9750340500,0,61995776,0,61995776,[132017925, 132017925, 132017925, 132017925, 132017925, 146334035, 146334035, 180620411, 146334035, 146334035, 200633137, 124074641, 170456466, 228324342, 228324342, 170456466, 124074641, 124074641, 124074641, 124074641, 82215150, 135031827, 136996674, 150346720, 164767801],[2949611, 2949611, 2949611, 2949611, 2949611, 2635236, 2635236, 2107533, 2635236, 2635236, 1865825, 3154593, 2230291, 1628988, 1628988, 2230291, 3154593, 3154593, 3154593, 3154593, 4858129, 2883427, 2840280, 2565171, 2325022]⟩,
⟨65075,133097578927,20970138647,0,61995776,0,61995776,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 196379009, 121443822, 223483063, 223483063, 223483063, 223483063, 121443822, 121443822, 121443822, 121443822, 80857131, 136370280, 132510744, 150083320, 164549798],[3127513, 3127513, 3127513, 3127513, 3127513, 2741548, 2741548, 2523427, 2741548, 2741548, 1917205, 3228251, 1668855, 1668855, 1668855, 1668855, 3228251, 3228251, 3228251, 3228251, 4938895, 2854036, 2938789, 2569557, 2328652]⟩]
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg mn ≤ 117564577412984532 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 ![5000000000000,1490000000000,0,0] 117564577412984532 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_18_16_16_0_0 117564577412984532 ≤ 120094262255289996 := by decide +kernel
end p_18_16_16_0_0_v

namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1493379879300,15366348833,13421885209,0],
![0,88164824764,0,487640293],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,416190310126,81290402216,1520945327],
![6701189126324,0,0,0],
![0,0,0,0],
![41617060137217,846616739413,20802197410,0],
![17337171977006,0,24060342318,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973783403,111476029485,19927630687,462239997]
  | some i => match i.val with
    | 1 => ![440467522996,123355710055,18342320235,406668675]
    | 3 => ![440467522996,123355710055,18342320235,406668675]
    | 4 => ![440467522996,123355710055,18342320235,406668675]
    | 5 => ![1397627503663,100605293074,18312312747,482343377]
    | 7 => ![1429648951103,100613160466,18345769347,470140924]
    | 9 => ![1321273811623,100609157770,18328924047,511439437]
    | 10 => ![1529516179643,100786331910,19080628347,452254020]
    | 12 => ![1387819251497,100793737558,21301463413,486081011]
    | 13 => ![1820454356123,100605214292,18312312747,469125828]
    | 15 => ![1461173477483,100605293074,18312312747,469125828]
    | 16 => ![1547335251497,103375861396,20207999637,433284088]
    | 17 => ![1577561924263,100605293074,18312312747,469125828]
    | 18 => ![1749589651497,103350368026,23537234069,388029307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729133, 133663588, 123729132, 123729132, 188310127, 114150348, 214300521, 214300521, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78281351, 137165290, 133283254, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2014659, 3439383, 1744471, 1744471, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5112673, 2836578, 2921825, 2385543, 2170225]⟩,
⟨49888,100519547345,12920091753,0,61995776,0,61995776,[114371885, 114371885, 114371885, 114371885, 114371885, 123955192, 123955192, 133907798, 123955192, 123955192, 189872307, 114270697, 214643605, 214643605, 214643605, 214643605, 114270697, 114270697, 114270697, 114270697, 78780036, 137171838, 133322708, 161230209, 175466884],[3431681, 3431681, 3431681, 3431681, 3431681, 3157937, 3157937, 2908110, 3157937, 3157937, 1995791, 3435199, 1741646, 1741646, 1741646, 1741646, 3435199, 3435199, 3435199, 3435199, 5078178, 2836434, 2920959, 2383932, 2169776]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841372, 133784840, 123841372, 123841372, 170456466, 114150348, 210061484, 170456466, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 77092266, 137168541, 133302843, 160902851, 175448167],[3733130, 3733130, 3733130, 3733130, 3733130, 3161124, 3161124, 2910811, 3161124, 3161124, 2230291, 3439383, 1779379, 2230291, 1779379, 2230291, 3439383, 3439383, 3439383, 3439383, 5194925, 2836506, 2921395, 2389384, 2170002]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 194744355, 116914072, 219608864, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 137315651, 134189286, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 1936948, 3355077, 1700758, 1700758, 1700758, 2230291, 3355077, 3355077, 3355077, 3355077, 4970596, 2833276, 2901929, 2378909, 2159915]⟩,
⟨51784,100700259020,13417042757,0,61995776,0,61995776,[111025498, 111025498, 111025498, 111025498, 111025498, 129133696, 129133696, 155484528, 129133696, 129133696, 187831628, 116157989, 213755980, 213755980, 213755980, 213755980, 116157989, 116157989, 116157989, 116157989, 78128603, 137321827, 136808571, 161103858, 176680538],[3548032, 3548032, 3548032, 3548032, 3548032, 3012947, 3012947, 2479613, 3012947, 3012947, 2020438, 3376246, 1748956, 1748956, 1748956, 1748956, 3376246, 3376246, 3376246, 3376246, 5123239, 2833140, 2844411, 2386036, 2155118]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 208937835, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84866207, 137165291, 133283254, 162410676, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1788632, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4700461, 2836577, 2921825, 2364274, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729133, 123729133, 191410230, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 137165290, 133283254, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 1977217, 3439383, 2230291, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5044218, 2836578, 2921825, 2382346, 2170225]⟩,
⟨48940,103283946933,12718778101,0,61995776,0,61995776,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 195613646, 120970510, 222612065, 222612065, 222612065, 170456466, 120970510, 120970510, 120970510, 120970510, 80612809, 139466267, 135519109, 161585692, 177079328],[3162653, 3162653, 3162653, 3162653, 3162653, 2850309, 2850309, 2612526, 2850309, 2850309, 1926449, 3241503, 1676027, 1676027, 1676027, 2230291, 3241503, 3241503, 3241503, 3241503, 4953426, 2786049, 2872727, 2378012, 2150302]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 137165290, 133283254, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2836578, 2921825, 2376492, 2170225]⟩,
⟨50132,103258435813,12317084493,0,61995776,0,61995776,[139967115, 139967115, 139967115, 139967115, 139967115, 146945236, 146945236, 171804025, 146945236, 146945236, 205480677, 127072435, 233840935, 233840935, 170456466, 233840935, 127072435, 127072435, 127072435, 127072435, 83762600, 139445093, 139445093, 162196621, 177584964],[2775051, 2775051, 2775051, 2775051, 2775051, 2621815, 2621815, 2214015, 2621815, 2621815, 1817101, 3070659, 1583560, 1583560, 2230291, 1583560, 3070659, 3070659, 3070659, 3070659, 4766096, 2786514, 2786514, 2367839, 2144195]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 170456466, 118123670, 217373261, 170456466, 170456466, 217373261, 118123670, 118123670, 118123670, 118123670, 79143281, 139093216, 135156615, 161300664, 176843424],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 2230291, 3321210, 1719168, 2230291, 2230291, 1719168, 3321210, 3321210, 3321210, 3321210, 5053051, 2794241, 2880687, 2382759, 2153151]⟩]
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg mn ≤ 118290732287882354 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 ![5000000000000,1490000000000,0,0] 118290732287882354 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_0_0_0_0 118290732287882354 ≤ 120737427317140028 := by decide +kernel
end p_19_0_0_0_0_v

namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1493379879300,15366348833,13421885209,0],
![0,88164824764,0,487640293],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,380650964159,78006297480,1593033599],
![4974723732660,0,0,0],
![0,0,0,0],
![41607336782235,882156085380,19764972089,0],
![16790647291951,0,23245567150,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973885198,111476029485,19927630687,462239997]
  | some i => match i.val with
    | 1 => ![440467756697,123355710055,18342320235,406668675]
    | 3 => ![440467756697,123355710055,18342320235,406668675]
    | 4 => ![440467756697,123355710055,18342320235,406668675]
    | 5 => ![1397627369329,100595767379,18312313272,482343377]
    | 7 => ![1429649147829,100603626193,18345769872,470140924]
    | 9 => ![1321274008349,100599675419,18328924572,511439437]
    | 10 => ![1529516376369,100776841293,19080627972,452283060]
    | 12 => ![1387819485198,100784268969,21301449731,486081011]
    | 13 => ![1820454221789,100595767379,18312313272,469154868]
    | 15 => ![1461173343149,100595764379,18312313272,469154868]
    | 16 => ![1547335085198,103897695665,20207988673,433284088]
    | 17 => ![1577562120989,100595764379,18312313272,469154868]
    | 18 => ![1749589504549,103341329655,23352604851,388029307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 133179726, 129410489, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 188310127, 114150348, 214300521, 214300521, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78281351, 133179727, 129410489, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2014659, 3439383, 1744471, 1744471, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5112673, 2924099, 3006869, 2472875, 2242506]⟩,
⟨49888,100519547345,12920091753,0,61995776,0,61995776,[114371885, 114371885, 114371885, 114371885, 114371885, 123955192, 123955192, 133907798, 123955192, 123955192, 189872307, 114270697, 214643605, 214643605, 214643605, 214643605, 114270697, 114270697, 114270697, 114270697, 78780036, 133185221, 129449943, 155985877, 169760101],[3431681, 3431681, 3431681, 3431681, 3431681, 3157937, 3157937, 2908110, 3157937, 3157937, 1995791, 3435199, 1741646, 1741646, 1741646, 1741646, 3435199, 3435199, 3435199, 3435199, 5078178, 2923978, 3006003, 2471264, 2241887]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841373, 133784840, 123841373, 123841373, 170456466, 114150348, 210061484, 170456466, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 77092266, 133182455, 129430078, 155658519, 169741384],[3733130, 3733130, 3733130, 3733130, 3733130, 3161124, 3161124, 2910811, 3161124, 3161124, 2230291, 3439383, 1779379, 2230291, 1779379, 2230291, 3439383, 3439383, 3439383, 3439383, 5194925, 2924039, 3006439, 2476716, 2242199]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 194744355, 116914072, 219608864, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 133305911, 130316521, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 1936948, 3355077, 1700758, 1700758, 1700758, 2230291, 3355077, 3355077, 3355077, 3355077, 4970596, 2921328, 2986973, 2466241, 2228840]⟩,
⟨51784,100700259020,13417042757,0,61995776,0,61995776,[111025498, 111025498, 111025498, 111025498, 111025498, 129133696, 129133696, 155484528, 129133696, 129133696, 187831628, 116157989, 213755980, 213755980, 213755980, 213755980, 116157989, 116157989, 116157989, 116157989, 78128603, 133311095, 132935806, 155859525, 170973755],[3548032, 3548032, 3548032, 3548032, 3548032, 3012947, 3012947, 2479613, 3012947, 3012947, 2020438, 3376246, 1748956, 1748956, 1748956, 1748956, 3376246, 3376246, 3376246, 3376246, 5123239, 2921214, 2929455, 2473368, 2224043]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 208937835, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84866207, 133179727, 129410489, 157166343, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1788632, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4700461, 2924099, 3006869, 2451606, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 1977217, 3439383, 2230291, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5044218, 2924099, 3006869, 2469678, 2242506]⟩,
⟨48940,103815088686,12608294765,0,61995776,0,61995776,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 195613646, 120970510, 202924354, 222612065, 202924354, 170456466, 120970510, 120970510, 120970510, 120970510, 80612809, 135480703, 131646344, 156341359, 171372544],[3162653, 3162653, 3162653, 3162653, 3162653, 2850309, 2850309, 2612526, 2850309, 2850309, 1926449, 3241503, 1838152, 1676027, 1838152, 2230291, 3241503, 3241503, 3241503, 3241503, 4953426, 2873570, 2957771, 2465344, 2219227]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2924099, 3006869, 2463824, 2242506]⟩,
⟨50132,103258435813,12317084493,0,61995776,0,61995776,[139967115, 139967115, 139967115, 139967115, 139967115, 146945236, 146945236, 170456466, 146945236, 146945236, 205480677, 127072435, 233840935, 233840935, 170456466, 233840935, 127072435, 127072435, 127072435, 127072435, 83762600, 135092971, 135354621, 156952289, 171878180],[2775051, 2775051, 2775051, 2775051, 2775051, 2621815, 2621815, 2230291, 2621815, 2621815, 1817101, 3070659, 1583560, 1583560, 2230291, 1583560, 3070659, 3070659, 3070659, 3070659, 4766096, 2882085, 2876339, 2455171, 2213120]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 170456466, 118123670, 217373261, 170456466, 170456466, 217373261, 118123670, 118123670, 118123670, 118123670, 79143281, 135107652, 131283850, 156056331, 171136641],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 2230291, 3321210, 1719168, 2230291, 2230291, 1719168, 3321210, 3321210, 3321210, 3321210, 5053051, 2881762, 2965731, 2470091, 2222076]⟩]
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg mn ≤ 116214643870507244 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 ![5000000000000,1490000000000,0,0] 116214643870507244 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_0_0_0 116214643870507244 ≤ 118661338899764918 := by decide +kernel
end p_19_16_0_0_0_v

namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![968974098320,23150118199,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1493379879300,103531173596,13421885209,0],
![0,0,0,487640293],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,380650964159,0,1593033599],
![4974723732660,0,78006297480,0],
![39519862103638,0,0,0],
![0,694569994502,36834768913,0],
![16133335159506,187586090879,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1452973896240,111476029485,19927630687,462239997]
  | some i => match i.val with
    | 1 => ![440467767739,123355710055,18342320235,406668675]
    | 3 => ![440467767739,123355710055,18342320235,406668675]
    | 4 => ![440467767739,123355710055,18342320235,406668675]
    | 5 => ![1397627385306,100595764380,18312313298,482343377]
    | 7 => ![1429649163806,100603626194,18345769898,470140924]
    | 9 => ![1321274024326,100860258564,18328924598,511439437]
    | 10 => ![1529516392346,100776841294,19080627998,452283060]
    | 12 => ![1387819496240,100784268970,21301433597,486081011]
    | 13 => ![1577562136966,100595764380,18312313298,469154868]
    | 15 => ![1461173359126,100595764380,18312313298,469154868]
    | 16 => ![1547335096240,103897695666,20207988673,433284088]
    | 17 => ![1577562136966,100595764380,18312313298,469154868]
    | 18 => ![1749589520526,103341329656,23651829261,388029307]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,123354930052,18341244523,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 3831225, 3831225, 2913473, 3831225, 3831225, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 214300521, 214300521, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78281351, 133179726, 129410489, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3164266, 3164266, 2913473, 3164266, 3164266, 2230291, 3439383, 1744471, 1744471, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5112673, 2924099, 3006869, 2577877, 2356776]⟩,
⟨49888,100519547345,12920091753,0,61995776,0,61995776,[114371885, 114371885, 114371885, 114371885, 114371885, 123955192, 123955192, 133907798, 123955192, 123955192, 189872307, 114270697, 170456466, 214643605, 214643605, 170456466, 114270697, 114270697, 114270697, 114270697, 78780036, 133185221, 129449943, 149680450, 162898134],[3431681, 3431681, 3431681, 3431681, 3431681, 3157937, 3157937, 2908110, 3157937, 3157937, 1995791, 3435199, 2230291, 1741646, 1741646, 2230291, 3435199, 3435199, 3435199, 3435199, 5078178, 2923978, 3006003, 2576266, 2356157]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841373, 133784840, 123841373, 123841373, 184585201, 114150348, 170456466, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133182455, 129430078, 149353092, 162879417],[3733130, 3733130, 3733130, 3733130, 3733130, 3161124, 3161124, 2910811, 3161124, 3161124, 2059648, 3439383, 2230291, 1779379, 2230291, 1779379, 3439383, 3439383, 3439383, 3439383, 5194925, 2924039, 3006439, 2581717, 2356469]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 194744355, 116914072, 219608864, 170456466, 170456466, 219608864, 116914072, 116914072, 116914072, 116914072, 80335310, 133305911, 130316521, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 1936948, 3355077, 1700758, 2230291, 2230291, 1700758, 3355077, 3355077, 3355077, 3355077, 4970596, 2921328, 2986973, 2571243, 2342560]⟩,
⟨51784,100700259020,13417042757,0,61995776,0,61995776,[111025498, 111025498, 111025498, 111025498, 111025498, 129133696, 129133696, 155484528, 129133696, 129133696, 187831628, 116157989, 213755980, 170456466, 213755980, 213755980, 116157989, 116157989, 116157989, 116157989, 78128603, 133311095, 132935806, 149554098, 164111788],[3548032, 3548032, 3548032, 3548032, 3548032, 3012947, 3012947, 2479613, 3012947, 3012947, 2020438, 3376246, 1748956, 2230291, 1748956, 1748956, 3376246, 3376246, 3376246, 3376246, 5123239, 2921214, 2929455, 2578370, 2335946]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2924099, 3006869, 2568826, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729133, 123729132, 191410230, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 1977217, 3439383, 1743508, 1743508, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5044218, 2924099, 3006869, 2574680, 2356776]⟩,
⟨48940,103815088686,12608294765,0,61995776,0,61995776,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 195613646, 120970510, 222612065, 222612065, 170456466, 170456466, 120970510, 120970510, 120970510, 120970510, 80612809, 135480703, 131646344, 150035932, 164510577],[3162653, 3162653, 3162653, 3162653, 3162653, 2850309, 2850309, 2612526, 2850309, 2850309, 1926449, 3241503, 1676027, 1676027, 2230291, 2230291, 3241503, 3241503, 3241503, 3241503, 4953426, 2873570, 2957771, 2570346, 2329305]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2924099, 3006869, 2568826, 2356776]⟩,
⟨50132,103258435813,12317084493,0,61995776,0,61995776,[139967115, 139967115, 139967115, 139967115, 139967115, 146945236, 146945236, 172640700, 146945236, 146945236, 205480677, 127072435, 233840935, 233840935, 233840935, 233840935, 127072435, 127072435, 127072435, 127072435, 83762600, 135092971, 135707499, 150646862, 165016213],[2775051, 2775051, 2775051, 2775051, 2775051, 2621815, 2621815, 2203910, 2621815, 2621815, 1817101, 3070659, 1583560, 1583560, 1583560, 1583560, 3070659, 3070659, 3070659, 3070659, 4766096, 2882085, 2868590, 2560173, 2320885]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 191010205, 118123670, 170456466, 217373261, 170456466, 170456466, 118123670, 118123670, 118123670, 118123670, 79143281, 135107652, 131283850, 149750904, 164274674],[3374010, 3374010, 3374010, 3374010, 3374010, 2895919, 2895919, 2658837, 2895919, 2895919, 1982048, 3321210, 2230291, 1719168, 2230291, 2230291, 3321210, 3321210, 3321210, 3321210, 5053051, 2881762, 2965731, 2575093, 2333234]⟩]
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg mn ≤ 114258033339272352 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 ![5000000000000,1490000000000,0,0] 114258033339272352 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_16_0_0 114258033339272352 ≤ 116704728368530026 := by decide +kernel
end p_19_16_16_0_0_v

namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23235358803,481297034,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1649435726596,11933726600,13421885209,0],
![0,91512206394,0,487640293],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130337,380650964159,0,454599051],
![4974723732660,0,78006297480,1028573910],
![0,0,0,109860638],
![41607336782235,882156085380,19160419367,0],
![16790647291951,0,23850119872,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688870108,100595764378,18192530938,461216740]
  | some i => match i.val with
    | 1 => ![440467756696,125488342865,17861023201,406668675]
    | 3 => ![440467756696,125488342865,17861023201,406668675]
    | 4 => ![440467756696,125488342865,17861023201,406668675]
    | 5 => ![1397627369328,100595764378,17831016238,482343377]
    | 7 => ![1467947161808,100611739208,18445628938,458025964]
    | 9 => ![1417713110588,100595764378,17847627538,474689324]
    | 10 => ![1529516376368,100691581890,18625948773,452283060]
    | 12 => ![1390765488708,100595764378,20895658617,484958159]
    | 13 => ![1577562120988,100595764378,17831016238,469154868]
    | 15 => ![1461173343148,100595764378,17831016238,469154868]
    | 16 => ![1604757706808,103301261712,19384524238,435040676]
    | 17 => ![1577562120988,100595764378,17831016238,469154868]
    | 18 => ![1749596787868,103341020718,22871307817,404031906]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 170456466, 114150348, 214300521, 214300521, 214300521, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 133179726, 129410489, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 2230291, 3439383, 1744471, 1744471, 1744471, 1744471, 3439383, 3439383, 3439383, 3439383, 5112673, 2924099, 3006869, 2472875, 2242506]⟩,
⟨49888,100527658717,12918334439,0,61995776,0,61995776,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 191740693, 116361187, 218204570, 170456466, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 133190871, 130135269, 156101560, 170405830],[3340471, 3340471, 3340471, 3340471, 3340471, 3083038, 3083038, 2814958, 3083038, 3083038, 1973225, 3370557, 1712322, 2230291, 1712322, 1712322, 3370557, 3370557, 3370557, 3370557, 5036921, 2923854, 2990953, 2469338, 2231134]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841372, 123841372, 170456466, 114210102, 214529786, 214529786, 214529786, 214529786, 114210102, 114210102, 114210102, 114210102, 78594152, 133179726, 129430078, 155949823, 169741384],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 2230291, 3437306, 1742583, 1742583, 1742583, 1742583, 3437306, 3437306, 3437306, 3437306, 5091036, 2924099, 3006439, 2471865, 2242199]⟩,
⟨58946,100607576903,18624902417,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 194744355, 116914072, 170456466, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 133246538, 130316521, 156287536, 170576610],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 1936948, 3355077, 2230291, 1700758, 1700758, 2230291, 3355077, 3355077, 3355077, 3355077, 4970596, 2922631, 2986973, 2466241, 2228840]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 156035667, 122345288, 122345288, 187975366, 116246879, 213919557, 213919557, 170456466, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 133179726, 133024846, 155868425, 170981120],[3539836, 3539836, 3539836, 3539836, 3539836, 3203012, 3203012, 2470435, 3203012, 3203012, 2018702, 3373757, 1747609, 1747609, 2230291, 1747609, 3373757, 3373757, 3373757, 3373757, 5120065, 2924099, 2927500, 2473220, 2223954]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2924099, 3006869, 2463824, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 191410230, 114150349, 214417546, 170456466, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 79270978, 133179726, 129410489, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 1977217, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5044218, 2924099, 3006869, 2469678, 2242506]⟩,
⟨48940,103218353745,12732422206,0,61995776,0,61995776,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 198415019, 119738509, 224914226, 224914226, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 135065053, 131242457, 156514810, 171449047],[3034034, 3034034, 3034034, 3034034, 3034034, 2901127, 2901127, 2664464, 2901127, 2901127, 1892615, 3275997, 1657069, 1657069, 1657069, 1657069, 3275997, 3275997, 3275997, 3275997, 4900241, 2882698, 2966640, 2462456, 2218303]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2230291, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2924099, 3006869, 2463824, 2242506]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 205481032, 127072654, 233841338, 233841338, 233841338, 233841338, 127072654, 127072654, 127072654, 127072654, 83762713, 135092773, 135354621, 156952311, 171878198],[2775038, 2775038, 2775038, 2775038, 2775038, 2724545, 2724545, 2230291, 2724545, 2724545, 1817098, 3070653, 1583556, 1583556, 1583556, 1583556, 3070653, 3070653, 3070653, 3070653, 4766089, 2882089, 2876339, 2455170, 2213119]⟩,
⟨51867,100511658668,17564069159,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 191337800, 115450762, 216860215, 216860215, 216860215, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 133179726, 129836804, 156076615, 170124610],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 1978091, 3396047, 1723393, 1723393, 1723393, 1723393, 3396047, 3396047, 3396047, 3396047, 5045818, 2924099, 2997508, 2469753, 2235817]⟩]
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg mn ≤ 114199346264455183 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 ![5000000000000,1490000000000,0,0] 114199346264455183 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_0_0_0 114199346264455183 ≤ 116574210562871493 := by decide +kernel
end p_19_17_0_0_0_v

namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23235358803,481297034,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1649435726596,11933726600,13421885209,0],
![0,91512206394,0,487640293],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,184003623197,0,1483172961],
![4974723732660,196647340963,78006297480,0],
![39519862103638,0,0,109860638],
![0,882156085380,14570732516,0],
![16133335159506,0,22264036398,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688886086,100595764377,18192530963,461216740]
  | some i => match i.val with
    | 1 => ![440467767739,125635434018,17861023201,406668675]
    | 3 => ![440467767739,125635434018,17861023201,406668675]
    | 4 => ![440467767739,125635434018,17861023201,406668675]
    | 5 => ![1397627385306,100595767377,17831016263,482343377]
    | 7 => ![1467947177786,100611739207,18445628963,457645154]
    | 9 => ![1417713126566,100595767377,17847627563,474689324]
    | 10 => ![1529516392346,100691581889,18625948773,452283060]
    | 12 => ![1390765504686,100595767377,20895642483,484958159]
    | 13 => ![1821029620046,100595764377,17831016263,469154868]
    | 15 => ![1461173359126,100595764377,17831016263,469154868]
    | 16 => ![1604757722786,103301261711,19384524263,435040676]
    | 17 => ![1577562136966,100595764377,17831016263,469154868]
    | 18 => ![1749596803846,103341020717,21423068803,404031906]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 188310127, 114150348, 214300521, 214300521, 170456466, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 133179727, 129410489, 149583725, 162860960],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 2014659, 3439383, 1744471, 1744471, 2230291, 1744471, 3439383, 3439383, 3439383, 3439383, 5112673, 2924099, 3006869, 2577877, 2356776]⟩,
⟨49888,100527658717,12918334439,0,61995776,0,61995776,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 191740693, 116361187, 218204570, 218204570, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 133190871, 130135269, 149796133, 163543863],[3340471, 3340471, 3340471, 3340471, 3340471, 3083038, 3083038, 2814958, 3083038, 3083038, 1973225, 3370557, 1712322, 1712322, 1712322, 1712322, 3370557, 3370557, 3370557, 3370557, 5036921, 2923854, 2990953, 2574340, 2345404]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841372, 123841372, 189290005, 114210102, 170456466, 214529786, 214529786, 170456466, 114210102, 114210102, 114210102, 114210102, 78594152, 133179727, 129430078, 149644396, 162879417],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 2002824, 3437306, 2230291, 1742583, 1742583, 2230291, 3437306, 3437306, 3437306, 3437306, 5091036, 2924099, 3006439, 2576867, 2356469]⟩,
⟨58946,100607576903,18624902417,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 170456466, 116914072, 219608864, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 133246538, 130316521, 149982109, 163714643],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2230291, 3355077, 1700758, 1700758, 1700758, 2230291, 3355077, 3355077, 3355077, 3355077, 4970596, 2922631, 2986973, 2571243, 2342560]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 156035667, 122345288, 122345288, 187975366, 116246879, 213919557, 213919557, 213919557, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 133179727, 133024846, 149562998, 164119153],[3539836, 3539836, 3539836, 3539836, 3539836, 3203012, 3203012, 2470435, 3203012, 3203012, 2018702, 3373757, 1747609, 1747609, 1747609, 1747609, 3373757, 3373757, 3373757, 3373757, 5120065, 2924099, 2927500, 2578222, 2335824]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 170456466, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84875169, 133179726, 129410489, 150862654, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2230291, 3439383, 2230291, 2230291, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4699928, 2924099, 3006869, 2556579, 2356776]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 149775672, 162860960],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 1977217, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5044218, 2924099, 3006869, 2574680, 2356776]⟩,
⟨48940,103218353745,12732422206,0,61995776,0,61995776,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 170456466, 119738509, 170456466, 224914226, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 135065053, 131242457, 150209383, 164587080],[3034034, 3034034, 3034034, 3034034, 3034034, 2901127, 2901127, 2664464, 2901127, 2901127, 2230291, 3275997, 2230291, 1657069, 1657069, 1657069, 3275997, 3275997, 3275997, 3275997, 4900241, 2882698, 2966640, 2567458, 2328031]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2924099, 3006869, 2568826, 2356776]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 159885493, 142267070, 142267070, 170456466, 127072654, 233841338, 170456466, 170456466, 170456466, 127072654, 127072654, 127072654, 127072654, 83762713, 135092773, 133646811, 150646884, 165016231],[2775038, 2775038, 2775038, 2775038, 2775038, 2724545, 2724545, 2406325, 2724545, 2724545, 2230291, 3070653, 1583556, 2230291, 2230291, 2230291, 3070653, 3070653, 3070653, 3070653, 4766089, 2882089, 2913842, 2560172, 2320885]⟩,
⟨51867,100511658668,17564069159,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171802, 191337800, 115450762, 216860215, 216860215, 216860215, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 133179726, 129836804, 149771188, 163262643],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 1978091, 3396047, 1723393, 1723393, 1723393, 1723393, 3396047, 3396047, 3396047, 3396047, 5045818, 2924099, 2997508, 2574755, 2350087]⟩]
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg mn ≤ 112261684713585788 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 ![5000000000000,1490000000000,0,0] 112261684713585788 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_16_0_0 112261684713585788 ≤ 114636549012002098 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746400,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1222873254812,31828599925,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1552996642344,11460987573,13467275477,437557937],
![0,92080888467,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1066237992901,380650964159,0,1499068105],
![4974723732660,0,78006297480,0],
![39519862103638,0,0,93965494],
![0,695335228848,36834768913,0],
![16133335159506,186820856533,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049733650665,94538693319,18697741226,537226399]
  | some i => match i.val with
    | 1 => ![440467767739,123556834866,18296929967,407869623]
    | 3 => ![440467767739,123556834866,18296929967,407869623]
    | 4 => ![440467767739,123556834866,18296929967,407869623]
    | 5 => ![1071753444445,91906580210,18266923030,524964625]
    | 7 => ![1151047914139,93999521762,19468383349,492846616]
    | 9 => ![1007757891145,92168039048,18328924030,560600654]
    | 10 => ![1172989114139,93211032052,20281341764,477865641]
    | 12 => ![1007758314139,92168039048,21343720593,560600654]
    | 13 => ![1215982712985,91906580210,18266923030,519237224]
    | 15 => ![1108680207905,91906580210,18266923030,519237224]
    | 16 => ![1083173359145,92401821196,18551303230,518825655]
    | 17 => ![1197915444545,91906580210,18266923030,519237224]
    | 18 => ![1232252714139,92563070708,21919182721,464556630]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841801, 64841801, 64841801, 64841801, 64841801, 105331334, 105331334, 133332273, 105331334, 105331334, 168320062, 104091735, 191551446, 191551446, 191551446, 191551446, 104091735, 104091735, 104091735, 104091735, 70336738, 133179726, 129410489, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 2265867, 3789113, 1975511, 1975511, 1975511, 1975511, 3789113, 3789113, 3789113, 3789113, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,123556054863,18295854255,135946601,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 168320062, 104091735, 191551446, 191551446, 191551446, 191551446, 104091735, 104091735, 104091735, 104091735, 70336738, 133179726, 129410489, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 2265867, 3789113, 1975511, 1975511, 1975511, 1975511, 3789113, 3789113, 3789113, 3789113, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,123556054863,18295854255,135946601,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 168320062, 104091735, 191551446, 170456466, 191551446, 191551446, 104091735, 104091735, 104091735, 104091735, 70336738, 133179726, 129410489, 148042798, 162860960],[6210345, 6210345, 6210345, 6210345, 6210345, 3746014, 3746014, 2920749, 3746014, 3746014, 2265867, 3789113, 1975511, 2230291, 1975511, 1975511, 3789113, 3789113, 3789113, 3789113, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 187707229, 114150348, 170456466, 213614411, 213614411, 213614411, 114150348, 114150348, 114150348, 114150348, 76525584, 133179726, 129410489, 149243179, 162860960],[3831854, 3831854, 3831854, 3831854, 3831854, 3172853, 3172853, 2920749, 3172853, 3172853, 2021941, 3439383, 2230291, 1750121, 1750121, 1750121, 3439383, 3439383, 3439383, 3439383, 5234124, 2924099, 3006869, 2583548, 2356776]⟩,
⟨49888,93916365236,14350658861,0,61995776,0,61995776,[110677611, 110677611, 110677611, 110677611, 110677611, 131542640, 131542640, 142104458, 131542640, 131542640, 191575620, 118473332, 170456466, 218016714, 218016714, 170456466, 118473332, 118473332, 118473332, 118473332, 77760466, 134638209, 130827693, 149482695, 164052691],[3560128, 3560128, 3560128, 3560128, 3560128, 2960048, 2960048, 2728116, 2960048, 2960048, 1975219, 3311420, 2230291, 1713869, 1713869, 2230291, 3311420, 3311420, 3311420, 3311420, 5148704, 2892071, 2975748, 2579559, 2336930]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841373, 133784840, 123841372, 123841373, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75528958, 133189909, 129483604, 149049874, 162929850],[4091971, 4091971, 4091971, 4091971, 4091971, 3161124, 3161124, 2910811, 3161124, 3161124, 2230291, 3439383, 1779379, 1779379, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5303063, 2923875, 3005264, 2586767, 2355629]⟩,
⟨58946,93127557326,20280295408,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 133014760, 133014760, 147841771, 133014760, 133014760, 170456466, 119135295, 219234871, 219234871, 219234871, 219234871, 119135295, 119135295, 119135295, 119135295, 78102169, 134088771, 131754594, 149548971, 164107544],[3486773, 3486773, 3486773, 3486773, 3486773, 2927721, 2927721, 2606885, 2927721, 2927721, 2230291, 3292886, 1703838, 1703838, 1703838, 1703838, 3292886, 3292886, 3292886, 3292886, 5125068, 2904136, 2955394, 2578456, 2336017]⟩,
⟨51784,91822474499,15397865604,0,61995776,0,61995776,[96899764, 96899764, 96899764, 96899764, 96899764, 123422442, 123422442, 155793190, 123422442, 123422442, 170456466, 114150348, 210061484, 210061484, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 75528958, 133179727, 133039199, 149049874, 163694467],[4091971, 4091971, 4091971, 4091971, 4091971, 3172853, 3172853, 2474473, 3172853, 3172853, 2230291, 3439383, 1779379, 1779379, 1779379, 2230291, 3439383, 3439383, 3439383, 3439383, 5303063, 2924099, 2927184, 2586767, 2342896]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 194743489, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78771726, 133179726, 129410489, 149678838, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 1936958, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5078753, 2924099, 3006869, 2576293, 2356776]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 170456466, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77100663, 133179726, 129410489, 149354720, 162860960],[3701770, 3701770, 3701770, 3701770, 3701770, 3172853, 3172853, 2920749, 3172853, 3172853, 2230291, 3439383, 1743508, 2230291, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5194344, 2924099, 3006869, 2581690, 2356776]⟩,
⟨48940,92317953269,14999825593,0,61995776,0,61995776,[104151242, 104151242, 104151242, 104151242, 104151242, 125343930, 125343930, 135408041, 125343930, 125343930, 188264359, 115173299, 214248436, 214248436, 214248436, 214248436, 115173299, 115173299, 115173299, 115173299, 76703433, 133524848, 129745843, 149277674, 163176938],[3787044, 3787044, 3787044, 3787044, 3787044, 3119055, 3119055, 2875166, 3119055, 3119055, 2015212, 3403816, 1744900, 1744900, 1744900, 1744900, 3403816, 3403816, 3403816, 3403816, 5221822, 2916520, 2999505, 2582973, 2351514]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78490356, 133179726, 129410489, 149624264, 162860960],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5098216, 2924099, 3006869, 2577202, 2356776]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 132319170, 132319170, 159993644, 132319170, 132319170, 195537230, 120923253, 222525102, 222525102, 222525102, 222525102, 120923253, 120923253, 120923253, 120923253, 79025107, 133637226, 133717810, 149727983, 164255703],[3311072, 3311072, 3311072, 3311072, 3311072, 2942996, 2942996, 2404524, 2942996, 2942996, 1927372, 3242827, 1676743, 1676743, 1676743, 1676743, 3242827, 3242827, 3242827, 3242827, 5061226, 2914052, 2912283, 2575475, 2333550]⟩,
⟨51867,94537913316,18696687661,0,61995776,0,61995776,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 186632995, 115416736, 212391913, 212391913, 170456466, 170456466, 115416736, 115416736, 115416736, 115416736, 76182663, 133673544, 129890330, 149176666, 163313077],[3921356, 3921356, 3921356, 3921356, 3921356, 3095876, 3095876, 2855527, 3095876, 3095876, 2034915, 3397000, 1760188, 1760188, 2230291, 2230291, 3397000, 3397000, 3397000, 3397000, 5257845, 2913255, 2996332, 2584655, 2349247]⟩]
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg mn ≤ 109705759252583870 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 ![5000000000000,1490000000000,0,0] 109705759252583870 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_16_0_0 109705759252583870 ≤ 112080623551000180 := by decide +kernel
end p_19_19_16_0_0_v

namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1474107737640,32294538883,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1593212348568,13409181076,14062853229,404736104],
![0,90273124560,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![978547106149,380650964159,78006297480,532440476],
![4974723732660,0,0,920281876],
![39519862103638,0,0,140311248],
![0,882156085380,13757290819,0],
![16133335159506,0,23077478095,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749432617525,96665111965,18294573538,588405078]
  | some i => match i.val with
    | 1 => ![440467767738,126195846882,17701352215,407247638]
    | 3 => ![440467767738,126195846882,17701352215,407247638]
    | 4 => ![440467767738,126195846882,17701352215,407247638]
    | 5 => ![757044017985,91300211656,17671345277,581903058]
    | 7 => ![907626658985,94094716698,19275632829,516822960]
    | 9 => ![716307747105,91719107214,17837919685,616702017]
    | 10 => ![828644211839,100288430929,18696751157,530126384]
    | 12 => ![716307811839,91300211656,18379164953,616702017]
    | 13 => ![1077319738485,91300214656,17671345277,552059056]
    | 15 => ![871182912065,91300211656,17671345277,552059056]
    | 16 => ![716307747105,91300211656,17671345277,616702017]
    | 17 => ![835221519565,91300214656,17696116938,552059056]
    | 18 => ![716307811839,91300211656,20131550169,616702017]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126195066879,17700276503,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 107967087, 107967087, 128984990, 107967087, 107967087, 172598084, 106737330, 196419916, 196419916, 196419916, 196419916, 106737330, 106737330, 106737330, 106737330, 70336739, 133179726, 129410489, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3654370, 3654370, 3017111, 3654370, 3654370, 2204425, 3697128, 1916711, 1916711, 1916711, 1916711, 3697128, 3697128, 3697128, 3697128, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,126195066879,17700276503,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 172598084, 106737330, 196419916, 196419916, 196419916, 196419916, 106737330, 106737330, 106737330, 106737330, 70336738, 133179726, 129410489, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3654370, 3654370, 3017111, 3654370, 3654370, 2204425, 3697128, 1916711, 1916711, 1916711, 1916711, 3697128, 3697128, 3697128, 3697128, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨66736,126195066879,17700276503,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 172598084, 106737330, 196419916, 196419916, 196419916, 196419916, 106737330, 106737330, 106737330, 106737330, 70336739, 133179726, 129410489, 148042798, 162860960],[6952583, 6952583, 6952583, 6952583, 6952583, 3654370, 3654370, 3017111, 3654370, 3654370, 2204425, 3697128, 1916711, 1916711, 1916711, 1916711, 3697128, 3697128, 3697128, 3697128, 5708377, 2924099, 3006869, 2603537, 2356776]⟩,
⟨53888,91216105945,17135632882,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 119398268, 119398268, 128984990, 119398268, 119398268, 186572524, 114150348, 212323095, 170456466, 170456466, 212323095, 114150348, 114150348, 114150348, 114150348, 74797713, 133179726, 129410489, 148908043, 162860960],[4247463, 4247463, 4247463, 4247463, 4247463, 3285524, 3285524, 3017111, 3285524, 3285524, 2035645, 3439383, 1760755, 2230291, 2230291, 1760755, 3439383, 3439383, 3439383, 3439383, 5353645, 2924099, 3006869, 2589129, 2356776]⟩,
⟨49888,94011847643,14329972775,0,61995776,0,61995776,[112052616, 112052616, 112052616, 112052616, 112052616, 130240274, 130240274, 140697523, 130240274, 130240274, 193918737, 119922352, 170456466, 220683227, 220683227, 220683227, 119922352, 119922352, 119922352, 119922352, 77142799, 135127077, 131302726, 149362893, 163953536],[3512320, 3512320, 3512320, 3512320, 3512320, 2988648, 2988648, 2759011, 2988648, 2988648, 1946920, 3270850, 2230291, 1691911, 1691911, 1691911, 3270850, 3270850, 3270850, 3270850, 5191430, 2881336, 2965317, 2581554, 2338582]⟩,
⟨53272,91718327211,17836886983,0,61995776,0,61995776,[88433006, 88433006, 88433006, 88433006, 88433006, 120359971, 120359971, 130023911, 120359971, 120359971, 184585201, 114150348, 170456466, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 74163312, 133352460, 129578334, 148784995, 163019106],[4501470, 4501470, 4501470, 4501470, 4501470, 3258598, 3258598, 2993399, 3258598, 3258598, 2059648, 3439383, 2230291, 1779379, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5403769, 2920305, 3003183, 2591178, 2354142]⟩,
⟨58946,100287650926,18695704801,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 126146838, 126146838, 136275416, 126146838, 126146838, 170456466, 117539479, 170456466, 216298222, 216298222, 216298222, 117539479, 117539479, 117539479, 117539479, 75912769, 134391848, 130588306, 149124318, 163756080],[3863622, 3863622, 3863622, 3863622, 3863622, 3096575, 3096575, 2856119, 3096575, 3096575, 2230291, 3337567, 2230291, 1728021, 1728021, 1728021, 3337567, 3337567, 3337567, 3337567, 5276514, 2897481, 2981005, 2585527, 2341870]⟩,
⟨51784,91216105945,15533159345,0,61995776,0,61995776,[88433007, 88433007, 88433007, 88433007, 88433007, 119398268, 119398268, 134154102, 119398268, 119398268, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 74163312, 133179726, 130245593, 148784995, 163475239],[4501470, 4501470, 4501470, 4501470, 4501470, 3285524, 3285524, 2902702, 3285524, 3285524, 2059648, 3439383, 1779379, 1779379, 2230291, 1779379, 3439383, 3439383, 3439383, 3439383, 5403769, 2924099, 2988531, 2591178, 2346547]⟩,
⟨46746,91216105945,12866165380,0,61995776,0,61995776,[128984990, 128984990, 128984990, 128984990, 128984990, 119398267, 119398268, 128984990, 119398268, 119398268, 202197252, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79785498, 133179727, 129410489, 149875468, 162860960],[3017111, 3017111, 3017111, 3017111, 3017111, 3285524, 3285524, 3017111, 3285524, 3285524, 1846934, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5008628, 2924099, 3006869, 2573019, 2356776]⟩,
⟨49416,91216105945,14745389688,0,61995776,0,61995776,[107553393, 107553393, 107553393, 107553393, 107553393, 119398268, 119398268, 128984990, 119398268, 119398268, 192140822, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76575246, 133179726, 129410489, 149252811, 162860960],[3668754, 3668754, 3668754, 3668754, 3668754, 3285524, 3285524, 3017111, 3285524, 3285524, 1968393, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5230689, 2924099, 3006869, 2583387, 2356776]⟩,
⟨48940,91216105945,15229021976,0,61995776,0,61995776,[88433007, 88433007, 88433007, 88433007, 88433007, 119398267, 119398267, 128984990, 119398267, 119398267, 184585201, 114150348, 170456466, 210061484, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 74163312, 133179726, 129410489, 148784995, 162860960],[4501470, 4501470, 4501470, 4501470, 4501470, 3285524, 3285524, 3017111, 3285524, 3285524, 2059648, 3439383, 2230291, 1779379, 1779379, 2230291, 3439383, 3439383, 3439383, 3439383, 5403769, 2924099, 3006869, 2591178, 2356776]⟩,
⟨54848,91216105945,17695090734,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 128984990, 119398268, 119398268, 170456466, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76015205, 133179727, 129410489, 149144186, 162860960],[3829294, 3829294, 3829294, 3829294, 3829294, 3285524, 3285524, 3017111, 3285524, 3285524, 2230291, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5269428, 2924099, 3006869, 2585196, 2356776]⟩,
⟨50132,91216105945,14943617917,0,61995776,0,61995776,[88433007, 88433007, 88433007, 88433007, 88433007, 119398268, 119398268, 146945236, 119398268, 119398268, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 74163312, 133179726, 132312085, 148784995, 163475239],[4501470, 4501470, 4501470, 4501470, 4501470, 3285524, 3285524, 2621815, 3285524, 3285524, 2059648, 3439383, 1779379, 2230291, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5403769, 2924099, 2943152, 2591178, 2346547]⟩,
⟨51867,96664331962,18293519973,0,61995776,0,61995776,[92522487, 92522487, 92522487, 92522487, 92522487, 123447695, 123447695, 133359554, 123447695, 123447695, 186201202, 115149709, 211900524, 211900524, 170456466, 211900524, 115149709, 115149709, 115149709, 115149709, 74679178, 133907051, 130117229, 148885052, 163526865],[4294923, 4294923, 4294923, 4294923, 4294923, 3172146, 3172146, 2920150, 3172146, 3172146, 2040130, 3404636, 1764235, 1764235, 2230291, 1764235, 3404636, 3404636, 3404636, 3404636, 5362704, 2908127, 2991350, 2589512, 2345687]⟩]
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg mn ≤ 107618760702754706 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 ![5000000000000,1490000000000,0,0] 107618760702754706 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_18_0_0 107618760702754706 ≤ 109993625001171016 := by decide +kernel
end p_19_19_18_0_0_v

namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1102404575937,31828599925,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1573082183784,12167293165,8812312969,0],
![0,91374582875,4654962508,461436170],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130337,182724564654,0,1593033599],
![4974723732660,197926399505,78006297480,0],
![0,0,0,0],
![41607336782235,882156085380,19189370027,0],
![16790647291951,0,23821169211,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136225708167,91906580210,18266923005,495358991]
  | some i => match i.val with
    | 1 => ![440467756695,123556834866,18296929967,407869623]
    | 3 => ![440467756695,123556834866,18296929967,407869623]
    | 4 => ![440467756695,123556834866,18296929967,407869623]
    | 5 => ![1108141226247,91957012345,18266923005,507389991]
    | 7 => ![1243857617947,93888923100,19405195305,470363343]
    | 9 => ![1128226636447,91921165626,18328924005,498190441]
    | 10 => ![1174401561007,98481591130,19096620423,477723983]
    | 12 => ![1108141226247,91957012345,19240531305,507389991]
    | 13 => ![1376060800927,91906580210,18266923005,495358991]
    | 15 => ![1108680191927,91928034997,18266923005,507143117]
    | 16 => ![1111891473927,91906580210,18266923005,505672285]
    | 17 => ![1197915428567,91906580210,18266923005,495358991]
    | 18 => ![1232252703096,92563070708,21919198855,463643460]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 98643089, 98643089, 133332273, 98643089, 98643089, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4018277, 4018277, 2920749, 4018277, 4018277, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 98643089, 98643089, 133332273, 98643089, 98643089, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4018277, 4018277, 2920749, 4018277, 4018277, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,123556054863,18295854255,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 98643089, 98643089, 133332273, 98643089, 98643089, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[6210345, 6210345, 6210345, 6210345, 6210345, 4018277, 4018277, 2920749, 4018277, 4018277, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,91822474499,17001119508,0,61995776,0,61995776,[106551988, 106551988, 106551988, 106551988, 106551988, 122726252, 122726252, 133332273, 122726252, 122726252, 184585201, 114150348, 170456466, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133179726, 129410489, 155658519, 169722927],[3703572, 3703572, 3703572, 3703572, 3703572, 3192346, 3192346, 2920749, 3192346, 3192346, 2059648, 3439383, 2230291, 2230291, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5194925, 2924099, 3006869, 2476716, 2242506]⟩,
⟨49888,93805698864,14374634524,0,61995776,0,61995776,[119601648, 119601648, 119601648, 119601648, 119601648, 130261033, 130261033, 141640830, 130261033, 130261033, 191206162, 118244854, 170456466, 217596264, 217596264, 217596264, 118244854, 118244854, 118244854, 118244854, 79205835, 134561125, 130752791, 156068464, 170987674],[3279829, 3279829, 3279829, 3279829, 3279829, 2988192, 2988192, 2738297, 2988192, 2988192, 1979681, 3317817, 2230291, 1717332, 1717332, 1717332, 3317817, 3317817, 3317817, 3317817, 5048724, 2893764, 2977393, 2469889, 2223875]⟩,
⟨53272,91837093726,17811849469,0,61995776,0,61995776,[108483291, 108483291, 108483291, 108483291, 108483291, 123841372, 123841372, 133784840, 123841372, 123841372, 185565079, 114373377, 211176604, 170456466, 211176604, 211176604, 114373377, 114373377, 114373377, 114373377, 77405067, 133189909, 129483604, 155719189, 169791817],[3636422, 3636422, 3636422, 3636422, 3636422, 3161124, 3161124, 2910811, 3161124, 3161124, 2047813, 3431629, 1770196, 2230291, 1770196, 1770196, 3431629, 3431629, 3431629, 3431629, 5173288, 2923875, 3005264, 2475705, 2241359]⟩,
⟨58946,98480811127,19095574067,0,61995776,0,61995776,[112923188, 112923188, 112923188, 112923188, 112923188, 126404937, 126404937, 139194170, 126404937, 126404937, 187817734, 116149397, 170456466, 213740169, 170456466, 213740169, 116149397, 116149397, 116149397, 116149397, 78124168, 134154338, 130357517, 155858665, 170615238],[3482051, 3482051, 3482051, 3482051, 3482051, 3089348, 3089348, 2792024, 3089348, 3089348, 2020606, 3376487, 2230291, 1749086, 2230291, 1749086, 3376487, 3376487, 3376487, 3376487, 5123546, 2902697, 2986073, 2473383, 2228373]⟩,
⟨51784,91822474499,15397865604,0,61995776,0,61995776,[106551988, 106551988, 106551988, 106551988, 106551988, 122726252, 122726252, 140438904, 122726252, 122726252, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133179726, 130558612, 155658519, 170804714],[3703572, 3703572, 3703572, 3703572, 3703572, 3192346, 3192346, 2764691, 3192346, 3192346, 2059648, 3439383, 1779379, 2230291, 1779379, 1779379, 3439383, 3439383, 3439383, 3439383, 5194925, 2924099, 2981657, 2476716, 2226085]⟩,
⟨46746,91822474499,12735438239,0,61995776,0,61995776,[115184121, 115184121, 115184121, 115184121, 115184121, 123422441, 123422441, 133332273, 123422441, 123422441, 197655725, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81264689, 133179726, 129410489, 156467797, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 1901785, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4914656, 2924099, 3006869, 2463239, 2242506]⟩,
⟨49416,91822474499,14614778447,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 122756187, 122756187, 133332273, 122756187, 122756187, 184611505, 114150348, 170456466, 210091418, 210091418, 210091418, 114150348, 114150348, 114150348, 114150348, 77100663, 133179726, 129410489, 155660147, 169722927],[3701770, 3701770, 3701770, 3701770, 3701770, 3191507, 3191507, 2920749, 3191507, 3191507, 2059330, 3439383, 2230291, 1779133, 1779133, 1779133, 3439383, 3439383, 3439383, 3439383, 5194344, 2924099, 3006869, 2476688, 2242506]⟩,
⟨48940,91822474499,15102890636,0,61995776,0,61995776,[106912591, 106912591, 106912591, 106912591, 106912591, 122934462, 122934462, 133332273, 122934462, 122934462, 184768159, 114150349, 210269693, 210269693, 210269693, 210269693, 114150349, 114150349, 114150349, 114150349, 77150671, 133179726, 129410489, 155669847, 169722927],[3691034, 3691034, 3691034, 3691034, 3691034, 3186516, 3186516, 2920749, 3186516, 3186516, 2057438, 3439383, 1777665, 1777665, 1777665, 1777665, 3439383, 3439383, 3439383, 3439383, 5190885, 2924099, 3006869, 2476527, 2242506]⟩,
⟨54848,91822474499,17560005021,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 188964856, 114150348, 202924354, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78490356, 133179726, 129410489, 155929691, 169722927],[3403513, 3403513, 3403513, 3403513, 3403513, 3172853, 3172853, 2920749, 3172853, 3172853, 2006751, 3439383, 1838152, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5098216, 2924099, 3006869, 2472200, 2242506]⟩,
⟨50132,92479290094,14668106830,0,61995776,0,61995776,[118485792, 118485792, 118485792, 118485792, 118485792, 129616746, 129616746, 159993644, 129616746, 129616746, 190640014, 117894739, 170456466, 216951977, 216951977, 170456466, 117894739, 117894739, 117894739, 117894739, 79025107, 133637226, 133717810, 156033410, 171117670],[3311072, 3311072, 3311072, 3311072, 3311072, 3002340, 3002340, 2404524, 3002340, 3002340, 1986519, 3327620, 2230291, 1722637, 1722637, 2230291, 3327620, 3327620, 3327620, 3327620, 5061226, 2914052, 2912283, 2470473, 2222305]⟩,
⟨45067,91822474499,14275540691,0,61995776,0,61995776,[109252438, 109252438, 109252438, 109252438, 109252438, 123422442, 123422442, 133332273, 123422442, 123422442, 185955319, 114150349, 211620704, 211620704, 211620704, 170456466, 114150349, 114150349, 114150349, 114150349, 77529640, 133179726, 129410489, 155743351, 169722927],[3609680, 3609680, 3609680, 3609680, 3609680, 3172853, 3172853, 2920749, 3172853, 3172853, 2043100, 3439383, 1766539, 1766539, 1766539, 2230291, 3439383, 3439383, 3439383, 3439383, 5164671, 2924099, 3006869, 2475303, 2242506]⟩]
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg mn ≤ 110879944472341976 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 ![5000000000000,1490000000000,0,0] 110879944472341976 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_1_0_0 110879944472341976 ≤ 113226207761741816 := by decide +kernel
end p_19_19_1_0_0_v

namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![812918251024,23235358803,481297034,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1649435726597,11933726600,13421885209,0],
![0,91512206394,0,487640293],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,416190310126,0,454599051],
![6701189126324,0,81290402216,949856265],
![0,0,0,116490012],
![41617060137217,846616739413,20197644689,0],
![17337171977006,0,24664895040,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1459688673382,100605293073,18192530412,461186851]
  | some i => match i.val with
    | 1 => ![440467522995,125488342865,17861023201,406668675]
    | 3 => ![440467522995,125488342865,17861023201,406668675]
    | 4 => ![440467522995,125488342865,17861023201,406668675]
    | 5 => ![1397627503662,100605293073,17831015712,482343377]
    | 7 => ![1467947296142,100621252729,18445629312,458025964]
    | 9 => ![1417712913862,100605293073,17847627012,474689324]
    | 10 => ![1529516179642,100701092355,18625948773,452254019]
    | 12 => ![1390765651496,100605293073,18963390312,484958159]
    | 13 => ![1577561924262,100605214291,17831015712,469125827]
    | 15 => ![1461173477482,100605214291,17831015712,469125827]
    | 16 => ![1604757510082,102875417491,19384524612,435011635]
    | 17 => ![1577561924262,100605214291,17831015712,469125827]
    | 18 => ![1749596851496,103350068935,22871321499,403999871]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 137165290, 133283254, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,125487562862,17859947489,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4199891, 4199891, 3054262, 4199891, 4199891, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 170456466, 114150348, 214300521, 214300521, 214300521, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 137165290, 133283254, 161133485, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3192346, 3192346, 2913473, 3192346, 3192346, 2230291, 3439383, 1744471, 1744471, 1744471, 1744471, 3439383, 3439383, 3439383, 3439383, 5112673, 2836578, 2921825, 2385543, 2170225]⟩,
⟨49888,100527658717,12918334439,0,61995776,0,61995776,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 191740693, 116361187, 218204570, 170456466, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 137178570, 134008034, 161345893, 176112614],[3340471, 3340471, 3340471, 3340471, 3340471, 3083038, 3083038, 2814958, 3083038, 3083038, 1973225, 3370557, 1712322, 2230291, 1712322, 1712322, 3370557, 3370557, 3370557, 3370557, 5036921, 2836286, 2905909, 2382006, 2161977]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841373, 123841372, 170456466, 114210102, 214529786, 214529786, 214529786, 214529786, 114210102, 114210102, 114210102, 114210102, 78594152, 137165290, 133302843, 161194155, 175448167],[3464881, 3464881, 3464881, 3464881, 3464881, 3161124, 3161124, 2910811, 3161124, 3161124, 2230291, 3437306, 1742583, 1742583, 1742583, 1742583, 3437306, 3437306, 3437306, 3437306, 5091036, 2836578, 2921395, 2384533, 2170002]⟩,
⟨58946,100607576903,18624902417,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920450, 194744355, 116914072, 170456466, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 137244902, 134189286, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 1936948, 3355077, 2230291, 1700758, 1700758, 2230291, 3355077, 3355077, 3355077, 3355077, 4970596, 2834829, 2901929, 2378909, 2159915]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 141929096, 122345288, 122345288, 187975366, 116246879, 213919557, 213919557, 170456466, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 137165290, 134618601, 161112758, 176687904],[3539836, 3539836, 3539836, 3539836, 3539836, 3203012, 3203012, 2731967, 3203012, 3203012, 2018702, 3373757, 1747609, 1747609, 2230291, 1747609, 3373757, 3373757, 3373757, 3373757, 5120065, 2836578, 2892502, 2385888, 2155029]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 137165291, 133283254, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2836577, 2921825, 2376492, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 137165291, 133283254, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 1977217, 3439383, 1743508, 2230291, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5044218, 2836577, 2921825, 2382346, 2170225]⟩,
⟨48940,102783157975,12822947721,0,61995776,0,61995776,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 198415019, 119738509, 224914226, 224914226, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 139050617, 135115222, 161759142, 177155831],[3034034, 3034034, 3034034, 3034034, 3034034, 2901127, 2901127, 2664464, 2901127, 2901127, 1892615, 3275997, 1657069, 1657069, 1657069, 1657069, 3275997, 3275997, 3275997, 3275997, 4900241, 2795177, 2881596, 2375124, 2149378]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 137165291, 133283254, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2230291, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4925429, 2836577, 2921825, 2376492, 2170225]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 205481032, 127072654, 233841338, 233841338, 233841338, 233841338, 127072654, 127072654, 127072654, 127072654, 83762713, 139444857, 139227386, 162196643, 177584982],[2775038, 2775038, 2775038, 2775038, 2775038, 2724545, 2724545, 2230291, 2724545, 2724545, 1817098, 3070653, 1583556, 1583556, 1583556, 1583556, 3070653, 3070653, 3070653, 3070653, 4766089, 2786519, 2791295, 2367839, 2144194]⟩,
⟨51867,100511658668,17564069159,0,61995776,0,61995776,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171802, 191337800, 115450762, 216860215, 216860215, 216860215, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 137165290, 133709569, 161320947, 175831393],[3358969, 3358969, 3358969, 3358969, 3358969, 3095876, 3095876, 2855527, 3095876, 3095876, 1978091, 3396047, 1723393, 1723393, 1723393, 1723393, 3396047, 3396047, 3396047, 3396047, 5045818, 2836578, 2912463, 2382421, 2165374]⟩]
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg mn ≤ 116275712373619241 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 ![5000000000000,1490000000000,0,0] 116275712373619241 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_0_0_0 116275712373619241 ≤ 118650576672035551 := by decide +kernel
end p_19_1_0_0_0_v

namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447020528501,0,0,368157098],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792599345400,23150118199,500161516,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1669754632221,12018967203,13421885209,487640293],
![0,91512206394,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,183920034453,81290402216,1520945327],
![6701189126324,232270275673,0,0],
![0,0,0,0],
![41617060137217,630035450560,44862539728,0],
![17337171977006,216581288853,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1321273811622,100830970558,17812151231,511439437]
  | some i => match i.val with
    | 1 => ![440467522995,125719022763,17842158719,406668675]
    | 3 => ![440467522995,125719022763,17842158719,406668675]
    | 4 => ![440467522995,125719022763,17842158719,406668675]
    | 5 => ![1417946311162,100605293074,17812151231,474600411]
    | 7 => ![1482644704842,100695568120,18429076031,457583535]
    | 9 => ![1438032052422,100609157770,17828762531,468761188]
    | 10 => ![1529516179642,100786331910,18607084291,452254020]
    | 12 => ![1392335651496,100605293074,20862178969,484360017]
    | 13 => ![1821052250482,100605293074,17812151231,469125828]
    | 15 => ![1461173477482,100605293074,17812151231,469125828]
    | 16 => ![1614460878682,102747910860,19278434831,436927268]
    | 17 => ![1577561924262,100605293074,17812151231,469125828]
    | 18 => ![1749596851496,103350068936,21404234137,406899603]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336738, 137165291, 133283254, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,125571151605,17841083007,135946600,2863339,100334165,3946792,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5655658, 5655658, 5655658, 5655658, 5655658, 4256867, 4256867, 3096972, 4256867, 4256867, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 170456466, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78597786, 137165290, 133283254, 161194860, 175429710],[3464232, 3464232, 3464232, 3464232, 3464232, 3192346, 3192346, 2913473, 3192346, 3192346, 2230291, 3439383, 1743508, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 5090785, 2836578, 2921825, 2384521, 2170225]⟩,
⟨49888,100602008413,12902226716,0,61995776,0,61995776,[118611540, 118611540, 118611540, 118611540, 118611540, 126318210, 126318210, 138166689, 126318210, 126318210, 192457714, 116369503, 218585957, 170456466, 218585957, 218585957, 116369503, 116369503, 116369503, 116369503, 79605360, 137240280, 134010760, 161390288, 176115182],[3307551, 3307551, 3307551, 3307551, 3307551, 3091776, 3091776, 2814587, 3091776, 3091776, 1964565, 3370324, 1709182, 2230291, 1709182, 1709182, 3370324, 3370324, 3370324, 3370324, 5021088, 2834931, 2905849, 2381266, 2161946]⟩,
⟨53272,100515575451,15982313507,0,61995776,0,61995776,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 190281268, 114210102, 214529786, 214529786, 170456466, 170456466, 114210102, 114210102, 114210102, 114210102, 78910587, 137168541, 133302843, 161255531, 175448167],[3408363, 3408363, 3408363, 3408363, 3408363, 3161124, 3161124, 2910811, 3161124, 3161124, 1990852, 3437306, 1742583, 1742583, 2230291, 2230291, 3437306, 3437306, 3437306, 3437306, 5069148, 2836506, 2921395, 2383511, 2170002]⟩,
⟨58946,100692817506,18606037935,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 170456466, 116914072, 170456466, 219608864, 219608864, 219608864, 116914072, 116914072, 116914072, 116914072, 80335310, 137315651, 134189286, 161531868, 176283394],[3202565, 3202565, 3202565, 3202565, 3202565, 3018918, 3018918, 2790321, 3018918, 3018918, 2230291, 3355077, 2230291, 1700758, 1700758, 1700758, 3355077, 3355077, 3355077, 3355077, 4970596, 2833276, 2901929, 2378909, 2159915]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[111386791, 111386791, 111386791, 111386791, 111386791, 121304366, 121304366, 155928888, 121304366, 121304366, 188051950, 116294240, 170456466, 170456466, 214006711, 214006711, 116294240, 116294240, 116294240, 116294240, 78198935, 137165290, 136880360, 161117500, 176691829],[3535470, 3535470, 3535470, 3535470, 3535470, 3232156, 3232156, 2472213, 3232156, 3232156, 2017777, 3372431, 2230291, 2230291, 1746891, 1746891, 3372431, 3372431, 3372431, 3372431, 5118374, 2836578, 2842834, 2385809, 2154982]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84875520, 137165290, 133283254, 162412482, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4699907, 2836578, 2921825, 2364244, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 137165290, 133283254, 161325432, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3164266, 3164266, 2913473, 3164266, 3164266, 1977217, 3439383, 2230291, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 5044218, 2836578, 2921825, 2382346, 2170225]⟩,
⟨48940,102655620169,12849476990,0,61995776,0,61995776,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 198888403, 119424751, 224324870, 224324870, 224324870, 224324870, 119424751, 119424751, 119424751, 119424751, 81658189, 138944761, 135012362, 161788452, 177058914],[3012439, 3012439, 3012439, 3012439, 3012439, 2914069, 2914069, 2678445, 2914069, 2914069, 1886897, 3284782, 1661923, 1661923, 1661923, 1661923, 3284782, 3284782, 3284782, 3284782, 4891253, 2797501, 2883855, 2374636, 2150548]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729133, 123729133, 197088276, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 81083546, 137165290, 133283254, 161676995, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3164266, 3164266, 2913473, 3164266, 3164266, 1908639, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4925429, 2836578, 2921825, 2376492, 2170225]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 159885493, 141138994, 141138994, 205481032, 127072654, 233841338, 233841338, 233841338, 170456466, 127072654, 127072654, 127072654, 127072654, 83762713, 139444857, 137519576, 162196643, 177584982],[2775038, 2775038, 2775038, 2775038, 2775038, 2749317, 2749317, 2406325, 2749317, 2749317, 1817098, 3070653, 1583556, 1583556, 1583556, 2230291, 3070653, 3070653, 3070653, 3070653, 4766089, 2786519, 2828798, 2367839, 2144194]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[105701877, 105701877, 105701877, 105701877, 105701877, 117359139, 117359139, 133663588, 117359139, 117359139, 184585201, 114150348, 210061484, 210061484, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 77092266, 137165290, 133283254, 160902851, 175429710],[3733130, 3733130, 3733130, 3733130, 3733130, 3342616, 3342616, 2913473, 3342616, 3342616, 2059648, 3439383, 1779379, 1779379, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 5194925, 2836578, 2921825, 2389384, 2170225]⟩]
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg mn ≤ 115845334212442263 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 ![5000000000000,1490000000000,0,0] 115845334212442263 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_1_0_0 115845334212442263 ≤ 118191597501842103 := by decide +kernel
end p_19_1_1_0_0_v

namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741326529809,0,0,291791400],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531098829452,13550299985,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1636949146861,103350014758,12606020049,0],
![0,0,0,509143197],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166621130336,199532341168,0,432281132],
![9768778871604,271865327641,86770572424,830566547],
![0,0,0,137804288],
![40821032811375,556963588662,21770371515,0],
![18052455836401,234445792069,24332402133,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1890849062152,111476029485,19927630687,430605580]
  | some i => match i.val with
    | 1 => ![440467644162,119887694093,19158185395,406637967]
    | 3 => ![440467644162,119887694093,19158185395,406637967]
    | 4 => ![440467644162,119887693101,19158185395,406637967]
    | 5 => ![1843888863272,110400509008,19128178179,447574908]
    | 7 => ![1866722733592,110400509008,19128178179,447574908]
    | 9 => ![1699532573971,110596016726,21258969257,477624327]
    | 10 => ![2017716220052,110400509008,19128178179,447574908]
    | 12 => ![1929728973971,111482142718,21762685497,421581351]
    | 13 => ![2433960937592,110400509008,19128178179,447574908]
    | 15 => ![1948521369452,110400509008,19128178179,447574908]
    | 16 => ![2219272173971,114338215468,22599191705,374363204]
    | 17 => ![2102101427692,110400512008,19128178179,447574908]
    | 18 => ![2479828973971,116171413408,26376449977,355673236]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 143815982, 139745719, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 143815982, 139745719, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨66736,119739821943,19157109683,135946600,2863339,100334165,3946792,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5098020, 5098020, 5098020, 5098020, 5098020, 4168165, 4168165, 3452674, 4168165, 4168165, 2347419, 3915973, 2042822, 2042822, 2042822, 2042822, 3915973, 3915973, 3915973, 3915973, 5708377, 2690532, 2779913, 2296942, 2080039]⟩,
⟨53888,110292635720,12903803322,0,61995776,0,61995776,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 195723311, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 80647816, 143815982, 139745719, 168453964, 182896826],[3199557, 3199557, 3199557, 3199557, 3199557, 3018918, 3018918, 2782699, 3018918, 3018918, 1925124, 3439383, 1743508, 2230291, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 4951344, 2690532, 2779913, 2263638, 2080039]⟩,
⟨49888,110292635720,10802770355,0,61995776,0,61995776,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920450, 170456466, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 143815982, 139745719, 168522936, 182896826],[3157095, 3157095, 3157095, 3157095, 3157095, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 1743508, 1743508, 2230291, 1743508, 3439383, 3439383, 3439383, 3439383, 4930195, 2690532, 2779913, 2262489, 2080039]⟩,
⟨53272,110292635720,13921183009,0,61995776,0,61995776,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 188680844, 116683158, 214722404, 170456466, 214722404, 170456466, 116683158, 116683158, 116683158, 116683158, 78399693, 143815982, 142258799, 168017921, 184191172],[3483528, 3483528, 3483528, 3483528, 3483528, 3161124, 3161124, 2601659, 3161124, 3161124, 2010181, 3361542, 1740997, 2230291, 1740997, 2230291, 3361542, 3361542, 3361542, 3361542, 5104487, 2690532, 2724727, 2270899, 2064407]⟩,
⟨58946,110292635720,16481515181,0,61995776,0,61995776,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 204203522, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 143815982, 139745719, 168979027, 182896826],[2905777, 2905777, 2905777, 2905777, 2905777, 3018918, 3018918, 2782699, 3018918, 3018918, 1827618, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4790343, 2690532, 2779913, 2254894, 2080039]⟩,
⟨51784,111375515684,11035165585,0,61995776,0,61995776,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 158850987, 136621534, 136621534, 199911027, 123628077, 227502566, 227502566, 227502566, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 145137147, 142852804, 168713252, 184766663],[3039928, 3039928, 3039928, 3039928, 3039928, 2848518, 2848518, 2423553, 2848518, 2848518, 1874546, 3167096, 1635755, 1635755, 1635755, 1635755, 3167096, 3167096, 3167096, 3167096, 4871838, 2661519, 2711682, 2259320, 2057456]⟩,
⟨46746,110292635720,8753451797,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 89837253, 143815982, 139745719, 170236336, 182896826],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 2230291, 1743508, 2230291, 2230291, 3439383, 3439383, 3439383, 3439383, 4430546, 2690532, 2779913, 2233956, 2080039]⟩,
⟨49416,110292635720,10636322337,0,61995776,0,61995776,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 143815982, 139745719, 168770017, 182896826],[3006699, 3006699, 3006699, 3006699, 3006699, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 1743508, 1743508, 1743508, 1743508, 3439383, 3439383, 3439383, 3439383, 4854432, 2690532, 2779913, 2258375, 2080039]⟩,
⟨48940,114233819716,10441083929,0,61995776,0,61995776,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 214036472, 126637090, 237872372, 237872372, 237872372, 237872372, 126637090, 126637090, 126637090, 126637090, 86493813, 147967336, 143839250, 169587847, 185490521],[2614223, 2614223, 2614223, 2614223, 2614223, 2526040, 2526040, 2321873, 2526040, 2526040, 1746646, 3082848, 1550361, 1550361, 1550361, 1550361, 3082848, 3082848, 3082848, 3082848, 4603661, 2604794, 2690021, 2244755, 2048713]⟩,
⟨54848,110292635720,13445255214,0,61995776,0,61995776,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150349, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 84669064, 143815983, 139745719, 169233921, 182896826],[2782699, 2782699, 2782699, 2782699, 2782699, 3018918, 3018918, 2782699, 3018918, 3018918, 2230291, 3439383, 2230291, 1743508, 1743508, 2230291, 3439383, 3439383, 3439383, 3439383, 4712185, 2690532, 2779913, 2250649, 2080039]⟩,
⟨50132,116067925602,9523227038,0,61995776,0,61995776,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 226747795, 140224350, 202924354, 258043321, 258043321, 250671240, 140224350, 140224350, 140224350, 140224350, 90551571, 149329403, 148293564, 170374885, 186141913],[2326035, 2326035, 2326035, 2326035, 2326035, 2398339, 2398339, 1963715, 2398339, 2398339, 1641970, 2769402, 1838152, 1407191, 1407191, 1444965, 2769402, 2769402, 2769402, 2769402, 4394468, 2582112, 2599361, 2231649, 2040846]⟩,
⟨57995,111475249482,19926543418,0,61995776,0,61995776,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 198014267, 116930007, 170456466, 170456466, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 144753780, 140656975, 168595812, 183755431],[3112229, 3112230, 3112229, 3112229, 3112229, 2895919, 2895919, 2658837, 2895919, 2895919, 1897455, 3354631, 2230291, 2230291, 1700512, 1700512, 3354631, 3354631, 3354631, 3354631, 4907849, 2669938, 2759902, 2261275, 2069669]⟩]
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg mn ≤ 124071583487674317 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 ![5000000000000,1490000000000,0,0] 124071583487674317 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_0_0_0_0 124071583487674317 ≤ 126518278516931991 := by decide +kernel
end p_1_0_0_0_0_v

namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471763078843,0,0,346579130],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![376925826051,0,0,10836772],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1983859261522,115407024071,9901177315,481800093],
![0,0,2914277580,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,380064570695,79025180268,1557622113],
![4974723732660,0,0,0],
![41607336782235,0,0,0],
![0,678888740181,19766199526,0],
![16790647291951,203267345200,23244339712,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563023485196,121557254078,23155517860,428669471]
  | some i => match i.val with
    | 1 => ![440467429084,125183291814,17929867761,406659964]
    | 3 => ![415725206353,125183291814,17929867761,431059782]
    | 4 => ![415725206353,125183291814,17929867761,431059782]
    | 5 => ![1397627369327,112456425568,17899860799,499569782]
    | 7 => ![1405530433647,112456425568,17899860799,499569782]
    | 9 => ![1301959636887,112703260273,17899860799,518799625]
    | 10 => ![1529516376367,112848105498,17899860799,499569782]
    | 12 => ![1330356308387,112517328656,18896313799,507978543]
    | 13 => ![1820947501187,112456425568,17899860799,499569782]
    | 15 => ![1461173343147,112456425568,17899860799,499569782]
    | 16 => ![1584183983107,115460352814,19624425183,461692166]
    | 17 => ![1577562120987,112456425568,17899860799,499569782]
    | 18 => ![1672811085196,114229872594,21082191161,435080071]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125182511811,17928792049,135946600,2863339,100334165,3946792,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 159674854, 98745404, 207533203, 207533203, 207533203, 207533203, 98745404, 98745404, 98745404, 98745404, 70722064, 133179726, 129410489, 154422962, 169722927],[5498091, 5498091, 5498091, 5498091, 5498091, 4565562, 4565562, 4096887, 4565562, 4565562, 2409833, 4013952, 1800199, 1800199, 1800199, 1800199, 4013952, 4013952, 4013952, 4013952, 5677703, 2924099, 3006869, 2497291, 2242506]⟩,
⟨66736,125182511811,17928792049,128310011,3036009,94698049,4185042,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 158467783, 97998933, 207533203, 207533203, 207533203, 170456466, 97998932, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 2429934, 4045507, 1800199, 1800199, 1800199, 2230291, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,125182511811,17928792049,128310011,3036009,94698049,4185042,[70999002, 70999002, 70999002, 70999002, 70999002, 85491098, 85491098, 94925927, 85491098, 85491098, 158467783, 97998933, 202924354, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5655658, 5655658, 5655658, 5655658, 5655658, 4663296, 4663296, 4175409, 4663296, 4663296, 2429934, 4045507, 1838152, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,112372319856,12442457946,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 114043261, 114043261, 130652986, 114043261, 114043261, 183355064, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78281351, 133179726, 129410489, 155889152, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3443107, 3443107, 2979585, 3443107, 3443107, 2074505, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5112673, 2924099, 3006869, 2472875, 2242506]⟩,
⟨49888,112372319856,10352210660,0,61995776,0,61995776,[112442384, 112442384, 112442384, 112442384, 112442384, 114043261, 114043261, 130652986, 114043261, 114043261, 183740604, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78404425, 133179726, 129410489, 155913024, 169722927],[3498768, 3498768, 3498768, 3498768, 3498768, 3443107, 3443107, 2979585, 3443107, 3443107, 2069848, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5104160, 2924099, 3006869, 2472477, 2242506]⟩,
⟨53272,112372319856,13482758750,0,61995776,0,61995776,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 178687876, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 76791474, 133179726, 129410489, 155600178, 169722927],[3786854, 3786854, 3786854, 3786854, 3786854, 3461479, 3461479, 3099499, 3461479, 3461479, 2130874, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5215732, 2924099, 3006869, 2477687, 2242506]⟩,
⟨58946,112828360149,15920337446,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 130652986, 118593941, 118593941, 170456466, 110485302, 207533203, 170456466, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80335310, 133179726, 129410489, 156287536, 169722927],[3202565, 3202565, 3202565, 3202565, 3202565, 3308044, 3308044, 2979585, 3308044, 3308044, 2230291, 3566814, 1800199, 2230291, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4970596, 2924099, 3006869, 2466241, 2242506]⟩,
⟨51784,112433250468,10799162422,0,61995776,0,61995776,[106428454, 106428454, 106428454, 106428454, 106428454, 115434855, 115434855, 128174287, 115434855, 115434855, 180073216, 111360067, 214265996, 214265996, 214265996, 214265996, 111360067, 111360067, 111360067, 111360067, 77233707, 133222167, 130585552, 155685953, 170830097],[3707868, 3707868, 3707868, 3707868, 3707868, 3396493, 3396493, 3039809, 3396493, 3396493, 2114142, 3536399, 1744756, 1744756, 1744756, 1744756, 3536399, 3536399, 3536399, 3536399, 5185141, 2923167, 2981065, 2476259, 2225778]⟩,
⟨46746,112372319856,8305092200,0,61995776,0,61995776,[130652986, 130652986, 130652986, 130652986, 130652986, 114043261, 114043261, 130652986, 114043261, 114043261, 202924354, 110485302, 207533203, 202924354, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 84873887, 133179726, 129410489, 157167833, 169722927],[2979585, 2979585, 2979585, 2979585, 2979585, 3443107, 3443107, 2979585, 3443107, 3443107, 1838152, 3566814, 1800199, 1838152, 1838152, 1800199, 3566814, 3566814, 3566814, 3566814, 4700004, 2924099, 3006869, 2451581, 2242506]⟩,
⟨49416,112372319856,10188360245,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 114043261, 114043261, 130652986, 114043261, 114043261, 186455166, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 79270978, 133179726, 129410489, 156081099, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3443107, 3443107, 2979585, 3443107, 3443107, 2037063, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5044218, 2924099, 3006869, 2469678, 2242506]⟩,
⟨48940,115377620392,10203160787,0,61995776,0,61995776,[126734677, 126734677, 126734677, 126734677, 126734677, 132596977, 132596977, 143243449, 132596977, 132596977, 170456466, 116689955, 219187888, 219187888, 219187888, 219187888, 116689955, 116689955, 116689955, 116689955, 81186672, 135273044, 131444561, 156452665, 171464666],[3080116, 3080116, 3080116, 3080116, 3080116, 2936895, 2936895, 2703104, 2936895, 2936895, 2230291, 3361352, 1704225, 1704225, 1704225, 1704225, 3361352, 3361352, 3361352, 3361352, 4919296, 2878130, 2962202, 2463491, 2218114]⟩,
⟨54848,112372319856,12981946865,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 114043261, 114043261, 130652986, 114043261, 114043261, 192133213, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81083546, 133179726, 129410489, 156432663, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3443107, 3443107, 2979585, 3443107, 3443107, 1968485, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4925429, 2924099, 3006869, 2463824, 2242506]⟩,
⟨50132,114146576949,9942289339,0,61995776,0,61995776,[133824830, 133824830, 133824830, 133824830, 133824830, 129133696, 129133696, 153884100, 129133696, 129133696, 170456466, 121691772, 202924354, 202924354, 202924354, 229037679, 121691772, 121691772, 121691772, 121691772, 82566896, 134415571, 133163629, 156720371, 171686234],[2909932, 2909932, 2909932, 2909932, 2909932, 3012947, 3012947, 2506264, 3012947, 3012947, 2230291, 3221309, 1838152, 1838152, 1838152, 1623114, 3221309, 3221309, 3221309, 3221309, 4837209, 2896960, 2924452, 2459033, 2215438]⟩,
⟨65075,121477151554,23154391651,0,61995776,0,61995776,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166246, 170456466, 118379534, 242842133, 202924354, 242842133, 242842133, 118379534, 118379534, 118379534, 118379534, 80857131, 139521622, 135572897, 156388747, 171411765],[3127513, 3127513, 3127513, 3127513, 3127513, 2968314, 2968314, 2650437, 2968314, 2968314, 2230291, 3314047, 1509436, 1838152, 1509436, 1509436, 3314047, 3314047, 3314047, 3314047, 4938895, 2784834, 2871546, 2464555, 2218753]⟩]
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg mn ≤ 117197766773112962 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 ![5000000000000,1490000000000,0,0] 117197766773112962 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_22_16_0_0_0 117197766773112962 ≤ 119727451615418426 := by decide +kernel
end p_22_16_0_0_0_v

namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489388640241,0,0,331207885],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264765184181,11888808344,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2053651791652,115378876916,8749005441,487598251],
![0,0,4675834476,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020384,183207399742,79025180268,1455710506],
![4974723732660,196857170953,0,0],
![41607336782235,0,0,101911607],
![0,678893277382,19054966204,0],
![16790647291951,203262807999,23955573034,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1343729192148,100842569683,17290475777,536790323]
  | some i => match i.val with
    | 1 => ![440467756696,127883484004,17320482739,406653781]
    | 3 => ![440467756696,127883484004,17320482739,406653781]
    | 4 => ![440467756696,127883484004,17320482739,406653781]
    | 5 => ![1397627415448,100595764379,17290475777,518037687]
    | 7 => ![1445970783008,100657672945,18041594177,501713879]
    | 9 => ![1414120162528,100595764379,17290475777,512299579]
    | 10 => ![1529516422488,101363890549,18477102753,479135324]
    | 12 => ![1403151996937,100595764379,20631387227,516115611]
    | 13 => ![1577561836048,100595764379,17290475777,504608396]
    | 15 => ![1461173389268,100595764379,17290475777,504608396]
    | 16 => ![1624330796937,103405989315,18903798513,469173868]
    | 17 => ![1577561836048,100595764379,17290475777,504608396]
    | 18 => ![1749596833988,103341020719,22972363307,431536403]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 181288125, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77621535, 133179726, 129410489, 155761175, 169722927],[3520750, 3520750, 3520750, 3520750, 3520750, 3500250, 3500250, 3134166, 3500250, 3500250, 2099469, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5158314, 2924099, 3006869, 2475006, 2242506]⟩,
⟨49888,100573650031,12908370507,0,61995776,0,61995776,[115677619, 115677619, 115677619, 115677619, 115677619, 115668386, 115668386, 128433591, 115668386, 115668386, 170456466, 113187170, 202924354, 212608332, 212608332, 212608332, 113187170, 113187170, 113187170, 113187170, 78374405, 133222906, 130296243, 155907201, 170557503],[3389696, 3389696, 3389696, 3389696, 3389696, 3389954, 3389954, 3032549, 3389954, 3389954, 2230291, 3472872, 1838152, 1758406, 1758406, 1758406, 3472872, 3472872, 3472872, 3472872, 5106237, 2923150, 2987418, 2472574, 2229070]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 182092722, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 77878382, 133179726, 129410489, 155810993, 169722927],[3474875, 3474875, 3474875, 3474875, 3474875, 3461479, 3461479, 3099499, 3461479, 3461479, 2089751, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5140548, 2924099, 3006869, 2474176, 2242506]⟩,
⟨58946,101280149002,18476056397,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134672143, 121317173, 121317173, 187722353, 114657999, 215371105, 215371105, 202924354, 202924354, 114657999, 114657999, 114657999, 114657999, 79675494, 133715012, 130778425, 156159559, 171011826],[3202565, 3202565, 3202565, 3202565, 3202565, 3231797, 3231797, 2891326, 3231797, 3231797, 2021758, 3421733, 1735655, 1735655, 1838152, 1838152, 3421733, 3421733, 3421733, 3421733, 5016237, 2912344, 2976830, 2468372, 2223583]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[112252109, 112252109, 112252109, 112252109, 112252109, 112773262, 112773262, 125218960, 112773262, 112773262, 181557632, 112278053, 230109174, 230109174, 230109174, 230109174, 112278053, 112278053, 112278053, 112278053, 77707568, 133179726, 133350635, 155777862, 170906166],[3505384, 3505384, 3505384, 3505384, 3505384, 3487263, 3487263, 3122554, 3487263, 3487263, 2096214, 3504481, 1614290, 1614290, 1614290, 1614290, 3504481, 3504481, 3504481, 3504481, 5152363, 2924099, 2920346, 2474728, 2224859]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 170456466, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 133179726, 129410489, 156304685, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403914, 3403914, 3094948, 3403914, 3403914, 1993449, 3566814, 2230291, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4964671, 2924099, 3006869, 2465955, 2242506]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115170480, 115170480, 126204920, 115170480, 115170480, 170456466, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 78611162, 133179726, 129410489, 155953122, 169722927],[3355644, 3355644, 3355644, 3355644, 3355644, 3403914, 3403914, 3094948, 3403914, 3403914, 2230291, 3566814, 1800199, 1800199, 1800199, 1838152, 3566814, 3566814, 3566814, 3566814, 5089859, 2924099, 3006869, 2471810, 2242506]⟩,
⟨48940,103323141712,12710625155,0,61995776,0,61995776,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 170456466, 116289805, 218436255, 202924354, 218436255, 218436255, 116289805, 116289805, 116289805, 116289805, 81152077, 135138042, 131313380, 156445955, 171459113],[2995101, 2995101, 2995101, 2995101, 2995101, 3052308, 3052308, 2818612, 3052308, 3052308, 2230291, 3372556, 1710414, 1838152, 1710414, 1710414, 3372556, 3372556, 3372556, 3372556, 4921354, 2881095, 2965083, 2463603, 2218181]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 133179726, 129410489, 156304685, 169722927],[3094948, 3094948, 3094948, 3094948, 3094948, 3403914, 3403914, 3094948, 3403914, 3403914, 1993449, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4964671, 2924099, 3006869, 2465955, 2242506]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 133800756, 133800756, 151228333, 133800756, 133800756, 198459029, 122730139, 245926580, 202924354, 245926580, 245926580, 122730139, 122730139, 122730139, 122730139, 83102897, 135092773, 136111220, 156824334, 171772278],[2775038, 2775038, 2775038, 2775038, 2775038, 2910461, 2910461, 2550490, 2910461, 2910461, 1892083, 3192237, 1484036, 1838152, 1484036, 1484036, 3192237, 3192237, 3192237, 3192237, 4805331, 2882089, 2859724, 2457302, 2214399]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[107498308, 107498308, 107498308, 107498308, 107498308, 108755513, 108755513, 120757810, 108755513, 108755513, 178658690, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 76782157, 133179726, 129410489, 155598370, 169722927],[3670670, 3670670, 3670670, 3670670, 3670670, 3626957, 3626957, 3247459, 3626957, 3626957, 2131226, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5216376, 2924099, 3006869, 2477717, 2242506]⟩]
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg mn ≤ 111460248761751434 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 ![5000000000000,1490000000000,0,0] 111460248761751434 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_17_1_0_0 111460248761751434 ≤ 113806512051151274 := by decide +kernel
end p_23_17_1_0_0_v

namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489388640240,0,0,331207885],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264765184181,11888808344,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2053651791652,115378876916,8749005441,487598251],
![0,0,4675834476,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,183207399742,82309285004,1376992861],
![6701189126324,232396516921,0,0],
![41617060137217,0,0,108540981],
![0,630186471015,20092191526,0],
![17337171977006,216430268399,24770348203,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1343729326481,100830897162,17290475250,536790323]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406653781]
    | 3 => ![440467522995,127883484004,17320482739,406653781]
    | 4 => ![440467522995,127883484004,17320482739,406653781]
    | 5 => ![1397627549781,100605214291,17290475250,518037687]
    | 7 => ![1445970586281,100667238413,18041594550,501713879]
    | 9 => ![1414119965801,100605293073,17290475250,512299579]
    | 10 => ![1529516225761,101373295599,18477102753,479106283]
    | 12 => ![1403151948001,100605293073,20582123629,516115611]
    | 13 => ![1577561970381,100605293073,17290475250,504579355]
    | 15 => ![1461173523601,100605214291,17290475250,504579355]
    | 16 => ![1624330563235,102963287945,18903809029,469144827]
    | 17 => ![1577561970381,100605293073,17290475250,504579355]
    | 18 => ![1749596963235,103350068935,22515196445,431504368]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946600,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 137165291, 133283254, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨66736,127882704001,17319407027,135946601,2863339,100334165,3946792,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[5385847, 5385847, 5385847, 5385847, 5385847, 4943946, 4943946, 4438173, 4943946, 4943946, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨53888,100511658668,15073559997,0,61995776,0,61995776,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 181288125, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 77621535, 137165291, 133283254, 161005508, 175429710],[3520750, 3520750, 3520750, 3520750, 3520750, 3500250, 3500250, 3134166, 3500250, 3500250, 2099469, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5158314, 2836577, 2921825, 2387674, 2170225]⟩,
⟨49888,100573650031,12908370507,0,61995776,0,61995776,[115677619, 115677619, 115677619, 115677619, 115677619, 115668386, 115668386, 128433591, 115668386, 115668386, 170456466, 113187170, 202924354, 212608332, 212608332, 212608332, 113187170, 113187170, 113187170, 113187170, 78374405, 137216743, 134169008, 161151533, 176264287],[3389696, 3389696, 3389696, 3389696, 3389696, 3389954, 3389954, 3032549, 3389954, 3389954, 2230291, 3472872, 1838152, 1758406, 1758406, 1758406, 3472872, 3472872, 3472872, 3472872, 5106237, 2835448, 2902374, 2385242, 2160145]⟩,
⟨53272,100511658668,15983139216,0,61995776,0,61995776,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 182092722, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77878382, 137165290, 133283254, 161055325, 175429710],[3474875, 3474875, 3474875, 3474875, 3474875, 3461479, 3461479, 3099499, 3461479, 3461479, 2089751, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5140548, 2836578, 2921825, 2386844, 2170225]⟩,
⟨58946,101280149002,18476056397,0,61995776,0,61995776,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134672143, 121317173, 121317173, 187722353, 114657999, 215371105, 215371105, 202924354, 202924354, 114657999, 114657999, 114657999, 114657999, 79675494, 137803131, 134651190, 161403891, 176718610],[3202565, 3202565, 3202565, 3202565, 3202565, 3231797, 3231797, 2891326, 3231797, 3231797, 2021758, 3421733, 1735655, 1735655, 1838152, 1838152, 3421733, 3421733, 3421733, 3421733, 5016237, 2822571, 2891786, 2381040, 2154658]⟩,
⟨51784,100511658668,13459123513,0,61995776,0,61995776,[112252109, 112252109, 112252109, 112252109, 112252109, 112773262, 112773262, 125218960, 112773262, 112773262, 181557632, 112278053, 229776223, 229776223, 229776223, 229776223, 112278053, 112278053, 112278053, 112278053, 77707568, 137165290, 137165290, 161022195, 176612949],[3505384, 3505384, 3505384, 3505384, 3505384, 3487263, 3487263, 3122554, 3487263, 3487263, 2096214, 3504481, 1617032, 1617032, 1617032, 1617032, 3504481, 3504481, 3504481, 3504481, 5152363, 2836578, 2836578, 2387396, 2155934]⟩,
⟨46746,100511658668,10862134961,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 170456466, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 137165290, 133283254, 161549018, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3403914, 3403914, 3094948, 3403914, 3403914, 1993449, 3566814, 2230291, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4964671, 2836578, 2921825, 2378623, 2170225]⟩,
⟨49416,100511658668,12743135994,0,61995776,0,61995776,[116893832, 116893832, 116893832, 116893832, 116893832, 115170480, 115170480, 126204920, 115170480, 115170480, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78611162, 137165291, 133283254, 161197455, 175429710],[3355644, 3355644, 3355644, 3355644, 3355644, 3403914, 3403914, 3094948, 3403914, 3403914, 2230291, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5089859, 2836577, 2921825, 2384478, 2170225]⟩,
⟨48940,102871097617,12804655307,0,61995776,0,61995776,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 170456466, 116289805, 218436255, 202924354, 218436255, 218436255, 116289805, 116289805, 116289805, 116289805, 81152077, 139123606, 135186145, 161690287, 177165896],[2995101, 2995101, 2995101, 2995101, 2995101, 3052308, 3052308, 2818612, 3052308, 3052308, 2230291, 3372556, 1710414, 1838152, 1710414, 1710414, 3372556, 3372556, 3372556, 3372556, 4921354, 2793574, 2880039, 2376271, 2149256]⟩,
⟨54848,100511658668,15624243960,0,61995776,0,61995776,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 137165290, 133283254, 161549018, 175429710],[3094948, 3094948, 3094948, 3094948, 3094948, 3403914, 3403914, 3094948, 3403914, 3403914, 1993449, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4964671, 2836578, 2921825, 2378623, 2170225]⟩,
⟨50132,103258151587,12317146485,0,61995776,0,61995776,[139967696, 139967696, 139967696, 139967696, 139967696, 133800756, 133800756, 151228333, 133800756, 133800756, 198459029, 122730139, 242837525, 202924354, 202924354, 242837525, 122730139, 122730139, 122730139, 122730139, 83102897, 139444857, 139444857, 162068666, 177479062],[2775038, 2775038, 2775038, 2775038, 2775038, 2910461, 2910461, 2550490, 2910461, 2910461, 1892083, 3192237, 1509474, 1838152, 1838152, 1509474, 3192237, 3192237, 3192237, 3192237, 4805331, 2786519, 2786519, 2369970, 2145474]⟩,
⟨45067,100511658668,12617369092,0,61995776,0,61995776,[107498308, 107498308, 107498308, 107498308, 107498308, 108755513, 108755513, 120757810, 108755513, 108755513, 178658690, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 76782157, 137165291, 133283254, 160842703, 175429710],[3670670, 3670670, 3670670, 3670670, 3670670, 3626957, 3626957, 3247459, 3626957, 3626957, 2131226, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5216376, 2836577, 2921825, 2390385, 2170225]⟩]
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg mn ≤ 113536578253082512 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 ![5000000000000,1490000000000,0,0] 113536578253082512 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_1_1_0_0 113536578253082512 ≤ 115882841542482352 := by decide +kernel
end p_23_1_1_0_0_v

namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30128444101,0,0,545256860],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136637451661,0,0,0],
![0,0,0,146685459],
![77660354760,22920858880,0,0],
![0,0,0,0],
![0,0,0,0],
![2392070230832,118985126477,6753016946,0],
![0,0,2480467751,432875844],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439499155105,191222391490,82897964908,337946263],
![4974723732660,185024604661,0,929373127],
![41607336782235,0,0,140311248],
![0,680432121600,43010539238,0],
![16790647291951,201723963781,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761162388407,90373245776,17609046357,611365155]
  | some i => match i.val with
    | 1 => ![440467756695,126471894021,17639053319,407247638]
    | 3 => ![440467756695,126471894021,17639053319,407247638]
    | 4 => ![440467756695,126471894021,17639053319,407247638]
    | 5 => ![757044002007,89992338333,17609046357,645804459]
    | 7 => ![894126600796,92922707404,19551536271,529754198]
    | 9 => ![729647131707,92689783491,17633288597,634986991]
    | 10 => ![828644200796,96821824019,19463941232,566231075]
    | 12 => ![687904200796,89975289192,19312723359,668345007]
    | 13 => ![1038635030447,91510075496,17609046357,562636819]
    | 15 => ![840442981907,91510075496,17609046357,562636819]
    | 16 => ![664404475387,90758255109,17609046357,688949956]
    | 17 => ![835221503587,91510075496,17633818042,562636819]
    | 18 => ![681565800796,90023128272,20476431215,673410159]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 150110424, 92830613, 181365739, 181365739, 181365739, 181365739, 92830613, 92830613, 92830613, 92830613, 70336739, 133179726, 129410489, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 2569106, 4279360, 2098531, 2098531, 2098531, 2098531, 4279360, 4279360, 4279360, 4279360, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨66736,126471114018,17637977607,135946600,2863339,100334165,3946792,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6952583, 6952583, 6952583, 6952583, 6952583, 6202633, 6202633, 7884876, 5478916, 5478916, 2569106, 4279361, 2098531, 2098531, 2098531, 2098531, 4279361, 4279361, 4279361, 4279361, 5708377, 2924099, 3006869, 2498535, 2242506]⟩,
⟨53888,89937441756,17419284519,0,61995776,0,61995776,[93462160, 93462160, 93462160, 93462160, 93462160, 91163937, 91163937, 72923522, 103842346, 103842346, 164084864, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 74797713, 133179726, 129410489, 155213470, 169722927],[4247463, 4247463, 4247463, 4247463, 4247463, 4363539, 4363539, 5502460, 3798494, 3798494, 2336395, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5353645, 2924099, 3006869, 2484127, 2242506]⟩,
⟨49888,92839984914,14583854653,0,61995776,0,61995776,[110385909, 110385909, 110385909, 110385909, 110385909, 110194924, 110194924, 83214991, 118497292, 118497292, 170772461, 103542993, 194492918, 194492918, 194492918, 194492918, 103542993, 103542993, 103542993, 103542993, 76932553, 135373172, 131701553, 155627541, 170781753],[3570270, 3570270, 3570270, 3570270, 3570270, 3576910, 3576910, 4798664, 3310750, 3310750, 2226474, 3811148, 1939985, 1939985, 1939985, 1939985, 3811148, 3811148, 3811148, 3811148, 5205973, 2875932, 2956559, 2477231, 2226362]⟩,
⟨53272,92689003488,17632255895,0,61995776,0,61995776,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 162748300, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 74371049, 133179726, 129410489, 155130715, 169722927],[4418294, 4418294, 4418294, 4418294, 4418294, 4290448, 4290448, 5666190, 3922304, 3922304, 2358652, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5387232, 2924099, 3006869, 2485505, 2242506]⟩,
⟨58946,96821044016,19462894876,0,61995776,0,61995776,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 167577887, 103130960, 193718965, 193718965, 193718965, 193718965, 103130960, 103130960, 103130960, 103130960, 75912769, 135398510, 131566476, 155429745, 170618047],[3863622, 3863622, 3863622, 3863622, 3863622, 3825881, 3825881, 5111460, 3531644, 3531644, 2278227, 3828566, 1949332, 1949332, 1949332, 1949332, 3828566, 3828566, 3828566, 3828566, 5276514, 2875375, 2959525, 2480525, 2228339]⟩,
⟨51784,89736163545,15863366021,0,61995776,0,61995776,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 160711856, 99386702, 192879317, 192879317, 192879317, 192879317, 99386702, 99386702, 99386702, 99386702, 73720968, 133211231, 131419934, 155004626, 170266197],[4696883, 4696883, 4696883, 4696883, 4696883, 4515840, 4515840, 5939392, 4110947, 4110947, 2392564, 3986843, 1959473, 1959473, 1959473, 1959473, 3986843, 3986843, 3986843, 3986843, 5438981, 2923407, 2962743, 2487605, 2233459]⟩,
⟨46746,91495751294,12805876573,0,61995776,0,61995776,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 177822348, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 79183045, 133179726, 129410489, 156064044, 169722927],[3038348, 3038348, 3038348, 3038348, 3038348, 3796156, 3796156, 4217067, 3297309, 3297309, 2141328, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5050301, 2924099, 3006869, 2469962, 2242506]⟩,
⟨49416,91495751294,14685154331,0,61995776,0,61995776,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 168153500, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76096518, 133179726, 129410489, 155465385, 169722927],[3802046, 3802046, 3802046, 3802046, 3802046, 3796156, 3796156, 5050186, 3487787, 3487787, 2268641, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5263804, 2924099, 3006869, 2479932, 2242506]⟩,
⟨48940,90616649900,15353715437,0,61995776,0,61995776,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 159565423, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 73354999, 133179726, 129410489, 154933643, 169722927],[4869427, 4869427, 4869427, 4869427, 4869427, 4654664, 4654664, 6099524, 4223399, 4223399, 2411655, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5468113, 2924099, 3006869, 2488787, 2242506]⟩,
⟨54848,91495751294,17632791838,0,61995776,0,61995776,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 167898779, 96554423, 181365739, 181365739, 181365739, 181365739, 96554422, 96554423, 96554423, 96554423, 76015205, 133179726, 129410489, 155449613, 169722927],[3829294, 3829294, 3829294, 3829294, 3829294, 3796156, 3796156, 5077301, 3507195, 3507195, 2272883, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5269428, 2924099, 3006869, 2480194, 2242506]⟩,
⟨50132,89690933115,15276270938,0,61995776,0,61995776,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 160402633, 99195474, 200742204, 200742204, 200742204, 200742204, 99195474, 99195474, 99195474, 99195474, 73622257, 133179726, 132792231, 154985480, 170250351],[4743422, 4743422, 4743422, 4743422, 4743422, 4550064, 4550064, 5982584, 4139591, 4139591, 2397714, 3994927, 1864508, 1864508, 1864508, 1864508, 3994927, 3994927, 3994927, 3994927, 5446839, 2924099, 2932608, 2487923, 2233723]⟩,
⟨45067,90357653669,14555074908,0,61995776,0,61995776,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 164285780, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 74861850, 133179726, 129410489, 155225910, 169722927],[4221783, 4221783, 4221783, 4221783, 4221783, 4130841, 4130841, 5477848, 3782476, 3782476, 2333049, 4106569, 2098531, 2098531, 2098531, 2098531, 4106569, 4106569, 4106569, 4106569, 5349209, 2924099, 3006869, 2483920, 2242506]⟩]
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg mn ≤ 102687619758058031 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 ![5000000000000,1490000000000,0,0] 102687619758058031 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_23_7_0_0 102687619758058031 ≤ 105033883047457871 := by decide +kernel
end p_23_23_7_0_0_v

namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233887746401,0,0,442948269],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543811349731,16945678605,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2030106519942,22289570432,13976716169,476927247],
![0,93141108873,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268190020385,183207399742,0,447454471],
![6701189126324,232396516921,82309285004,1038079371],
![0,0,0,0],
![41617060137217,846616739413,44862539728,0],
![17337171977006,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1088228432641,95538078796,16738598999,528598375]
  | some i => match i.val with
    | 1 => ![440467522994,130328854160,16768606487,407869623]
    | 3 => ![440467522994,130328854160,16768606487,407869623]
    | 4 => ![440467522994,130328854160,16768606487,407869623]
    | 5 => ![1118581337681,95496620423,16738598999,518037687]
    | 7 => ![1215197888081,97052745263,17803508699,491865911]
    | 9 => ![1135074084761,96524676977,16824843553,513889319]
    | 10 => ![1172989269395,102153405677,18284016124,500388456]
    | 12 => ![1088228469395,95538078796,17669813699,528598375]
    | 13 => ![1377888055401,95496541641,16738598999,515250359]
    | 15 => ![1108680326261,95496620423,16738598999,521482535]
    | 16 => ![1156495984181,95900402211,17014964699,509181223]
    | 17 => ![1197915231841,95496620423,16763371210,515250359]
    | 18 => ![1206824869395,95947542255,18005869553,490534995]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165291, 133283254, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836577, 2921825, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946601,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨66736,130328074157,16767530775,135946600,2863339,100334165,3946792,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 137165290, 133283254, 159592557, 175429710],[6210345, 6210345, 6210345, 6210345, 6210345, 4849266, 4849266, 4348893, 4849266, 4849266, 2429934, 4045507, 1800199, 1800199, 1800199, 1800199, 4045507, 4045507, 4045507, 4045507, 5708377, 2836578, 2921825, 2411203, 2170225]⟩,
⟨53888,95402986018,16206839067,0,61995776,0,61995776,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 180139463, 110485302, 202924354, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77254855, 137165290, 133283254, 160934387, 175429710],[3668669, 3668669, 3668669, 3668669, 3668669, 3500250, 3500250, 3207734, 3500250, 3500250, 2113342, 3566814, 1838152, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5183679, 2836578, 2921825, 2388858, 2170225]⟩,
⟨49888,96960068451,13691246227,0,61995776,0,61995776,[116845898, 116845898, 116845898, 116845898, 116845898, 118932298, 118932298, 129949688, 118932298, 118932298, 184852923, 114315912, 214728537, 214728537, 214728537, 214728537, 114315912, 114315912, 114315912, 114315912, 78759504, 138457656, 134539043, 161226227, 176612943],[3356986, 3356986, 3356986, 3356986, 3356986, 3298570, 3298570, 2995029, 3298570, 3298570, 2056414, 3433627, 1740947, 1740947, 1740947, 1740947, 3433627, 3433627, 3433627, 3433627, 5079598, 2808198, 2894249, 2383999, 2155934]⟩,
⟨53272,96523896974,16823810851,0,61995776,0,61995776,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 180944060, 110708331, 207952134, 207952134, 207952134, 170456466, 110708331, 110708331, 110708331, 110708331, 77511702, 137240535, 133356369, 160984205, 175498601],[3613531, 3613531, 3613531, 3613531, 3613531, 3461479, 3461479, 3195063, 3461479, 3461479, 2103624, 3559059, 1796749, 1796749, 1796749, 2230291, 3559059, 3559059, 3559059, 3559059, 5165912, 2834925, 2920220, 2388029, 2169393]⟩,
⟨58946,102152625674,18282969768,0,61995776,0,61995776,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 182793759, 113042493, 202924354, 217795359, 217795359, 217795359, 113042493, 113042493, 113042493, 113042493, 78102169, 139008493, 135074291, 161098731, 176676295],[3486773, 3486773, 3486773, 3486773, 3486773, 3378474, 3378474, 3019802, 3378474, 3378474, 2081284, 3477902, 1838152, 1715692, 1715692, 1715692, 3477902, 3477902, 3477902, 3477902, 5125068, 2796102, 2882495, 2386122, 2155169]⟩,
⟨51784,95402986018,14598977210,0,61995776,0,61995776,[104637303, 104637303, 104637303, 104637303, 104637303, 110347485, 110347485, 122525473, 110347485, 110347485, 170456466, 110485302, 213825194, 213825194, 213825194, 213825194, 110485302, 110485302, 110485302, 110485302, 76782157, 137165290, 134381385, 160842703, 176464393],[3770144, 3770144, 3770144, 3770144, 3770144, 3571606, 3571606, 3197967, 3571606, 3571606, 2230291, 3566814, 1748386, 1748386, 1748386, 1748386, 3566814, 3566814, 3566814, 3566814, 5216376, 2836578, 2897711, 2390385, 2157729]⟩,
⟨46746,95402986018,11963514911,0,61995776,0,61995776,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 192789809, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 81293147, 137165291, 133283254, 161717649, 175429710],[3207734, 3207734, 3207734, 3207734, 3207734, 3476044, 3476044, 3207734, 3476044, 3476044, 1960554, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 4912964, 2836577, 2921825, 2375815, 2170225]⟩,
⟨49416,95402986018,13843539487,0,61995776,0,61995776,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 170456466, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 77100663, 137165290, 133283254, 160904480, 175429710],[3701770, 3701770, 3701770, 3701770, 3701770, 3523526, 3523526, 3207734, 3523526, 3523526, 2230291, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5194344, 2836578, 2921825, 2389356, 2170225]⟩,
⟨48940,95807080373,14274048717,0,61995776,0,61995776,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 181989132, 111479423, 209400538, 202924354, 209400538, 209400538, 111479423, 111479423, 111479423, 111479423, 77845314, 137500686, 133609157, 161048912, 175736783],[3541913, 3541913, 3541913, 3541913, 3541913, 3411119, 3411119, 3151254, 3411119, 3411119, 2091002, 3532249, 1784822, 1838152, 1784822, 1784822, 3532249, 3532249, 3532249, 3532249, 5142835, 2829212, 2914668, 2386951, 2166516]⟩,
⟨54848,95402986018,16762345006,0,61995776,0,61995776,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 122176627, 113095932, 113095932, 184009793, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78490356, 137165290, 133283254, 161174023, 175429710],[3403513, 3403513, 3403513, 3403513, 3403513, 3476044, 3476044, 3207734, 3476044, 3476044, 2066597, 3566814, 1800199, 1800199, 1800199, 1800199, 3566814, 3566814, 3566814, 3566814, 5098216, 2836578, 2921825, 2384868, 2170225]⟩,
⟨50132,95854193842,13932011939,0,61995776,0,61995776,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 184444441, 114063300, 216097993, 202924354, 202924354, 216097993, 114063300, 114063300, 114063300, 114063300, 78629107, 137539789, 134778052, 161200935, 176760884],[3379527, 3379527, 3379527, 3379527, 3379527, 3314421, 3314421, 2962541, 3314421, 3314421, 2061348, 3442410, 1729670, 1838152, 1838152, 1729670, 3442410, 3442410, 3442410, 3442410, 5088618, 2828354, 2889000, 2384420, 2154148]⟩,
⟨45067,95402986018,13592265668,0,61995776,0,61995776,[104637303, 104637303, 104637303, 104637303, 104637303, 110347485, 110347485, 122176627, 110347485, 110347485, 178658690, 110485302, 207533203, 202924354, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 76782157, 137165290, 133283254, 160842703, 175429710],[3770144, 3770144, 3770144, 3770144, 3770144, 3571606, 3571606, 3207734, 3571606, 3571606, 2131226, 3566814, 1800199, 1838152, 1838152, 1800199, 3566814, 3566814, 3566814, 3566814, 5216376, 2836578, 2921825, 2390385, 2170225]⟩]
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg mn ≤ 110671630443633026 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 ![5000000000000,1490000000000,0,0] 110671630443633026 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_3_1_0_0 110671630443633026 ≤ 113017893733032866 := by decide +kernel
end p_23_3_1_0_0_v
end
end Band78A1.Early80

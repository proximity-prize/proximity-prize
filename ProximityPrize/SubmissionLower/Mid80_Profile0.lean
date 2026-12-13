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
  | none => ![2023401773972,131090973441,21348586416,398541852]
  | some i => match i.val with
    | 1 => ![440467644163,119740601946,19158185395,406356295]
    | 3 => ![440467644163,119740601946,19158185395,406356295]
    | 4 => ![440467644163,119740601946,19158185395,406356295]
    | 5 => ![1843888863273,110293415723,19128178180,446623452]
    | 7 => ![1866722733593,110293415723,19128178180,446623452]
    | 9 => ![1689727773972,110293415723,20572070601,480152982]
    | 10 => ![2017716220053,110293415723,19128178180,446623452]
    | 12 => ![1923317773972,111644035687,22334329929,417935567]
    | 13 => ![2433960937593,110293415723,19128178180,446623452]
    | 15 => ![1948521369453,110293415723,19128178180,446623452]
    | 16 => ![2172671373972,115071402280,23060656633,374608223]
    | 17 => ![2102101427693,110293415723,19128178180,446623452]
    | 18 => ![2479828973972,116068705605,26376449977,354815452]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 195723311, 114150349, 170456466, 170456466, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 80647816, 143815982, 139745719, 168453964, 182896826],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 1924348, 3437996, 2229391, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4949347, 2689447, 2778791, 2262725, 2079200]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 143815982, 139745719, 168522936, 182896826],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4928207, 2689447, 2778791, 2261577, 2079200]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 170456466, 116387349, 214178052, 214178052, 214178052, 214178052, 116387349, 116387349, 116387349, 116387349, 78246998, 143815982, 141448777, 167988304, 184166660],[3504756, 3504756, 3504756, 3504756, 3504756, 3112950, 3112950, 2567239, 3112950, 3112950, 2229391, 3368466, 1744776, 1744776, 1744776, 1744776, 3368466, 3368466, 3368466, 3368466, 5112987, 2689447, 2741408, 2270476, 2063870]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 204203522, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 143815982, 139745719, 168979027, 182896826],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 1826881, 3437996, 1742805, 2229391, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 4788412, 2689447, 2778791, 2253985, 2079200]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 199598254, 123434653, 227146624, 227146624, 227146624, 227146624, 123434653, 123434653, 123434653, 123434653, 81884790, 145463802, 143526913, 168693886, 184750635],[3050620, 3050620, 3050620, 3050620, 3050620, 2806450, 2806450, 2353119, 2806450, 2806450, 1877566, 3171232, 1638025, 1638025, 1638025, 1638025, 3171232, 3171232, 3171232, 3171232, 4875809, 2653276, 2695792, 2258731, 2056820]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 204203522, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 89837253, 143815982, 139745719, 170236336, 182896826],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 1826881, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4428759, 2689447, 2778791, 2233056, 2079200]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 200827831, 114150349, 214417546, 214417546, 170456466, 214417546, 114150349, 114150349, 114150349, 114150349, 82277301, 143815982, 139745719, 168770017, 182896826],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 1862722, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 4852475, 2689447, 2778791, 2257464, 2079200]⟩,
⟨48940,115070622277,10267019777,0,0,0,0,[144305974, 144305974, 144305974, 144305974, 144305974, 152329454, 152329454, 168325227, 152329454, 152329454, 170456466, 128297037, 170456466, 240990380, 240990380, 240990380, 128297037, 128297037, 128297037, 128297037, 85768079, 148588773, 144383430, 169447084, 185374019],[2678691, 2678691, 2678691, 2678691, 2678691, 2531132, 2531132, 2264868, 2531132, 2531132, 2229391, 3035148, 2229391, 1524070, 1524070, 1524070, 3035148, 3035148, 3035148, 3035148, 4644949, 2593399, 2676991, 2246193, 2049294]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 204203522, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 143815982, 139745719, 169233921, 182896826],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 1826881, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 4710285, 2689447, 2778791, 2249742, 2079200]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 226747795, 140224350, 170456466, 258043321, 258043321, 258043321, 140224350, 140224350, 140224350, 140224350, 90551571, 149329403, 148293564, 170374885, 186141913],[2325097, 2325097, 2325097, 2325097, 2325097, 2397372, 2397372, 1962923, 2397372, 2397372, 1641308, 2768285, 2229391, 1406624, 1406624, 1406624, 2768285, 2768285, 2768285, 2768285, 4392696, 2581071, 2598313, 2230749, 2040023]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 170456466, 122029746, 229218037, 229218037, 229218037, 229218037, 122029746, 122029746, 122029746, 122029746, 83443442, 146474323, 142328823, 168996200, 185000845],[2896316, 2896316, 2896316, 2896316, 2896316, 2684480, 2684480, 2476563, 2684480, 2684480, 2229391, 3210551, 1620974, 1620974, 1620974, 1620974, 3210551, 3210551, 3210551, 3210551, 4783148, 2631094, 2722091, 2253699, 2053799]⟩]
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg mn ≤ 127354975593068087 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 ![5000000000000,1490000000000,0,0] 127354975593068087 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_0_0_0_0_0 127354975593068087 ≤ 129884639407568653 := by decide +kernel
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
  | none => ![1563023566903,133098358930,20971264856,428300446]
  | some i => match i.val with
    | 1 => ![440467374900,123355710055,18342320235,406356235]
    | 3 => ![415725093819,123355710055,18342320235,430885918]
    | 4 => ![415725093819,123355710055,18342320235,430885918]
    | 5 => ![1397627646203,112368424935,18312313019,486009390]
    | 7 => ![1410164557343,112368424935,18312313019,486009390]
    | 9 => ![1293568204883,112372341719,18328924319,522250655]
    | 10 => ![1529516322183,112549583774,19080627719,469144366]
    | 12 => ![1323067372662,112523421423,22084486204,510550033]
    | 13 => ![1820454167603,112368424935,18312313019,486009390]
    | 15 => ![1461173288963,112368424935,18312313019,486009390]
    | 16 => ![1614171674783,113596050948,19546467719,458919182]
    | 17 => ![1577562066803,112368424935,18312313019,486009390]
    | 18 => ![1650224572662,115027418562,24275407265,403937793]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 125498240, 94994938, 142819394, 142819394, 142819394, 142819394, 94994938, 94994938, 94994938, 94994938, 67388104, 133850054, 130061845, 166528777, 182896826],[5495874, 5495874, 5495874, 5495874, 5495874, 3743448, 3743448, 2912298, 3743448, 3743448, 3113478, 4170809, 2711322, 2711322, 2711322, 2711322, 4170809, 4170809, 4170809, 4170809, 5968274, 2908205, 2991359, 2294771, 2079200]⟩,
⟨66736,123354930052,18341244523,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 3791190, 3791190, 2912298, 3791190, 3791190, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,123354930052,18341244523,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850055, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 3791190, 3791190, 2912298, 3791190, 3791190, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,112367644932,12443495005,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 133850054, 130061845, 167994968, 182896826],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 2908205, 2991359, 2270365, 2079200]⟩,
⟨49888,112367644932,10353223473,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 149790076, 107168382, 170463967, 170463967, 170463967, 170463967, 107168382, 107168382, 107168383, 107168383, 75142637, 133850054, 130061845, 168032837, 182896826],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 2573402, 3680656, 2229301, 2229301, 2229301, 2229301, 3680656, 3680656, 3680656, 3680656, 5327637, 2908205, 2991359, 2269735, 2079200]⟩,
⟨53272,112371561716,13482918576,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 133854833, 130081434, 167680646, 182915283],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 2683171, 3678579, 2337020, 2337020, 2337020, 2337020, 3678579, 3678579, 3678579, 3678579, 5468150, 2908100, 2990929, 2275597, 2078978]⟩,
⟨58946,112548803771,15982205689,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 177090198, 177090198, 170456466, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 134071077, 130967877, 168393351, 183750509],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2149303, 2149303, 2229391, 2149303, 3584602, 3584602, 3584602, 3584602, 5199117, 2903354, 2971471, 2263734, 2068894]⟩,
⟨51784,112522641420,10779217396,0,0,0,0,[105845341, 105845341, 105845341, 105845341, 105845341, 128170738, 128170738, 161200531, 128170738, 128170738, 145541009, 110166160, 165628448, 165628448, 165628448, 165628448, 110166160, 110166160, 110166160, 110166160, 73786234, 134039157, 134039157, 167769751, 183985774],[3726638, 3726638, 3726638, 3726638, 3726638, 3038683, 3038683, 2383465, 3038683, 3038683, 2651581, 3576467, 2309758, 2309758, 2309758, 2309758, 3576467, 3576467, 3576467, 3576467, 5431594, 2904054, 2904054, 2274114, 2066054]⟩,
⟨46746,112367644932,8306100068,0,0,0,0,[133663588, 133663588, 133663588, 133663588, 133663588, 123729132, 123729132, 133663588, 123729132, 123729132, 169806158, 107168382, 193242650, 193242650, 170456466, 193242650, 107168382, 107168382, 107168382, 107168382, 81532247, 133850054, 130061845, 169272158, 182896826],[2912298, 2912298, 2912298, 2912298, 2912298, 3162990, 3162990, 2912298, 3162990, 3162990, 2240216, 3680656, 1954297, 1954297, 2229391, 1954297, 3680656, 3680656, 3680656, 3680656, 4896768, 2908205, 2991359, 2249105, 2079200]⟩,
⟨49416,112367644932,10189367219,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 170456466, 107168383, 107168382, 107168382, 107168382, 75937018, 133850055, 130061845, 168186914, 182896826],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2195111, 2195111, 2195111, 2229391, 3680656, 3680656, 3680656, 3680656, 5272709, 2908205, 2991359, 2267170, 2079200]⟩,
⟨48940,113595270945,10573909108,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 132068018, 132068018, 142672019, 132068018, 132068018, 159742611, 111607789, 181790142, 181790142, 170456466, 181790142, 111607789, 111607789, 111607789, 111607789, 78319724, 135347815, 131517217, 168649061, 184268109],[3011732, 3011732, 3011732, 3011732, 3011732, 2947322, 2947322, 2714557, 2947322, 2947322, 2407733, 3526363, 2092561, 2092561, 2229391, 2092561, 3526363, 3526363, 3526363, 3526363, 5107958, 2875328, 2959413, 2259477, 2062645]⟩,
⟨54848,112367644932,12982988336,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 170456466, 179757626, 170456466, 170456466, 107168382, 107168383, 107168383, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2229391, 2117100, 2229391, 2229391, 3680656, 3680656, 3680656, 3680656, 5147380, 2908205, 2991359, 2261318, 2079200]⟩,
⟨50132,115026638559,9750340500,0,0,0,0,[132017925, 132017925, 132017925, 132017925, 132017925, 146334035, 146334035, 177192018, 146334035, 146334035, 161501459, 122247301, 170456466, 170456466, 183791745, 183791745, 122247301, 122247301, 122247301, 122247301, 78881190, 137094151, 137094151, 168757962, 184803667],[2948422, 2948422, 2948422, 2948422, 2948422, 2634174, 2634174, 2148074, 2634174, 2634174, 2378456, 3204463, 2229391, 2229391, 2068396, 2068396, 3204463, 3204463, 3204463, 3204463, 5069136, 2836995, 2836995, 2257664, 2056179]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 157247331, 116625275, 170456466, 170456466, 178950466, 170456466, 116625275, 116625275, 116625275, 116625275, 77523171, 137040608, 133162100, 168494563, 184585664],[3126252, 3126252, 3126252, 3126252, 3126252, 2740443, 2740443, 2522409, 2740443, 2740443, 2449269, 3361807, 2229391, 2229391, 2126844, 2229391, 3361807, 3361807, 3361807, 3361807, 5163036, 2838170, 2923306, 2262049, 2058811]⟩]
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg mn ≤ 121823449837483528 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 ![5000000000000,1490000000000,0,0] 121823449837483528 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_10_0_0_0_0 121823449837483528 ≤ 124353113651984094 := by decide +kernel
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
  | none => ![1452973772663,111476029485,19927630687,462053540]
  | some i => match i.val with
    | 1 => ![440467458389,123355710055,18342320235,406356291]
    | 3 => ![436927915008,123355710055,18342320235,409865369]
    | 4 => ![436927915008,123355710055,18342320235,409865369]
    | 5 => ![1397627646204,100512438671,18312313019,482148837]
    | 7 => ![1410164557344,100512438671,18312313019,477373154]
    | 9 => ![1293568204884,100516355454,18328924319,522250655]
    | 10 => ![1529516322184,100693597509,19080627719,451261818]
    | 12 => ![1385864172663,100782681709,21325123681,486629696]
    | 13 => ![1820454167604,100512438671,18312313019,468126842]
    | 15 => ![1461173288964,100512438671,18312313019,468126842]
    | 16 => ![1521508973964,102652802595,20463759201,441031164]
    | 17 => ![1577562066804,100512438671,18312313019,468126842]
    | 18 => ![1745919772663,103402706819,23486346657,386394795]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 133850054, 130061845, 166464732, 182896826],[5630845, 5630845, 5630845, 5630845, 5630845, 3821376, 3821376, 2912298, 3821376, 3821376, 3142428, 4207895, 2737162, 2737162, 2737162, 2737162, 4207895, 4207895, 4207895, 4207895, 5998233, 2908205, 2991359, 2295837, 2079200]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,123354930052,18341244523,134854092,2886166,99527849,3979271,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729132, 133663588, 123729132, 123729133, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 133850054, 130061845, 167994968, 182896826],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 2908205, 2991359, 2270365, 2079200]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 149790076, 107168382, 170463967, 170463967, 170463967, 170463967, 107168382, 107168382, 107168382, 107168382, 75142637, 133850055, 130061845, 168032837, 182896826],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 2573402, 3680656, 2229301, 2229301, 2229301, 2229301, 3680656, 3680656, 3680656, 3680656, 5327637, 2908205, 2991359, 2269735, 2079200]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841372, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 133854833, 130081434, 167680646, 182915283],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 2683171, 3678579, 2337020, 2337020, 2337020, 2337020, 3678579, 3678579, 3678579, 3678579, 5468150, 2908100, 2990929, 2275597, 2078978]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 155612677, 109932106, 177090198, 170456466, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 134071077, 130967877, 168393351, 183750509],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2149303, 2229391, 2149303, 2149303, 3584602, 3584602, 3584602, 3584602, 5199117, 2903354, 2971471, 2263734, 2068894]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 129702140, 129702140, 155657105, 129702140, 129702140, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 134179764, 133615043, 167959435, 184142766],[3552037, 3552037, 3552037, 3552037, 3552037, 2999255, 2999255, 2475740, 2999255, 2999255, 2593136, 3495872, 2251724, 2251724, 2251724, 2251724, 3495872, 3495872, 3495872, 3495872, 5353804, 2900968, 2913364, 2270957, 2064158]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 169806158, 107168382, 193242650, 193242650, 193242650, 170456466, 107168382, 107168382, 107168382, 107168382, 81532247, 133850054, 130061845, 169272158, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2240216, 3680656, 1954297, 1954297, 1954297, 2229391, 3680656, 3680656, 3680656, 3680656, 4896768, 2908205, 2991359, 2249105, 2079200]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 170456466, 173295900, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 133850054, 130061845, 168186914, 182896826],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2229391, 2195111, 2195111, 2229391, 3680656, 3680656, 3680656, 3680656, 5272709, 2908205, 2991359, 2267170, 2079200]⟩,
⟨48940,102652022592,12850225325,0,0,0,0,[121720680, 121720680, 121720680, 121720680, 121720680, 138267966, 138267966, 149369773, 138267966, 138267966, 155222039, 114908481, 170456466, 176645644, 176645644, 176645644, 114908481, 114908481, 114908481, 114908481, 76876649, 136461398, 132599283, 168369164, 184481878],[3219201, 3219201, 3219201, 3219201, 3219201, 2811229, 2811229, 2580399, 2811229, 2811229, 2482982, 3411647, 2229391, 2154670, 2154670, 2154670, 3411647, 3411647, 3411647, 3411647, 5207739, 2850885, 2935660, 2264136, 2060064]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 157956599, 107168382, 179757626, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2117100, 2117100, 2117100, 2117100, 3680656, 3680656, 3680656, 3680656, 5147380, 2908205, 2991359, 2261318, 2079200]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 171432456, 147545180, 147545180, 166169974, 125781098, 189104604, 170456466, 170456466, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 137376316, 136163655, 169047019, 185042905],[2780376, 2780376, 2780376, 2780376, 2780376, 2610771, 2610771, 2217608, 2610771, 2610771, 2300744, 3105562, 2004255, 2229391, 2229391, 2004255, 3105562, 3105562, 3105562, 3105562, 4966090, 2830801, 2857420, 2252853, 2053291]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 172840664, 172840664, 172840664, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 135777980, 131935207, 168162146, 184310540],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 2538638, 3482050, 2200607, 2200607, 2200607, 2200607, 3482050, 3482050, 3482050, 3482050, 5281539, 2865886, 2950237, 2267582, 2062133]⟩]
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg mn ≤ 118515182122321165 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 ![5000000000000,1490000000000,0,0] 118515182122321165 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_0_0_0_0 118515182122321165 ≤ 120961856123773941 := by decide +kernel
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
  | none => ![749432562037,96665111965,18294573538,588167794]
  | some i => match i.val with
    | 1 => ![440467567339,126195846882,17701352215,406863627]
    | 3 => ![440467567339,126195846882,17701352215,406863627]
    | 4 => ![440467567339,126195846882,17701352215,406863627]
    | 5 => ![757043962497,91216885948,17671344827,581668377]
    | 7 => ![913965740377,92651466181,19111887231,509297590]
    | 9 => ![716307691617,91719107214,17837919685,616453362]
    | 10 => ![828644011440,97418441888,19331904541,529106550]
    | 12 => ![663453300497,91216885948,19506908527,667799455]
    | 13 => ![1019713256637,91216885948,17671344827,527579422]
    | 15 => ![825494921277,91216885948,17671344827,531353757]
    | 16 => ![634772579517,92148751768,17671344827,699343842]
    | 17 => ![835221464077,91216885948,17696116938,527579678]
    | 18 => ![651983211440,91216885948,20843351439,679332663]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126195066879,17700276503,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 94872825, 95481128, 107967087, 107967087, 107967087, 107967087, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 121035499, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 3652897, 3652897, 3015894, 3652897, 3652897, 4175969, 4150265, 3652897, 3652897, 3652897, 3652897, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3238377, 2303758, 2085275]⟩,
⟨66736,126195066879,17700276503,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 94872825, 95481128, 107967087, 107967087, 107967087, 107967087, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 121035499, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 3652897, 3652897, 3015894, 3652897, 3652897, 4175969, 4150265, 3652897, 3652897, 3652897, 3652897, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3238377, 2303758, 2085275]⟩,
⟨66736,126195066879,17700276503,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 94872825, 95481128, 107967087, 107967087, 107967087, 107967087, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 121035499, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 3652897, 3652897, 3015894, 3652897, 3652897, 4175969, 4150265, 3652897, 3652897, 3652897, 3652897, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3238377, 2303758, 2085275]⟩,
⟨53888,91216105945,17135632882,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 119398268, 119398268, 128984990, 119398268, 119398268, 108847265, 95481128, 123870267, 123870267, 123870267, 123870267, 95481128, 95481128, 95481128, 95481128, 64814475, 116878265, 121035499, 166854141, 182393695],[4245750, 4245750, 4245750, 4245750, 4245750, 3284199, 3284199, 3015894, 3284199, 3284199, 3622306, 4150265, 3159040, 3159040, 3159040, 3159040, 4150265, 4150265, 4150265, 4150265, 6210644, 3354726, 3238377, 2289355, 2085275]⟩,
⟨49888,92650686178,14624865872,0,0,0,0,[112835209, 112835209, 112835209, 112835209, 112835209, 129133696, 129133696, 139502095, 129133696, 129133696, 116502729, 100664018, 132582330, 132582330, 132582330, 132582330, 100664018, 100664018, 100664018, 100664018, 67258281, 118458066, 122734606, 167328139, 183502119],[3483704, 3483704, 3483704, 3483704, 3483704, 3011732, 3011732, 2784139, 3011732, 3011732, 3365236, 3931262, 2936033, 2936033, 2936033, 2936033, 3931262, 3931262, 3931262, 3931262, 5980053, 3310512, 3190824, 2281465, 2071893]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[88433006, 88433006, 88433006, 88433006, 88433006, 120359971, 120359971, 130023911, 120359971, 120359971, 106859942, 95993115, 121608655, 121608655, 121608655, 121608655, 95993115, 95993115, 95993115, 95993115, 64180074, 116468155, 121203343, 166731093, 182551842],[4499655, 4499655, 4499655, 4499655, 4499655, 3257283, 3257283, 2992192, 3257283, 3257283, 3691376, 4128631, 3222336, 3222336, 3222336, 3222336, 4128631, 4128631, 4128631, 4128631, 6275746, 3366204, 3233680, 2291404, 2083365]⟩,
⟨58946,97417661885,19330858185,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 127845393, 127845393, 140911572, 127845393, 127845393, 112340288, 101358617, 127845393, 127845393, 127845393, 127845393, 101358617, 101358617, 101358617, 101358617, 65929531, 117599094, 122962317, 167070416, 183288815],[3862064, 3862064, 3862064, 3862064, 3862064, 3047788, 3047788, 2753200, 3047788, 3047788, 3500905, 3901912, 3047788, 3047788, 3047788, 3047788, 3901912, 3901912, 3901912, 3901912, 6100610, 3334552, 3184451, 2285755, 2074468]⟩,
⟨51784,91216105945,15533159345,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 118674247, 118674247, 142385458, 118674247, 118674247, 104281420, 95481128, 118674247, 118674247, 118674247, 118674247, 95481128, 95481128, 95481128, 95481128, 63356948, 115936045, 123200433, 166571441, 182875838],[4874444, 4874444, 4874444, 4874444, 4874444, 3304462, 3304462, 2720847, 3304462, 3304462, 3780993, 4150265, 3304462, 3304462, 3304462, 3304462, 4150265, 4150265, 4150265, 4150265, 6360215, 3381096, 3177787, 2294061, 2079454]⟩,
⟨46746,91216105945,12866165380,0,0,0,0,[125890453, 125890453, 125890453, 125890453, 125890453, 119398268, 119398268, 128984990, 119398268, 119398268, 121661646, 95481128, 138453276, 138453276, 138453276, 138453276, 95481128, 95481128, 95481128, 95481128, 68905130, 119522674, 121035499, 167647560, 182393695],[3102501, 3102501, 3102501, 3102501, 3102501, 3284199, 3284199, 3015894, 3284199, 3284199, 3220853, 4150265, 2807161, 2807161, 2807161, 2807161, 4150265, 4150265, 4150265, 4150265, 5830635, 3280717, 3238377, 2276148, 2085275]⟩,
⟨49416,91216105945,14745389688,0,0,0,0,[101912909, 101912909, 101912909, 101912909, 101912909, 119398268, 119398268, 128984990, 119398268, 119398268, 112186667, 95481128, 127670570, 127670570, 127670570, 127670570, 95481128, 95481128, 95481128, 95481128, 65880491, 117567392, 121035499, 167060904, 182393695],[3878490, 3878490, 3878490, 3878490, 3878490, 3284199, 3284199, 3015894, 3284199, 3284199, 3506244, 4150265, 3052681, 3052681, 3052681, 3052681, 4150265, 4150265, 4150265, 4150265, 6105059, 3335440, 3238377, 2285914, 2085275]⟩,
⟨48940,91216105945,15229021976,0,0,0,0,[78366912, 78366912, 78366912, 78366912, 78366912, 117081931, 117081931, 128984990, 117081931, 117081931, 102882219, 95481128, 117081931, 117081931, 117081931, 117081931, 95481128, 95481128, 95481128, 95481128, 62910290, 115647302, 121035499, 166484808, 182393695],[5104695, 5104695, 5104695, 5104695, 5104695, 3349026, 3349026, 3015894, 3349026, 3349026, 3837532, 4150265, 3349026, 3349026, 3349026, 3349026, 4150265, 4150265, 4150265, 4150265, 6406051, 3389177, 3238377, 2295503, 2085275]⟩,
⟨54848,91216105945,17695090734,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 128984990, 119398268, 119398268, 112661181, 95481128, 128210575, 128210575, 128210575, 128210575, 95481128, 95481128, 95481128, 95481128, 66031967, 117665314, 121035499, 167090284, 182393695],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 3015894, 3284199, 3284199, 3489753, 4150265, 3037568, 3037568, 3037568, 3037568, 4150265, 4150265, 4150265, 4150265, 6091316, 3332699, 3238377, 2285424, 2085275]⟩,
⟨50132,91216105945,14943617917,0,0,0,0,[80491693, 80491693, 80491693, 80491693, 80491693, 118037445, 118037445, 152140519, 118037445, 118037445, 103721849, 95481128, 118037445, 118037445, 118037445, 118037445, 95481128, 95481128, 95481128, 95481128, 63178320, 115820570, 124776427, 166536794, 182847163],[4958628, 4958628, 4958628, 4958628, 4958628, 3322284, 3322284, 2534277, 3322284, 3322284, 3802054, 4150265, 3322284, 3322284, 3322284, 3322284, 4150265, 4150265, 4150265, 4150265, 6378545, 3384328, 3133680, 2294638, 2079800]⟩,
⟨51867,96664331962,18293519973,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 123447695, 123447695, 133359554, 123447695, 123447695, 108475944, 97636939, 123447695, 123447695, 123447695, 123447695, 97636939, 97636939, 97636939, 97636939, 64695940, 116801638, 121742238, 166831150, 183059601],[4293191, 4293191, 4293191, 4293191, 4293191, 3170867, 3170867, 2918972, 3170867, 3170867, 3635211, 4059172, 3170867, 3170867, 3170867, 3170867, 4059172, 4059172, 4059172, 4059172, 6222808, 3356871, 3218598, 2289738, 2077235]⟩]
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg mn ≤ 107368082953375756 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 ![5000000000000,1490000000000,0,0] 107368082953375756 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_11_10_0_0 107368082953375756 ≤ 109742926223987168 := by decide +kernel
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
  | none => ![1459688815924,100554185157,18183291827,460191257]
  | some i => match i.val with
    | 1 => ![440467644162,125529280355,17851784343,406356315]
    | 3 => ![440467644162,125529280355,17851784343,406356315]
    | 4 => ![440467644162,125529280355,17851784343,406356315]
    | 5 => ![1397627646204,100512438671,17821777127,482148837]
    | 7 => ![1471040532264,100984490247,18350753027,456515177]
    | 9 => ![1417713056404,100512438671,17838388427,474497935]
    | 10 => ![1529516322184,100650103392,18616709915,451261817]
    | 12 => ![1385097772663,100781242907,20957130573,486921643]
    | 13 => ![1821040805924,100512438671,17821777127,468126841]
    | 15 => ![1461173288964,100512438671,17821777127,468126841]
    | 16 => ![1604997009004,102059686868,19377254327,433982969]
    | 17 => ![1577562066804,100512438671,17821777127,468126841]
    | 18 => ![1745919772663,103402706819,23366101837,403733883]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125528500352,17850708631,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,125528500352,17850708631,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,125528500352,17850708631,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 133850054, 130061845, 167994968, 182896826],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 2583583, 3680656, 2240853, 2240853, 2240853, 2240853, 3680656, 3680656, 3680656, 3680656, 5341137, 2908205, 2991359, 2270365, 2079200]⟩,
⟨49888,100983710244,12819531725,0,0,0,0,[117683196, 117683196, 117683196, 117683196, 117683196, 126802032, 126802032, 137524725, 126802032, 126802032, 152759918, 109071173, 173843704, 173843704, 173843704, 173843704, 109071173, 109071173, 109071173, 109071173, 76090682, 134425979, 130685638, 168216719, 183484577],[3332199, 3332199, 3332199, 3332199, 3332199, 3076989, 3076989, 2827544, 3076989, 3076989, 2523967, 3614524, 2188498, 2188498, 2188498, 2188498, 3614524, 3614524, 3614524, 3614524, 5262084, 2895563, 2977666, 2266674, 2072105]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 150158328, 107168382, 170883044, 170883044, 170883044, 170883044, 107168383, 107168383, 107168383, 107168383, 75260192, 133850055, 130081434, 168055638, 182915283],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 2567272, 3680656, 2224241, 2224241, 2224241, 2224241, 3680656, 3680656, 3680656, 3680656, 5319508, 2908205, 2990929, 2269355, 2078978]⟩,
⟨58946,100649323389,18615663559,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 155612677, 109876777, 177090198, 170456466, 177090198, 177090198, 109876777, 109876777, 109876777, 109876777, 77001350, 134018012, 130967877, 168393351, 183750509],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3586525, 2149303, 2229391, 2149303, 2149303, 3586525, 3586525, 3586525, 3586525, 5199117, 2904518, 2971471, 2263734, 2068894]⟩,
⟨51784,100780462904,13399147562,0,0,0,0,[110807775, 110807775, 110807775, 110807775, 110807775, 122030615, 122030615, 156551575, 122030615, 122030615, 148567179, 112456796, 169072287, 169072287, 169072287, 169072287, 112456796, 112456796, 112456796, 112456796, 74752259, 134178008, 133759551, 167957120, 184140850],[3554168, 3554168, 3554168, 3554168, 3554168, 3210527, 3210527, 2460851, 3210527, 3210527, 2593759, 3496856, 2252432, 2252432, 2252432, 2252432, 3496856, 3496856, 3496856, 3496856, 5354727, 2901006, 2910192, 2270995, 2064182]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168383, 193275212, 193275212, 193275212, 193275212, 107168382, 107168382, 107168382, 107168382, 81541381, 133850054, 130061845, 169273930, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 1953904, 1953904, 1953904, 1953904, 3680656, 3680656, 3680656, 3680656, 4896225, 2908205, 2991359, 2249076, 2079200]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168383, 75937018, 133850054, 130061845, 168186914, 182896826],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2195111, 2195111, 2195111, 2195111, 3680656, 3680656, 3680656, 3680656, 5272709, 2908205, 2991359, 2267170, 2079200]⟩,
⟨48940,102058906865,12973599931,0,0,0,0,[128399732, 128399732, 128399732, 128399732, 128399732, 134239113, 134239113, 145017436, 134239113, 134239113, 159295029, 112763624, 181280785, 181280785, 181280785, 181280785, 112763624, 112763624, 112763624, 112763624, 78176845, 135737769, 131896135, 168621348, 184625134],[3032274, 3032274, 3032274, 3032274, 3032274, 2899665, 2899665, 2663074, 2899665, 2899665, 2415184, 3486192, 2098711, 2098711, 2098711, 2098711, 3486192, 3486192, 3486192, 3486192, 5117838, 2866769, 2951095, 2259939, 2058335]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 170456466, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2229391, 2117100, 2117100, 2229391, 3680656, 3680656, 3680656, 3680656, 5147380, 2908205, 2991359, 2261318, 2079200]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 174135306, 142062932, 142062932, 166169974, 125781098, 189104604, 189104604, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 137376316, 136600319, 169047019, 185042905],[2780376, 2780376, 2780376, 2780376, 2780376, 2727927, 2727927, 2184977, 2727927, 2727927, 2300744, 3105562, 2004255, 2004255, 2004255, 2004255, 3105562, 3105562, 3105562, 3105562, 4966090, 2830801, 2847835, 2252853, 2053291]⟩,
⟨51867,100553405154,17556154050,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171801, 126171801, 152206122, 107989697, 173213473, 173213473, 173213473, 173213473, 107989697, 107989697, 107989697, 107989697, 75913897, 133900987, 130488160, 168182430, 183298509],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 2533185, 3652111, 2196106, 2196106, 2196106, 2196106, 3652111, 3652111, 3652111, 3652111, 5274308, 2907087, 2982001, 2267245, 2074351]⟩]
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg mn ≤ 116512084470830351 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 ![5000000000000,1490000000000,0,0] 116512084470830351 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_0_0_0 116512084470830351 ≤ 118886927741441763 := by decide +kernel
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
  | none => ![1314289912403,100512438671,17812151504,513893518]
  | some i => match i.val with
    | 1 => ![440467644161,125571931608,17842158719,406356315]
    | 3 => ![440467644161,125571931608,17842158719,406356315]
    | 4 => ![440467644161,125571931608,17842158719,406356315]
    | 5 => ![1417946453703,100512438671,17812151504,474409022]
    | 7 => ![1482819978123,100624407328,18424544804,457358723]
    | 9 => ![1438031863903,100516355454,17828762804,467762202]
    | 10 => ![1529516322183,100693597509,18607084291,451261818]
    | 12 => ![1385864172662,100782681709,20940457221,486629696]
    | 13 => ![1821052393023,100512438671,17812151504,468126842]
    | 15 => ![1461173288963,100512438671,17812151504,468126842]
    | 16 => ![1614461021223,101970965472,19278435104,435941002]
    | 17 => ![1577562066803,100512438671,17812151504,468126842]
    | 18 => ![1745919772662,103402706819,23359702005,407398659]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003235, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168383, 170896000, 170896000, 170896000, 170896000, 107168383, 107168383, 107168383, 107168383, 75263826, 133850055, 130061845, 168056343, 182896826],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 2567083, 3680656, 2224085, 2224085, 2224085, 2224085, 3680656, 3680656, 3680656, 3680656, 5319257, 2908205, 2991359, 2269344, 2079200]⟩,
⟨49888,100623627325,12897543019,0,0,0,0,[118625571, 118625571, 118625571, 118625571, 118625571, 126327947, 126327947, 138133614, 126327947, 126327947, 153334593, 109371237, 174497695, 174497695, 174497695, 174497695, 109371237, 109371237, 109371237, 109371237, 76274132, 133986661, 130784008, 168252300, 183577263],[3305824, 3305824, 3305824, 3305824, 3305824, 3090257, 3090257, 2814178, 3090257, 3090257, 2514401, 3604095, 2180602, 2180602, 2180602, 2180602, 3604095, 3604095, 3604095, 3604095, 5249400, 2905207, 2975507, 2266082, 2070986]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 172011120, 172011120, 172011120, 172011120, 107228136, 107228136, 107228136, 107228136, 75576627, 133854833, 130081434, 168117013, 182915283],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 2550772, 3678579, 2210622, 2210622, 2210622, 2210622, 3678579, 3678579, 3678579, 3678579, 5297628, 2908100, 2990929, 2268334, 2078978]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 155612677, 109932106, 177090198, 170456466, 177090198, 170456466, 109932106, 109932106, 109932106, 109932106, 77001350, 134071077, 130967877, 168393351, 183750509],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2476480, 3584602, 2149303, 2229391, 2149303, 2229391, 3584602, 3584602, 3584602, 3584602, 5199117, 2903354, 2971471, 2263734, 2068894]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 156500132, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 134179764, 133751240, 167959435, 184142766],[3552037, 3552037, 3552037, 3552037, 3552037, 3240907, 3240907, 2461707, 3240907, 3240907, 2593136, 3495872, 2251724, 2251724, 2251724, 2251724, 3495872, 3495872, 3495872, 3495872, 5353804, 2900968, 2910374, 2270957, 2064158]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729133, 123729133, 169835332, 107168382, 170456466, 193275851, 193275851, 170456466, 107168382, 107168382, 107168382, 107168382, 81541560, 133850054, 130061845, 169273965, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2239731, 3680656, 2229391, 1953896, 1953896, 2229391, 3680656, 3680656, 3680656, 3680656, 4896214, 2908205, 2991359, 2249075, 2079200]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 170456466, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 133850054, 130061845, 168186914, 182896826],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2531979, 3680656, 2195111, 2229391, 2195111, 2229391, 3680656, 3680656, 3680656, 3680656, 5272709, 2908205, 2991359, 2267170, 2079200]⟩,
⟨48940,101970185469,12992054959,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 170456466, 170456466, 181806204, 181806204, 112442785, 112442785, 112442785, 112442785, 78324229, 135629525, 131790954, 168649935, 184526030],[3011224, 3011224, 3011224, 3011224, 3011224, 2912894, 2912894, 2677365, 2912894, 2912894, 2407498, 3497343, 2229391, 2229391, 2092367, 2092367, 3497343, 3497343, 3497343, 3497343, 5107647, 2869145, 2953404, 2259463, 2059531]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 157956599, 107168382, 179757626, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2437463, 3680656, 2117100, 2117100, 2117100, 2117100, 3680656, 3680656, 3680656, 3680656, 5147380, 2908205, 2991359, 2261318, 2079200]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 174158851, 140934856, 140934856, 166169974, 125781098, 189104604, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 137376316, 136604123, 169047019, 185042905],[2780376, 2780376, 2780376, 2780376, 2780376, 2752689, 2752689, 2184693, 2752689, 2752689, 2300744, 3105562, 2004255, 2004255, 2004255, 2229391, 3105562, 3105562, 3105562, 3105562, 4966090, 2830801, 2847752, 2252853, 2053291]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 133850054, 130061845, 167743238, 182896826],[3751043, 3751043, 3751043, 3751043, 3751043, 3352120, 3352120, 2912298, 3352120, 3352120, 2660980, 3680656, 2317870, 2317870, 2317870, 2317870, 3680656, 3680656, 3680656, 3680656, 5442471, 2908205, 2991359, 2274555, 2079200]⟩]
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg mn ≤ 116061716073863820 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 ![5000000000000,1490000000000,0,0] 116061716073863820 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_1_0_0 116061716073863820 ≤ 118407958335458762 := by decide +kernel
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
  | none => ![1066906986943,91823254502,17726637888,527454190]
  | some i => match i.val with
    | 1 => ![440467644161,125950843437,17756645105,407526438]
    | 3 => ![440467644161,125950843437,17756645105,407526438]
    | 4 => ![440467644161,125950843437,17756645105,407526438]
    | 5 => ![1106728539043,91823254502,17726637888,527454190]
    | 7 => ![1204194258343,93614767718,19527378406,487920430]
    | 9 => ![1126814280303,91837873729,17812882171,526093150]
    | 10 => ![1172989204863,94268448581,20029025289,477499358]
    | 12 => ![1028754639363,91823254502,20895787526,548687271]
    | 13 => ![1376706644803,91823254502,17726637888,527454190]
    | 15 => ![1108680468803,91823254502,17726637888,527454190]
    | 16 => ![1137525726603,91823254502,17726637888,527454190]
    | 17 => ![1197915374383,91823254502,17726637888,527454190]
    | 18 => ![1232252990562,92480070097,21560003878,454844647]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125950063434,17755569393,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2919571, 4013343, 4013343, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,125950063434,17755569393,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2919571, 4013343, 4013343, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,125950063434,17755569393,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4013343, 4013343, 2919571, 4013343, 4013343, 3147261, 4214494, 2741475, 2741475, 2741475, 2741475, 4214494, 4214494, 4214494, 4214494, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133332273, 122726252, 122726252, 145384611, 107168382, 165450463, 165450463, 165450463, 165450463, 107168382, 107168383, 107168383, 107168383, 73736308, 133850054, 130061845, 167760067, 182896826],[3706799, 3706799, 3706799, 3706799, 3706799, 3191058, 3191058, 2919571, 3191058, 3191058, 2655014, 3680656, 2312721, 2312721, 2312721, 2312721, 3680656, 3680656, 3680656, 3680656, 5435567, 2908205, 2991359, 2274275, 2079200]⟩,
⟨49888,93613987715,14416168387,0,0,0,0,[115787858, 115787858, 115787858, 115787858, 115787858, 128137401, 128137401, 146478559, 128137401, 128137401, 150139494, 113646948, 170861612, 170861612, 170861612, 170861612, 113646948, 113646948, 113646948, 113646948, 75254180, 136035784, 132185715, 168054472, 184221423],[3385244, 3385244, 3385244, 3385244, 3385244, 3039616, 3039616, 2631001, 3039616, 3039616, 2567586, 3455492, 2224500, 2224500, 2224500, 2224500, 3455492, 3455492, 3455492, 3455492, 5319924, 2860227, 2944739, 2269375, 2063209]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 133784840, 123841372, 123841372, 146364489, 107391411, 166565583, 166565583, 166565583, 166565583, 107391411, 107391411, 107391411, 107391411, 74049108, 133867891, 130134961, 167820738, 182965717],[3639677, 3639677, 3639677, 3639677, 3639677, 3159849, 3159849, 2909637, 3159849, 3159849, 2633505, 3672904, 2294159, 2294159, 2294159, 2294159, 3672904, 3672904, 3672904, 3672904, 5410677, 2907814, 2989754, 2273265, 2078369]⟩,
⟨58946,94267668578,20027978933,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 149943730, 126404937, 126404937, 148617144, 112494617, 169129148, 169129148, 169129148, 169129148, 112494617, 112494617, 112494617, 112494617, 74768209, 136611911, 132745536, 167960214, 184143410],[3485367, 3485367, 3485367, 3485367, 3485367, 3088102, 3088102, 2570845, 3088102, 3088102, 2592927, 3495541, 2251486, 2251486, 2251486, 2251486, 3495541, 3495541, 3495541, 3495541, 5353526, 2847581, 2932450, 2270944, 2064151]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[98918669, 98918669, 98918669, 98918669, 98918669, 118397252, 118397252, 156466946, 118397252, 118397252, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72521987, 133850054, 133799405, 167524539, 183782824],[4005012, 4005012, 4005012, 4005012, 4005012, 3312214, 3312214, 2462260, 3312214, 3312214, 2738514, 3680656, 2384781, 2384781, 2384781, 2384781, 3680656, 3680656, 3680656, 3680656, 5532192, 2908205, 2909317, 2278196, 2068504]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 158555562, 107168382, 180439258, 170456466, 180439258, 170456466, 107168382, 107168382, 107168382, 107168382, 77940789, 133850054, 130061845, 168575563, 182896826],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2427493, 3680656, 2108870, 2229391, 2108870, 2229391, 3680656, 3680656, 3680656, 3680656, 5134160, 2908205, 2991359, 2260701, 2079200]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133332273, 122834610, 122834610, 145479827, 107168382, 165558821, 165558821, 165558821, 165558821, 107168383, 107168383, 107168383, 107168383, 73766703, 133850054, 130061845, 167765963, 182896826],[3700277, 3700277, 3700277, 3700277, 3700277, 3188026, 3188026, 2919571, 3188026, 3188026, 2652924, 3680656, 2310917, 2310917, 2310917, 2310917, 3680656, 3680656, 3680656, 3680656, 5433148, 2908205, 2991359, 2274177, 2079200]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[109377441, 109377441, 109377441, 109377441, 109377441, 123422442, 123422442, 133332273, 123422442, 123422442, 146887063, 107168383, 167160283, 167160283, 167160283, 167160283, 107168383, 107168383, 107168383, 107168383, 74215926, 133850054, 130061845, 167853093, 182896826],[3603880, 3603880, 3603880, 3603880, 3603880, 3171574, 3171574, 2919571, 3171574, 3171574, 2622034, 3680656, 2284259, 2284259, 2284259, 2284259, 3680656, 3680656, 3680656, 3680656, 5397403, 2908205, 2991359, 2272727, 2079200]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 149833178, 107168382, 170513018, 170513018, 170513018, 170513018, 107168382, 107168382, 107168382, 107168382, 75156396, 133850054, 130061845, 168035506, 182896826],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2572685, 3680656, 2228709, 2228709, 2228709, 2228709, 3680656, 3680656, 3680656, 3680656, 5326685, 2908205, 2991359, 2269690, 2079200]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 129695169, 129695169, 161315242, 129695169, 129695169, 151508336, 114683083, 172419380, 172419380, 172419380, 172419380, 114683083, 114683083, 114683083, 114683083, 75691147, 134651400, 134582679, 168139225, 184291570],[3309736, 3309736, 3309736, 3309736, 3309736, 2999408, 2999408, 2381555, 2999408, 2999408, 2544800, 3419481, 2205693, 2205693, 2205693, 2205693, 3419481, 3419481, 3419481, 3419481, 5289710, 2890615, 2892124, 2267964, 2062362]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[102587170, 102587170, 102587170, 102587170, 102587170, 120515418, 120515418, 133332273, 120515418, 120515418, 143441907, 107168382, 163239629, 163239629, 163239629, 163239629, 107168382, 107168382, 107168382, 107168382, 73116150, 133850054, 130061845, 167639782, 182896826],[3849999, 3849999, 3849999, 3849999, 3849999, 3252933, 3252933, 2919571, 3252933, 3252933, 2697658, 3680656, 2349522, 2349522, 2349522, 2349522, 3680656, 3680656, 3680656, 3680656, 5484914, 2908205, 2991359, 2276278, 2079200]⟩]
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg mn ≤ 113180118960062698 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 ![5000000000000,1490000000000,0,0] 113180118960062698 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_3_1_0_0 113180118960062698 ≤ 115526361221657640 := by decide +kernel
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
  | none => ![1452973695840,111476029485,19927630687,470030442]
  | some i => match i.val with
    | 1 => ![440467638214,123355710055,18342320235,406356282]
    | 3 => ![434222249957,123355710055,18342320235,412547695]
    | 4 => ![434222249957,123355710055,18342320235,412547695]
    | 5 => ![1397627660877,100512438671,18312312846,482879898]
    | 7 => ![1410164572017,100512438671,18312312846,479969530]
    | 9 => ![1293568219557,100516355454,18328924146,522250655]
    | 10 => ![1529516336857,100693597509,19080627546,460435723]
    | 12 => ![1356982495840,101988814862,21674411054,497631207]
    | 13 => ![1820454182277,100512438671,18312312846,468126666]
    | 15 => ![1461173303637,100512438671,18312312846,468127002]
    | 16 => ![1644357078137,101443617649,19247556846,442765627]
    | 17 => ![1577562081477,100512438671,18312312846,468126666]
    | 18 => ![1731391758957,103970784172,23352636126,405390114]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[71498627, 71498627, 71498627, 71498627, 71498627, 103414776, 103414776, 133663588, 103414776, 103414776, 90872619, 95481129, 103414776, 103414776, 103414776, 103414776, 95481129, 95481129, 95481129, 95481129, 60450761, 114057337, 123080630, 166007761, 182393695],[5613622, 5613622, 5613622, 5613622, 5613622, 3815029, 3815029, 2912298, 3815029, 3815029, 4376487, 4150265, 3815029, 3815029, 3815029, 3815029, 4150265, 4150265, 4150265, 4150265, 6674965, 3441229, 3181140, 2303444, 2085275]⟩,
⟨66736,123354930052,18341244523,134019033,2904496,98911542,4005313,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481129, 103068045, 103068045, 103068045, 103068045, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 123080630, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4391869, 4150265, 3829680, 3829680, 3829680, 3829680, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3181140, 2303758, 2085275]⟩,
⟨66736,123354930052,18341244523,134019033,2904496,98911542,4005313,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481129, 103068045, 103068045, 103068045, 103068045, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123080630, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 4391869, 4150265, 3829680, 3829680, 3829680, 3829680, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3181140, 2303758, 2085275]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481129, 95481129, 95481129, 95481129, 68298113, 119130267, 123080630, 167529824, 182393695],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 3394553, 4150265, 2962200, 2962200, 2962200, 2962200, 4150265, 4150265, 4150265, 4150265, 5885710, 3291699, 3181140, 2278108, 2085275]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481128, 132086289, 132086289, 132086289, 132086289, 95481129, 95481129, 95481129, 95481129, 68493359, 119256484, 123080630, 167567693, 182393695],[3484471, 3484471, 3484471, 3484471, 3484471, 3162990, 3162990, 2912298, 3162990, 3162990, 3377436, 4150265, 2946921, 2946921, 2946921, 2946921, 4150265, 4150265, 4150265, 4150265, 5867995, 3288167, 3181140, 2277478, 2085275]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841372, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 118082654, 123100219, 167215502, 182412152],[3812044, 3812044, 3812044, 3812044, 3812044, 3159849, 3159849, 2909637, 3159849, 3159849, 3569082, 4149667, 3110266, 3110266, 3110266, 3110266, 4149667, 4149667, 4149667, 4149667, 6032742, 3321019, 3180592, 2283340, 2085052]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 120458051, 123986662, 167928207, 183247378],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3214478, 4122610, 2801471, 2801471, 2801471, 2801471, 4122610, 4122610, 4122610, 4122610, 5704855, 3254538, 3155783, 2271476, 2074968]⟩,
⟨51784,101988034859,13129712534,0,0,0,0,[108558562, 108558562, 108558562, 108558562, 108558562, 129133696, 129133696, 158206649, 129133696, 129133696, 113472345, 100815020, 129133696, 129133696, 129133696, 129133696, 100815020, 100815020, 100815020, 100815020, 67665132, 118721076, 127045723, 167407051, 183567431],[3632340, 3632340, 3632340, 3632340, 3632340, 3011732, 3011732, 2433301, 3011732, 3011732, 3461560, 3924882, 3011732, 3011732, 3011732, 3011732, 3924882, 3924882, 3924882, 3924882, 5943140, 3303151, 3070169, 2280152, 2071104]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 136082929, 95481128, 154864972, 154864972, 154864972, 154864972, 95481128, 95481128, 95481128, 95481128, 74882969, 123387055, 123080630, 168807014, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2859192, 4150265, 2488926, 2488926, 2488926, 2488926, 4150265, 4150265, 4150265, 4150265, 5345591, 3172564, 3181140, 2256848, 2085275]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 118555323, 95481129, 134918222, 134918222, 134918222, 134918222, 95481129, 95481129, 95481129, 95481129, 69287740, 119770013, 123080630, 167721770, 182393695],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3307790, 4150265, 2884758, 2884758, 2884758, 2884758, 4150265, 4150265, 4150265, 4150265, 5795921, 3273795, 3181140, 2274913, 2085275]⟩,
⟨48940,101442837646,13101749116,0,0,0,0,[131548526, 131548526, 131548526, 131548526, 131548526, 130048351, 130048351, 140490190, 130048351, 130048351, 127491984, 98845317, 145088312, 145088312, 145088312, 145088312, 98845317, 98845317, 98845317, 98845317, 72140535, 121614205, 124183512, 168275095, 183432855],[2958725, 2958725, 2958725, 2958725, 2958725, 2991655, 2991655, 2762450, 2991655, 2991655, 3057679, 4008112, 2661518, 2661518, 2661518, 2661518, 4008112, 4008112, 4008112, 4008112, 5562544, 3222181, 3150274, 2265702, 2072729]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481128, 95481128, 95481128, 71100308, 120941749, 123080630, 168073334, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3148878, 4150265, 2742919, 2742919, 2742919, 2742919, 4150265, 4150265, 4150265, 4150265, 5645317, 3241001, 3181140, 2269061, 2085275]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 170456466, 149920347, 149920347, 131737988, 106705700, 149920347, 149920347, 149920347, 149920347, 106705700, 106705700, 106705700, 106705700, 73495961, 122490422, 129024762, 168537992, 184503454],[2805888, 2805888, 2805888, 2805888, 2805888, 2571234, 2571234, 2229391, 2571234, 2571234, 2954566, 3696737, 2571234, 2571234, 2571234, 2571234, 3696737, 3696737, 3696737, 3696737, 5454692, 3197658, 3014781, 2261326, 2059804]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 119687462, 124953991, 167697002, 183807409],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 3318986, 3908802, 2894751, 2894751, 2894751, 2894751, 3908802, 3908802, 3908802, 3908802, 5807507, 3276105, 3128710, 2275325, 2068207]⟩]
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg mn ≤ 114073263364452544 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 ![5000000000000,1490000000000,0,0] 114073263364452544 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_8_8_0_0 114073263364452544 ≤ 116519937365905320 := by decide +kernel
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
  | none => ![1314289912403,100512438671,17812151504,513893518]
  | some i => match i.val with
    | 1 => ![440467644161,126448531275,17842158719,406356315]
    | 3 => ![440467644161,126448530283,17842158719,406356315]
    | 4 => ![440467644161,126448530283,17842158719,406356315]
    | 5 => ![1417946453703,100512438671,17812151504,474409784]
    | 7 => ![1483216256943,100673239874,18414309104,457267703]
    | 9 => ![1438031863903,100516355454,17828762804,467661691]
    | 10 => ![1529516322183,100693597509,18607084291,446623659]
    | 12 => ![1359988172662,101863292561,20998462581,496486298]
    | 13 => ![1821052393023,100512438671,17812151504,468126395]
    | 15 => ![1461173288963,100512438671,17812151504,468126395]
    | 16 => ![1614461021223,101347746548,19278435104,431108999]
    | 17 => ![1577562066803,100512438671,17812151504,468126395]
    | 18 => ![1749596972662,103258931590,23319247781,406735471]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411047, 126100167, 122531294, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4092107, 4487146, 3574399, 3574399, 3574399, 3574399, 4487146, 4487146, 4487146, 4487146, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767890, 139675955, 139675955, 139675955, 139675955, 101767890, 101767890, 101767890, 101767890, 72672094, 126100166, 122531294, 168056343, 182896826],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 3190784, 3884618, 2780323, 2780323, 2780323, 2780323, 3884618, 3884618, 3884618, 3884618, 5520248, 3096632, 3196514, 2269344, 2079200]⟩,
⟨49888,100672459871,12886963539,0,0,0,0,[118657264, 118657264, 118657264, 118657264, 118657264, 126349942, 126349942, 138058904, 126349942, 126349942, 125920246, 103933927, 143299644, 143299644, 143299644, 143299644, 103933927, 103933927, 103933927, 103933927, 73688569, 126830941, 123241386, 168253497, 183565890],[3304937, 3304937, 3304937, 3304937, 3304937, 3089642, 3089642, 2815818, 3089642, 3089642, 3101668, 3793092, 2700780, 2700780, 2700780, 2700780, 3793092, 3793092, 3793092, 3793092, 5439366, 3076180, 3176641, 2266062, 2071123]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841373, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 126117967, 122550883, 168117013, 182915283],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 3163360, 3882093, 2755845, 2755845, 2755845, 2755845, 3882093, 3882093, 3882093, 3882093, 5495358, 3096134, 3195966, 2268334, 2078978]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 126923458, 123437326, 168393351, 183750509],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3038451, 3779742, 2644356, 2644356, 2644356, 2644356, 3779742, 3779742, 3779742, 3779742, 5381991, 3073591, 3171157, 2263734, 2068894]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 119508500, 119508500, 156923530, 119508500, 119508500, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 129967414, 126289091, 167881274, 184078076],[3623983, 3623983, 3623983, 3623983, 3623983, 3281114, 3281114, 2454659, 3281114, 3281114, 3269918, 3589686, 2850955, 2850955, 2850955, 2850955, 3589686, 3589686, 3589686, 3589686, 5592069, 2993432, 3091345, 2272258, 2064939]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729133, 123729132, 142401658, 101767890, 162055806, 162055806, 162055806, 162055806, 101767890, 101767890, 101767890, 101767890, 78949828, 126100166, 122531294, 169273965, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2720492, 3884618, 2369228, 2369228, 2369228, 2369228, 3884618, 3884618, 3884618, 3884618, 5064390, 3096632, 3196514, 2249075, 2079200]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729133, 133663588, 123729133, 123729133, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 126100166, 122531294, 168186914, 182896826],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3131764, 3884618, 2727643, 2727643, 2727643, 2727643, 3884618, 3884618, 3884618, 3884618, 5466681, 3096632, 3196514, 2267170, 2079200]⟩,
⟨48940,101346966545,13121691361,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 127879637, 124260402, 168649935, 184526030],[3011224, 3011224, 3011224, 3011224, 3011224, 2912894, 2912894, 2677365, 2912894, 2912894, 2941724, 3685038, 2560151, 2560151, 2560151, 2560151, 3685038, 3685038, 3685038, 3685038, 5286851, 3046830, 3148122, 2259463, 2059531]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 126100166, 122531294, 168538478, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2981238, 3884618, 2594251, 2594251, 2594251, 2594251, 3884618, 3884618, 3884618, 3884618, 5326584, 3096632, 3196514, 2261318, 2079200]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 173863568, 141138994, 141138994, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 131670159, 129025866, 169058126, 185052098],[2773919, 2773919, 2773919, 2773919, 2773919, 2748208, 2748208, 2188258, 2748208, 2748208, 2797011, 3383813, 2435264, 2435264, 2435264, 2435264, 3383813, 3383813, 3383813, 3383813, 5141335, 2956055, 3014750, 2252668, 2053180]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767890, 133921104, 133921104, 133921104, 133921104, 101767891, 101767891, 101767891, 101767891, 71057811, 126100166, 122531294, 167743238, 182896826],[3751043, 3751043, 3751043, 3751043, 3751043, 3352120, 3352120, 2912298, 3352120, 3352120, 3332312, 3884618, 2906646, 2906646, 2906646, 2906646, 3884618, 3884618, 3884618, 3884618, 5648698, 3096632, 3196514, 2274555, 2079200]⟩]
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg mn ≤ 114233266758937587 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 ![5000000000000,1490000000000,0,0] 114233266758937587 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_1_0_0 114233266758937587 ≤ 116579509020532529 := by decide +kernel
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
  | none => ![1480007638098,100593762491,18174532848,472099084]
  | some i => match i.val with
    | 1 => ![440467567340,125568090727,17843025537,406356315]
    | 3 => ![440467567340,125568090727,17843025537,406356315]
    | 4 => ![440467567340,125568090727,17843025537,406356315]
    | 5 => ![1417946468378,100512438671,17813018148,486507548]
    | 7 => ![1489860976878,100941590905,18244044348,469811660]
    | 9 => ![1438031878578,100512438671,17829629448,481844532]
    | 10 => ![1529516336858,100689680726,18607951108,460604284]
    | 12 => ![1392263295841,100512438671,19632302934,492470836]
    | 13 => ![1821051083458,100512438671,17813018148,468126548]
    | 15 => ![1461173303638,100512438671,17813018148,476472052]
    | 16 => ![1681716868078,102088049470,18612893148,445740196]
    | 17 => ![1577562081478,100512438671,17813018148,468126548]
    | 18 => ![1749596895841,103258931590,23319824150,409508868]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125567310724,17841949825,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 81963453, 95481128, 93275975, 93275975, 93275975, 93275975, 95481128, 95481128, 95481128, 95481128, 60353501, 113994462, 123432251, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4871133, 4150265, 4255150, 4255150, 4255150, 4255150, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3171299, 2303758, 2085275]⟩,
⟨66736,125567310724,17841949825,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 81963453, 95481129, 93275975, 93275975, 93275975, 93275975, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123432251, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4871133, 4150265, 4255150, 4255150, 4255150, 4255150, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3171299, 2303758, 2085275]⟩,
⟨66736,125567310724,17841949825,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 81963453, 95481128, 93275975, 93275975, 93275975, 93275975, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 123432251, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 4871133, 4150265, 4255150, 4255150, 4255150, 4255150, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3171299, 2303758, 2085275]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68614548, 119334827, 123432251, 167591199, 182393695],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5857000, 3285974, 3171299, 2277086, 2085275]⟩,
⟨49888,100940810902,12828825788,0,0,0,0,[119188833, 119188833, 119188833, 119188833, 119188833, 126641469, 126641469, 136809762, 126641469, 126641469, 111350364, 97031581, 126718841, 126718841, 126718841, 126718841, 97031581, 97031581, 97031581, 97031581, 69734502, 120058823, 123940537, 167808424, 182872613],[3290060, 3290060, 3290060, 3290060, 3290060, 3081483, 3081483, 2843238, 3081483, 3081483, 3535310, 4084751, 3079317, 3079317, 3079317, 3079317, 4084751, 4084751, 4084751, 4084751, 5755387, 3265712, 3157074, 2273470, 2079493]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841373, 133784840, 123841373, 123841373, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68927349, 119537037, 123451840, 167651869, 182412152],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4150265, 3159849, 3159849, 3159849, 3159849, 4150265, 4150265, 4150265, 4150265, 5828619, 3280315, 3170751, 2276076, 2085052]⟩,
⟨58946,100688900723,18606904752,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 113284962, 96121473, 128920450, 128920450, 128920450, 128920450, 96121473, 96121473, 96121473, 96121473, 70352072, 120458051, 124338283, 167928207, 183247378],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 3468073, 4123208, 3017701, 3017701, 3017701, 3017701, 4123208, 4123208, 4123208, 4123208, 5704855, 3254538, 3145942, 2271476, 2074968]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111381021, 111381021, 111381021, 111381021, 111381021, 121300361, 121300361, 146945236, 121300361, 121300361, 106589038, 95481128, 121300361, 121300361, 121300361, 121300361, 95481128, 95481128, 95481128, 95481128, 68214574, 119076263, 125577989, 167513620, 183655633],[3534245, 3534245, 3534245, 3534245, 3534245, 3230965, 3230965, 2620757, 3230965, 3230965, 3700791, 4150265, 3230965, 3230965, 3230965, 3230965, 4150265, 4150265, 4150265, 4150265, 5893289, 3293211, 3111246, 2278378, 2070040]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 127507567, 95481128, 145106046, 145106046, 145106046, 145106046, 95481128, 95481128, 95481128, 95481128, 74892266, 123393065, 123432251, 168808817, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3057243, 4150265, 2661129, 2661129, 2661129, 2661129, 4150265, 4150265, 4150265, 4150265, 5344948, 3172396, 3171299, 2256818, 2085275]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 109950837, 95481128, 125126152, 125126152, 125126152, 125126152, 95481128, 95481128, 95481128, 95481128, 69287740, 119770013, 123432251, 167721770, 182393695],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 3583951, 4150265, 3123892, 3123892, 3123892, 3123892, 4150265, 4150265, 4150265, 4150265, 5795921, 3273795, 3171299, 2274913, 2085275]⟩,
⟨48940,102087269467,12967700197,0,0,0,0,[134537310, 134537310, 134537310, 134537310, 134537310, 129133696, 129133696, 139502095, 129133696, 129133696, 120710105, 98358378, 137370405, 137370405, 137370405, 137370405, 98358378, 98358378, 98358378, 98358378, 72722355, 121990323, 124375501, 168387944, 183282445],[2893120, 2893120, 2893120, 2893120, 2893120, 3011732, 3011732, 2784139, 3011732, 3011732, 3247484, 4028687, 2830931, 2830931, 2830931, 2830931, 4028687, 4028687, 4028687, 4028687, 5516248, 3211655, 3144900, 2263824, 2074545]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 115628884, 95481128, 131587878, 131587878, 131587878, 131587878, 95481128, 95481128, 95481128, 95481128, 71100308, 120941749, 123432251, 168073334, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3389693, 4150265, 2957861, 2957861, 2957861, 2957861, 4150265, 4150265, 4150265, 4150265, 5645317, 3241001, 3171299, 2269061, 2085275]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 173861447, 141138994, 141138994, 124021639, 104942525, 141138994, 141138994, 141138994, 141138994, 104942525, 104942525, 104942525, 104942525, 73779475, 122673700, 129926481, 168592982, 184548967],[2773919, 2773919, 2773919, 2773919, 2773919, 2748208, 2748208, 2188283, 2748208, 2748208, 3154804, 3758016, 2748208, 2748208, 2748208, 2748208, 3758016, 3758016, 3758016, 3758016, 5432132, 3192529, 2994330, 2260411, 2059254]⟩,
⟨51867,100592982488,17548650212,0,0,0,0,[118400571, 118400571, 118400571, 118400571, 118400571, 126171801, 126171802, 136302384, 126171802, 126171802, 110869670, 95774937, 126171801, 126171801, 126171801, 126171801, 95774937, 95774937, 95774937, 95774937, 69581053, 119959625, 123858566, 167778661, 182795378],[3312121, 3312121, 3312121, 3312121, 3312121, 3094627, 3094627, 2854375, 3094627, 3094627, 3552017, 4137850, 3094627, 3094627, 3094627, 3094627, 4137850, 4137850, 4137850, 4137850, 5769309, 3268488, 3159368, 2273966, 2080425]⟩]
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg mn ≤ 111974193442895445 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 ![5000000000000,1490000000000,0,0] 111974193442895445 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_8_0_0 111974193442895445 ≤ 114349036713506857 := by decide +kernel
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
  | none => ![1369350502037,100512438671,17812151329,510407679]
  | some i => match i.val with
    | 1 => ![440467567339,125571931608,17842158719,406356315]
    | 3 => ![440467567339,125571931608,17842158719,406356315]
    | 4 => ![440467567339,125571931608,17842158719,406356315]
    | 5 => ![1473006712277,100512438671,17812151329,486341935]
    | 7 => ![1534125685237,100864672362,18165922429,472151831]
    | 9 => ![1493092453537,100516355454,17828762629,481678095]
    | 10 => ![1584576580757,100693597509,18607084291,460438671]
    | 12 => ![1462344495840,100512438671,20858288923,488817231]
    | 13 => ![1821052407697,100512438671,17812151329,468127103]
    | 15 => ![1461173303637,100512438671,17812151329,489089151]
    | 16 => ![1681757919517,102088758887,18612026329,445740751]
    | 17 => ![1577562081477,100512438671,17812151329,468127103]
    | 18 => ![1749596895840,103258931590,22195857131,422125967]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 123963877, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3156421, 2303758, 2085275]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123963877, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3156421, 2303758, 2085275]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123963877, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4409481, 4409481, 3211412, 4409481, 4409481, 5041746, 4150265, 4409481, 4409481, 4409481, 4409481, 4150265, 4150265, 4150265, 4150265, 6686174, 3443414, 3156421, 2303758, 2085275]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481129, 95481128, 95481128, 69472026, 119889145, 123963877, 167757514, 182393695],[3327796, 3327796, 3327796, 3327796, 3327796, 3191058, 3191058, 2912298, 3191058, 3191058, 3657244, 4150265, 3191058, 3191058, 3191058, 3191058, 4150265, 4150265, 4150265, 4150265, 5779201, 3270461, 3156421, 2274318, 2085275]⟩,
⟨49888,100863892359,12845490047,0,0,0,0,[122730010, 122730010, 122730010, 122730010, 122730010, 126119480, 126119480, 136245862, 126119480, 126119480, 110823694, 96753688, 126119480, 126119480, 126119480, 126119480, 96753688, 96753688, 96753688, 96753688, 70423855, 120504456, 124381060, 167942130, 182786774],[3190953, 3190953, 3190953, 3190953, 3190953, 3096092, 3096092, 2855616, 3096092, 3096092, 3553615, 4096493, 3096092, 3096092, 3096092, 3096092, 4096493, 4096493, 4096493, 4096493, 5699143, 3253240, 3144745, 2271245, 2080529]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 120091355, 123983466, 167818185, 182412152],[3282825, 3282825, 3282825, 3282825, 3282825, 3159849, 3159849, 2909637, 3159849, 3159849, 3623188, 4149667, 3159849, 3159849, 3159849, 3159849, 4149667, 4149667, 4149667, 4149667, 5750821, 3264801, 3155872, 2273308, 2085052]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920451, 139271728, 128920451, 128920451, 113284962, 96135624, 128920450, 128920450, 128920450, 128920450, 96135624, 96135624, 96135624, 96135624, 71209550, 121012369, 124869909, 168094522, 183247378],[3077995, 3077995, 3077995, 3077995, 3077995, 3017701, 3017701, 2789196, 3017701, 3017701, 3468073, 4122610, 3017701, 3017701, 3017701, 3017701, 4122610, 4122610, 4122610, 4122610, 5636624, 3239025, 3131063, 2268708, 2074968]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[116987504, 116987504, 116987504, 116987504, 116987504, 122134286, 122134286, 155900365, 122134286, 122134286, 107321825, 95481128, 122134286, 122134286, 122134286, 122134286, 95481128, 95481128, 95481128, 95481128, 69305975, 119781801, 127556375, 167725307, 183830836],[3351669, 3351669, 3351669, 3351669, 3351669, 3207626, 3207626, 2471691, 3207626, 3207626, 3675323, 4150265, 3207626, 3207626, 3207626, 3207626, 4150265, 4150265, 4150265, 4150265, 5794267, 3273465, 3055877, 2274854, 2067924]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 124821482, 95481129, 142049231, 142049231, 142049231, 142049231, 95481129, 95481128, 95481128, 95481128, 74892282, 123393076, 123963877, 168808821, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3132419, 4150265, 2728228, 2728228, 2728228, 2728228, 4150265, 4150265, 4150265, 4150265, 5344947, 3172396, 3156421, 2256818, 2085275]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 119770013, 123963877, 167721770, 182393695],[3354291, 3354291, 3354291, 3354291, 3354291, 3209445, 3209445, 2912298, 3209445, 3209445, 3677308, 4150265, 3209445, 3209445, 3209445, 3209445, 4150265, 4150265, 4150265, 4150265, 5795921, 3273795, 3156421, 2274913, 2085275]⟩,
⟨48940,102087978884,12967552631,0,0,0,0,[134540600, 134540600, 134540600, 134540600, 134540600, 129133696, 129133696, 139502095, 129133696, 129133696, 118025976, 98358378, 134315815, 134315815, 134315815, 134315815, 98358378, 98358378, 98358378, 98358378, 72722995, 121990737, 124907126, 168388068, 183282445],[2893047, 2893047, 2893047, 2893047, 2893047, 3011732, 3011732, 2784139, 3011732, 3011732, 3322605, 4028687, 2897981, 2897981, 2897981, 2897981, 4028687, 4028687, 4028687, 4028687, 5516197, 3211643, 3130022, 2263822, 2074545]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481128, 95481128, 95481128, 71100308, 120941749, 123963877, 168073334, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 3479967, 4150265, 3028600, 3028600, 3028600, 3028600, 4150265, 4150265, 4150265, 4150265, 5645317, 3241001, 3156421, 2269061, 2085275]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 165663634, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 122673700, 129133696, 168592982, 184548967],[2773919, 2773919, 2773919, 2773919, 2773919, 2815309, 2815309, 2309172, 2815309, 2815309, 3229981, 3758016, 2815309, 2815309, 2815309, 2815309, 3758016, 3758016, 3758016, 3758016, 5432132, 3192529, 3011732, 2260411, 2059254]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 118845589, 123963877, 167444410, 182393695],[3597952, 3597952, 3597952, 3597952, 3597952, 3352120, 3352120, 2912298, 3352120, 3352120, 3841636, 4150265, 3352120, 3352120, 3352120, 3352120, 4150265, 4150265, 4150265, 4150265, 5925664, 3299667, 3156421, 2279530, 2085275]⟩]
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg mn ≤ 111492184211564761 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 ![5000000000000,1490000000000,0,0] 111492184211564761 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_9_0_0 111492184211564761 ≤ 113838426473159703 := by decide +kernel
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
  | none => ![1452973594883,119573284664,18399307206,479812543]
  | some i => match i.val with
    | 1 => ![440467374900,127883484004,17320482739,406356235]
    | 3 => ![415725093819,127883484004,17320482739,430885918]
    | 4 => ![415725093819,127883484004,17320482739,430885918]
    | 5 => ![1397627646203,104737568821,17290475523,503565871]
    | 7 => ![1405530379463,104737568821,17290475523,503565871]
    | 9 => ![1295879996863,104737568821,17596282023,521180000]
    | 10 => ![1529516322183,105165391575,17617437609,496972671]
    | 12 => ![1364572629443,105111040998,18716655289,494740096]
    | 13 => ![1821676110063,104737568821,17290475523,503565871]
    | 15 => ![1461173288963,104737568821,17290475523,503565871]
    | 16 => ![1564901008163,107034604417,19492328521,455227327]
    | 17 => ![1577562066803,104737568821,17290475523,503565871]
    | 18 => ![1729232572662,106864432940,22460208953,439968722]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 133850054, 130061845, 166528777, 182896826],[5495874, 5495874, 5495874, 5495874, 5495874, 4542969, 4542969, 4075949, 4542969, 4542969, 3226777, 4323071, 2264922, 2264922, 2264922, 2264922, 4323071, 4323071, 4323071, 4323071, 5968274, 2908205, 2991359, 2294771, 2079200]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 133850054, 130061845, 167994968, 182896826],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 2660598, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5341137, 2908205, 2991359, 2270365, 2079200]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 145515745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75070465, 133850055, 130061845, 168018839, 182896826],[3497357, 3497357, 3497357, 3497357, 3497357, 3402443, 3402443, 3093700, 3402443, 3402443, 2652136, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5332627, 2908205, 2991359, 2269968, 2079200]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 140166429, 104603362, 194261762, 194261762, 194261762, 194261762, 104603362, 104603362, 104603362, 104603362, 73362836, 133850055, 130422467, 167687629, 183236611],[3804229, 3804229, 3804229, 3804229, 3804229, 3460083, 3460083, 3098249, 3460083, 3460083, 2769557, 3769804, 1941993, 1941993, 1941993, 1941993, 3769804, 3769804, 3769804, 3769804, 5465285, 2908205, 2983443, 2275481, 2075098]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 151564432, 104583712, 196447783, 196447783, 196447783, 196447783, 104583712, 104583712, 104583712, 104583712, 77001350, 134214550, 130416025, 168393351, 183230542],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306709, 3032344, 3306709, 3306709, 2543867, 3770487, 1915602, 1915602, 1915602, 1915602, 3770487, 3770487, 3770487, 3770487, 5199117, 2900204, 2983584, 2263734, 2075172]⟩,
⟨51784,105110260995,12433077372,0,0,0,0,[109165759, 109165759, 109165759, 109165759, 109165759, 118159382, 118159382, 131199494, 118159382, 118159382, 143517607, 108634561, 198906282, 198906282, 198906282, 198906282, 108634561, 108634561, 108634561, 108634561, 74432612, 134305708, 131744016, 167895122, 184089537],[3611237, 3611237, 3611237, 3611237, 3611237, 3318872, 3318872, 2966387, 3318872, 3318872, 2695996, 3629699, 1885920, 1885920, 1885920, 1885920, 3629699, 3629699, 3629699, 3629699, 5380161, 2898203, 2954434, 2272027, 2064801]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 165817517, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 81551274, 133850054, 130061845, 169275849, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2306611, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 4895637, 2908205, 2991359, 2249044, 2079200]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 133850055, 130061845, 168186914, 182896826],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 2599366, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5272709, 2908205, 2991359, 2267170, 2079200]⟩,
⟨48940,107033824414,11938762273,0,0,0,0,[125192038, 125192038, 125192038, 125192038, 125192038, 131704243, 131704243, 142279036, 131704243, 131704243, 153290682, 111424753, 209297847, 209297847, 209297847, 209297847, 111424753, 111424753, 111424753, 111424753, 77552410, 136522571, 132658725, 168500234, 184590358],[3122048, 3122048, 3122048, 3122048, 3122048, 2955307, 2955307, 2723184, 2955307, 2955307, 2515132, 3532725, 1784947, 1784947, 1784947, 1784947, 3532725, 3532725, 3532725, 3532725, 5161014, 2849542, 2934356, 2261955, 2058755]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 133850054, 130061845, 168538478, 182896826],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 2504850, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5147380, 2908205, 2991359, 2261318, 2079200]⟩,
⟨50132,106863652937,11530756317,0,0,0,0,[138338550, 138338550, 138338550, 138338550, 138338550, 130910346, 130910346, 158576363, 130910346, 130910346, 161307630, 122100584, 223562123, 223562123, 202924354, 202924354, 122100584, 122100584, 122100584, 122100584, 80111611, 136444928, 136158584, 168996613, 185001187],[2809680, 2809680, 2809680, 2809680, 2809680, 2972734, 2972734, 2427147, 2972734, 2972734, 2381682, 3208569, 1667531, 1667531, 1837411, 1837411, 3208569, 3208569, 3208569, 3208569, 4984059, 2851246, 2857531, 2253692, 2053795]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136476, 147830282, 107395870, 201730079, 201730079, 201730079, 201730079, 107395870, 107395870, 107395870, 107395870, 75809321, 135163312, 131337935, 168162146, 184099186],[3372649, 3372649, 3372649, 3372649, 3372649, 3151590, 3151590, 2902639, 3151590, 3151590, 2606025, 3672749, 1851829, 1851829, 1851829, 1851829, 3672749, 3672749, 3672749, 3672749, 5281539, 2879378, 2963348, 2267582, 2064685]⟩]
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg mn ≤ 116214064674327095 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 ![5000000000000,1490000000000,0,0] 116214064674327095 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_0_0_0_0 116214064674327095 ≤ 118660738675779871 := by decide +kernel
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
  | none => ![780106595277,91480504912,17043063138,563792206]
  | some i => match i.val with
    | 1 => ![440467567340,128979770425,17073070526,406863627]
    | 3 => ![440467567340,128979770425,17073070526,406863627]
    | 4 => ![440467567340,128979770425,17073070526,406863627]
    | 5 => ![757043962497,91528983166,17067421922,581668377]
    | 7 => ![953777029617,92533287469,18039838338,496880970]
    | 9 => ![778447322557,95374546966,17067305804,564978078]
    | 10 => ![828644011440,99700752246,18826809530,529103395]
    | 12 => ![700305611440,91433189631,17559909738,630744380]
    | 13 => ![1032728218417,91592294452,17043063138,524405610]
    | 15 => ![835221464077,91592294452,17043063138,524405866]
    | 16 => ![681940353017,92911273080,17043063138,649210747]
    | 17 => ![835221464077,94037097291,17067835249,524405866]
    | 18 => ![687308821977,92443335484,20036964310,643812673]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128978990422,17071994814,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 121035499, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3238377, 2303758, 2085275]⟩,
⟨66736,128978990422,17071994814,135946601,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 121035499, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3238377, 2303758, 2085275]⟩,
⟨66736,128978990422,17071994814,135946601,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 121035499, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 4459991, 4459991, 3998836, 4459991, 4459991, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3238377, 2303758, 2085275]⟩,
⟨53888,91528203163,17066398998,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586317, 120569943, 108586317, 108586317, 79480085, 91816083, 110154346, 110154346, 110154346, 110154346, 91816083, 91816083, 91816083, 91816083, 64814475, 116878265, 121035499, 166854141, 182393695],[4245750, 4245750, 4245750, 4245750, 4245750, 3631375, 3631375, 3251407, 3631375, 3631375, 5027726, 4328855, 3576878, 3576878, 3576878, 3576878, 4328855, 4328855, 4328855, 4328855, 6210644, 3354726, 3238377, 2289355, 2085275]⟩,
⟨49888,92532507466,14650469069,0,0,0,0,[117750204, 117750204, 117750204, 117750204, 117750204, 121888086, 121888086, 131674720, 121888086, 121888086, 89077761, 95401603, 123456114, 123456114, 123456114, 123456114, 95401603, 95401603, 95401603, 95401603, 67878281, 118858866, 122210941, 167448393, 183501223],[3330323, 3330323, 3330323, 3330323, 3330323, 3214516, 3214516, 2955955, 3214516, 3214516, 4467103, 4153626, 3170631, 3170631, 3170631, 3170631, 4153626, 4153626, 4153626, 4153626, 5923801, 3299295, 3205480, 2279463, 2071904]⟩,
⟨53272,95373766963,17066273102,0,0,0,0,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 80524248, 91816083, 111601490, 111601490, 111601490, 111601490, 91816083, 91816083, 91816083, 91816083, 65147796, 117093741, 121035499, 166918792, 182393695],[4123923, 4123923, 4123923, 4123923, 4123923, 3581079, 3581079, 3206436, 3581079, 3581079, 4956693, 4328855, 3526582, 3526582, 3526582, 3526582, 4328855, 4328855, 4328855, 4328855, 6176439, 3348696, 3238377, 2288279, 2085275]⟩,
⟨58946,99699972243,18825763174,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 82973108, 98136689, 114995454, 114995454, 114995454, 114995454, 98136689, 98136689, 98136689, 98136689, 65929531, 117599094, 123107584, 167070416, 183288815],[3862064, 3862064, 3862064, 3862064, 3862064, 3463122, 3463122, 3100966, 3463122, 3463122, 4811109, 4038055, 3408624, 3408624, 3408624, 3408624, 4038055, 4038055, 4038055, 4038055, 6100610, 3334552, 3180386, 2285755, 2074468]⟩,
⟨51784,91432409628,15484897386,0,0,0,0,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 76712081, 91922780, 106318068, 106318068, 106318068, 106318068, 91922780, 91922780, 91922780, 91922780, 63930862, 116307052, 121644987, 166682757, 182967969],[4603969, 4603969, 4603969, 4603969, 4603969, 3764706, 3764706, 3370622, 3764706, 3764706, 5219118, 4323468, 3710209, 3710209, 3710209, 3710209, 4323468, 4323468, 4323468, 4323468, 6301320, 3370713, 3221320, 2292208, 2078342]⟩,
⟨46746,91591514449,12785230971,0,0,0,0,[124398992, 124398992, 124398992, 124398992, 124398992, 111121767, 111121767, 124398992, 111121767, 111121767, 92929412, 91816083, 128794259, 128794259, 128794259, 128794259, 91816083, 91816083, 91816083, 91816083, 69107820, 119653703, 121035499, 167686873, 182393695],[3144243, 3144243, 3144243, 3144243, 3144243, 3543255, 3543255, 3144243, 3543255, 3543255, 4272647, 4328855, 3021232, 3021232, 3021232, 3021232, 4328855, 4328855, 4328855, 4328855, 5812245, 3277050, 3238377, 2275494, 2085275]⟩,
⟨49416,91591514449,14664527034,0,0,0,0,[103113721, 103113721, 103113721, 103113721, 103113721, 111121767, 111121767, 124398992, 111121767, 111121767, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 117665314, 121035499, 167090284, 182393695],[3827750, 3827750, 3827750, 3827750, 3827750, 3543255, 3543255, 3144243, 3543255, 3543255, 4792032, 4328855, 3394974, 3394974, 3394974, 3394974, 4328855, 4328855, 4328855, 4328855, 6091316, 3332699, 3238377, 2285424, 2085275]⟩,
⟨48940,91448941402,15180589636,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103508307, 103508307, 114931521, 103508307, 103508307, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816082, 91816082, 91816082, 63644853, 116122161, 121035499, 166627283, 182393695],[4738760, 4738760, 4738760, 4738760, 4738760, 3811077, 3811077, 3410846, 3811077, 3811077, 5281068, 4328855, 3753365, 3753365, 3753365, 3753365, 4328855, 4328855, 4328855, 4328855, 6330670, 3375887, 3238377, 2293132, 2085275]⟩,
⟨54848,94036317288,17066809045,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 124398992, 113872162, 113872162, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 117665314, 121035499, 167090284, 182393695],[3827750, 3827750, 3827750, 3827750, 3827750, 3447665, 3447665, 3144243, 3447665, 3447665, 4792032, 4328855, 3394974, 3394974, 3394974, 3394974, 4328855, 4328855, 4328855, 4328855, 6091316, 3332699, 3238377, 2285424, 2085275]⟩,
⟨50132,91417742471,14899639295,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 76078033, 91816082, 105439318, 105439318, 105439318, 105439318, 91816083, 91816083, 91816083, 91816083, 63728459, 116176208, 124566397, 166643499, 182935477],[4699358, 4699358, 4699358, 4699358, 4699358, 3795739, 3795739, 3397930, 3795739, 3795739, 5262959, 4328855, 3740750, 3740750, 3740750, 3740750, 4328855, 4328855, 4328855, 4328855, 6322091, 3374375, 3139558, 2292862, 2078734]⟩,
⟨45067,91479724909,14340948170,0,0,0,0,[96309389, 96309389, 96309389, 96309389, 96309389, 106644891, 106644891, 122301365, 106644891, 106644891, 80605197, 91816083, 111713680, 111713680, 111713680, 111713680, 91816083, 91816083, 91816083, 91816083, 65173637, 117110446, 121035499, 166923804, 182393695],[4115267, 4115267, 4115267, 4115267, 4115267, 3698850, 3698850, 3202949, 3698850, 3698850, 4951881, 4328855, 3522683, 3522683, 3522683, 3522683, 4328855, 4328855, 4328855, 4328855, 6173787, 3348228, 3238377, 2288196, 2085275]⟩]
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg mn ≤ 103911057409222563 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 ![5000000000000,1490000000000,0,0] 103911057409222563 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_11_0_0 103911057409222563 ≤ 106257299670817505 := by decide +kernel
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
  | none => ![1033466947403,95403766021,16738599272,547430487]
  | some i => match i.val with
    | 1 => ![440467644161,130328854160,16768606487,407526438]
    | 3 => ![440467644161,130328854160,16768606487,407526438]
    | 4 => ![440467644161,130328854160,16768606487,407526438]
    | 5 => ![1118581480223,95403766021,16738599272,517829401]
    | 7 => ![1207202600563,95858168529,18009772789,490231299]
    | 9 => ![1135073896243,96524676977,16824843553,512515919]
    | 10 => ![1172989204863,99809917560,18802650302,499813115]
    | 12 => ![1045070190562,95403766021,19755285757,543395119]
    | 13 => ![1377888197943,95403766021,16738599272,514250927]
    | 15 => ![1108680468803,95403766021,16738599272,521272227]
    | 16 => ![1184404484723,95403766021,16738599272,514250927]
    | 17 => ![1197915374383,95403766021,16763371210,514250927]
    | 18 => ![1186565790562,96647141897,21405726109,496010847]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 4243301, 4653962, 3001500, 3001500, 3001500, 3001500, 4653962, 4653962, 4653962, 4653962, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102844, 98102844, 98102844, 98102844, 71329163, 126100166, 122531294, 167795870, 182896826],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3206441, 3498839, 3498839, 3402190, 4039485, 2409518, 2409518, 2409518, 2409518, 4039485, 4039485, 4039485, 4039485, 5627106, 3096632, 3196514, 2273679, 2079200]⟩,
⟨49888,95857388526,13930139779,0,0,0,0,[116077121, 116077121, 116077121, 116077121, 116077121, 118391711, 118391711, 131457463, 118391711, 118391711, 119505754, 102676494, 165627380, 165627380, 165627380, 165627380, 102676494, 102676494, 102676494, 102676494, 72709298, 127643218, 124030674, 168063559, 184228944],[3377148, 3377148, 3377148, 3377148, 3377148, 3312369, 3312369, 2960724, 3312369, 3312369, 3281191, 3846225, 2309776, 2309776, 2309776, 2309776, 3846225, 3846225, 3846225, 3846225, 5517287, 3053447, 3154551, 2269223, 2063118]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 115986943, 98325873, 160750531, 160750531, 160750531, 160750531, 98325873, 98325873, 98325873, 98325873, 71586010, 126175411, 122604409, 167845687, 182965717],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3193775, 3460083, 3460083, 3379672, 4030061, 2390956, 2390956, 2390956, 2390956, 4030061, 4030061, 4030061, 4030061, 5606669, 3094526, 3194468, 2272850, 2078369]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 117836642, 105431741, 163314096, 163314096, 163314096, 163314096, 105431741, 105431741, 105431741, 105431741, 72176477, 128572780, 124933927, 167960214, 184143410],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3018584, 3377111, 3377111, 3327904, 3741013, 2348283, 2348283, 2348283, 2348283, 3741013, 3741013, 3741013, 3741013, 5559685, 3027431, 3129272, 2270944, 2064151]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102844, 98102844, 98102844, 98102844, 70184342, 126100166, 126089062, 167573821, 183823613],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 3526770, 4039485, 2492253, 2492253, 2492253, 2492253, 4039485, 4039485, 4039485, 4039485, 5718201, 3096632, 3096943, 2277376, 2068012]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 127832692, 98102844, 177167986, 177167986, 177167986, 177167986, 98102844, 98102844, 98102844, 98102844, 75367455, 126100166, 122531294, 168579132, 182896826],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 3048144, 4039485, 2148364, 2148364, 2148364, 2148364, 4039485, 4039485, 4039485, 4039485, 5312092, 3096632, 3196514, 2260641, 2079200]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 114699324, 98102845, 158965974, 158965974, 158965974, 158965974, 98102845, 98102845, 98102845, 98102845, 71174971, 126100166, 122531294, 167765963, 182896826],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3206441, 3522105, 3522105, 3418916, 4039485, 2420661, 2420661, 2420661, 2420661, 4039485, 4039485, 4039485, 4039485, 5639376, 3096632, 3196514, 2274177, 2079200]⟩,
⟨48940,95402986018,14358104794,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 118393546, 98102844, 164085930, 164085930, 164085930, 164085930, 98102844, 98102844, 98102844, 98102844, 72354255, 126100166, 122531294, 167994695, 182896826],[3447218, 3447218, 3447218, 3447218, 3447218, 3474643, 3474643, 3206441, 3474643, 3474643, 3312318, 4039485, 2335435, 2335435, 2335435, 2335435, 4039485, 4039485, 4039485, 4039485, 5545539, 3096632, 3196514, 2270370, 2079200]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 126100166, 122531294, 168035506, 182896826],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 3293871, 4039485, 2320228, 2320228, 2320228, 2320228, 4039485, 4039485, 4039485, 4039485, 5528796, 3096632, 3196514, 2269690, 2079200]⟩,
⟨50132,96646361894,13759233424,0,0,0,0,[114092813, 114092813, 114092813, 114092813, 114092813, 116996390, 116996390, 129908154, 116996390, 116996390, 118498983, 108495272, 164232059, 164232059, 164232059, 164232059, 108495272, 108495272, 108495272, 108495272, 72387912, 129836286, 128035336, 168001223, 184177352],[3439996, 3439996, 3439996, 3439996, 3439996, 3351420, 3351420, 2994733, 3351420, 3351420, 3309367, 3634540, 2333002, 2333002, 2333002, 2333002, 3634540, 3634540, 3634540, 3634540, 5542860, 2996310, 3042472, 2270261, 2063741]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 111030027, 98102844, 153880560, 153880560, 153880560, 153880560, 98102845, 98102845, 98102845, 98102845, 70003644, 126100166, 122531294, 167538773, 182896826],[3985865, 3985865, 3985865, 3985865, 3985865, 3698850, 3698850, 3311738, 3698850, 3698850, 3546444, 4039485, 2505312, 2505312, 2505312, 2505312, 4039485, 4039485, 4039485, 4039485, 5732579, 3096632, 3196514, 2277959, 2079200]⟩]
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg mn ≤ 109064476965560520 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 ![5000000000000,1490000000000,0,0] 109064476965560520 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_1_0_0 109064476965560520 ≤ 111410719227155462 := by decide +kernel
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
  | none => ![1049733595176,101858777836,17309857633,537009665]
  | some i => match i.val with
    | 1 => ![440467567338,130328854160,16768606487,407526438]
    | 3 => ![440467567338,130328854160,16768606487,407526438]
    | 4 => ![440467567338,130328854160,16768606487,407526438]
    | 5 => ![1071753388956,96514216087,16738599098,524752960]
    | 7 => ![1122591713739,97266254981,17874275125,511021481]
    | 9 => ![1015266607516,96524676977,16824843553,556195008]
    | 10 => ![1172989313739,96694267231,19492170652,499320681]
    | 12 => ![951614513739,96910386443,17539484725,595230829]
    | 13 => ![1377888212616,96514216087,16738599098,514251481]
    | 15 => ![1108680483476,96514216087,16738599098,514251561]
    | 16 => ![1184404499396,96514216087,16738599098,514251481]
    | 17 => ![1197915389056,96514216087,16738599098,514251481]
    | 18 => ![1177696913739,97732250002,18938550741,498228057]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 113994462, 121717335, 165988896, 182393695],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3219295, 2303758, 2085275]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 121717335, 165988896, 182393695],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3219295, 2303758, 2085275]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841801, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 121717335, 165988896, 182393695],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3219295, 2303758, 2085275]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095931, 122176627, 113095932, 113095932, 84892811, 91816083, 117656041, 117656041, 117656041, 117656041, 91816083, 91816083, 91816083, 91816083, 66542346, 117995249, 121717335, 167189277, 182393695],[3830309, 3830309, 3830309, 3830309, 3830309, 3474643, 3474643, 3206441, 3474643, 3474643, 4696983, 4328855, 3332959, 3332959, 3332959, 3332959, 4328855, 4328855, 4328855, 4328855, 6045009, 3323465, 3219295, 2283777, 2085275]⟩,
⟨49888,97265474978,13625080471,0,0,0,0,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 87372969, 95902331, 121093382, 121093382, 121093382, 121093382, 95902331, 95902331, 95902331, 95902331, 67334071, 118507061, 123056930, 167342839, 183514286],[3653788, 3653788, 3653788, 3653788, 3653788, 3245767, 3245767, 2982434, 3245767, 3245767, 4553172, 4132467, 3236757, 3236757, 3236757, 3236757, 4132467, 4132467, 4132467, 4132467, 5973176, 3309141, 3181803, 2281220, 2071746]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 82137095, 91892181, 113836793, 113836793, 113836793, 113836793, 91892181, 91892181, 91892181, 91892181, 65662655, 117426572, 121790450, 167018653, 182462586],[4059813, 4059813, 4059813, 4059813, 4059813, 3460083, 3460083, 3193775, 3460083, 3460083, 4860810, 4325013, 3448894, 3448894, 3448894, 3448894, 4325013, 4325013, 4325013, 4325013, 6124823, 3339381, 3217249, 2286617, 2084443]⟩,
⟨58946,96693487228,19491124296,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116198145, 116198145, 137883425, 116198145, 116198145, 89831621, 93125876, 124500917, 124500917, 124500917, 124500917, 93125876, 93125876, 93125876, 93125876, 68118931, 119014435, 124933082, 167495070, 183640280],[3485367, 3485367, 3485367, 3485367, 3485367, 3373761, 3373761, 2819670, 3373761, 3373761, 4429043, 4262728, 3141390, 3141390, 3141390, 3141390, 4262728, 4262728, 4262728, 4262728, 5901967, 3294941, 3129295, 2278686, 2070225]⟩,
⟨51784,96909606440,14262818099,0,0,0,0,[91501327, 91501327, 91501327, 91501327, 91501327, 109211118, 109211118, 121263696, 109211118, 109211118, 79031797, 94698049, 109533048, 109533048, 109533048, 109533048, 94698049, 94698049, 94698049, 94698049, 64671370, 116785755, 122662130, 166826385, 183086843],[4344746, 4344746, 4344746, 4344746, 4344746, 3609660, 3609660, 3231991, 3609660, 3609660, 5058722, 4183354, 3598471, 3598471, 3598471, 3598471, 4183354, 4183354, 4183354, 4183354, 6225330, 3357315, 3192853, 2289817, 2076906]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 99827671, 91816083, 138354808, 138354808, 138354808, 138354808, 91816083, 91816083, 91816083, 91816083, 71309909, 121077246, 121717335, 168113988, 182393695],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 3966602, 4328855, 2809323, 2809323, 2809323, 2809323, 4328855, 4328855, 4328855, 4328855, 5628638, 3237209, 3219295, 2268384, 2085275]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095932, 113095932, 122176627, 113095932, 113095932, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 118367010, 121717335, 167300819, 182393695],[3700277, 3700277, 3700277, 3700277, 3700277, 3474643, 3474643, 3206441, 3474643, 3474643, 4589885, 4328855, 3263082, 3263082, 3263082, 3263082, 4328855, 4328855, 4328855, 4328855, 5992833, 3313061, 3219295, 2281920, 2085275]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095932, 113095932, 122176627, 113095932, 113095932, 90388526, 91816083, 125272752, 125272752, 125272752, 125272752, 91816083, 91816083, 91816083, 91816083, 68296709, 119129359, 121717335, 167529551, 182393695],[3447218, 3447218, 3447218, 3447218, 3447218, 3474643, 3474643, 3206441, 3474643, 3474643, 4400927, 4328855, 3119789, 3119789, 3119789, 3119789, 4328855, 4328855, 4328855, 4328855, 5885837, 3291725, 3219295, 2278112, 2085275]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816083, 91816083, 91816083, 68507118, 119265379, 121717335, 167570362, 182393695],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 4367650, 4328855, 3094222, 3094222, 3094222, 3094222, 4328855, 4328855, 4328855, 4328855, 5866747, 3287918, 3219295, 2277433, 2085275]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 90061294, 97667300, 124819229, 124819229, 124819229, 124819229, 97667300, 97667300, 97667300, 97667300, 68192248, 119061831, 124311972, 167509290, 183652049],[3469634, 3469634, 3469634, 3469634, 3469634, 3141492, 3141492, 2811912, 3141492, 3141492, 4417448, 4057889, 3132482, 3132482, 3132482, 3132482, 4057889, 4057889, 4057889, 4057889, 5895315, 3293615, 3146678, 2278450, 2070083]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 83818578, 93784950, 116167222, 116167222, 116167222, 116167222, 93784950, 93784950, 93784950, 93784950, 66199425, 117773567, 122362789, 167122764, 183001856],[3919774, 3919774, 3919774, 3919774, 3919774, 3383636, 3383636, 3094626, 3383636, 3383636, 4760846, 4229454, 3374626, 3374626, 3374626, 3374626, 4229454, 4229454, 4229454, 4229454, 6076122, 3329669, 3201230, 2284884, 2077932]⟩]
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg mn ≤ 107140760632845144 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 ![5000000000000,1490000000000,0,0] 107140760632845144 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_8_0_0 107140760632845144 ≤ 109515603903456556 := by decide +kernel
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
  | none => ![761162348897,90358433672,17609045931,611118587]
  | some i => match i.val with
    | 1 => ![440467567339,126471894021,17639053319,406863627]
    | 3 => ![440467567339,126471894021,17639053319,406863627]
    | 4 => ![440467567339,126471894021,17639053319,406863627]
    | 5 => ![757043962497,90229549585,17609045931,616725715]
    | 7 => ![940694200537,93905638151,18348751431,540906158]
    | 9 => ![729647092197,92689783491,17633288597,634730951]
    | 10 => ![828644011440,96821824019,19463941232,566002859]
    | 12 => ![687904067857,89736943548,19312754959,668075499]
    | 13 => ![1038634990937,91496531297,17609045931,561608382]
    | 15 => ![840442942397,91496531297,17609045931,561608382]
    | 16 => ![664404435877,90617429903,17609045931,688613073]
    | 17 => ![835221464077,91496531297,17633818042,561608638]
    | 18 => ![681565611440,89691713118,20038584447,673138579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353501, 113994462, 121035499, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3238377, 2303758, 2085275]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 121035499, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3238377, 2303758, 2085275]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 113994462, 121035499, 165988896, 182393695],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 6584248, 5401743, 2900644, 2900644, 2900644, 2900644, 5401743, 5401743, 5401743, 5401743, 6686174, 3443414, 3238377, 2303758, 2085275]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 116878265, 121035499, 166854141, 182393695],[4245750, 4245750, 4245750, 4245750, 4245750, 4167061, 4167061, 5500241, 3796962, 3796962, 5322813, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6210644, 3354726, 3238377, 2289355, 2085275]⟩,
⟨49888,93904858148,14353151850,0,0,0,0,[116135011, 116135011, 116135011, 116135011, 116135011, 115173299, 115173299, 86711066, 123475667, 123475667, 84171816, 80546012, 151295887, 151295887, 151295887, 151295887, 80546012, 80546012, 80546012, 80546012, 67674533, 118727153, 121907792, 167408875, 183215590],[3375528, 3375528, 3375528, 3375528, 3375528, 3402443, 3402443, 4588889, 3170084, 3170084, 4739846, 4955399, 2548337, 2548337, 2548337, 2548337, 4955399, 4955399, 4955399, 4955399, 5942287, 3302981, 3213964, 2280121, 2075352]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 64387811, 116602448, 121035499, 166771386, 182393695],[4416512, 4416512, 4416512, 4416512, 4416512, 4288718, 4288718, 5663905, 3920723, 3920723, 5424465, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6254428, 3362446, 3238377, 2290733, 2085275]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 117599094, 123191486, 167070416, 183288815],[3862064, 3862064, 3862064, 3862064, 3862064, 3824339, 3824339, 5109398, 3530220, 3530220, 5081289, 4722610, 2425902, 2425902, 2425902, 2425902, 4722610, 4722610, 4722610, 4722610, 6100610, 3334552, 3178038, 2285755, 2074468]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 116182202, 123044944, 166645297, 182936965],[4694988, 4694988, 4694988, 4694988, 4694988, 4514019, 4514018, 5936997, 4109289, 4109289, 5586507, 4749185, 2446293, 2446293, 2446293, 2446293, 4749185, 4749185, 4749185, 4749185, 6321139, 3374207, 3182139, 2292832, 2078716]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 119713168, 121035499, 167704715, 182393695],[3037123, 3037123, 3037123, 3037123, 3037123, 3794625, 3794625, 4215366, 3295980, 3295980, 4473559, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 5803899, 3275386, 3238377, 2275197, 2085275]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 117717879, 121035499, 167106056, 182393695],[3800512, 3800512, 3800512, 3800512, 3800512, 3794625, 3794625, 5048150, 3486381, 3486381, 5041489, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6083938, 3331228, 3238377, 2285162, 2085275]⟩,
⟨48940,90616649900,15353715437,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 115945621, 121035499, 166574314, 182393695],[4867463, 4867463, 4867463, 4867463, 4867463, 4652786, 4652786, 6097065, 4221696, 4221696, 5677730, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6358695, 3380828, 3238377, 2294013, 2085275]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 117665314, 121035499, 167090284, 182393695],[3827750, 3827750, 3827750, 3827750, 3827750, 3794625, 3794625, 5075254, 3505780, 3505780, 5059101, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6091316, 3332699, 3238377, 2285424, 2085275]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 116118390, 123900875, 166626151, 182921119],[4741509, 4741509, 4741509, 4741509, 4741509, 4548229, 4548229, 5980171, 4137922, 4137922, 5611112, 4593968, 2457573, 2457573, 2457573, 2457573, 4593968, 4593968, 4593968, 4593968, 6331269, 3375993, 3158184, 2293150, 2078907]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 75413317, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64878612, 116919726, 121035499, 166866581, 182393695],[4220081, 4220081, 4220081, 4220081, 4220081, 4129175, 4129175, 5475639, 3780951, 3780951, 5308920, 5138003, 2634967, 2634967, 2634967, 2634967, 5138003, 5138003, 5138003, 5138003, 6204063, 3353566, 3238377, 2289148, 2085275]⟩]
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg mn ≤ 100893290279434757 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 ![5000000000000,1490000000000,0,0] 100893290279434757 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_15_0_0 100893290279434757 ≤ 103239532541029699 := by decide +kernel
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
  | none => ![749432547363,100161276492,17631702860,612878603]
  | some i => match i.val with
    | 1 => ![440467644161,126477461313,17637796881,406863627]
    | 3 => ![440467644161,126477461313,17637796881,406863627]
    | 4 => ![440467644161,126477461313,17637796881,406863627]
    | 5 => ![757043947823,91502171159,17607789665,607789919]
    | 7 => ![932390538943,93929151075,18384975665,539611784]
    | 9 => ![720550210843,92695743459,17632032159,634730951]
    | 10 => ![828644088262,98623087374,19065306081,560177017]
    | 12 => ![678807288262,91502171159,19116186887,668075499]
    | 13 => ![1032167057043,91502171159,17607789665,561362984]
    | 15 => ![835312159843,91502171159,17607789665,561362984]
    | 16 => ![655307554523,92470590832,17607789665,689060169]
    | 17 => ![835221780463,91502171159,17632561604,561362984]
    | 18 => ![672468888262,91502171159,20575712759,673138579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126476681310,17636721169,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 65889449, 65889449, 51418412, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 6104246, 6104246, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,126476681310,17636721169,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098201, 65889449, 65889449, 51418412, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 6104246, 6104246, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨66736,126476681310,17636721169,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 65889449, 65889449, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 6104246, 6104246, 7881696, 5476707, 5476707, 4528291, 4961217, 2434963, 2434963, 2434963, 2434963, 4961217, 4961217, 4961217, 4961217, 6252044, 3096632, 3196514, 2296015, 2079200]⟩,
⟨53888,91501391156,17072346823,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 96512506, 96512506, 72923522, 103842346, 103842346, 101840245, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68872021, 126100166, 122531294, 167319285, 182896826],[4245750, 4245750, 4245750, 4245750, 4245750, 4106684, 4106684, 5500241, 3796962, 3796962, 3881561, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5833639, 3096632, 3196514, 2281613, 2079200]⟩,
⟨49888,93928371072,14348057819,0,0,0,0,[115109873, 115109873, 115109873, 115109873, 115109873, 115258119, 115258119, 86087671, 122587960, 122587960, 110394566, 86967597, 163358054, 163358054, 163358054, 163358054, 86967597, 86967597, 86967597, 86967597, 71602764, 127043353, 123447787, 167848937, 183760366],[3404648, 3404648, 3404648, 3404648, 3404648, 3400069, 3400069, 4625949, 3194929, 3194929, 3568529, 4573638, 2347551, 2347551, 2347551, 2347551, 4573638, 4573638, 4573638, 4573638, 5605336, 3070235, 3170864, 2272796, 2068775]⟩,
⟨53272,92694963456,17630999457,0,0,0,0,[88956738, 88956738, 88956738, 88956738, 88956738, 92611081, 92611081, 70183738, 99940922, 99940922, 100059880, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68303686, 126100166, 122531294, 167209052, 182896826],[4473213, 4473213, 4473213, 4473213, 4473213, 4288718, 4288718, 5718249, 3961817, 3961817, 3956790, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5885204, 3096632, 3196514, 2283447, 2079200]⟩,
⟨58946,98622307371,19064259725,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104166983, 104166983, 78298896, 111496824, 111496824, 105333268, 89319082, 167775032, 167775032, 167775032, 167775032, 89319082, 89319082, 89319082, 89319082, 69987077, 127836694, 124218674, 167535560, 183791946],[3862064, 3862064, 3862064, 3862064, 3862064, 3784970, 3784970, 5109398, 3530220, 3530220, 3744436, 4454920, 2274026, 2274026, 2274026, 2274026, 4454920, 4454920, 4454920, 4454920, 5733898, 3048032, 3149290, 2278012, 2068394]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[83803278, 83803278, 83803278, 83803278, 83803278, 88148495, 88148496, 67049877, 95478336, 95478336, 98023436, 89598937, 168300706, 168300706, 168300706, 168300706, 89598937, 89598937, 89598937, 89598937, 67653604, 126100166, 124310419, 167082963, 183417354],[4761756, 4761756, 4761756, 4761756, 4761756, 4514019, 4514018, 5998961, 4150383, 4150383, 4042840, 4440791, 2265276, 2265276, 2265276, 2265276, 4440791, 4440791, 4440791, 4440791, 5944185, 3096632, 3146722, 2285546, 2072916]⟩,
⟨46746,91501391156,12804660674,0,0,0,0,[127427973, 127427973, 127427973, 127427973, 127427973, 103936882, 103936882, 93578407, 118968840, 118968840, 115262193, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73156626, 126100166, 122531294, 168150322, 182896826],[3059471, 3059471, 3059471, 3059471, 3059471, 3792967, 3792967, 4239881, 3296217, 3296217, 3399955, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5481693, 3096632, 3196514, 2267779, 2079200]⟩,
⟨49416,91501391156,14683939510,0,0,0,0,[103124881, 103124881, 103124881, 103124881, 103124881, 103936882, 103936882, 78799500, 112209679, 112209679, 105658571, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70090921, 126100166, 122531294, 167555702, 182896826],[3827278, 3827278, 3827278, 3827278, 3827278, 3792967, 3792967, 5074784, 3505445, 3505445, 3733130, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5725635, 3096632, 3196514, 2277677, 2079200]⟩,
⟨48940,92427107941,14977120219,0,0,0,0,[80902094, 80902094, 80902094, 80902094, 80902094, 85636245, 85636245, 65285644, 92966086, 92966086, 96877003, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67287635, 126100166, 122531294, 167011980, 182896826],[4934230, 4934230, 4934230, 4934230, 4934230, 4652786, 4652786, 6162293, 4270795, 4270795, 4091283, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5977390, 3096632, 3196514, 2286728, 2079200]⟩,
⟨54848,91501391156,17631535400,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 78792714, 112200015, 112200015, 105654161, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70089513, 126100166, 122531294, 167555429, 182896826],[3827750, 3827750, 3827750, 3827750, 3827750, 3792967, 3792967, 5075254, 3505780, 3505780, 3733283, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5725747, 3096632, 3196514, 2277682, 2079200]⟩,
⟨50132,91501391156,14881394813,0,0,0,0,[83020754, 83020754, 83020754, 83020754, 83020754, 87470877, 87470877, 66574018, 94800718, 94800718, 97714214, 89465158, 178162366, 178162366, 178162366, 178162366, 89465158, 89465158, 89465158, 89465158, 67554893, 126100166, 126031558, 167063817, 183401508],[4808277, 4808277, 4808277, 4808277, 4808277, 4548229, 4548229, 6042136, 4179016, 4179016, 4055906, 4447545, 2136359, 2136359, 2136359, 2136359, 4447545, 4447545, 4447545, 4447545, 5953141, 3096632, 3098552, 2285865, 2073108]⟩,
⟨51867,100160496489,17630649295,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 95698805, 95698805, 72352099, 103028646, 103028646, 101468924, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68753486, 126100166, 122531294, 167296294, 182896826],[4293191, 4293191, 4293191, 4293191, 4293191, 4141067, 4141067, 5545710, 3831345, 3831345, 3897251, 4739837, 2434963, 2434963, 2434963, 2434963, 4739837, 4739837, 4739837, 4739837, 5844394, 3096632, 3196514, 2281995, 2079200]⟩]
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg mn ≤ 104693554860046832 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 ![5000000000000,1490000000000,0,0] 104693554860046832 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_6_0_0 104693554860046832 ≤ 107068398130658244 := by decide +kernel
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
  | none => ![1049733580504,101858777836,17309857633,537009665]
  | some i => match i.val with
    | 1 => ![440467644162,130328854160,16768606487,407526438]
    | 3 => ![440467644162,130328854160,16768606487,407526438]
    | 4 => ![440467644162,130328854160,16768606487,407526438]
    | 5 => ![1071753374284,96514216087,16738599272,524752960]
    | 7 => ![1122748201384,97640163488,17870234157,500497932]
    | 9 => ![1015266592844,96524676977,16824843553,556195008]
    | 10 => ![1172989204864,99484474213,18874673728,477495906]
    | 12 => ![1012486190563,96514216087,17499393572,557742834]
    | 13 => ![1377888197944,96514216087,16738599272,514251374]
    | 15 => ![1108680468804,96514216087,16738599272,514251374]
    | 16 => ![1153356684744,96820039969,17046049172,507502142]
    | 17 => ![1197915374384,96514216087,16738599272,514251374]
    | 18 => ![1183629804324,97500264764,18999572285,472627778]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4397080, 4397080, 3940371, 4397080, 4397080, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003235, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095932, 122176627, 113095932, 113095932, 139630090, 103503336, 193518430, 193518430, 193518430, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 133850054, 130061845, 167654421, 182896826],[3830309, 3830309, 3830309, 3830309, 3830309, 3474643, 3474643, 3206441, 3474643, 3474643, 2781330, 3811287, 1950967, 1950967, 1950967, 1950967, 3811287, 3811287, 3811287, 3811287, 5478908, 2908205, 2991359, 2276034, 2079200]⟩,
⟨49888,97639383485,13544073890,0,0,0,0,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 135223763, 131396675, 167808456, 184017808],[3653265, 3653265, 3653265, 3653265, 3653265, 3246532, 3246532, 2983082, 3246532, 3246532, 2726721, 3666522, 1909341, 1909341, 1909341, 1909341, 3666522, 3666522, 3666522, 3666522, 5415716, 2878051, 2962059, 2273470, 2065667]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 133862817, 130134961, 167483797, 182965717],[4059813, 4059813, 4059813, 4059813, 4059813, 3460083, 3460083, 3193775, 3460083, 3460083, 2841819, 3806948, 1997077, 1997077, 1997077, 1997077, 3806948, 3806948, 3806948, 3806948, 5548906, 2907925, 2989754, 2278874, 2078369]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 136410075, 132549412, 167960214, 184143410],[3485367, 3485367, 3485367, 3485367, 3485367, 3150400, 3150400, 2826459, 3150400, 3150400, 2672919, 3602041, 1868330, 1868330, 1868330, 1868330, 3602041, 3602041, 3602041, 3602041, 5353526, 2852011, 2936755, 2270944, 2064151]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388, 97354388, 97354388, 97354388, 97354388, 113095931, 113095931, 125833654, 113095931, 113095931, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 133850054, 130959009, 167475398, 183742153],[4071111, 4071111, 4071111, 4071111, 4071111, 3474643, 3474643, 3104091, 3474643, 3474643, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5552352, 2908205, 2971666, 2279014, 2068995]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095932, 122176627, 113095931, 113095931, 154564950, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 133850054, 130061845, 168579132, 182896826],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 2493920, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5132887, 2908205, 2991359, 2260641, 2079200]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 133850054, 130061845, 167765963, 182896826],[3700277, 3700277, 3700277, 3700277, 3700277, 3474643, 3474643, 3206441, 3474643, 3474643, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 2908205, 2991359, 2274177, 2079200]⟩,
⟨48940,96819259966,14063504210,0,0,0,0,[110899640, 110899640, 110899640, 110899640, 110899640, 115173299, 115173299, 124420790, 115173299, 115173299, 143611132, 104609273, 196495796, 196495796, 196495796, 196495796, 104609273, 104609273, 104609273, 104609273, 74462467, 134223174, 130424405, 167900912, 183238437],[3550975, 3550975, 3550975, 3550975, 3550975, 3402443, 3402443, 3143633, 3402443, 3402443, 2693943, 3769598, 1915022, 1915022, 1915022, 1915022, 3769598, 3769598, 3769598, 3769598, 5377786, 2900015, 2983400, 2271931, 2075076]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503336, 103503336, 75156396, 133850054, 130061845, 168035506, 182896826],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 2908205, 2991359, 2269690, 2079200]⟩,
⟨50132,97499484761,13573160152,0,0,0,0,[113810504, 113810504, 113810504, 113810504, 113810504, 122642469, 122642469, 138682273, 122642469, 122642469, 145088006, 109823263, 201082755, 201082755, 201082755, 201082755, 109823263, 109823263, 109823263, 109823263, 74933921, 135053080, 132728442, 167992355, 184170012],[3449808, 3449808, 3449808, 3449808, 3449808, 3193403, 3193403, 2802135, 3193403, 3193403, 2661525, 3588385, 1859644, 1859644, 1859644, 1859644, 3588385, 3588385, 3588385, 3588385, 5342068, 2881798, 2932825, 2270409, 2063829]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 134514308, 130707300, 167587908, 183504987],[3919774, 3919774, 3919774, 3919774, 3919774, 3383636, 3383636, 3094626, 3383636, 3383636, 2804910, 3760231, 1968942, 1968942, 1968942, 1968942, 3760231, 3760231, 3760231, 3760231, 5506195, 2893624, 2977191, 2277141, 2071858]⟩]
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg mn ≤ 111747767374602082 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 ![5000000000000,1490000000000,0,0] 111747767374602082 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_0_0_0 111747767374602082 ≤ 114122610645213494 := by decide +kernel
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
  | none => ![1033466947403,95403766021,16738599272,547430487]
  | some i => match i.val with
    | 1 => ![440467644162,130328854160,16768606487,407526438]
    | 3 => ![440467644162,130328854160,16768606487,407526438]
    | 4 => ![440467644162,130328854160,16768606487,407526438]
    | 5 => ![1118581480223,95403766021,16738599272,517829413]
    | 7 => ![1197802990562,96910079924,18252623717,492863775]
    | 9 => ![1135073896243,96524676977,16824843553,512890333]
    | 10 => ![1172989204863,99809917560,18802650302,499813115]
    | 12 => ![1045070190562,95403766021,19755286141,543395119]
    | 13 => ![1377888197943,95403766021,16738599272,514251373]
    | 15 => ![1108680468803,95403766021,16738599272,521272227]
    | 16 => ![1172233394883,95523653935,16859124572,511605613]
    | 17 => ![1197915374383,95403766021,16763371210,514251373]
    | 18 => ![1206824990562,95854973845,18733355405,490341025]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841801, 64841801, 64841801, 64841801, 64841801, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,130328074157,16767530775,135946601,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,130328074157,16767530775,135946601,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 3260559, 4369199, 2292769, 2292769, 2292769, 2292769, 4369199, 4369199, 4369199, 4369199, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73920895, 133850054, 130061845, 167795870, 182896826],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3206441, 3498839, 3498839, 2731183, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5420879, 2908205, 2991359, 2273679, 2079200]⟩,
⟨49888,96909299921,13702245134,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 117756164, 117756164, 130751776, 117756164, 117756164, 145779443, 108950549, 202041043, 202041043, 202041043, 202041043, 108950549, 108950549, 108950549, 108950549, 75154644, 135687828, 131847606, 168035166, 184205445],[3402443, 3402443, 3402443, 3402443, 3402443, 3330156, 3330156, 2976214, 3330156, 3330156, 2646347, 3618716, 1848075, 1848075, 1848075, 1848075, 3618716, 3618716, 3618716, 3618716, 5326806, 2867865, 2952160, 2269696, 2063402]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 133925299, 130134961, 167845687, 182965717],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3193775, 3460083, 3460083, 2713522, 3801863, 1935044, 1935044, 1935044, 1935044, 3801863, 3801863, 3801863, 3801863, 5400442, 2906554, 2989754, 2272850, 2078369]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 136322668, 132464479, 167960214, 184143410],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3018584, 3377111, 3377111, 2672919, 3602041, 1868330, 1868330, 1868330, 1868330, 3602041, 3602041, 3602041, 3602041, 5353526, 2853930, 2938620, 2270944, 2064151]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 133850055, 133619614, 167573821, 183823613],[3938723, 3938723, 3938723, 3938723, 3938723, 3671584, 3671584, 3287359, 3671584, 3671584, 2809904, 3766216, 1972748, 1972748, 1972748, 1972748, 3766216, 3766216, 3766216, 3766216, 5511974, 2908205, 2913264, 2277376, 2068012]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 133850054, 130061845, 168579132, 182896826],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 2493920, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5132887, 2908205, 2991359, 2260641, 2079200]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 133850054, 130061845, 167765963, 182896826],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3206441, 3522105, 3522105, 2741786, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5433148, 2908205, 2991359, 2274177, 2079200]⟩,
⟨48940,95522873932,14333166787,0,0,0,0,[112714692, 112714692, 112714692, 112714692, 112714692, 113910293, 113910293, 123056375, 113910293, 113910293, 144532028, 103936882, 195232791, 195232791, 195232791, 195232791, 103936882, 103936882, 103936882, 103936882, 74756439, 133996323, 130203975, 167957931, 183030743],[3487893, 3487893, 3487893, 3487893, 3487893, 3446339, 3446339, 3181819, 3446339, 3446339, 2673729, 3792967, 1930270, 1930270, 1930270, 1930270, 3792967, 3792967, 3792967, 3792967, 5354394, 2904995, 2988239, 2270982, 2077584]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 122176627, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 133850054, 130061845, 168035506, 182896826],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 2646227, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5326685, 2908205, 2991359, 2269690, 2079200]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 134400549, 132414507, 168062418, 184228000],[3378165, 3378165, 3378165, 3378165, 3378165, 3313084, 3313084, 2961347, 3313084, 3313084, 2636686, 3558616, 1840710, 1840710, 1840710, 1840710, 3558616, 3558616, 3558616, 3558616, 5317091, 2896122, 2939716, 2269242, 2063129]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503336, 190929770, 190929770, 190929770, 190929770, 103503337, 103503337, 103503337, 103503337, 72595376, 133850054, 130061845, 167538773, 182896826],[3985865, 3985865, 3985865, 3985865, 3985865, 3698850, 3698850, 3311738, 3698850, 3698850, 2822329, 3811287, 1982220, 1982220, 1982220, 1982220, 3811287, 3811287, 3811287, 3811287, 5526352, 2908205, 2991359, 2277959, 2079200]⟩]
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg mn ≤ 110956876386523156 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 ![5000000000000,1490000000000,0,0] 110956876386523156 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_1_0_0 110956876386523156 ≤ 113303118648118098 := by decide +kernel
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
  | none => ![749432547364,104725915549,16766250058,588167794]
  | some i => match i.val with
    | 1 => ![440467644162,132967866176,16173028735,406863627]
    | 3 => ![440467644162,132967866176,16173028735,406863627]
    | 4 => ![440467644162,132967866176,16173028735,406863627]
    | 5 => ![757043947824,98077176948,16143021520,581668377]
    | 7 => ![871453288263,99661452988,17735422853,502259266]
    | 9 => ![716308008004,98968774708,16309596205,616453362]
    | 10 => ![828643949324,109208494804,16722663915,529103395]
    | 12 => ![716308088263,98077176948,16860971189,616453362]
    | 13 => ![1027914922404,98077176948,16143021520,534950803]
    | 15 => ![830550523864,98077176948,16143021520,534950803]
    | 16 => ![716308008004,98077176948,16143021520,616453362]
    | 17 => ![835221780464,98077176948,16167793458,534950803]
    | 18 => ![716308088263,98077176948,19119491141,616453362]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,132967086173,16171953023,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 94268128, 94268128, 104671593, 94268128, 94268128, 124751606, 94429780, 172897798, 172897798, 172897798, 172897798, 94429780, 94429780, 94429780, 94429780, 67002779, 133850054, 130061845, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 4205060, 4205060, 3767432, 4205060, 4205060, 3134374, 4196898, 2199917, 2199917, 2199917, 2199917, 4196898, 4196898, 4196898, 4196898, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,132967086173,16171953023,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 94268128, 94268128, 104671593, 94268128, 94268128, 124751606, 94429780, 172897798, 172897798, 172897798, 172897798, 94429780, 94429780, 94429780, 94429780, 67002779, 133850054, 130061845, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 4205060, 4205060, 3767432, 4205060, 4205060, 3134374, 4196898, 2199917, 2199917, 2199917, 2199917, 4196898, 4196898, 4196898, 4196898, 6003234, 2908205, 2991359, 2296015, 2079200]⟩,
⟨66736,132967086173,16171953023,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 94268128, 94268128, 104671593, 94268128, 94268128, 124751606, 94429780, 172897798, 172897798, 172897798, 172897798, 94429780, 94429780, 94429780, 94429780, 67002778, 133850054, 130061845, 166454040, 182896826],[6949780, 6949780, 6949780, 6949780, 6949780, 4205060, 4205060, 3767432, 4205060, 4205060, 3134374, 4196898, 2199917, 2199917, 2199917, 2199917, 4196898, 4196898, 4196898, 4196898, 6003235, 2908205, 2991359, 2296015, 2079200]⟩,
⟨53888,98076396945,15613784695,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 109071757, 109071757, 117829344, 109071757, 109071757, 138726046, 103503336, 192265483, 192265483, 192265483, 192265483, 103503336, 103503336, 103503336, 103503336, 71463753, 133850055, 130061845, 167319285, 182896826],[4245750, 4245750, 4245750, 4245750, 4245750, 3614504, 3614504, 3328108, 3614504, 3614504, 2801174, 3811287, 1966094, 1966094, 1966094, 1966094, 3811287, 3811287, 3811287, 3811287, 5616397, 2908205, 2991359, 2281613, 2079200]⟩,
⟨49888,99660672985,13106165283,0,0,0,0,[107586736, 107586736, 107586736, 107586736, 107586736, 119833257, 119833257, 129454905, 119833257, 119833257, 144307521, 109232480, 200001052, 200001052, 200001052, 200001052, 109232480, 109232480, 109232480, 109232480, 73245492, 135782945, 131940032, 167664869, 183898969],[3666116, 3666116, 3666116, 3666116, 3666116, 3272025, 3272025, 3004682, 3272025, 3272025, 2678657, 3608918, 1872703, 1872703, 1872703, 1872703, 3608918, 3608918, 3608918, 3608918, 5474622, 2865777, 2950131, 2275860, 2067102]⟩,
⟨53272,98967994705,16308563503,0,0,0,0,[88433006, 88433006, 88433006, 88433006, 88433006, 110033461, 110033461, 118868265, 110033461, 110033461, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 134022788, 130229690, 167196238, 183054973],[4499655, 4499655, 4499655, 4499655, 4499655, 3581079, 3581079, 3299032, 3581079, 3581079, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5666877, 2904414, 2987675, 2283661, 2077291]⟩,
⟨58946,109207714801,16721617559,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112808411, 112808411, 121866020, 112808411, 112808411, 142219069, 105492634, 197106591, 197106591, 197106591, 197106591, 105492634, 105492634, 105492634, 105492634, 72578809, 134521201, 130713997, 167535560, 183511298],[3862064, 3862064, 3862064, 3862064, 3862064, 3484635, 3484635, 3215134, 3484635, 3484635, 2724500, 3738897, 1907648, 1907648, 1907648, 1907648, 3738897, 3738897, 3738897, 3738897, 5527671, 2893473, 2977044, 2278012, 2071782]⟩,
⟨51784,98076396945,14002482281,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 109071758, 109071758, 123072046, 109071758, 109071758, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 133850055, 130908839, 167196238, 183511106],[4499655, 4499655, 4499655, 4499655, 4499655, 3614504, 3614504, 3181380, 3614504, 3614504, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5666877, 2908205, 2972767, 2283661, 2071784]⟩,
⟨46746,98076396945,11387153614,0,0,0,0,[117829344, 117829344, 117829344, 117829344, 117829344, 109071757, 109071758, 117829344, 109071758, 109071758, 151940553, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75682138, 133850054, 130061845, 168137478, 182896826],[3328108, 3328108, 3328108, 3328108, 3328108, 3614504, 3614504, 3328108, 3614504, 3614504, 2537606, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5290333, 2908205, 2991359, 2267993, 2079200]⟩,
⟨49416,98076396945,13267689178,0,0,0,0,[102537057, 102537057, 102537057, 102537057, 102537057, 109071758, 109071757, 117829344, 109071757, 109071757, 142312087, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72608502, 133850055, 130061845, 167541319, 182896826],[3852117, 3852117, 3852117, 3852117, 3852117, 3614504, 3614504, 3328108, 3614504, 3614504, 2722458, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5525308, 2908205, 2991359, 2277917, 2079200]⟩,
⟨48940,98076396945,13802005869,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 109071757, 109071757, 117829344, 109071757, 109071757, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 133850054, 130061845, 167196238, 182896826],[4499655, 4499655, 4499655, 4499655, 4499655, 3614504, 3614504, 3328108, 3614504, 3614504, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5666877, 2908205, 2991359, 2283661, 2079200]⟩,
⟨54848,98076396945,16166767254,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 117829344, 109071757, 109071757, 142539962, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 133850054, 130061845, 167555429, 182896826],[3827750, 3827750, 3827750, 3827750, 3827750, 3614504, 3614504, 3328108, 3614504, 3614504, 2717456, 3811287, 1940102, 1940102, 1940102, 1940102, 3811287, 3811287, 3811287, 3811287, 5519520, 2908205, 2991359, 2277682, 2079200]⟩,
⟨50132,98076396945,13447330753,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 109071757, 109071757, 123118434, 109071757, 109071757, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 133850055, 133572188, 167196238, 183511106],[4499655, 4499655, 4499655, 4499655, 4499655, 3614504, 3614504, 3180082, 3614504, 3614504, 2844797, 3811287, 1999346, 1999346, 1999346, 1999346, 3811287, 3811287, 3811287, 3811287, 5666877, 2908205, 2914305, 2283661, 2071784]⟩,
⟨51867,104725135546,16765196493,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 113121185, 113121185, 122203908, 113121185, 113121185, 138354725, 104726556, 191750855, 191750855, 191750855, 191750855, 104726556, 104726556, 104726556, 104726556, 71345218, 134577379, 130768585, 167296294, 183562732],[4293191, 4293191, 4293191, 4293191, 4293191, 3473765, 3473765, 3205677, 3473765, 3473765, 2809325, 3765522, 1972307, 1972307, 1972307, 1972307, 3765522, 3765522, 3765522, 3765522, 5625829, 2892240, 2975846, 2281995, 2071161]⟩]
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg mn ≤ 109832364749583938 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 ![5000000000000,1490000000000,0,0] 109832364749583938 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_2_0_0 109832364749583938 ≤ 112207208020195350 := by decide +kernel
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
  | none => ![1452973609557,119573284664,18399307206,505469471]
  | some i => match i.val with
    | 1 => ![440467389574,127883484004,17320482739,406356235]
    | 3 => ![415725016997,127883484004,17320482739,430885918]
    | 4 => ![415725016997,127883484004,17320482739,430885918]
    | 5 => ![1397627660877,104586088102,17290475350,518318927]
    | 7 => ![1405530394137,104586088102,17290475350,516484703]
    | 9 => ![1295880011537,104586088102,17596282750,541942183]
    | 10 => ![1529516336857,105065197599,17639611402,487698767]
    | 12 => ![1365811295840,104982258457,18366702550,525706087]
    | 13 => ![1821676124737,104586088102,17290475350,503562987]
    | 15 => ![1461173303637,104586088102,17290475350,503566031]
    | 16 => ![1677107850757,105714641697,18381499450,466190095]
    | 17 => ![1577562081477,104586088102,17290475350,503562987]
    | 18 => ![1682566895840,108588438490,21382034989,452164911]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 114243557, 123368868, 166063633, 182393695],[5495874, 5495874, 5495874, 5495874, 5495874, 4542969, 4542969, 4075949, 4542969, 4542969, 6029552, 4940804, 4296367, 4296367, 4296367, 4296367, 4940804, 4940804, 4940804, 4940804, 6641769, 3434757, 3173073, 2302514, 2085275]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 123368868, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3173073, 2303758, 2085275]⟩,
⟨66736,127882704001,17319407027,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 123368868, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4636978, 4636978, 4154440, 4636978, 4636978, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3173073, 2303758, 2085275]⟩,
⟨53888,104585308099,14169884628,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204921, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816083, 91816083, 91816083, 68298113, 119130267, 123368868, 167529824, 182393695],[3519330, 3519330, 3519330, 3519330, 3519330, 3402443, 3402443, 3093700, 3402443, 3402443, 4400705, 4328855, 3119618, 3119618, 3119618, 3119618, 4328855, 4328855, 4328855, 4328855, 5885710, 3291699, 3173073, 2278108, 2085275]⟩,
⟨49888,104585308099,12039252256,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 119209828, 123368868, 167553695, 182393695],[3497357, 3497357, 3497357, 3497357, 3497357, 3402443, 3402443, 3093700, 3402443, 3402443, 4381240, 4328855, 3104664, 3104664, 3104664, 3104664, 4328855, 4328855, 4328855, 4328855, 5874543, 3289473, 3173073, 2277711, 2085275]⟩,
⟨53272,104585308099,15124361336,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 85429151, 91816082, 118399373, 118399373, 118399373, 118399373, 91816083, 91816083, 91816083, 91816083, 66713558, 118105930, 123729489, 167222485, 182733481],[3804229, 3804229, 3804229, 3804229, 3804229, 3460083, 3460083, 3098249, 3460083, 3460083, 4665098, 4328855, 3312155, 3312155, 3312155, 3312155, 4328855, 4328855, 4328855, 4328855, 6029475, 3320368, 3162980, 2283224, 2081173]⟩,
⟨58946,105064417596,17638565046,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 119004002, 119004002, 128559068, 119004002, 119004002, 96827154, 92976220, 134196281, 134196281, 134196281, 134196281, 92976220, 92976220, 92976220, 92976220, 70352072, 120458051, 123749196, 167928207, 182752049],[3201273, 3201273, 3201273, 3201273, 3201273, 3295233, 3295233, 3027815, 3295233, 3295233, 4093389, 4270284, 2900605, 2900605, 2900605, 2900605, 4270284, 4270284, 4270284, 4270284, 5704855, 3254538, 3162429, 2271476, 2080948]⟩,
⟨51784,104981478454,12461811500,0,0,0,0,[109264846, 109264846, 109264846, 109264846, 109264846, 118243127, 118243127, 131292481, 118243127, 118243127, 88840754, 94698049, 123127638, 123127638, 123127638, 123127638, 94698049, 94698049, 94698049, 94698049, 67802623, 118809957, 124638003, 167433719, 183589503],[3607793, 3607793, 3607793, 3607793, 3607793, 3316528, 3316528, 2964346, 3316528, 3316528, 4479069, 4183354, 3179825, 3179825, 3179825, 3179825, 4183354, 4183354, 4183354, 4183354, 5930665, 3300664, 3137554, 2279708, 2070838]⟩,
⟨46746,104585308099,9983895913,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 123399355, 123368868, 168810705, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3544699, 4328855, 2504154, 2504154, 2504154, 2504154, 4328855, 4328855, 4328855, 4328855, 5344276, 3172220, 3173073, 2256786, 2085275]⟩,
⟨49416,104585308099,11865675572,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 93493029, 91816083, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 119770013, 123368868, 167721770, 182393695],[3354291, 3354291, 3354291, 3354291, 3354291, 3402443, 3402443, 3093700, 3402443, 3402443, 4244192, 4328855, 3002037, 3002037, 3002037, 3002037, 4328855, 4328855, 4328855, 4328855, 5795921, 3273795, 3173073, 2274913, 2085275]⟩,
⟨48940,105713861694,12213329060,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 104027451, 95740629, 144175435, 144175435, 144175435, 144175435, 95740629, 95740629, 95740629, 95740629, 72650579, 121943924, 124655453, 168374022, 183605944],[2901213, 2901213, 2901213, 2901213, 2901213, 3149907, 3149907, 2901213, 3149907, 3149907, 3789820, 4139300, 2681556, 2681556, 2681556, 2681556, 4139300, 4139300, 4139300, 4139300, 5521960, 3212953, 3137065, 2264055, 2070639]⟩,
⟨54848,104585308099,14716723554,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 120941749, 123368868, 168073334, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3402443, 3402443, 3093700, 3402443, 3402443, 3994347, 4328855, 2829298, 2829298, 2829298, 2829298, 4328855, 4328855, 4328855, 4328855, 5645317, 3241001, 3173073, 2269061, 2085275]⟩,
⟨50132,108587658487,11154736207,0,0,0,0,[134605292, 134605292, 134605292, 134605292, 134605292, 139660002, 139660002, 155072930, 139660002, 139660002, 104293753, 106535005, 144544513, 144544513, 144544513, 144544513, 106535005, 106535005, 106535005, 106535005, 72735589, 121998878, 128194175, 168390511, 184381392],[2891627, 2891627, 2891627, 2891627, 2891627, 2780673, 2780673, 2485464, 2780673, 2780673, 3780564, 3702669, 2673455, 2673455, 2673455, 2673455, 3702669, 3702669, 3702669, 3702669, 5515195, 3211415, 3038027, 2263781, 2061278]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136476, 124136476, 93093004, 95708616, 129020986, 129020986, 129020986, 129020986, 95708616, 95708616, 95708616, 95708616, 69160043, 119687462, 124644958, 167697002, 183596055],[3372649, 3372649, 3372649, 3372649, 3372649, 3151590, 3151590, 2902639, 3151590, 3151590, 4264388, 4140653, 3014887, 3014887, 3014887, 3014887, 4140653, 4140653, 4140653, 4140653, 5807507, 3276105, 3137359, 2275325, 2070759]⟩]
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg mn ≤ 111600721046003430 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 ![5000000000000,1490000000000,0,0] 111600721046003430 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_8_8_0_0 111600721046003430 ≤ 114047395047456206 := by decide +kernel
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
  | none => ![1406218998937,100512438671,17565122724,500782689]
  | some i => match i.val with
    | 1 => ![440467567339,127883484004,17320482739,406356315]
    | 3 => ![440467567339,127883484004,17320482739,406356315]
    | 4 => ![440467567339,127883484004,17320482739,406356315]
    | 5 => ![1397627660877,100512438671,17290475350,503184999]
    | 7 => ![1423520194537,100764714993,17800661050,496765689]
    | 9 => ![1371752011277,100512438671,17290475350,512092971]
    | 10 => ![1529516336857,101376798826,18455885933,472156105]
    | 12 => ![1395430895840,100908609026,18433346650,503857659]
    | 13 => ![1821676124737,100512438671,17290475350,500782545]
    | 15 => ![1461173303637,100512438671,17290475350,500782545]
    | 16 => ![1675251597337,101976525998,18399882850,469733025]
    | 17 => ![1577562081477,100512438671,17290475350,500782545]
    | 18 => ![1730123695840,104020373955,21041593705,425581977]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 122543038, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3196186, 2303758, 2085275]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 122543038, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3196186, 2303758, 2085275]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 122543038, 165988896, 182393695],[5653378, 5653378, 5653378, 5653378, 5653378, 4941953, 4941953, 4436383, 4941953, 4941953, 6139717, 5038123, 4380827, 4380827, 4380827, 4380827, 5038123, 5038123, 5038123, 5038123, 6686174, 3443414, 3196186, 2303758, 2085275]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204920, 115264388, 115264388, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 119130267, 122543038, 167529824, 182393695],[3519330, 3519330, 3519330, 3519330, 3519330, 3399894, 3399894, 3093700, 3399894, 3399894, 4400705, 4328855, 3119618, 3119618, 3119618, 3119618, 4328855, 4328855, 4328855, 4328855, 5885710, 3291699, 3196186, 2278108, 2085275]⟩,
⟨49888,100763934990,12867145625,0,0,0,0,[113881576, 113881576, 113881576, 113881576, 113881576, 117015078, 117015078, 129928904, 117015078, 117015078, 91656108, 93651283, 127029540, 127029540, 127029540, 127029540, 93651283, 93651283, 93651283, 93651283, 68701351, 119390941, 123144672, 167608035, 182960568],[3447337, 3447337, 3447337, 3447337, 3447337, 3350897, 3350897, 2994277, 3350897, 3350897, 4336931, 4236202, 3070622, 3070622, 3070622, 3070622, 4236202, 4236202, 4236202, 4236202, 5849124, 3284404, 3179348, 2276806, 2078431]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816083, 91816083, 91816083, 91816083, 67895144, 118869767, 122543038, 167451664, 182393695],[3591275, 3591275, 3591275, 3591275, 3591275, 3460083, 3460083, 3098249, 3460083, 3460083, 4464436, 4328855, 3168582, 3168582, 3168582, 3168582, 4328855, 4328855, 4328855, 4328855, 5922271, 3298990, 3196186, 2279409, 2085275]⟩,
⟨58946,101376018823,18454839577,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 122756252, 122756252, 134517276, 122756252, 122756252, 96827154, 95912459, 134196281, 134196281, 134196281, 134196281, 95912459, 95912459, 95912459, 95912459, 70352072, 120458051, 123885954, 167928207, 183659020],[3201273, 3201273, 3201273, 3201273, 3201273, 3190219, 3190219, 2893559, 3190219, 3190219, 4093389, 4132039, 2900605, 2900605, 2900605, 2900605, 4132039, 4132039, 4132039, 4132039, 5704855, 3254538, 3158601, 2271476, 2069999]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111634428, 111634428, 111634428, 111634428, 111634428, 115115865, 115115865, 127820093, 115115865, 115115865, 90285762, 94698049, 125130327, 125130327, 125130327, 125130327, 94698049, 94698049, 94698049, 94698049, 68263904, 119108153, 123890763, 167523188, 183663552],[3525438, 3525438, 3525438, 3525438, 3525438, 3404439, 3404439, 3048496, 3404439, 3404439, 4406115, 4183354, 3123775, 3123775, 3123775, 3123775, 4183354, 4183354, 4183354, 4183354, 5888813, 3292318, 3158467, 2278218, 2069944]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204921, 115845292, 115845292, 126204920, 115845292, 115845292, 111080238, 91816082, 153950150, 153950150, 153950150, 153950150, 91816082, 91816082, 91816082, 91816082, 74901996, 123399355, 122543038, 168810705, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3383636, 3383636, 3093700, 3383636, 3383636, 3544699, 4328855, 2504154, 2504154, 2504154, 2504154, 4328855, 4328855, 4328855, 4328855, 5344276, 3172220, 3196186, 2256786, 2085275]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115845292, 115845292, 126204920, 115845292, 115845292, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816082, 91816083, 91816083, 91816083, 69287740, 119770013, 122543038, 167721770, 182393695],[3354291, 3354291, 3354291, 3354291, 3354291, 3383636, 3383636, 3093700, 3383636, 3383636, 4244192, 4328855, 3002037, 3002037, 3002037, 3002037, 4328855, 4328855, 4328855, 4328855, 5795921, 3273795, 3196186, 2274913, 2085275]⟩,
⟨48940,101975745995,12990898308,0,0,0,0,[134020080, 134020080, 134020080, 134020080, 134020080, 124320824, 124320824, 134302788, 124320824, 124320824, 103936882, 95806758, 144049912, 144049912, 144049912, 144049912, 95806758, 95806758, 95806758, 95806758, 72621667, 121925233, 123851302, 168368415, 183626370],[2904473, 2904473, 2904473, 2904473, 2904473, 3146431, 3146431, 2898267, 3146431, 3146431, 3792967, 4136506, 2684312, 2684312, 2684312, 2684312, 4136506, 4136506, 4136506, 4136506, 5524260, 3213476, 3159571, 2264149, 2070393]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 120941749, 122543038, 168073334, 182393695],[3093700, 3093700, 3093700, 3093700, 3093700, 3383636, 3383636, 3093700, 3383636, 3383636, 3994347, 4328855, 2829298, 2829298, 2829298, 2829298, 4328855, 4328855, 4328855, 4328855, 5645317, 3241001, 3196186, 2269061, 2085275]⟩,
⟨50132,104019593952,12151069501,0,0,0,0,[138409838, 138409838, 138409838, 138409838, 138409838, 137745522, 137745522, 152947167, 137745522, 137745522, 106613824, 105310397, 147759984, 147759984, 147759984, 147759984, 105310397, 105310397, 105310397, 105310397, 73476210, 122477654, 126966881, 168534161, 184500284],[2808115, 2808115, 2808115, 2808115, 2808115, 2822697, 2822697, 2520850, 2822697, 2822697, 3699930, 3745231, 2607195, 2607195, 2607195, 2607195, 3745231, 3745231, 3745231, 3745231, 5456263, 3198016, 3072375, 2261390, 2059842]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 128035096, 115845291, 115845291, 90812068, 91816082, 125859754, 125859754, 125859754, 125859754, 91816083, 91816083, 91816083, 91816083, 68431913, 119216762, 122838715, 167555775, 182672288],[3495442, 3495442, 3495442, 3495442, 3495442, 3383636, 3383636, 3042479, 3383636, 3383636, 4379544, 4328855, 3103361, 3103361, 3103361, 3103361, 4328855, 4328855, 4328855, 4328855, 5873570, 3289279, 3187911, 2277676, 2081911]⟩]
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg mn ≤ 109580771519971945 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 ![5000000000000,1490000000000,0,0] 109580771519971945 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_9_8_0_0 109580771519971945 ≤ 111955614790583357 := by decide +kernel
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
  | none => ![2023401701951,131090973441,21348586416,398541530]
  | some i => match i.val with
    | 1 => ![440467522997,119740601946,19158185395,406356295]
    | 3 => ![440467522997,119740601946,19158185395,406356295]
    | 4 => ![440467522997,119740601946,19158185395,406356295]
    | 5 => ![1843889051791,110293415723,19128177907,446623978]
    | 7 => ![1866722922111,110293415723,19128177907,446623978]
    | 9 => ![1689727652805,110293415723,21376279181,480152981]
    | 10 => ![2017716408571,110293415723,19128177907,446623978]
    | 12 => ![1923317652805,111644035687,22334312269,417939201]
    | 13 => ![2102101285151,110293415723,19128177907,446623978]
    | 15 => ![1948521557971,110293415723,19128177907,446623978]
    | 16 => ![2201138052805,115631645874,22778746525,370714639]
    | 17 => ![2102101285151,110293415723,19128177907,446623978]
    | 18 => ![2438655252805,117678683026,26031102125,338228195]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 170456466, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165291, 133283254, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 2346472, 3914394, 2041998, 2229391, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165291, 133283254, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 195723311, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 80647816, 137165290, 133283254, 161592482, 175429710],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 1924348, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4949347, 2835434, 2920647, 2376940, 2169350]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985280, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 137165290, 133283254, 161661454, 175429710],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4928207, 2835434, 2920647, 2375792, 2169350]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229483, 112229483, 112229483, 112229482, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 170456466, 116387349, 170456466, 214178052, 170456466, 170456466, 116387349, 116387349, 116387349, 116387349, 78246998, 137165290, 135934692, 161126822, 176699544],[3504756, 3504756, 3504756, 3504756, 3504756, 3112950, 3112950, 2567239, 3112950, 3112950, 2229391, 3368466, 2229391, 1744776, 2229391, 2229391, 3368466, 3368466, 3368466, 3368466, 5112987, 2835434, 2862446, 2384692, 2154019]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 137165290, 133283254, 162117545, 175429710],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4788412, 2835434, 2920647, 2368200, 2169350]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 199598254, 123434653, 227146624, 227146624, 227146624, 227146624, 123434653, 123434653, 123434653, 123434653, 81884790, 138286294, 137064448, 161832404, 177283519],[3050620, 3050620, 3050620, 3050620, 3050620, 2806450, 2806450, 2353119, 2806450, 2806450, 1877566, 3171232, 1638025, 1638025, 1638025, 1638025, 3171232, 3171232, 3171232, 3171232, 4875809, 2810827, 2837647, 2372947, 2146969]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84669064, 137165290, 133283254, 162372438, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4710285, 2835434, 2920647, 2363957, 2169350]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 137165290, 133283254, 161908535, 175429710],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4852475, 2835434, 2920647, 2371679, 2169350]⟩,
⟨48940,115630865871,10150482937,0,0,0,0,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 213151797, 127283035, 170456466, 170456466, 239085700, 239085700, 127283035, 127283035, 127283035, 127283035, 86211404, 141595978, 137588545, 162671588, 177978070],[2637188, 2637188, 2637188, 2637188, 2637188, 2504824, 2504824, 2299119, 2504824, 2504824, 1753224, 3063527, 2229391, 2229391, 1539749, 1539749, 3063527, 3063527, 3063527, 3063527, 4618593, 2738177, 2826143, 2358978, 2138584]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 137165290, 133283254, 162372438, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 4710285, 2835434, 2920647, 2363957, 2169350]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 190007438, 167096486, 167096486, 170456466, 138982155, 250671240, 255757412, 170456466, 255757412, 138982155, 138982155, 138982155, 138982155, 89910354, 143295003, 141423870, 163389032, 178571863],[2370618, 2370618, 2370618, 2370618, 2370618, 2285321, 2285321, 1993355, 2285321, 2285321, 2229391, 2795552, 1444382, 1418332, 2229391, 1418332, 2795552, 2795552, 2795552, 2795552, 4425068, 2700882, 2741955, 2347035, 2131415]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 204480884, 122029746, 229218037, 229218037, 229218037, 170456466, 122029746, 122029746, 122029746, 122029746, 83443442, 139823631, 135866358, 162134718, 177533729],[2896316, 2896316, 2896316, 2896316, 2896316, 2684480, 2684480, 2476563, 2684480, 2684480, 1824598, 3210551, 1620974, 1620974, 1620974, 2229391, 3210551, 3210551, 3210551, 3210551, 4783148, 2777081, 2863946, 2367914, 2143948]⟩]
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg mn ≤ 124574415756544516 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 ![5000000000000,1490000000000,0,0] 124574415756544516 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_0_0_0_0 124574415756544516 ≤ 127104079571045082 := by decide +kernel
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
  | none => ![2023401886505,131090973441,21348586416,398541740]
  | some i => match i.val with
    | 1 => ![440467756696,119740601946,19158185395,406356295]
    | 3 => ![440467756696,119740601946,19158185395,406356295]
    | 4 => ![440467756696,119740601946,19158185395,406356295]
    | 5 => ![1843888917456,110293415723,19128178432,446624188]
    | 7 => ![1866722787776,110293415723,19128178432,446624188]
    | 9 => ![1689727517856,110293415723,21376265499,480152982]
    | 10 => ![2017716274236,110293415723,19128178432,446624188]
    | 12 => ![1923317494776,111644035687,22334298587,417935567]
    | 13 => ![2102101150816,110293415723,19128178432,446624188]
    | 15 => ![1948521423636,110293415723,19128178432,446624188]
    | 16 => ![2201138286505,116654395548,22778735697,370714639]
    | 17 => ![2102101150816,110293415723,19128178432,446624188]
    | 18 => ![2438655091516,117678683026,26031088443,338231749]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 170456466, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 2346472, 3914394, 2041998, 2229391, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4072674, 4072674, 3367438, 4072674, 4072674, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 195723311, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 80647816, 133179726, 129410489, 156348149, 169722927],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 1924348, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4949347, 2922919, 3005657, 2464237, 2241602]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 133179726, 129410489, 156417121, 169722927],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4928207, 2922919, 3005657, 2463089, 2241602]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 170456466, 116387349, 170456466, 214178052, 170456466, 170456466, 116387349, 116387349, 116387349, 116387349, 78246998, 133179726, 132061927, 155882489, 170992760],[3504756, 3504756, 3504756, 3504756, 3504756, 3112950, 3112950, 2567239, 3112950, 3112950, 2229391, 3368466, 2229391, 1744776, 2229391, 2229391, 3368466, 3368466, 3368466, 3368466, 5112987, 2922919, 2947456, 2471989, 2222917]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 133179726, 129410489, 156873212, 169722927],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4788412, 2922919, 3005657, 2455497, 2241602]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 199598254, 123434653, 227146624, 227146624, 227146624, 227146624, 123434653, 123434653, 123434653, 123434653, 81884790, 134120490, 133191683, 156588071, 171576735],[3050620, 3050620, 3050620, 3050620, 3050620, 2806450, 2806450, 2353119, 2806450, 2806450, 1877566, 3171232, 1638025, 1638025, 1638025, 1638025, 3171232, 3171232, 3171232, 3171232, 4875809, 2902269, 2922657, 2460243, 2215866]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84669064, 133179726, 129410489, 157128105, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4710285, 2922919, 3005657, 2451254, 2241602]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 133179726, 129410489, 156664202, 169722927],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4852475, 2922919, 3005657, 2458976, 2241602]⟩,
⟨48940,116653615545,9937739738,0,0,0,0,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 213151797, 127283035, 170456466, 170456466, 239085700, 239085700, 127283035, 127283035, 127283035, 127283035, 86211404, 137610414, 133715780, 157427256, 172271287],[2637188, 2637188, 2637188, 2637188, 2637188, 2504824, 2504824, 2299119, 2504824, 2504824, 1753224, 3063527, 2229391, 2229391, 1539749, 1539749, 3063527, 3063527, 3063527, 3063527, 4618593, 2825663, 2911153, 2446274, 2207481]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 133179726, 129410489, 157128105, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 4710285, 2922919, 3005657, 2451254, 2241602]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 190007438, 167096486, 167096486, 170456466, 138982155, 202924354, 255757412, 170456466, 255757412, 138982155, 138982155, 138982155, 138982155, 89910354, 138323873, 137551105, 158144700, 172865079],[2370618, 2370618, 2370618, 2370618, 2370618, 2285321, 2285321, 1993355, 2285321, 2285321, 2229391, 2795552, 1837411, 1418332, 2229391, 1418332, 2795552, 2795552, 2795552, 2795552, 4425068, 2810002, 2826965, 2434332, 2200312]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 204480884, 122029746, 229218037, 229218037, 229218037, 170456466, 122029746, 122029746, 122029746, 122029746, 83443442, 135838067, 131993593, 156890385, 171826946],[2896316, 2896316, 2896316, 2896316, 2896316, 2684480, 2684480, 2476563, 2684480, 2684480, 1824598, 3210551, 1620974, 1620974, 1620974, 2229391, 3210551, 3210551, 3210551, 3210551, 4783148, 2864567, 2948956, 2455211, 2212846]⟩]
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg mn ≤ 122498952810324065 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 ![5000000000000,1490000000000,0,0] 122498952810324065 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_16_0_0_0 122498952810324065 ≤ 125028616624824631 := by decide +kernel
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
  | none => ![1890848919610,111476029485,19927630687,429661433]
  | some i => match i.val with
    | 1 => ![440467522996,119740601946,19158185395,406356295]
    | 3 => ![440467522996,119740601946,19158185395,406356295]
    | 4 => ![440467522996,119740601946,19158185395,406356295]
    | 5 => ![1843889051790,110293415723,19128177907,446623977]
    | 7 => ![1866722922110,110293415723,19128177907,446623977]
    | 9 => ![1699532452804,110293415723,21258952445,477052202]
    | 10 => ![2017716408570,110293415723,19128177907,446623977]
    | 12 => ![1929728852804,111376295687,22256777085,421415032]
    | 13 => ![2102101285150,110293415723,19128177907,446623977]
    | 15 => ![1948521557970,110293415723,19128177907,446623977]
    | 16 => ![2172671358990,116043821656,23060639085,380077711]
    | 17 => ![2102101285150,110293415723,19128177907,446623977]
    | 18 => ![2479828852804,116068705605,26376432317,354811743]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165291, 133283254, 159592557, 175429710],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618809, 128920450, 128920450, 195723311, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 80647816, 137165290, 133283254, 161592482, 175429710],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 1924348, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4949347, 2835434, 2920647, 2376940, 2169350]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920450, 139618809, 128920450, 128920450, 196837270, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 81003419, 137165290, 133283254, 161661454, 175429710],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4928207, 2835434, 2920647, 2375792, 2169350]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 188680844, 116683158, 170456466, 214722404, 214722404, 214722404, 116683158, 116683158, 116683158, 116683158, 78399693, 137165290, 135796335, 161156438, 176724056],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 2009371, 3360187, 2229391, 1740295, 1740295, 1740295, 3360187, 3360187, 3360187, 3360187, 5102429, 2835434, 2865483, 2384199, 2153724]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 137165291, 133283254, 162117545, 175429710],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4788412, 2835434, 2920647, 2368200, 2169350]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 162457621, 136621534, 136621534, 170456466, 123628077, 170456466, 227502566, 170456466, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 138064072, 136973015, 161851769, 177299547],[3038702, 3038702, 3038702, 3038702, 3038702, 2847369, 2847369, 2362539, 2847369, 2847369, 2229391, 3165819, 2229391, 1635095, 2229391, 1635095, 3165819, 3165819, 3165819, 3165819, 4869874, 2815705, 2839654, 2372624, 2146776]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920450, 128920450, 139618809, 128920450, 128920450, 170456466, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84669064, 137165291, 133283254, 162372438, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4710285, 2835434, 2920647, 2363957, 2169350]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618809, 128920450, 128920450, 200827831, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 137165290, 133283254, 161908535, 175429710],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 1862722, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4852475, 2835434, 2920647, 2371679, 2169350]⟩,
⟨48940,116043041653,10064745834,0,0,0,0,[144305974, 144305974, 144305974, 144305974, 144305974, 150109348, 150109348, 168325227, 150109348, 150109348, 211763036, 128297037, 240990380, 240990380, 170456466, 240990380, 128297037, 128297037, 128297037, 128297037, 85768079, 141938081, 137920965, 162585602, 177906903],[2678691, 2678691, 2678691, 2678691, 2678691, 2568088, 2568088, 2264868, 2568088, 2568088, 1764655, 3035148, 1524070, 1524070, 2229391, 1524070, 3035148, 3035148, 3035148, 3035148, 4644949, 2730668, 2818846, 2360409, 2139443]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 200827831, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 137165290, 133283254, 162372438, 175429710],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 1862722, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4710285, 2835434, 2920647, 2363957, 2169350]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 170456466, 140224350, 250671240, 202924354, 250671240, 202924354, 140224350, 140224350, 140224350, 140224350, 90551571, 141958734, 141831099, 163513402, 178674797],[2325097, 2325097, 2325097, 2325097, 2325097, 2397372, 2397372, 1962923, 2397372, 2397372, 2229391, 2768285, 1444382, 1837411, 1444382, 1837411, 2768285, 2768285, 2768285, 2768285, 4392696, 2730214, 2733016, 2344965, 2130172]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 198014267, 116930007, 170456466, 170456466, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 138103088, 134194510, 161734329, 176288316],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 1896690, 3353278, 2229391, 2229391, 1699826, 1699826, 3353278, 3353278, 3353278, 3353278, 4905870, 2814848, 2900644, 2374579, 2158984]⟩]
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg mn ≤ 121259945096629459 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 ![5000000000000,1490000000000,0,0] 121259945096629459 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_0_0_0_0 121259945096629459 ≤ 123706619098082235 := by decide +kernel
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
  | none => ![1890849116336,111476029485,19927630687,429661643]
  | some i => match i.val with
    | 1 => ![440467756697,119740601946,19158185395,406356295]
    | 3 => ![440467756697,119740601946,19158185395,406356295]
    | 4 => ![440467756697,119740601946,19158185395,406356295]
    | 5 => ![1843888917456,110293415723,19128178432,446624187]
    | 7 => ![1866722787776,110293415723,19128178432,446624187]
    | 9 => ![1699532686505,110293415723,21258938763,477052203]
    | 10 => ![2017716274236,110293415723,19128178432,446624187]
    | 12 => ![1929728802736,111376295687,22256763403,421411299]
    | 13 => ![2102101150816,110293415723,19128178432,446624187]
    | 15 => ![1948521423636,110293415723,19128178432,446624187]
    | 16 => ![2172671486505,117145539946,23060628569,380077711]
    | 17 => ![2102101150816,110293415723,19128178432,446624187]
    | 18 => ![2479829086505,116068705605,26376418635,354811743]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,119739821943,19157109683,135946601,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 195723311, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 80647816, 133179726, 129410489, 156348149, 169722927],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 1924348, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4949347, 2922919, 3005657, 2464237, 2241602]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 196837270, 114150349, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 81003419, 133179727, 129410489, 156417121, 169722927],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4928207, 2922919, 3005657, 2463089, 2241602]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 188680844, 116683158, 170456466, 214722404, 214722404, 214722404, 116683158, 116683158, 116683158, 116683158, 78399693, 133179726, 131923570, 155912106, 171017273],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 2009371, 3360187, 2229391, 1740295, 1740295, 1740295, 3360187, 3360187, 3360187, 3360187, 5102429, 2922919, 2950493, 2471496, 2222621]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 133179726, 129410489, 156873212, 169722927],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4788412, 2922919, 3005657, 2455497, 2241602]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 162457621, 136621534, 136621534, 170456466, 123628077, 170456466, 227502566, 170456466, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 133933998, 133100250, 156607437, 171592763],[3038702, 3038702, 3038702, 3038702, 3038702, 2847369, 2847369, 2362539, 2847369, 2847369, 2229391, 3165819, 2229391, 1635095, 2229391, 1635095, 3165819, 3165819, 3165819, 3165819, 4869874, 2906363, 2924664, 2459921, 2215673]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 170456466, 114150349, 214417546, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 84669064, 133179727, 129410489, 157128105, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4710285, 2922919, 3005657, 2451254, 2241602]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 200827831, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 133179726, 129410489, 156664202, 169722927],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 1862722, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4852475, 2922919, 3005657, 2458976, 2241602]⟩,
⟨48940,117144759943,9835576292,0,0,0,0,[144305974, 144305974, 144305974, 144305974, 144305974, 150109348, 150109348, 168325227, 150109348, 150109348, 211763036, 128297037, 240990380, 240990380, 170456466, 240990380, 128297037, 128297037, 128297037, 128297037, 85768079, 137952517, 134048200, 157341269, 172200120],[2678691, 2678691, 2678691, 2678691, 2678691, 2568088, 2568088, 2264868, 2568088, 2568088, 1764655, 3035148, 1524070, 1524070, 2229391, 1524070, 3035148, 3035148, 3035148, 3035148, 4644949, 2818153, 2903856, 2447706, 2208340]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 200827831, 114150349, 170456466, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 84669064, 133179726, 129410489, 157128105, 169722927],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 1862722, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4710285, 2922919, 3005657, 2451254, 2241602]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 170456466, 140224350, 250671240, 202924354, 250671240, 202924354, 140224350, 140224350, 140224350, 140224350, 90551571, 137202457, 137958334, 158269069, 172968014],[2325097, 2325097, 2325097, 2325097, 2325097, 2397372, 2397372, 1962923, 2397372, 2397372, 2229391, 2768285, 1444382, 1837411, 1444382, 1837411, 2768285, 2768285, 2768285, 2768285, 4392696, 2834618, 2818026, 2432262, 2199070]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 198014267, 116930007, 170456466, 170456466, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 134003466, 130321745, 156489997, 170581532],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 1896690, 3353278, 2229391, 2229391, 1699826, 1699826, 3353278, 3353278, 3353278, 3353278, 4905870, 2904838, 2985654, 2461876, 2227881]⟩]
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg mn ≤ 119184482388676565 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 ![5000000000000,1490000000000,0,0] 119184482388676565 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_0_0_0 119184482388676565 ≤ 121631156390129341 := by decide +kernel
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
  | none => ![1890848801253,111476029485,19927630687,429661644]
  | some i => match i.val with
    | 1 => ![440467767738,119740601946,19158185395,406356295]
    | 3 => ![440467767738,119740601946,19158185395,406356295]
    | 4 => ![440467767738,119740601946,19158185395,406356295]
    | 5 => ![1843888933433,110293415723,19128178458,446624188]
    | 7 => ![1866722803753,110293415723,19128178458,446624188]
    | 9 => ![1699532697547,110293415723,20297371189,477051478]
    | 10 => ![2017716290213,110293415723,19128178458,446624188]
    | 12 => ![1929728818713,111376295687,22256747269,421411299]
    | 13 => ![2433961007753,110293415723,19128178458,446624188]
    | 15 => ![1948521439613,110293415723,19128178458,446624188]
    | 16 => ![2212408041373,116459953011,22667135609,374642707]
    | 17 => ![2102101166793,110293415723,19128178458,446624188]
    | 18 => ![2479829097547,116068705605,26376402501,354815375]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 133179726, 129410489, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 195723311, 114150349, 214417546, 170456466, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 80647816, 133179726, 129410489, 150042722, 162860960],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 1924348, 3437996, 1742805, 2229391, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 4949347, 2922919, 3005657, 2569197, 2355825]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 81003419, 133179726, 129410489, 150111694, 162860960],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 1910899, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4928207, 2922919, 3005657, 2568049, 2355825]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 170456466, 116683158, 214722404, 214722404, 214722404, 170456466, 116683158, 116683158, 116683158, 116683158, 78399693, 133179726, 130789665, 149606679, 164155306],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 2229391, 3360187, 1740295, 1740295, 1740295, 2229391, 3360187, 3360187, 3360187, 3360187, 5102429, 2922919, 2975383, 2576455, 2334280]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 202924354, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 133179726, 129410489, 150567785, 162860960],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 1837411, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 4788412, 2922919, 3005657, 2560457, 2355825]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 162457621, 136621534, 136621534, 199911027, 123628077, 227502566, 227502566, 227502566, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 133933998, 133100250, 150302010, 164730796],[3038702, 3038702, 3038702, 3038702, 3038702, 2847369, 2847369, 2362539, 2847369, 2847369, 1873790, 3165819, 1635095, 1635095, 1635095, 1635095, 3165819, 3165819, 3165819, 3165819, 4869874, 2906363, 2924664, 2564881, 2324700]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150349, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 89837253, 133179726, 129410489, 151825094, 162860960],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4428759, 2922919, 3005657, 2539528, 2355825]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 200827831, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 133179726, 129410489, 150358775, 162860960],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 1862722, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4852475, 2922919, 3005657, 2563936, 2355825]⟩,
⟨48940,116459173008,9978185928,0,0,0,0,[146945236, 146945236, 146945236, 146945236, 146945236, 152315473, 152315473, 165453016, 152315473, 152315473, 213701602, 126881595, 238331644, 170456466, 238331644, 170456466, 126881595, 126881595, 126881595, 126881595, 86386915, 137474977, 133584176, 151155871, 165437494],[2620757, 2620757, 2620757, 2620757, 2620757, 2531365, 2531365, 2312678, 2531365, 2531365, 1748698, 3074762, 1545956, 2229391, 1545956, 2229391, 3074762, 3074762, 3074762, 3074762, 4608159, 2828636, 2914041, 2550667, 2312937]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 202924354, 114150349, 214417546, 214417546, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 84669064, 133179726, 129410489, 150822678, 162860960],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 1837411, 3437996, 1742805, 1742805, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 4710285, 2922919, 3005657, 2556214, 2355825]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 226747795, 140224350, 258043321, 250671240, 170456466, 258043321, 140224350, 140224350, 140224350, 140224350, 90551571, 137202457, 137958334, 151963642, 166106047],[2325097, 2325097, 2325097, 2325097, 2325097, 2397372, 2397372, 1962923, 2397372, 2397372, 1641308, 2768285, 1406624, 1444382, 2229391, 1406624, 2768285, 2768285, 2768285, 2768285, 4392696, 2834618, 2818026, 2537221, 2301808]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 170456466, 116930007, 219638797, 219638797, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 134003466, 130321745, 150184569, 163719565],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 2229391, 3353278, 1699826, 1699826, 1699826, 1699826, 3353278, 3353278, 3353278, 3353278, 4905870, 2904838, 2985654, 2566836, 2341533]⟩]
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg mn ≤ 117226760211251618 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 ![5000000000000,1490000000000,0,0] 117226760211251618 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_16_0_0 117226760211251618 ≤ 119673434212704394 := by decide +kernel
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
  | none => ![1563023496240,133098358930,20971264856,428300696]
  | some i => match i.val with
    | 1 => ![440467445063,123355710055,18342320235,406356235]
    | 3 => ![415725217397,123355710055,18342320235,430885918]
    | 4 => ![415725217397,123355710055,18342320235,430885918]
    | 5 => ![1397627385306,112368424935,18312313297,486009640]
    | 7 => ![1430943939466,112368424935,18312313297,486009640]
    | 9 => ![1321274024326,112372341719,18328924597,511233252]
    | 10 => ![1529516392346,112549583774,19080627997,469144616]
    | 12 => ![1323067496240,112523421423,22084525981,510550033]
    | 13 => ![1820454237766,112368424935,18312313297,486009640]
    | 15 => ![1461173359126,112368424935,18312313297,486009640]
    | 16 => ![1547335096240,115671854954,20207988673,444390648]
    | 17 => ![1577562136966,112368424935,18312313297,486009640]
    | 18 => ![1650224696240,115027418562,24745049661,406869860]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 164629918, 101809692, 187351990, 187351990, 187351990, 187351990, 101809692, 101809692, 101809692, 101809692, 70722064, 133179726, 129410489, 148117535, 162860960],[5495874, 5495874, 5495874, 5495874, 5495874, 3743448, 3743448, 2912298, 3743448, 3743448, 2326380, 3882852, 2025414, 2025414, 2025414, 2025414, 3882852, 3882852, 3882852, 3882852, 5675414, 2922919, 3005657, 2601243, 2355825]⟩,
⟨66736,123354930052,18341244523,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3791190, 3791190, 2912298, 3791190, 3791190, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,123354930052,18341244523,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3791190, 3791190, 2912298, 3791190, 3791190, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,112367644932,12443495005,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 188310127, 114150348, 214300521, 214300521, 170456466, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 133179726, 129410489, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2013846, 3437996, 1743768, 1743768, 2229391, 1743768, 3437996, 3437996, 3437996, 3437996, 5110612, 2922919, 3005657, 2576837, 2355825]⟩,
⟨49888,112367644932,10353223473,0,0,0,0,[114475483, 114475483, 114475483, 114475483, 114475483, 123729132, 123729132, 133663588, 123729132, 123729132, 189935483, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78800204, 133179726, 129410489, 149684361, 162860960],[3426696, 3426696, 3426696, 3426696, 3426696, 3162990, 3162990, 2912298, 3162990, 3162990, 1994224, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5074736, 2922919, 3005657, 2575162, 2355825]⟩,
⟨53272,112371561716,13482918576,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841373, 133784840, 123841373, 123841373, 170456466, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133182455, 129430078, 149353092, 162879417],[3731625, 3731625, 3731625, 3731625, 3731625, 3159849, 3159849, 2909637, 3159849, 3159849, 2229391, 3437996, 1778662, 2229391, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5192830, 2922859, 3005227, 2580676, 2355518]⟩,
⟨58946,112548803771,15982205689,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 170456466, 116914072, 170456466, 170456466, 170456466, 219608864, 116914072, 116914072, 116914072, 116914072, 80335310, 133305911, 130316521, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2229391, 3353724, 2229391, 2229391, 2229391, 1700072, 3353724, 3353724, 3353724, 3353724, 4968591, 2920150, 2985769, 2570206, 2341615]⟩,
⟨51784,112522641420,10779217396,0,0,0,0,[105845341, 105845341, 105845341, 105845341, 105845341, 128170738, 128170738, 161200531, 128170738, 128170738, 184672687, 114204451, 210161045, 210161045, 210161045, 210161045, 114204451, 114204451, 114204451, 114204451, 77120194, 133287688, 133859264, 149358509, 163949908],[3726638, 3726638, 3726638, 3726638, 3726638, 3038683, 3038683, 2383465, 3038683, 3038683, 2057761, 3436116, 1777842, 1777842, 1777842, 1777842, 3436116, 3436116, 3436116, 3436116, 5190899, 2920550, 2908003, 2580586, 2337699]⟩,
⟨46746,112367644932,8306100068,0,0,0,0,[133663588, 133663588, 133663588, 133663588, 133663588, 123729133, 123729133, 133663588, 123729133, 123729133, 189935483, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84866207, 133179726, 129410489, 150860916, 162860960],[2912298, 2912298, 2912298, 2912298, 2912298, 3162990, 3162990, 2912298, 3162990, 3162990, 1994224, 3437996, 2229391, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4698565, 2922919, 3005657, 2555577, 2355825]⟩,
⟨49416,112367644932,10189367219,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 2229391, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5042184, 2922919, 3005657, 2573642, 2355825]⟩,
⟨48940,115671074951,10142119006,0,0,0,0,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 170456466, 120970510, 222612065, 170456466, 222612065, 222612065, 120970510, 120970510, 120970510, 120970510, 80612809, 135480703, 131646344, 150035932, 164510577],[3161378, 3161378, 3161378, 3161378, 3161378, 2849160, 2849160, 2611472, 2849160, 2849160, 2229391, 3240196, 1675351, 2229391, 1675351, 1675351, 3240196, 3240196, 3240196, 3240196, 4951428, 2872411, 2956578, 2569310, 2328366]⟩,
⟨54848,112367644932,12982988336,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 189935483, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1994224, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2922919, 3005657, 2567790, 2355825]⟩,
⟨50132,115026638559,9750340500,0,0,0,0,[132017925, 132017925, 132017925, 132017925, 132017925, 146334035, 146334035, 180620411, 146334035, 146334035, 200633137, 124074641, 170456466, 228324342, 228324342, 170456466, 124074641, 124074641, 124074641, 124074641, 82215150, 135031827, 136996674, 150346720, 164767801],[2948422, 2948422, 2948422, 2948422, 2948422, 2634174, 2634174, 2106683, 2634174, 2634174, 1865072, 3153321, 2229391, 1628331, 1628331, 2229391, 3153321, 3153321, 3153321, 3153321, 4856169, 2882265, 2839135, 2564137, 2324084]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 196379009, 121443822, 223483063, 223483063, 223483063, 223483063, 121443822, 121443822, 121443822, 121443822, 80857131, 136370280, 132510744, 150083320, 164549798],[3126252, 3126252, 3126252, 3126252, 3126252, 2740443, 2740443, 2522409, 2740443, 2740443, 1916432, 3226950, 1668182, 1668182, 1668182, 1668182, 3226950, 3226950, 3226950, 3226950, 4936903, 2852885, 2937604, 2568521, 2327713]⟩]
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg mn ≤ 117556782375618979 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 ![5000000000000,1490000000000,0,0] 117556782375618979 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_18_16_16_0_0 117556782375618979 ≤ 120086446190119545 := by decide +kernel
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
  | none => ![1452973783403,111476029485,19927630687,462053540]
  | some i => match i.val with
    | 1 => ![440467522996,123355710055,18342320235,406356315]
    | 3 => ![440467522996,123355710055,18342320235,406356315]
    | 4 => ![440467522996,123355710055,18342320235,406356315]
    | 5 => ![1397627503663,100512438671,18312312747,482148837]
    | 7 => ![1429648951103,100520327348,18345769347,469951316]
    | 9 => ![1321273811623,100516355454,18328924047,511233252]
    | 10 => ![1529516179643,100693597509,19080628347,451261860]
    | 12 => ![1387819251497,100701039023,21301463413,485884964]
    | 13 => ![1820454356123,100512438671,18312312747,468126884]
    | 15 => ![1461173477483,100512438671,18312312747,468126884]
    | 16 => ![1547335251497,103284726936,20207999637,433109413]
    | 17 => ![1577561924263,100512438671,18312312747,468126884]
    | 18 => ![1749589651497,103259215816,23537234069,387872723]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729133, 133663588, 123729132, 123729132, 188310127, 114150348, 214300521, 214300521, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78281351, 137165290, 133283254, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2013846, 3437996, 1743768, 1743768, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5110612, 2835434, 2920647, 2384581, 2169350]⟩,
⟨49888,100519547345,12920091753,0,0,0,0,[114371885, 114371885, 114371885, 114371885, 114371885, 123955192, 123955192, 133907798, 123955192, 123955192, 189872307, 114270697, 214643605, 214643605, 214643605, 214643605, 114270697, 114270697, 114270697, 114270697, 78780036, 137171838, 133322708, 161230209, 175466884],[3430297, 3430297, 3430297, 3430297, 3430297, 3156664, 3156664, 2906938, 3156664, 3156664, 1994986, 3433813, 1740944, 1740944, 1740944, 1740944, 3433813, 3433813, 3433813, 3433813, 5076130, 2835290, 2919781, 2382971, 2168901]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841372, 133784840, 123841372, 123841372, 170456466, 114150348, 210061484, 170456466, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 77092266, 137168541, 133302843, 160902851, 175448167],[3731625, 3731625, 3731625, 3731625, 3731625, 3159849, 3159849, 2909637, 3159849, 3159849, 2229391, 3437996, 1778662, 2229391, 1778662, 2229391, 3437996, 3437996, 3437996, 3437996, 5192830, 2835362, 2920217, 2388420, 2169127]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 194744355, 116914072, 219608864, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 137315651, 134189286, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 1936167, 3353724, 1700072, 1700072, 1700072, 2229391, 3353724, 3353724, 3353724, 3353724, 4968591, 2832133, 2900759, 2377949, 2159044]⟩,
⟨51784,100700259020,13417042757,0,0,0,0,[111025498, 111025498, 111025498, 111025498, 111025498, 129133696, 129133696, 155484528, 129133696, 129133696, 187831628, 116157989, 213755980, 213755980, 213755980, 213755980, 116157989, 116157989, 116157989, 116157989, 78128603, 137321827, 136808571, 161103858, 176680538],[3546601, 3546601, 3546601, 3546601, 3546601, 3011732, 3011732, 2478613, 3011732, 3011732, 2019623, 3374885, 1748250, 1748250, 1748250, 1748250, 3374885, 3374885, 3374885, 3374885, 5121173, 2831998, 2843264, 2385074, 2154249]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 208937835, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84866207, 137165291, 133283254, 162410676, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1787911, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4698565, 2835434, 2920647, 2363321, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729133, 123729133, 191410230, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 137165290, 133283254, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 1976419, 3437996, 2229391, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5042184, 2835434, 2920647, 2381386, 2169350]⟩,
⟨48940,103283946933,12718778101,0,0,0,0,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 195613646, 120970510, 222612065, 222612065, 222612065, 170456466, 120970510, 120970510, 120970510, 120970510, 80612809, 139466267, 135519109, 161585692, 177079328],[3161378, 3161378, 3161378, 3161378, 3161378, 2849160, 2849160, 2611472, 2849160, 2849160, 1925672, 3240196, 1675351, 1675351, 1675351, 2229391, 3240196, 3240196, 3240196, 3240196, 4951428, 2784926, 2871568, 2377053, 2149434]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 137165290, 133283254, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2835434, 2920647, 2375534, 2169350]⟩,
⟨50132,103258435813,12317084493,0,0,0,0,[139967115, 139967115, 139967115, 139967115, 139967115, 146945236, 146945236, 171804025, 146945236, 146945236, 205480677, 127072435, 233840935, 233840935, 170456466, 233840935, 127072435, 127072435, 127072435, 127072435, 83762600, 139445093, 139445093, 162196621, 177584964],[2773932, 2773932, 2773932, 2773932, 2773932, 2620757, 2620757, 2213122, 2620757, 2620757, 1816368, 3069421, 1582921, 1582921, 2229391, 1582921, 3069421, 3069421, 3069421, 3069421, 4764174, 2785390, 2785390, 2366884, 2143330]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 170456466, 118123670, 217373261, 170456466, 170456466, 217373261, 118123670, 118123670, 118123670, 118123670, 79143281, 139093216, 135156615, 161300664, 176843424],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 2229391, 3319871, 1718475, 2229391, 2229391, 1718475, 3319871, 3319871, 3319871, 3319871, 5051014, 2793114, 2879525, 2381798, 2152282]⟩]
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg mn ≤ 118281388751179336 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 ![5000000000000,1490000000000,0,0] 118281388751179336 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_0_0_0_0 118281388751179336 ≤ 120728062752632112 := by decide +kernel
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
  | none => ![1452973885198,111476029485,19927630687,462053540]
  | some i => match i.val with
    | 1 => ![440467756697,123355710055,18342320235,406356315]
    | 3 => ![440467756697,123355710055,18342320235,406356315]
    | 4 => ![440467756697,123355710055,18342320235,406356315]
    | 5 => ![1397627369329,100512438671,18312313272,482148837]
    | 7 => ![1429649147829,100520327348,18345769872,469951316]
    | 9 => ![1321274008349,100516355454,18328924572,511233252]
    | 10 => ![1529516376369,100693597509,19080627972,451262068]
    | 12 => ![1387819485198,100701039023,21301449731,485884964]
    | 13 => ![1820454221789,100512438671,18312313272,468127092]
    | 15 => ![1461173343149,100512438671,18312313272,468127092]
    | 16 => ![1547335085198,103815868689,20207988673,433109413]
    | 17 => ![1577562120989,100512438671,18312313272,468127092]
    | 18 => ![1749589504549,103259215816,23352604851,387872723]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 133179726, 129410489, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 188310127, 114150348, 214300521, 214300521, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78281351, 133179727, 129410489, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2013846, 3437996, 1743768, 1743768, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5110612, 2922919, 3005657, 2471878, 2241602]⟩,
⟨49888,100519547345,12920091753,0,0,0,0,[114371885, 114371885, 114371885, 114371885, 114371885, 123955192, 123955192, 133907798, 123955192, 123955192, 189872307, 114270697, 214643605, 214643605, 214643605, 214643605, 114270697, 114270697, 114270697, 114270697, 78780036, 133185221, 129449943, 155985877, 169760101],[3430297, 3430297, 3430297, 3430297, 3430297, 3156664, 3156664, 2906938, 3156664, 3156664, 1994986, 3433813, 1740944, 1740944, 1740944, 1740944, 3433813, 3433813, 3433813, 3433813, 5076130, 2922799, 3004791, 2470268, 2240983]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841373, 133784840, 123841373, 123841373, 170456466, 114150348, 210061484, 170456466, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 77092266, 133182455, 129430078, 155658519, 169741384],[3731625, 3731625, 3731625, 3731625, 3731625, 3159849, 3159849, 2909637, 3159849, 3159849, 2229391, 3437996, 1778662, 2229391, 1778662, 2229391, 3437996, 3437996, 3437996, 3437996, 5192830, 2922859, 3005227, 2475717, 2241294]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 194744355, 116914072, 219608864, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 133305911, 130316521, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 1936167, 3353724, 1700072, 1700072, 1700072, 2229391, 3353724, 3353724, 3353724, 3353724, 4968591, 2920150, 2985769, 2465246, 2227941]⟩,
⟨51784,100700259020,13417042757,0,0,0,0,[111025498, 111025498, 111025498, 111025498, 111025498, 129133696, 129133696, 155484528, 129133696, 129133696, 187831628, 116157989, 213755980, 213755980, 213755980, 213755980, 116157989, 116157989, 116157989, 116157989, 78128603, 133311095, 132935806, 155859525, 170973755],[3546601, 3546601, 3546601, 3546601, 3546601, 3011732, 3011732, 2478613, 3011732, 3011732, 2019623, 3374885, 1748250, 1748250, 1748250, 1748250, 3374885, 3374885, 3374885, 3374885, 5121173, 2920036, 2928274, 2472371, 2223146]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 208937835, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84866207, 133179727, 129410489, 157166343, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1787911, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4698565, 2922919, 3005657, 2450618, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 1976419, 3437996, 2229391, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5042184, 2922919, 3005657, 2468682, 2241602]⟩,
⟨48940,103815088686,12608294765,0,0,0,0,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 195613646, 120970510, 202924354, 222612065, 202924354, 170456466, 120970510, 120970510, 120970510, 120970510, 80612809, 135480703, 131646344, 156341359, 171372544],[3161378, 3161378, 3161378, 3161378, 3161378, 2849160, 2849160, 2611472, 2849160, 2849160, 1925672, 3240196, 1837411, 1675351, 1837411, 2229391, 3240196, 3240196, 3240196, 3240196, 4951428, 2872411, 2956578, 2464350, 2218332]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2922919, 3005657, 2462830, 2241602]⟩,
⟨50132,103258435813,12317084493,0,0,0,0,[139967115, 139967115, 139967115, 139967115, 139967115, 146945236, 146945236, 170456466, 146945236, 146945236, 205480677, 127072435, 233840935, 233840935, 170456466, 233840935, 127072435, 127072435, 127072435, 127072435, 83762600, 135092971, 135354621, 156952289, 171878180],[2773932, 2773932, 2773932, 2773932, 2773932, 2620757, 2620757, 2229391, 2620757, 2620757, 1816368, 3069421, 1582921, 1582921, 2229391, 1582921, 3069421, 3069421, 3069421, 3069421, 4764174, 2880922, 2875179, 2454181, 2212227]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 170456466, 118123670, 217373261, 170456466, 170456466, 217373261, 118123670, 118123670, 118123670, 118123670, 79143281, 135107652, 131283850, 156056331, 171136641],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 2229391, 3319871, 1718475, 2229391, 2229391, 1718475, 3319871, 3319871, 3319871, 3319871, 5051014, 2880600, 2964535, 2469095, 2221180]⟩]
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg mn ≤ 116205926030972043 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 ![5000000000000,1490000000000,0,0] 116205926030972043 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_0_0_0 116205926030972043 ≤ 118652600032424819 := by decide +kernel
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
  | none => ![1452973896240,111476029485,19927630687,462053540]
  | some i => match i.val with
    | 1 => ![440467767739,123355710055,18342320235,406356315]
    | 3 => ![440467767739,123355710055,18342320235,406356315]
    | 4 => ![440467767739,123355710055,18342320235,406356315]
    | 5 => ![1397627385306,100512438671,18312313298,482148837]
    | 7 => ![1429649163806,100520327348,18345769898,469951316]
    | 9 => ![1321274024326,100516355454,18328924598,511233252]
    | 10 => ![1529516392346,100693597509,19080627998,451262068]
    | 12 => ![1387819496240,100701039023,21301433597,485884964]
    | 13 => ![1577562136966,100512438671,18312313298,468127092]
    | 15 => ![1461173359126,100512438671,18312313298,468127092]
    | 16 => ![1547335096240,103815868689,20207988673,433109413]
    | 17 => ![1577562136966,100512438671,18312313298,468127092]
    | 18 => ![1749589520526,103259215816,23651829261,387872723]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,123354930052,18341244523,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 3829680, 3829680, 2912298, 3829680, 3829680, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 214300521, 214300521, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78281351, 133179726, 129410489, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3162990, 3162990, 2912298, 3162990, 3162990, 2229391, 3437996, 1743768, 1743768, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5110612, 2922919, 3005657, 2576837, 2355825]⟩,
⟨49888,100519547345,12920091753,0,0,0,0,[114371885, 114371885, 114371885, 114371885, 114371885, 123955192, 123955192, 133907798, 123955192, 123955192, 189872307, 114270697, 170456466, 214643605, 214643605, 170456466, 114270697, 114270697, 114270697, 114270697, 78780036, 133185221, 129449943, 149680450, 162898134],[3430297, 3430297, 3430297, 3430297, 3430297, 3156664, 3156664, 2906938, 3156664, 3156664, 1994986, 3433813, 2229391, 1740944, 1740944, 2229391, 3433813, 3433813, 3433813, 3433813, 5076130, 2922799, 3004791, 2575227, 2355207]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841373, 133784840, 123841373, 123841373, 184585201, 114150348, 170456466, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133182455, 129430078, 149353092, 162879417],[3731625, 3731625, 3731625, 3731625, 3731625, 3159849, 3159849, 2909637, 3159849, 3159849, 2058817, 3437996, 2229391, 1778662, 2229391, 1778662, 3437996, 3437996, 3437996, 3437996, 5192830, 2922859, 3005227, 2580676, 2355518]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 194744355, 116914072, 219608864, 170456466, 170456466, 219608864, 116914072, 116914072, 116914072, 116914072, 80335310, 133305911, 130316521, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 1936167, 3353724, 1700072, 2229391, 2229391, 1700072, 3353724, 3353724, 3353724, 3353724, 4968591, 2920150, 2985769, 2570206, 2341615]⟩,
⟨51784,100700259020,13417042757,0,0,0,0,[111025498, 111025498, 111025498, 111025498, 111025498, 129133696, 129133696, 155484528, 129133696, 129133696, 187831628, 116157989, 213755980, 170456466, 213755980, 213755980, 116157989, 116157989, 116157989, 116157989, 78128603, 133311095, 132935806, 149554098, 164111788],[3546601, 3546601, 3546601, 3546601, 3546601, 3011732, 3011732, 2478613, 3011732, 3011732, 2019623, 3374885, 1748250, 2229391, 1748250, 1748250, 3374885, 3374885, 3374885, 3374885, 5121173, 2920036, 2928274, 2577330, 2335004]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2922919, 3005657, 2567790, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729133, 123729132, 191410230, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 1976419, 3437996, 1742805, 1742805, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5042184, 2922919, 3005657, 2573642, 2355825]⟩,
⟨48940,103815088686,12608294765,0,0,0,0,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 195613646, 120970510, 222612065, 222612065, 170456466, 170456466, 120970510, 120970510, 120970510, 120970510, 80612809, 135480703, 131646344, 150035932, 164510577],[3161378, 3161378, 3161378, 3161378, 3161378, 2849160, 2849160, 2611472, 2849160, 2849160, 1925672, 3240196, 1675351, 1675351, 2229391, 2229391, 3240196, 3240196, 3240196, 3240196, 4951428, 2872411, 2956578, 2569310, 2328366]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2922919, 3005657, 2567790, 2355825]⟩,
⟨50132,103258435813,12317084493,0,0,0,0,[139967115, 139967115, 139967115, 139967115, 139967115, 146945236, 146945236, 172640700, 146945236, 146945236, 205480677, 127072435, 233840935, 233840935, 233840935, 233840935, 127072435, 127072435, 127072435, 127072435, 83762600, 135092971, 135707499, 150646862, 165016213],[2773932, 2773932, 2773932, 2773932, 2773932, 2620757, 2620757, 2203021, 2620757, 2620757, 1816368, 3069421, 1582921, 1582921, 1582921, 1582921, 3069421, 3069421, 3069421, 3069421, 4764174, 2880922, 2867433, 2559140, 2319949]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 191010205, 118123670, 170456466, 217373261, 170456466, 170456466, 118123670, 118123670, 118123670, 118123670, 79143281, 135107652, 131283850, 149750904, 164274674],[3372649, 3372649, 3372649, 3372649, 3372649, 2894751, 2894751, 2657765, 2894751, 2894751, 1981249, 3319871, 2229391, 1718475, 2229391, 2229391, 3319871, 3319871, 3319871, 3319871, 5051014, 2880600, 2964535, 2574054, 2332293]⟩]
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg mn ≤ 114248204923622462 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 ![5000000000000,1490000000000,0,0] 114248204923622462 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_16_0_0 114248204923622462 ≤ 116694878925075238 := by decide +kernel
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
  | none => ![1459688870108,100512438671,18192530938,460191508]
  | some i => match i.val with
    | 1 => ![440467756696,125488342865,17861023201,406356315]
    | 3 => ![440467756696,125488342865,17861023201,406356315]
    | 4 => ![440467756696,125488342865,17861023201,406356315]
    | 5 => ![1397627369328,100512438671,17831016238,482148837]
    | 7 => ![1467947161808,100528438720,18445628938,457461346]
    | 9 => ![1417713110588,100512438671,17847627538,474497935]
    | 10 => ![1529516376368,100608356906,18625948773,451262068]
    | 12 => ![1390765488708,100512438671,20895658617,484762660]
    | 13 => ![1577562120988,100512438671,17831016238,468127092]
    | 15 => ![1461173343148,100512438671,17831016238,468127092]
    | 16 => ![1604757706808,103219133748,19384524238,434026468]
    | 17 => ![1577562120988,100512438671,17831016238,468127092]
    | 18 => ![1749596787868,103258931590,22871307817,403074418]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 170456466, 114150348, 214300521, 214300521, 214300521, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 133179726, 129410489, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 2229391, 3437996, 1743768, 1743768, 1743768, 1743768, 3437996, 3437996, 3437996, 3437996, 5110612, 2922919, 3005657, 2471878, 2241602]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 191740693, 116361187, 218204570, 170456466, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 133190871, 130135269, 156101560, 170405830],[3339124, 3339124, 3339124, 3339124, 3339124, 3081795, 3081795, 2813823, 3081795, 3081795, 1972430, 3369198, 1711632, 2229391, 1711632, 1711632, 3369198, 3369198, 3369198, 3369198, 5034890, 2922675, 2989747, 2468342, 2230234]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841372, 123841372, 170456466, 114210102, 214529786, 214529786, 214529786, 214529786, 114210102, 114210102, 114210102, 114210102, 78594152, 133179726, 129430078, 155949823, 169741384],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 2229391, 3435919, 1741881, 1741881, 1741881, 1741881, 3435919, 3435919, 3435919, 3435919, 5088983, 2922919, 3005227, 2470868, 2241294]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 194744355, 116914072, 170456466, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 133246538, 130316521, 156287536, 170576610],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 1936167, 3353724, 2229391, 1700072, 1700072, 2229391, 3353724, 3353724, 3353724, 3353724, 4968591, 2921453, 2985769, 2465246, 2227941]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 156035667, 122345288, 122345288, 187975366, 116246879, 213919557, 213919557, 170456466, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 133179726, 133024846, 155868425, 170981120],[3538409, 3538409, 3538409, 3538409, 3538409, 3201720, 3201720, 2469439, 3201720, 3201720, 2017888, 3372397, 1746904, 1746904, 2229391, 1746904, 3372397, 3372397, 3372397, 3372397, 5118001, 2922919, 2926319, 2472223, 2223057]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2922919, 3005657, 2462830, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 191410230, 114150349, 214417546, 170456466, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 79270978, 133179726, 129410489, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 1976419, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5042184, 2922919, 3005657, 2468682, 2241602]⟩,
⟨48940,103218353745,12732422206,0,0,0,0,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 198415019, 119738509, 224914226, 224914226, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 135065053, 131242457, 156514810, 171449047],[3032810, 3032810, 3032810, 3032810, 3032810, 2899957, 2899957, 2663389, 2899957, 2899957, 1891851, 3274676, 1656401, 1656401, 1656401, 1656401, 3274676, 3274676, 3274676, 3274676, 4898264, 2881535, 2965444, 2461463, 2217408]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2229391, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2922919, 3005657, 2462830, 2241602]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 205481032, 127072654, 233841338, 233841338, 233841338, 233841338, 127072654, 127072654, 127072654, 127072654, 83762713, 135092773, 135354621, 156952311, 171878198],[2773919, 2773919, 2773919, 2773919, 2773919, 2723446, 2723446, 2229391, 2723446, 2723446, 1816366, 3069415, 1582918, 1582918, 1582918, 1582918, 3069415, 3069415, 3069415, 3069415, 4764167, 2880927, 2875179, 2454180, 2212227]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 191337800, 115450762, 216860215, 216860215, 216860215, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 133179726, 129836804, 156076615, 170124610],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 1977294, 3394678, 1722698, 1722698, 1722698, 1722698, 3394678, 3394678, 3394678, 3394678, 5043783, 2922919, 2996299, 2468757, 2234915]⟩]
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg mn ≤ 114188122859079616 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 ![5000000000000,1490000000000,0,0] 114188122859079616 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_0_0_0 114188122859079616 ≤ 116562966129691028 := by decide +kernel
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
  | none => ![1459688886086,100512438671,18192530963,460191508]
  | some i => match i.val with
    | 1 => ![440467767739,125488342865,17861023201,406356315]
    | 3 => ![440467767739,125488342865,17861023201,406356315]
    | 4 => ![440467767739,125488342865,17861023201,406356315]
    | 5 => ![1397627385306,100512438671,17831016263,482148837]
    | 7 => ![1467947177786,100528438720,18445628963,457460615]
    | 9 => ![1417713126566,100512438671,17847627563,474497935]
    | 10 => ![1529516392346,100608356906,18625948773,451262068]
    | 12 => ![1390765504686,100512438671,20895642483,484762660]
    | 13 => ![1821029620046,100512438671,17831016263,468127092]
    | 15 => ![1461173359126,100512438671,17831016263,468127092]
    | 16 => ![1604757722786,103219133748,19384524263,434026468]
    | 17 => ![1577562136966,100512438671,17831016263,468127092]
    | 18 => ![1749596803846,103258931590,21423068803,403074418]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 188310127, 114150348, 214300521, 214300521, 170456466, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 133179727, 129410489, 149583725, 162860960],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 2013846, 3437996, 1743768, 1743768, 2229391, 1743768, 3437996, 3437996, 3437996, 3437996, 5110612, 2922919, 3005657, 2576837, 2355825]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 191740693, 116361187, 218204570, 218204570, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 133190871, 130135269, 149796133, 163543863],[3339124, 3339124, 3339124, 3339124, 3339124, 3081795, 3081795, 2813823, 3081795, 3081795, 1972430, 3369198, 1711632, 1711632, 1711632, 1711632, 3369198, 3369198, 3369198, 3369198, 5034890, 2922675, 2989747, 2573302, 2344458]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841372, 123841372, 189290005, 114210102, 170456466, 214529786, 214529786, 170456466, 114210102, 114210102, 114210102, 114210102, 78594152, 133179727, 129430078, 149644396, 162879417],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 2002016, 3435919, 2229391, 1741881, 1741881, 2229391, 3435919, 3435919, 3435919, 3435919, 5088983, 2922919, 3005227, 2575827, 2355518]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 170456466, 116914072, 219608864, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 133246538, 130316521, 149982109, 163714643],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2229391, 3353724, 1700072, 1700072, 1700072, 2229391, 3353724, 3353724, 3353724, 3353724, 4968591, 2921453, 2985769, 2570206, 2341615]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 156035667, 122345288, 122345288, 187975366, 116246879, 213919557, 213919557, 213919557, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 133179727, 133024846, 149562998, 164119153],[3538409, 3538409, 3538409, 3538409, 3538409, 3201720, 3201720, 2469439, 3201720, 3201720, 2017888, 3372397, 1746904, 1746904, 1746904, 1746904, 3372397, 3372397, 3372397, 3372397, 5118001, 2922919, 2926319, 2577182, 2334882]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 170456466, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84875169, 133179726, 129410489, 150862654, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2229391, 3437996, 2229391, 2229391, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4698032, 2922919, 3005657, 2555548, 2355825]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 149775672, 162860960],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 1976419, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5042184, 2922919, 3005657, 2573642, 2355825]⟩,
⟨48940,103218353745,12732422206,0,0,0,0,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 170456466, 119738509, 170456466, 224914226, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 135065053, 131242457, 150209383, 164587080],[3032810, 3032810, 3032810, 3032810, 3032810, 2899957, 2899957, 2663389, 2899957, 2899957, 2229391, 3274676, 2229391, 1656401, 1656401, 1656401, 3274676, 3274676, 3274676, 3274676, 4898264, 2881535, 2965444, 2566423, 2327093]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2922919, 3005657, 2567790, 2355825]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 159885493, 142267070, 142267070, 170456466, 127072654, 233841338, 170456466, 170456466, 170456466, 127072654, 127072654, 127072654, 127072654, 83762713, 135092773, 133646811, 150646884, 165016231],[2773919, 2773919, 2773919, 2773919, 2773919, 2723446, 2723446, 2405355, 2723446, 2723446, 2229391, 3069415, 1582918, 2229391, 2229391, 2229391, 3069415, 3069415, 3069415, 3069415, 4764167, 2880927, 2912667, 2559140, 2319949]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171802, 191337800, 115450762, 216860215, 216860215, 216860215, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 133179726, 129836804, 149771188, 163262643],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 1977294, 3394678, 1722698, 1722698, 1722698, 1722698, 3394678, 3394678, 3394678, 3394678, 5043783, 2922919, 2996299, 2573717, 2349139]⟩]
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg mn ≤ 112230401851645527 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 ![5000000000000,1490000000000,0,0] 112230401851645527 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_16_0_0 112230401851645527 ≤ 114605245122256939 := by decide +kernel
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
  | none => ![1049733650665,94538693319,18697741226,537009665]
  | some i => match i.val with
    | 1 => ![440467767739,123556834866,18296929967,407526438]
    | 3 => ![440467767739,123556834866,18296929967,407526438]
    | 4 => ![440467767739,123556834866,18296929967,407526438]
    | 5 => ![1071753444445,91823254502,18266923030,524752960]
    | 7 => ![1151047914139,93917145239,19468383349,491829016]
    | 9 => ![1007757891145,91837873729,18328924030,560374604]
    | 10 => ![1172989114139,93128337329,20281341764,477496735]
    | 12 => ![1007758314139,91823254502,21343720593,560374604]
    | 13 => ![1215982712985,91823254502,18266923030,518209448]
    | 15 => ![1108680207905,91823254502,18266923030,518209448]
    | 16 => ![1083173359145,92318733272,18551303230,518616456]
    | 17 => ![1197915444545,91823254502,18266923030,518209448]
    | 18 => ![1232252714139,92480070097,21919182721,463588430]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841801, 64841801, 64841801, 64841801, 64841801, 105331334, 105331334, 133332273, 105331334, 105331334, 168320062, 104091735, 191551446, 191551446, 191551446, 191551446, 104091735, 104091735, 104091735, 104091735, 70336738, 133179726, 129410489, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 2264954, 3787585, 1974714, 1974714, 1974714, 1974714, 3787585, 3787585, 3787585, 3787585, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,123556054863,18295854255,135946601,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 168320062, 104091735, 191551446, 191551446, 191551446, 191551446, 104091735, 104091735, 104091735, 104091735, 70336738, 133179726, 129410489, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 2264954, 3787585, 1974714, 1974714, 1974714, 1974714, 3787585, 3787585, 3787585, 3787585, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,123556054863,18295854255,135946601,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 168320062, 104091735, 191551446, 170456466, 191551446, 191551446, 104091735, 104091735, 104091735, 104091735, 70336738, 133179726, 129410489, 148042798, 162860960],[6207840, 6207840, 6207840, 6207840, 6207840, 3744503, 3744503, 2919571, 3744503, 3744503, 2264954, 3787585, 1974714, 2229391, 1974714, 1974714, 3787585, 3787585, 3787585, 3787585, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 187707229, 114150348, 170456466, 213614411, 213614411, 213614411, 114150348, 114150348, 114150348, 114150348, 76525584, 133179726, 129410489, 149243179, 162860960],[3830309, 3830309, 3830309, 3830309, 3830309, 3171574, 3171574, 2919571, 3171574, 3171574, 2021125, 3437996, 2229391, 1749416, 1749416, 1749416, 3437996, 3437996, 3437996, 3437996, 5232013, 2922919, 3005657, 2582506, 2355825]⟩,
⟨49888,93916365236,14350658861,0,0,0,0,[110677611, 110677611, 110677611, 110677611, 110677611, 131542640, 131542640, 142104458, 131542640, 131542640, 191575620, 118473332, 170456466, 218016714, 218016714, 170456466, 118473332, 118473332, 118473332, 118473332, 77760466, 134638209, 130827693, 149482695, 164052691],[3558692, 3558692, 3558692, 3558692, 3558692, 2958854, 2958854, 2727016, 2958854, 2958854, 1974423, 3310085, 2229391, 1713178, 1713178, 2229391, 3310085, 3310085, 3310085, 3310085, 5146628, 2890905, 2974548, 2578519, 2335988]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841373, 133784840, 123841372, 123841373, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75528958, 133189909, 129483604, 149049874, 162929850],[4090321, 4090321, 4090321, 4090321, 4090321, 3159849, 3159849, 2909637, 3159849, 3159849, 2229391, 3437996, 1778662, 1778662, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5300925, 2922696, 3004052, 2585724, 2354679]⟩,
⟨58946,93127557326,20280295408,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133014760, 133014760, 147841771, 133014760, 133014760, 170456466, 119135295, 219234871, 219234871, 219234871, 219234871, 119135295, 119135295, 119135295, 119135295, 78102169, 134088771, 131754594, 149548971, 164107544],[3485367, 3485367, 3485367, 3485367, 3485367, 2926540, 2926540, 2605834, 2926540, 2926540, 2229391, 3291559, 1703151, 1703151, 1703151, 1703151, 3291559, 3291559, 3291559, 3291559, 5123001, 2902965, 2954202, 2577416, 2335075]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123422442, 123422442, 155793190, 123422442, 123422442, 170456466, 114150348, 210061484, 210061484, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 75528958, 133179727, 133039199, 149049874, 163694467],[4090321, 4090321, 4090321, 4090321, 4090321, 3171574, 3171574, 2473475, 3171574, 3171574, 2229391, 3437996, 1778662, 1778662, 1778662, 2229391, 3437996, 3437996, 3437996, 3437996, 5300925, 2922919, 2926004, 2585724, 2341951]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 194743489, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78771726, 133179726, 129410489, 149678838, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 1936177, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5076705, 2922919, 3005657, 2575254, 2355825]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 170456466, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77100663, 133179726, 129410489, 149354720, 162860960],[3700277, 3700277, 3700277, 3700277, 3700277, 3171574, 3171574, 2919571, 3171574, 3171574, 2229391, 3437996, 1742805, 2229391, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5192250, 2922919, 3005657, 2580649, 2355825]⟩,
⟨48940,92317953269,14999825593,0,0,0,0,[104151242, 104151242, 104151242, 104151242, 104151242, 125343930, 125343930, 135408041, 125343930, 125343930, 188264359, 115173299, 214248436, 214248436, 214248436, 214248436, 115173299, 115173299, 115173299, 115173299, 76703433, 133524848, 129745843, 149277674, 163176938],[3785517, 3785517, 3785517, 3785517, 3785517, 3117797, 3117797, 2874006, 3117797, 3117797, 2014399, 3402443, 1744197, 1744197, 1744197, 1744197, 3402443, 3402443, 3402443, 3402443, 5219716, 2915344, 2998295, 2581932, 2350566]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78490356, 133179726, 129410489, 149624264, 162860960],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5096160, 2922919, 3005657, 2576162, 2355825]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 132319170, 132319170, 159993644, 132319170, 132319170, 195537230, 120923253, 222525102, 222525102, 222525102, 222525102, 120923253, 120923253, 120923253, 120923253, 79025107, 133637226, 133717810, 149727983, 164255703],[3309736, 3309736, 3309736, 3309736, 3309736, 2941809, 2941809, 2403555, 2941809, 2941809, 1926595, 3241519, 1676067, 1676067, 1676067, 1676067, 3241519, 3241519, 3241519, 3241519, 5059185, 2912877, 2911108, 2574436, 2332609]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 186632995, 115416736, 212391913, 212391913, 170456466, 170456466, 115416736, 115416736, 115416736, 115416736, 76182663, 133673544, 129890330, 149176666, 163313077],[3919774, 3919774, 3919774, 3919774, 3919774, 3094627, 3094627, 2854375, 3094627, 3094627, 2034094, 3395630, 1759479, 1759479, 2229391, 2229391, 3395630, 3395630, 3395630, 3395630, 5255724, 2912080, 2995124, 2583613, 2348300]⟩]
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg mn ≤ 109694654865946779 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 ![5000000000000,1490000000000,0,0] 109694654865946779 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_16_0_0 109694654865946779 ≤ 112069498136558191 := by decide +kernel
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
  | none => ![749432617525,96665111965,18294573538,588167794]
  | some i => match i.val with
    | 1 => ![440467767738,126195846882,17701352215,406863627]
    | 3 => ![440467767738,126195846882,17701352215,406863627]
    | 4 => ![440467767738,126195846882,17701352215,406863627]
    | 5 => ![757044017985,91216885948,17671345277,581668377]
    | 7 => ![907626658985,94012627646,19275632829,515808752]
    | 9 => ![716307747105,91719107214,17837919685,616453362]
    | 10 => ![828644211839,100288430929,18696751157,529107088]
    | 12 => ![716307811839,91216885948,18379164953,616453362]
    | 13 => ![1077319738485,91216885948,17671345277,551031280]
    | 15 => ![871182912065,91216885948,17671345277,551031280]
    | 16 => ![716307747105,91216885948,17671345277,616453362]
    | 17 => ![835221519565,91216885948,17696116938,551031280]
    | 18 => ![716307811839,91216885948,20131550169,616453362]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126195066879,17700276503,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 107967087, 107967087, 128984990, 107967087, 107967087, 172598084, 106737330, 196419916, 196419916, 196419916, 196419916, 106737330, 106737330, 106737330, 106737330, 70336739, 133179726, 129410489, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3652897, 3652897, 3015894, 3652897, 3652897, 2203536, 3695637, 1915938, 1915938, 1915938, 1915938, 3695637, 3695637, 3695637, 3695637, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,126195066879,17700276503,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 172598084, 106737330, 196419916, 196419916, 196419916, 196419916, 106737330, 106737330, 106737330, 106737330, 70336738, 133179726, 129410489, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3652897, 3652897, 3015894, 3652897, 3652897, 2203536, 3695637, 1915938, 1915938, 1915938, 1915938, 3695637, 3695637, 3695637, 3695637, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨66736,126195066879,17700276503,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 172598084, 106737330, 196419916, 196419916, 196419916, 196419916, 106737330, 106737330, 106737330, 106737330, 70336739, 133179726, 129410489, 148042798, 162860960],[6949780, 6949780, 6949780, 6949780, 6949780, 3652897, 3652897, 3015894, 3652897, 3652897, 2203536, 3695637, 1915938, 1915938, 1915938, 1915938, 3695637, 3695637, 3695637, 3695637, 5706075, 2922919, 3005657, 2602487, 2355825]⟩,
⟨53888,91216105945,17135632882,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 119398268, 119398268, 128984990, 119398268, 119398268, 186572524, 114150348, 212323095, 170456466, 170456466, 212323095, 114150348, 114150348, 114150348, 114150348, 74797713, 133179726, 129410489, 148908043, 162860960],[4245750, 4245750, 4245750, 4245750, 4245750, 3284199, 3284199, 3015894, 3284199, 3284199, 2034824, 3437996, 1760045, 2229391, 2229391, 1760045, 3437996, 3437996, 3437996, 3437996, 5351486, 2922919, 3005657, 2588085, 2355825]⟩,
⟨49888,94011847643,14329972775,0,0,0,0,[112052616, 112052616, 112052616, 112052616, 112052616, 130240274, 130240274, 140697523, 130240274, 130240274, 193918737, 119922352, 170456466, 220683227, 220683227, 220683227, 119922352, 119922352, 119922352, 119922352, 77142799, 135127077, 131302726, 149362893, 163953536],[3510903, 3510903, 3510903, 3510903, 3510903, 2987442, 2987442, 2757899, 2987442, 2987442, 1946134, 3269531, 2229391, 1691229, 1691229, 1691229, 3269531, 3269531, 3269531, 3269531, 5189336, 2880174, 2964121, 2580513, 2337639]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[88433006, 88433006, 88433006, 88433006, 88433006, 120359971, 120359971, 130023911, 120359971, 120359971, 184585201, 114150348, 170456466, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 74163312, 133352460, 129578334, 148784995, 163019106],[4499655, 4499655, 4499655, 4499655, 4499655, 3257283, 3257283, 2992192, 3257283, 3257283, 2058817, 3437996, 2229391, 1778662, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5401590, 2919128, 3001972, 2590133, 2353193]⟩,
⟨58946,100287650926,18695704801,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 126146838, 126146838, 136275416, 126146838, 126146838, 170456466, 117539479, 170456466, 216298222, 216298222, 216298222, 117539479, 117539479, 117539479, 117539479, 75912769, 134391848, 130588306, 149124318, 163756080],[3862064, 3862064, 3862064, 3862064, 3862064, 3095326, 3095326, 2854967, 3095326, 3095326, 2229391, 3336221, 2229391, 1727324, 1727324, 1727324, 3336221, 3336221, 3336221, 3336221, 5274386, 2896312, 2979803, 2584485, 2340925]⟩,
⟨51784,91216105945,15533159345,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 119398268, 119398268, 134154102, 119398268, 119398268, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 74163312, 133179726, 130245593, 148784995, 163475239],[4499655, 4499655, 4499655, 4499655, 4499655, 3284199, 3284199, 2901531, 3284199, 3284199, 2058817, 3437996, 1778662, 1778662, 2229391, 1778662, 3437996, 3437996, 3437996, 3437996, 5401590, 2922919, 2987326, 2590133, 2345600]⟩,
⟨46746,91216105945,12866165380,0,0,0,0,[128984990, 128984990, 128984990, 128984990, 128984990, 119398267, 119398268, 128984990, 119398268, 119398268, 202197252, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79785498, 133179727, 129410489, 149875468, 162860960],[3015894, 3015894, 3015894, 3015894, 3015894, 3284199, 3284199, 3015894, 3284199, 3284199, 1846189, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5006608, 2922919, 3005657, 2571981, 2355825]⟩,
⟨49416,91216105945,14745389688,0,0,0,0,[107553393, 107553393, 107553393, 107553393, 107553393, 119398268, 119398268, 128984990, 119398268, 119398268, 192140822, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76575246, 133179726, 129410489, 149252811, 162860960],[3667275, 3667275, 3667275, 3667275, 3667275, 3284199, 3284199, 3015894, 3284199, 3284199, 1967599, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5228579, 2922919, 3005657, 2582346, 2355825]⟩,
⟨48940,91216105945,15229021976,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 119398267, 119398267, 128984990, 119398267, 119398267, 184585201, 114150348, 170456466, 210061484, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 74163312, 133179726, 129410489, 148784995, 162860960],[4499655, 4499655, 4499655, 4499655, 4499655, 3284199, 3284199, 3015894, 3284199, 3284199, 2058817, 3437996, 2229391, 1778662, 1778662, 2229391, 3437996, 3437996, 3437996, 3437996, 5401590, 2922919, 3005657, 2590133, 2355825]⟩,
⟨54848,91216105945,17695090734,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 128984990, 119398268, 119398268, 170456466, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76015205, 133179727, 129410489, 149144186, 162860960],[3827750, 3827750, 3827750, 3827750, 3827750, 3284199, 3284199, 3015894, 3284199, 3284199, 2229391, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5267303, 2922919, 3005657, 2584154, 2355825]⟩,
⟨50132,91216105945,14943617917,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 119398268, 119398268, 146945236, 119398268, 119398268, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 74163312, 133179726, 132312085, 148784995, 163475239],[4499655, 4499655, 4499655, 4499655, 4499655, 3284199, 3284199, 2620757, 3284199, 3284199, 2058817, 3437996, 1778662, 2229391, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5401590, 2922919, 2941965, 2590133, 2345600]⟩,
⟨51867,96664331962,18293519973,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 123447695, 123447695, 133359554, 123447695, 123447695, 186201202, 115149709, 211900524, 211900524, 170456466, 211900524, 115149709, 115149709, 115149709, 115149709, 74679178, 133907051, 130117229, 148885052, 163526865],[4293191, 4293191, 4293191, 4293191, 4293191, 3170867, 3170867, 2918972, 3170867, 3170867, 2039307, 3403263, 1763523, 1763523, 2229391, 1763523, 3403263, 3403263, 3403263, 3403263, 5360542, 2906954, 2990143, 2588467, 2344741]⟩]
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg mn ≤ 107610883097136988 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 ![5000000000000,1490000000000,0,0] 107610883097136988 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_18_0_0 107610883097136988 ≤ 109985726367748400 := by decide +kernel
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
  | none => ![1136225708167,91823254502,18266923005,494331215]
  | some i => match i.val with
    | 1 => ![440467756695,123556834866,18296929967,407526438]
    | 3 => ![440467756695,123556834866,18296929967,407526438]
    | 4 => ![440467756695,123556834866,18296929967,407526438]
    | 5 => ![1108141226247,91823254502,18266923005,507185450]
    | 7 => ![1243857617947,93806478867,19405195305,469344895]
    | 9 => ![1128226636447,91837873729,18328924005,497989599]
    | 10 => ![1174401561007,98481591130,19096620423,476849850]
    | 12 => ![1108141226247,91823254502,19240531305,507185450]
    | 13 => ![1376060800927,91823254502,18266923005,494331215]
    | 15 => ![1108680191927,91823254502,18266923005,506938576]
    | 16 => ![1111891473927,91823254502,18266923005,505468429]
    | 17 => ![1197915428567,91823254502,18266923005,494331215]
    | 18 => ![1232252703096,92480070097,21919198855,463270384]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 98643089, 98643089, 133332273, 98643089, 98643089, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4016657, 4016657, 2919571, 4016657, 4016657, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 98643089, 98643089, 133332273, 98643089, 98643089, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4016657, 4016657, 2919571, 4016657, 4016657, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,123556054863,18295854255,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 98643089, 98643089, 133332273, 98643089, 98643089, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[6207840, 6207840, 6207840, 6207840, 6207840, 4016657, 4016657, 2919571, 4016657, 4016657, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[106551988, 106551988, 106551988, 106551988, 106551988, 122726252, 122726252, 133332273, 122726252, 122726252, 184585201, 114150348, 170456466, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133179726, 129410489, 155658519, 169722927],[3702079, 3702079, 3702079, 3702079, 3702079, 3191058, 3191058, 2919571, 3191058, 3191058, 2058817, 3437996, 2229391, 2229391, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5192830, 2922919, 3005657, 2475717, 2241602]⟩,
⟨49888,93805698864,14374634524,0,0,0,0,[119601648, 119601648, 119601648, 119601648, 119601648, 130261033, 130261033, 141640830, 130261033, 130261033, 191206162, 118244854, 170456466, 217596264, 217596264, 217596264, 118244854, 118244854, 118244854, 118244854, 79205835, 134561125, 130752791, 156068464, 170987674],[3278507, 3278507, 3278507, 3278507, 3278507, 2986987, 2986987, 2737193, 2986987, 2986987, 1978883, 3316479, 2229391, 1716639, 1716639, 1716639, 3316479, 3316479, 3316479, 3316479, 5046688, 2892597, 2976192, 2468893, 2222978]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[108483291, 108483291, 108483291, 108483291, 108483291, 123841372, 123841372, 133784840, 123841372, 123841372, 185565079, 114373377, 211176604, 170456466, 211176604, 211176604, 114373377, 114373377, 114373377, 114373377, 77405067, 133189909, 129483604, 155719189, 169791817],[3634956, 3634956, 3634956, 3634956, 3634956, 3159849, 3159849, 2909637, 3159849, 3159849, 2046987, 3430245, 1769482, 2229391, 1769482, 1769482, 3430245, 3430245, 3430245, 3430245, 5171202, 2922696, 3004052, 2474707, 2240455]⟩,
⟨58946,98480811127,19095574067,0,0,0,0,[112923188, 112923188, 112923188, 112923188, 112923188, 126404937, 126404937, 139194170, 126404937, 126404937, 187817734, 116149397, 170456466, 213740169, 170456466, 213740169, 116149397, 116149397, 116149397, 116149397, 78124168, 134154338, 130357517, 155858665, 170615238],[3480646, 3480646, 3480646, 3480646, 3480646, 3088102, 3088102, 2790898, 3088102, 3088102, 2019791, 3375125, 2229391, 1748380, 2229391, 1748380, 3375125, 3375125, 3375125, 3375125, 5121480, 2901526, 2984869, 2472385, 2227474]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[106551988, 106551988, 106551988, 106551988, 106551988, 122726252, 122726252, 140438904, 122726252, 122726252, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133179726, 130558612, 155658519, 170804714],[3702079, 3702079, 3702079, 3702079, 3702079, 3191058, 3191058, 2763576, 3191058, 3191058, 2058817, 3437996, 1778662, 2229391, 1778662, 1778662, 3437996, 3437996, 3437996, 3437996, 5192830, 2922919, 2980455, 2475717, 2225187]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422441, 123422441, 133332273, 123422441, 123422441, 197655725, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81264689, 133179726, 129410489, 156467797, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 1901018, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4912674, 2922919, 3005657, 2462246, 2241602]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122756187, 122756187, 133332273, 122756187, 122756187, 184611505, 114150348, 170456466, 210091418, 210091418, 210091418, 114150348, 114150348, 114150348, 114150348, 77100663, 133179726, 129410489, 155660147, 169722927],[3700277, 3700277, 3700277, 3700277, 3700277, 3190220, 3190220, 2919571, 3190220, 3190220, 2058499, 3437996, 2229391, 1778415, 1778415, 1778415, 3437996, 3437996, 3437996, 3437996, 5192250, 2922919, 3005657, 2475690, 2241602]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 122934462, 122934462, 133332273, 122934462, 122934462, 184768159, 114150349, 210269693, 210269693, 210269693, 210269693, 114150349, 114150349, 114150349, 114150349, 77150671, 133179726, 129410489, 155669847, 169722927],[3689546, 3689546, 3689546, 3689546, 3689546, 3185231, 3185231, 2919571, 3185231, 3185231, 2056608, 3437996, 1776948, 1776948, 1776948, 1776948, 3437996, 3437996, 3437996, 3437996, 5188792, 2922919, 3005657, 2475528, 2241602]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 188964856, 114150348, 202924354, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78490356, 133179726, 129410489, 155929691, 169722927],[3402140, 3402140, 3402140, 3402140, 3402140, 3171574, 3171574, 2919571, 3171574, 3171574, 2005942, 3437996, 1837411, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5096160, 2922919, 3005657, 2471203, 2241602]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 129616746, 129616746, 159993644, 129616746, 129616746, 190640014, 117894739, 170456466, 216951977, 216951977, 170456466, 117894739, 117894739, 117894739, 117894739, 79025107, 133637226, 133717810, 156033410, 171117670],[3309736, 3309736, 3309736, 3309736, 3309736, 3001129, 3001129, 2403555, 3001129, 3001129, 1985718, 3326278, 2229391, 1721942, 1721942, 2229391, 3326278, 3326278, 3326278, 3326278, 5059185, 2912877, 2911108, 2469476, 2221409]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[109252438, 109252438, 109252438, 109252438, 109252438, 123422442, 123422442, 133332273, 123422442, 123422442, 185955319, 114150349, 211620704, 211620704, 211620704, 170456466, 114150349, 114150349, 114150349, 114150349, 77529640, 133179726, 129410489, 155743351, 169722927],[3608224, 3608224, 3608224, 3608224, 3608224, 3171574, 3171574, 2919571, 3171574, 3171574, 2042276, 3437996, 1765827, 1765827, 1765827, 2229391, 3437996, 3437996, 3437996, 3437996, 5162588, 2922919, 3005657, 2474305, 2241602]⟩]
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg mn ≤ 110869035443636432 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 ![5000000000000,1490000000000,0,0] 110869035443636432 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_1_0_0 110869035443636432 ≤ 113215277705231374 := by decide +kernel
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
  | none => ![1459688673382,100512438671,18192530412,460191299]
  | some i => match i.val with
    | 1 => ![440467522995,125488342865,17861023201,406356315]
    | 3 => ![440467522995,125488342865,17861023201,406356315]
    | 4 => ![440467522995,125488342865,17861023201,406356315]
    | 5 => ![1397627503662,100512438671,17831015712,482148837]
    | 7 => ![1467947296142,100528438720,18445629312,457461346]
    | 9 => ![1417712913862,100512438671,17847627012,474497935]
    | 10 => ![1529516179642,100608356906,18625948773,451261859]
    | 12 => ![1390765651496,100512438671,18963390312,484762660]
    | 13 => ![1577561924262,100512438671,17831015712,468126883]
    | 15 => ![1461173477482,100512438671,17831015712,468126883]
    | 16 => ![1604757510082,102783937978,19384524612,434026259]
    | 17 => ![1577561924262,100512438671,17831015712,468126883]
    | 18 => ![1749596851496,103258931590,22871321499,403074519]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 137165290, 133283254, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,125487562862,17859947489,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4198197, 4198197, 3053030, 4198197, 4198197, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 170456466, 114150348, 214300521, 214300521, 214300521, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 137165290, 133283254, 161133485, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3191058, 3191058, 2912298, 3191058, 3191058, 2229391, 3437996, 1743768, 1743768, 1743768, 1743768, 3437996, 3437996, 3437996, 3437996, 5110612, 2835434, 2920647, 2384581, 2169350]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 191740693, 116361187, 218204570, 170456466, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 137178570, 134008034, 161345893, 176112614],[3339124, 3339124, 3339124, 3339124, 3339124, 3081795, 3081795, 2813823, 3081795, 3081795, 1972430, 3369198, 1711632, 2229391, 1711632, 1711632, 3369198, 3369198, 3369198, 3369198, 5034890, 2835142, 2904737, 2381045, 2161105]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841373, 123841372, 170456466, 114210102, 214529786, 214529786, 214529786, 214529786, 114210102, 114210102, 114210102, 114210102, 78594152, 137165290, 133302843, 161194155, 175448167],[3463484, 3463484, 3463484, 3463484, 3463484, 3159849, 3159849, 2909637, 3159849, 3159849, 2229391, 3435919, 1741881, 1741881, 1741881, 1741881, 3435919, 3435919, 3435919, 3435919, 5088983, 2835434, 2920217, 2383571, 2169127]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920450, 194744355, 116914072, 170456466, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 137244902, 134189286, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 1936167, 3353724, 2229391, 1700072, 1700072, 2229391, 3353724, 3353724, 3353724, 3353724, 4968591, 2833686, 2900759, 2377949, 2159044]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 141929096, 122345288, 122345288, 187975366, 116246879, 213919557, 213919557, 170456466, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 137165290, 134618601, 161112758, 176687904],[3538409, 3538409, 3538409, 3538409, 3538409, 3201720, 3201720, 2730865, 3201720, 3201720, 2017888, 3372397, 1746904, 1746904, 2229391, 1746904, 3372397, 3372397, 3372397, 3372397, 5118001, 2835434, 2891335, 2384926, 2154160]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 137165291, 133283254, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2835434, 2920647, 2375534, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 137165291, 133283254, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 1976419, 3437996, 1742805, 2229391, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5042184, 2835434, 2920647, 2381386, 2169350]⟩,
⟨48940,102783157975,12822947721,0,0,0,0,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 198415019, 119738509, 224914226, 224914226, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 139050617, 135115222, 161759142, 177155831],[3032810, 3032810, 3032810, 3032810, 3032810, 2899957, 2899957, 2663389, 2899957, 2899957, 1891851, 3274676, 1656401, 1656401, 1656401, 1656401, 3274676, 3274676, 3274676, 3274676, 4898264, 2794049, 2880434, 2374166, 2148511]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 137165291, 133283254, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2229391, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4923443, 2835434, 2920647, 2375534, 2169350]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 205481032, 127072654, 233841338, 233841338, 233841338, 233841338, 127072654, 127072654, 127072654, 127072654, 83762713, 139444857, 139227386, 162196643, 177584982],[2773919, 2773919, 2773919, 2773919, 2773919, 2723446, 2723446, 2229391, 2723446, 2723446, 1816366, 3069415, 1582918, 1582918, 1582918, 1582918, 3069415, 3069415, 3069415, 3069415, 4764167, 2785396, 2790169, 2366884, 2143330]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171802, 191337800, 115450762, 216860215, 216860215, 216860215, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 137165290, 133709569, 161320947, 175831393],[3357615, 3357615, 3357615, 3357615, 3357615, 3094627, 3094627, 2854375, 3094627, 3094627, 1977294, 3394678, 1722698, 1722698, 1722698, 1722698, 3394678, 3394678, 3394678, 3394678, 5043783, 2835434, 2911289, 2381460, 2164501]⟩]
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg mn ≤ 116263585034256084 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 ![5000000000000,1490000000000,0,0] 116263585034256084 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_0_0_0 116263585034256084 ≤ 118638428304867496 := by decide +kernel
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
  | none => ![1321273811622,100512438671,17812151231,511233252]
  | some i => match i.val with
    | 1 => ![440467522995,125571931608,17842158719,406356315]
    | 3 => ![440467522995,125571931608,17842158719,406356315]
    | 4 => ![440467522995,125571931608,17842158719,406356315]
    | 5 => ![1417946311162,100512438671,17812151231,474409022]
    | 7 => ![1482644704842,100602788416,18429076031,457399127]
    | 9 => ![1438032052422,100516355454,17828762531,467762244]
    | 10 => ![1529516179642,100693597509,18607084291,451261860]
    | 12 => ![1392335651496,100512438671,20862178969,484164655]
    | 13 => ![1821052250482,100512438671,17812151231,468126884]
    | 15 => ![1461173477482,100512438671,17812151231,468126884]
    | 16 => ![1614460878682,102656400172,19278434831,435941044]
    | 17 => ![1577561924262,100512438671,17812151231,468126884]
    | 18 => ![1749596851496,103258931590,21404234137,406735471]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336738, 137165291, 133283254, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,125571151605,17841083007,135946600,2862185,100334165,3945200,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5653378, 5653378, 5653378, 5653378, 5653378, 4255150, 4255150, 3095723, 4255150, 4255150, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 170456466, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78597786, 137165290, 133283254, 161194860, 175429710],[3462835, 3462835, 3462835, 3462835, 3462835, 3191058, 3191058, 2912298, 3191058, 3191058, 2229391, 3437996, 1742805, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 5088732, 2835434, 2920647, 2383559, 2169350]⟩,
⟨49888,100602008413,12902226716,0,0,0,0,[118611540, 118611540, 118611540, 118611540, 118611540, 126318210, 126318210, 138166689, 126318210, 126318210, 192457714, 116369503, 218585957, 170456466, 218585957, 218585957, 116369503, 116369503, 116369503, 116369503, 79605360, 137240280, 134010760, 161390288, 176115182],[3306217, 3306217, 3306217, 3306217, 3306217, 3090530, 3090530, 2813452, 3090530, 3090530, 1963773, 3368965, 1708492, 2229391, 1708492, 1708492, 3368965, 3368965, 3368965, 3368965, 5019063, 2833788, 2904678, 2380306, 2161074]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 190281268, 114210102, 214529786, 214529786, 170456466, 170456466, 114210102, 114210102, 114210102, 114210102, 78910587, 137168541, 133302843, 161255531, 175448167],[3406989, 3406989, 3406989, 3406989, 3406989, 3159849, 3159849, 2909637, 3159849, 3159849, 1990049, 3435919, 1741881, 1741881, 2229391, 2229391, 3435919, 3435919, 3435919, 3435919, 5067103, 2835362, 2920217, 2382549, 2169127]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 170456466, 116914072, 170456466, 219608864, 219608864, 219608864, 116914072, 116914072, 116914072, 116914072, 80335310, 137315651, 134189286, 161531868, 176283394],[3201273, 3201273, 3201273, 3201273, 3201273, 3017701, 3017701, 2789196, 3017701, 3017701, 2229391, 3353724, 2229391, 1700072, 1700072, 1700072, 3353724, 3353724, 3353724, 3353724, 4968591, 2832133, 2900759, 2377949, 2159044]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111386791, 111386791, 111386791, 111386791, 111386791, 121304366, 121304366, 155928888, 121304366, 121304366, 188051950, 116294240, 170456466, 170456466, 214006711, 214006711, 116294240, 116294240, 116294240, 116294240, 78198935, 137165290, 136880360, 161117500, 176691829],[3534044, 3534044, 3534044, 3534044, 3534044, 3230853, 3230853, 2471216, 3230853, 3230853, 2016963, 3371071, 2229391, 2229391, 1746186, 1746186, 3371071, 3371071, 3371071, 3371071, 5116310, 2835434, 2841688, 2384847, 2154113]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84875520, 137165290, 133283254, 162412482, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4698011, 2835434, 2920647, 2363291, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 137165290, 133283254, 161325432, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3162990, 3162990, 2912298, 3162990, 3162990, 1976419, 3437996, 2229391, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 5042184, 2835434, 2920647, 2381386, 2169350]⟩,
⟨48940,102655620169,12849476990,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 198888403, 119424751, 224324870, 224324870, 224324870, 224324870, 119424751, 119424751, 119424751, 119424751, 81658189, 138944761, 135012362, 161788452, 177058914],[3011224, 3011224, 3011224, 3011224, 3011224, 2912894, 2912894, 2677365, 2912894, 2912894, 1886136, 3283458, 1661252, 1661252, 1661252, 1661252, 3283458, 3283458, 3283458, 3283458, 4889281, 2796373, 2882692, 2373678, 2149681]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729133, 123729133, 197088276, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 81083546, 137165290, 133283254, 161676995, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3162990, 3162990, 2912298, 3162990, 3162990, 1907869, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4923443, 2835434, 2920647, 2375534, 2169350]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 159885493, 141138994, 141138994, 205481032, 127072654, 233841338, 233841338, 233841338, 170456466, 127072654, 127072654, 127072654, 127072654, 83762713, 139444857, 137519576, 162196643, 177584982],[2773919, 2773919, 2773919, 2773919, 2773919, 2748208, 2748208, 2405355, 2748208, 2748208, 1816366, 3069415, 1582918, 1582918, 1582918, 2229391, 3069415, 3069415, 3069415, 3069415, 4764167, 2785396, 2827657, 2366884, 2143330]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 117359139, 117359139, 133663588, 117359139, 117359139, 184585201, 114150348, 210061484, 210061484, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 77092266, 137165290, 133283254, 160902851, 175429710],[3731625, 3731625, 3731625, 3731625, 3731625, 3341268, 3341268, 2912298, 3341268, 3341268, 2058817, 3437996, 1778662, 1778662, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 5192830, 2835434, 2920647, 2388420, 2169350]⟩]
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg mn ≤ 115813406300693858 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 ![5000000000000,1490000000000,0,0] 115813406300693858 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_1_0_0 115813406300693858 ≤ 118159648562288800 := by decide +kernel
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
  | none => ![1890849062152,111476029485,19927630687,429661756]
  | some i => match i.val with
    | 1 => ![440467644162,119740601946,19158185395,406356295]
    | 3 => ![440467644162,119740601946,19158185395,406356295]
    | 4 => ![440467644162,119740601946,19158185395,406356295]
    | 5 => ![1843888863272,110293415723,19128178179,446623452]
    | 7 => ![1866722733592,110293415723,19128178179,446623452]
    | 9 => ![1699532573971,110293415723,21258969257,477052203]
    | 10 => ![2017716220052,110293415723,19128178179,446623452]
    | 12 => ![1929728973971,111376295687,21762685497,421411299]
    | 13 => ![2433960937592,110293415723,19128178179,446623452]
    | 15 => ![1948521369452,110293415723,19128178179,446623452]
    | 16 => ![2219272173971,114234599719,22599191705,373703795]
    | 17 => ![2102101427692,110293415723,19128178179,446623452]
    | 18 => ![2479828973971,116068705605,26376449977,354815452]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 143815982, 139745719, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 143815982, 139745719, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨66736,119739821943,19157109683,135946600,2862185,100334165,3945200,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5095964, 5095964, 5095964, 5095964, 5095964, 4166485, 4166485, 3451282, 4166485, 4166485, 2346472, 3914394, 2041998, 2041998, 2041998, 2041998, 3914394, 3914394, 3914394, 3914394, 5706075, 2689447, 2778791, 2296015, 2079200]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 195723311, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 80647816, 143815982, 139745719, 168453964, 182896826],[3198267, 3198267, 3198267, 3198267, 3198267, 3017701, 3017701, 2781577, 3017701, 3017701, 1924348, 3437996, 1742805, 2229391, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 4949347, 2689447, 2778791, 2262725, 2079200]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920450, 170456466, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 143815982, 139745719, 168522936, 182896826],[3155822, 3155822, 3155822, 3155822, 3155822, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 1742805, 1742805, 2229391, 1742805, 3437996, 3437996, 3437996, 3437996, 4928207, 2689447, 2778791, 2261577, 2079200]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 188680844, 116683158, 214722404, 170456466, 214722404, 170456466, 116683158, 116683158, 116683158, 116683158, 78399693, 143815982, 142258799, 168017921, 184191172],[3482123, 3482123, 3482123, 3482123, 3482123, 3159849, 3159849, 2600610, 3159849, 3159849, 2009371, 3360187, 1740295, 2229391, 1740295, 2229391, 3360187, 3360187, 3360187, 3360187, 5102429, 2689447, 2723628, 2269983, 2063574]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 204203522, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 143815982, 139745719, 168979027, 182896826],[2904605, 2904605, 2904605, 2904605, 2904605, 3017701, 3017701, 2781577, 3017701, 3017701, 1826881, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4788412, 2689447, 2778791, 2253985, 2079200]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 158850987, 136621534, 136621534, 199911027, 123628077, 227502566, 227502566, 227502566, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 145137147, 142852804, 168713252, 184766663],[3038702, 3038702, 3038702, 3038702, 3038702, 2847369, 2847369, 2422575, 2847369, 2847369, 1873790, 3165819, 1635095, 1635095, 1635095, 1635095, 3165819, 3165819, 3165819, 3165819, 4869874, 2660446, 2710589, 2258409, 2056626]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 89837253, 143815982, 139745719, 170236336, 182896826],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 2229391, 1742805, 2229391, 2229391, 3437996, 3437996, 3437996, 3437996, 4428759, 2689447, 2778791, 2233056, 2079200]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 143815982, 139745719, 168770017, 182896826],[3005487, 3005487, 3005487, 3005487, 3005487, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 1742805, 1742805, 1742805, 1742805, 3437996, 3437996, 3437996, 3437996, 4852475, 2689447, 2778791, 2257464, 2079200]⟩,
⟨48940,114233819716,10441083929,0,0,0,0,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 214036472, 126637090, 237872372, 237872372, 237872372, 237872372, 126637090, 126637090, 126637090, 126637090, 86493813, 147967336, 143839250, 169587847, 185490521],[2613168, 2613168, 2613168, 2613168, 2613168, 2525021, 2525021, 2320937, 2525021, 2525021, 1745941, 3081605, 1549736, 1549736, 1549736, 1549736, 3081605, 3081605, 3081605, 3081605, 4601804, 2603744, 2688936, 2243850, 2047887]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150349, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 84669064, 143815983, 139745719, 169233921, 182896826],[2781577, 2781577, 2781577, 2781577, 2781577, 3017701, 3017701, 2781577, 3017701, 3017701, 2229391, 3437996, 2229391, 1742805, 1742805, 2229391, 3437996, 3437996, 3437996, 3437996, 4710285, 2689446, 2778791, 2249742, 2079200]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 226747795, 140224350, 202924354, 258043321, 258043321, 250671240, 140224350, 140224350, 140224350, 140224350, 90551571, 149329403, 148293564, 170374885, 186141913],[2325097, 2325097, 2325097, 2325097, 2325097, 2397372, 2397372, 1962923, 2397372, 2397372, 1641308, 2768285, 1837411, 1406624, 1406624, 1444382, 2768285, 2768285, 2768285, 2768285, 4392696, 2581071, 2598313, 2230749, 2040023]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 198014267, 116930007, 170456466, 170456466, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 144753780, 140656975, 168595812, 183755431],[3110974, 3110974, 3110974, 3110974, 3110974, 2894751, 2894751, 2657765, 2894751, 2894751, 1896690, 3353278, 2229391, 2229391, 1699826, 1699826, 3353278, 3353278, 3353278, 3353278, 4905870, 2668861, 2758789, 2260364, 2068835]⟩]
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg mn ≤ 124040505243367654 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 ![5000000000000,1490000000000,0,0] 124040505243367654 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_0_0_0_0 124040505243367654 ≤ 126487179244820430 := by decide +kernel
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
  | none => ![1563023485196,121477931557,23155517860,428297785]
  | some i => match i.val with
    | 1 => ![440467429084,125183291814,17929867761,406356235]
    | 3 => ![415725206353,125183291814,17929867761,430885918]
    | 4 => ![415725206353,125183291814,17929867761,430885918]
    | 5 => ![1397627369327,112373099859,17899860799,498542006]
    | 7 => ![1405530433647,112373099859,17899860799,498542006]
    | 9 => ![1301959636887,112373099859,17899860799,518590426]
    | 10 => ![1529516376367,112829140152,17899860799,498542006]
    | 12 => ![1330356308387,112434030471,18896313799,507773591]
    | 13 => ![1820947501187,112373099859,17899860799,498542006]
    | 15 => ![1461173343147,112373099859,17899860799,498542006]
    | 16 => ![1584183983107,115378400395,19624425183,460678806]
    | 17 => ![1577562120987,112373099859,17899860799,498542006]
    | 18 => ![1672811085196,114147356952,21082191161,434900251]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125182511811,17928792049,135946600,2862185,100334165,3945200,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 159674854, 98745404, 207533203, 207533203, 207533203, 207533203, 98745404, 98745404, 98745404, 98745404, 70722064, 133179726, 129410489, 154422962, 169722927],[5495874, 5495874, 5495874, 5495874, 5495874, 4563721, 4563721, 4095235, 4563721, 4563721, 2408861, 4012333, 1799473, 1799473, 1799473, 1799473, 4012333, 4012333, 4012333, 4012333, 5675414, 2922919, 3005657, 2496284, 2241602]⟩,
⟨66736,125182511811,17928792049,128310011,3034785,94698049,4183354,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 158467783, 97998933, 207533203, 207533203, 207533203, 170456466, 97998932, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 2428954, 4043875, 1799473, 1799473, 1799473, 2229391, 4043876, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,125182511811,17928792049,128310011,3034785,94698049,4183354,[70999002, 70999002, 70999002, 70999002, 70999002, 85491098, 85491098, 94925927, 85491098, 85491098, 158467783, 97998933, 202924354, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5653378, 5653378, 5653378, 5653378, 5653378, 4661415, 4661415, 4173725, 4661415, 4661415, 2428954, 4043875, 1837411, 1799473, 1799473, 1799473, 4043876, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,112372319856,12442457946,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 114043261, 114043261, 130652986, 114043261, 114043261, 183355064, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78281351, 133179726, 129410489, 155889152, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3441718, 3441718, 2978383, 3441718, 3441718, 2073668, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5110612, 2922919, 3005657, 2471878, 2241602]⟩,
⟨49888,112372319856,10352210660,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 114043261, 114043261, 130652986, 114043261, 114043261, 183740604, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78404425, 133179726, 129410489, 155913024, 169722927],[3497357, 3497357, 3497357, 3497357, 3497357, 3441718, 3441718, 2978383, 3441718, 3441718, 2069014, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5102102, 2922919, 3005657, 2471480, 2241602]⟩,
⟨53272,112372319856,13482758750,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 178687876, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 76791474, 133179726, 129410489, 155600178, 169722927],[3785327, 3785327, 3785327, 3785327, 3785327, 3460083, 3460083, 3098249, 3460083, 3460083, 2130015, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5213628, 2922919, 3005657, 2476688, 2241602]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 130652986, 118593941, 118593941, 170456466, 110485302, 207533203, 170456466, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80335310, 133179726, 129410489, 156287536, 169722927],[3201273, 3201273, 3201273, 3201273, 3201273, 3306710, 3306709, 2978383, 3306709, 3306709, 2229391, 3565376, 1799473, 2229391, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4968591, 2922919, 3005657, 2465246, 2241602]⟩,
⟨51784,112433250468,10799162422,0,0,0,0,[106428454, 106428454, 106428454, 106428454, 106428454, 115434855, 115434855, 128174287, 115434855, 115434855, 180073216, 111360067, 214265996, 214265996, 214265996, 214265996, 111360067, 111360067, 111360067, 111360067, 77233707, 133222167, 130585552, 155685953, 170830097],[3706372, 3706372, 3706372, 3706372, 3706372, 3395123, 3395123, 3038583, 3395123, 3395123, 2113290, 3534973, 1744052, 1744052, 1744052, 1744052, 3534973, 3534973, 3534973, 3534973, 5183050, 2921988, 2979863, 2475260, 2224880]⟩,
⟨46746,112372319856,8305092200,0,0,0,0,[130652986, 130652986, 130652986, 130652986, 130652986, 114043261, 114043261, 130652986, 114043261, 114043261, 202924354, 110485302, 207533203, 202924354, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 84873887, 133179726, 129410489, 157167833, 169722927],[2978383, 2978383, 2978383, 2978383, 2978383, 3441718, 3441718, 2978383, 3441718, 3441718, 1837411, 3565376, 1799473, 1837411, 1837411, 1799473, 3565376, 3565376, 3565376, 3565376, 4698108, 2922919, 3005657, 2450593, 2241602]⟩,
⟨49416,112372319856,10188360245,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 114043261, 114043261, 130652986, 114043261, 114043261, 186455166, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 79270978, 133179726, 129410489, 156081099, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3441718, 3441718, 2978383, 3441718, 3441718, 2036241, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5042184, 2922919, 3005657, 2468682, 2241602]⟩,
⟨48940,115377620392,10203160787,0,0,0,0,[126734677, 126734677, 126734677, 126734677, 126734677, 132596977, 132596977, 143243449, 132596977, 132596977, 170456466, 116689955, 219187888, 219187888, 219187888, 219187888, 116689955, 116689955, 116689955, 116689955, 81186672, 135273044, 131444561, 156452665, 171464666],[3078874, 3078874, 3078874, 3078874, 3078874, 2935711, 2935711, 2702014, 2935711, 2935711, 2229391, 3359997, 1703538, 1703538, 1703538, 1703538, 3359997, 3359997, 3359997, 3359997, 4917312, 2876970, 2961007, 2462497, 2217219]⟩,
⟨54848,112372319856,12981946865,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 114043261, 114043261, 130652986, 114043261, 114043261, 192133213, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81083546, 133179726, 129410489, 156432663, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3441718, 3441718, 2978383, 3441718, 3441718, 1967691, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4923443, 2922919, 3005657, 2462830, 2241602]⟩,
⟨50132,114146576949,9942289339,0,0,0,0,[133824830, 133824830, 133824830, 133824830, 133824830, 129133696, 129133696, 153884100, 129133696, 129133696, 170456466, 121691772, 202924354, 202924354, 202924354, 229037679, 121691772, 121691772, 121691772, 121691772, 82566896, 134415571, 133163629, 156720371, 171686234],[2908759, 2908759, 2908759, 2908759, 2908759, 3011732, 3011732, 2505254, 3011732, 3011732, 2229391, 3220010, 1837411, 1837411, 1837411, 1622459, 3220010, 3220010, 3220010, 3220010, 4835258, 2895792, 2923273, 2458041, 2214544]⟩,
⟨65075,121477151554,23154391651,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166246, 170456466, 118379534, 242842133, 202924354, 242842133, 242842133, 118379534, 118379534, 118379534, 118379534, 80857131, 139521622, 135572897, 156388747, 171411765],[3126252, 3126252, 3126252, 3126252, 3126252, 2967117, 2967117, 2649369, 2967117, 2967117, 2229391, 3312710, 1508828, 1837411, 1508828, 1508828, 3312710, 3312710, 3312710, 3312710, 4936903, 2783711, 2870388, 2463561, 2217858]⟩]
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg mn ≤ 117185876217401300 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 ![5000000000000,1490000000000,0,0] 117185876217401300 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_22_16_0_0_0 117185876217401300 ≤ 119715540031901866 := by decide +kernel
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
  | none => ![1343729192148,100512438671,17290475777,536573947]
  | some i => match i.val with
    | 1 => ![440467756696,127883484004,17320482739,406356217]
    | 3 => ![440467756696,127883484004,17320482739,406356217]
    | 4 => ![440467756696,127883484004,17320482739,406356217]
    | 5 => ![1397627415448,100512438671,17290475777,517828859]
    | 7 => ![1445970783008,100574430034,18041594177,501511563]
    | 9 => ![1414120162528,100512438671,17290475777,512092971]
    | 10 => ![1529516422488,101280929005,18477102753,478117724]
    | 12 => ![1403151996937,100512438671,20631387227,515907523]
    | 13 => ![1577561836048,100512438671,17290475777,503580620]
    | 15 => ![1461173389268,100512438671,17290475777,503580620]
    | 16 => ![1624330796937,103323921715,18903798513,468159660]
    | 17 => ![1577561836048,100512438671,17290475777,503580620]
    | 18 => ![1749596833988,103258931590,22972363307,430578915]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5383675, 5383675, 5383675, 5383675, 5383675, 4941952, 4941952, 4436383, 4941952, 4941952, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043876, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 181288125, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77621535, 133179726, 129410489, 155761175, 169722927],[3519330, 3519330, 3519330, 3519330, 3519330, 3498839, 3498839, 3132902, 3498839, 3498839, 2098622, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5156234, 2922919, 3005657, 2474008, 2241602]⟩,
⟨49888,100573650031,12908370507,0,0,0,0,[115677619, 115677619, 115677619, 115677619, 115677619, 115668386, 115668386, 128433591, 115668386, 115668386, 170456466, 113187170, 202924354, 212608332, 212608332, 212608332, 113187170, 113187170, 113187170, 113187170, 78374405, 133222906, 130296243, 155907201, 170557503],[3388329, 3388329, 3388329, 3388329, 3388329, 3388587, 3388587, 3031326, 3388587, 3388587, 2229391, 3471472, 1837411, 1757697, 1757697, 1757697, 3471472, 3471472, 3471472, 3471472, 5104177, 2921972, 2986214, 2471577, 2228171]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 182092722, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 77878382, 133179726, 129410489, 155810993, 169722927],[3473474, 3473474, 3473474, 3473474, 3473474, 3460083, 3460083, 3098249, 3460083, 3460083, 2088908, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5138475, 2922919, 3005657, 2473179, 2241602]⟩,
⟨58946,101280149002,18476056397,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134672143, 121317173, 121317173, 187722353, 114657999, 215371105, 215371105, 202924354, 202924354, 114657999, 114657999, 114657999, 114657999, 79675494, 133715012, 130778425, 156159559, 171011826],[3201273, 3201273, 3201273, 3201273, 3201273, 3230494, 3230494, 2890160, 3230494, 3230494, 2020943, 3420353, 1734955, 1734955, 1837411, 1837411, 3420353, 3420353, 3420353, 3420353, 5014214, 2911169, 2975630, 2467376, 2222687]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[112252109, 112252109, 112252109, 112252109, 112252109, 112773262, 112773262, 125218960, 112773262, 112773262, 181557632, 112278053, 230109174, 230109174, 230109174, 230109174, 112278053, 112278053, 112278053, 112278053, 77707568, 133179726, 133350635, 155777862, 170906166],[3503970, 3503970, 3503970, 3503970, 3503970, 3485857, 3485857, 3121294, 3485857, 3485857, 2095368, 3503068, 1613639, 1613639, 1613639, 1613639, 3503068, 3503068, 3503068, 3503068, 5150285, 2922919, 2919168, 2473730, 2223962]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 170456466, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 133179726, 129410489, 156304685, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402541, 3402541, 3093700, 3402541, 3402541, 1992645, 3565376, 2229391, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4962669, 2922919, 3005657, 2464961, 2241602]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115170480, 115170480, 126204920, 115170480, 115170480, 170456466, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 78611162, 133179726, 129410489, 155953122, 169722927],[3354291, 3354291, 3354291, 3354291, 3354291, 3402541, 3402541, 3093700, 3402541, 3402541, 2229391, 3565376, 1799473, 1799473, 1799473, 1837411, 3565376, 3565376, 3565376, 3565376, 5087807, 2922919, 3005657, 2470813, 2241602]⟩,
⟨48940,103323141712,12710625155,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 170456466, 116289805, 218436255, 202924354, 218436255, 218436255, 116289805, 116289805, 116289805, 116289805, 81152077, 135138042, 131313380, 156445955, 171459113],[2993893, 2993893, 2993893, 2993893, 2993893, 3051077, 3051077, 2817476, 3051077, 3051077, 2229391, 3371196, 1709725, 1837411, 1709725, 1709725, 3371196, 3371196, 3371196, 3371196, 4919369, 2879933, 2963887, 2462609, 2217286]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 133179726, 129410489, 156304685, 169722927],[3093700, 3093700, 3093700, 3093700, 3093700, 3402541, 3402541, 3093700, 3402541, 3402541, 1992645, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4962669, 2922919, 3005657, 2464961, 2241602]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 133800756, 133800756, 151228333, 133800756, 133800756, 198459029, 122730139, 245926580, 202924354, 245926580, 245926580, 122730139, 122730139, 122730139, 122730139, 83102897, 135092773, 136111220, 156824334, 171772278],[2773919, 2773919, 2773919, 2773919, 2773919, 2909287, 2909287, 2549461, 2909287, 2909287, 1891320, 3190949, 1483438, 1837411, 1483438, 1483438, 3190949, 3190949, 3190949, 3190949, 4803393, 2880927, 2858571, 2456311, 2213506]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[107498308, 107498308, 107498308, 107498308, 107498308, 108755513, 108755513, 120757810, 108755513, 108755513, 178658690, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 76782157, 133179726, 129410489, 155598370, 169722927],[3669189, 3669189, 3669189, 3669189, 3669189, 3625495, 3625495, 3246149, 3625495, 3625495, 2130367, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5214273, 2922919, 3005657, 2476718, 2241602]⟩]
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg mn ≤ 111449305680585488 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 ![5000000000000,1490000000000,0,0] 111449305680585488 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_17_1_0_0 111449305680585488 ≤ 113795547942180430 := by decide +kernel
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
  | none => ![1343729326481,100512438671,17290475250,536573947]
  | some i => match i.val with
    | 1 => ![440467522995,127883484004,17320482739,406356217]
    | 3 => ![440467522995,127883484004,17320482739,406356217]
    | 4 => ![440467522995,127883484004,17320482739,406356217]
    | 5 => ![1397627549781,100512438671,17290475250,517828859]
    | 7 => ![1445970586281,100574430034,18041594550,501511563]
    | 9 => ![1414119965801,100512438671,17290475250,512092971]
    | 10 => ![1529516225761,101280929005,18477102753,478117515]
    | 12 => ![1403151948001,100512438671,20582123629,515907523]
    | 13 => ![1577561970381,100512438671,17290475250,503580411]
    | 15 => ![1461173523601,100512438671,17290475250,503580411]
    | 16 => ![1624330563235,102871877620,18903809029,468159451]
    | 17 => ![1577561970381,100512438671,17290475250,503580411]
    | 18 => ![1749596963235,103258931590,22515196445,430579016]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941952, 4941952, 4436383, 4941952, 4941952, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946600,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 137165291, 133283254, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941953, 4941953, 4436383, 4941953, 4941953, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043876, 4043876, 4043876, 4043876, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,127882704001,17319407027,135946601,2862185,100334165,3945200,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[5383675, 5383675, 5383675, 5383675, 5383675, 4941952, 4941952, 4436383, 4941952, 4941952, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 181288125, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 77621535, 137165291, 133283254, 161005508, 175429710],[3519330, 3519330, 3519330, 3519330, 3519330, 3498839, 3498839, 3132902, 3498839, 3498839, 2098622, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5156234, 2835434, 2920647, 2386711, 2169350]⟩,
⟨49888,100573650031,12908370507,0,0,0,0,[115677619, 115677619, 115677619, 115677619, 115677619, 115668386, 115668386, 128433591, 115668386, 115668386, 170456466, 113187170, 202924354, 212608332, 212608332, 212608332, 113187170, 113187170, 113187170, 113187170, 78374405, 137216743, 134169008, 161151533, 176264287],[3388329, 3388329, 3388329, 3388329, 3388329, 3388587, 3388587, 3031326, 3388587, 3388587, 2229391, 3471472, 1837411, 1757697, 1757697, 1757697, 3471472, 3471472, 3471472, 3471472, 5104177, 2834304, 2901204, 2384280, 2159274]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 182092722, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77878382, 137165290, 133283254, 161055325, 175429710],[3473474, 3473474, 3473474, 3473474, 3473474, 3460083, 3460083, 3098249, 3460083, 3460083, 2088908, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5138475, 2835434, 2920647, 2385882, 2169350]⟩,
⟨58946,101280149002,18476056397,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134672143, 121317173, 121317173, 187722353, 114657999, 215371105, 215371105, 202924354, 202924354, 114657999, 114657999, 114657999, 114657999, 79675494, 137803131, 134651190, 161403891, 176718610],[3201273, 3201273, 3201273, 3201273, 3201273, 3230494, 3230494, 2890160, 3230494, 3230494, 2020943, 3420353, 1734955, 1734955, 1837411, 1837411, 3420353, 3420353, 3420353, 3420353, 5014214, 2821433, 2890620, 2380080, 2153789]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[112252109, 112252109, 112252109, 112252109, 112252109, 112773262, 112773262, 125218960, 112773262, 112773262, 181557632, 112278053, 229776223, 229776223, 229776223, 229776223, 112278053, 112278053, 112278053, 112278053, 77707568, 137165290, 137165290, 161022195, 176612949],[3503970, 3503970, 3503970, 3503970, 3503970, 3485857, 3485857, 3121294, 3485857, 3485857, 2095368, 3503068, 1616380, 1616380, 1616380, 1616380, 3503068, 3503068, 3503068, 3503068, 5150285, 2835434, 2835434, 2386433, 2155065]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 170456466, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 137165290, 133283254, 161549018, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3402541, 3402541, 3093700, 3402541, 3402541, 1992645, 3565376, 2229391, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4962669, 2835434, 2920647, 2377664, 2169350]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115170480, 115170480, 126204920, 115170480, 115170480, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78611162, 137165291, 133283254, 161197455, 175429710],[3354291, 3354291, 3354291, 3354291, 3354291, 3402541, 3402541, 3093700, 3402541, 3402541, 2229391, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5087807, 2835434, 2920647, 2383516, 2169350]⟩,
⟨48940,102871097617,12804655307,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 170456466, 116289805, 218436255, 202924354, 218436255, 218436255, 116289805, 116289805, 116289805, 116289805, 81152077, 139123606, 135186145, 161690287, 177165896],[2993893, 2993893, 2993893, 2993893, 2993893, 3051077, 3051077, 2817476, 3051077, 3051077, 2229391, 3371196, 1709725, 1837411, 1709725, 1709725, 3371196, 3371196, 3371196, 3371196, 4919369, 2792447, 2878877, 2375312, 2148389]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 137165290, 133283254, 161549018, 175429710],[3093700, 3093700, 3093700, 3093700, 3093700, 3402541, 3402541, 3093700, 3402541, 3402541, 1992645, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4962669, 2835434, 2920647, 2377664, 2169350]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 133800756, 133800756, 151228333, 133800756, 133800756, 198459029, 122730139, 242837525, 202924354, 202924354, 242837525, 122730139, 122730139, 122730139, 122730139, 83102897, 139444857, 139444857, 162068666, 177479062],[2773919, 2773919, 2773919, 2773919, 2773919, 2909287, 2909287, 2549461, 2909287, 2909287, 1891320, 3190949, 1508866, 1837411, 1837411, 1508866, 3190949, 3190949, 3190949, 3190949, 4803393, 2785396, 2785396, 2369014, 2144608]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[107498308, 107498308, 107498308, 107498308, 107498308, 108755513, 108755513, 120757810, 108755513, 108755513, 178658690, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 76782157, 137165291, 133283254, 160842703, 175429710],[3669189, 3669189, 3669189, 3669189, 3669189, 3625495, 3625495, 3246149, 3625495, 3625495, 2130367, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5214273, 2835434, 2920647, 2389421, 2169350]⟩]
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg mn ≤ 113524769307740055 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 ![5000000000000,1490000000000,0,0] 113524769307740055 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_1_1_0_0 113524769307740055 ≤ 115871011569334997 := by decide +kernel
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
  | none => ![761162388407,90358433672,17609046357,611118587]
  | some i => match i.val with
    | 1 => ![440467756695,126471894021,17639053319,406863627]
    | 3 => ![440467756695,126471894021,17639053319,406863627]
    | 4 => ![440467756695,126471894021,17639053319,406863627]
    | 5 => ![757044002007,89938221759,17609046357,645543979]
    | 7 => ![894126600796,92840764917,19551536271,529170676]
    | 9 => ![729647131707,92689783491,17633288597,634730951]
    | 10 => ![828644200796,96821824019,19463941232,566002859]
    | 12 => ![687904200796,89736943548,19312723359,668075499]
    | 13 => ![1038635030447,91496531297,17609046357,561609043]
    | 15 => ![840442981907,91496531297,17609046357,561609043]
    | 16 => ![664404475387,90617429903,17609046357,688613073]
    | 17 => ![835221503587,91496531297,17633818042,561609043]
    | 18 => ![681565800796,89691713118,20476431215,673138579]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 150110424, 92830613, 181365739, 181365739, 181365739, 181365739, 92830613, 92830613, 92830613, 92830613, 70336739, 133179726, 129410489, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨66736,126471114018,17637977607,135946600,2862185,100334165,3945200,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6949780, 6949780, 6949780, 6949780, 6949780, 6200131, 6200131, 7881696, 5476707, 5476707, 2568070, 4277635, 2097685, 2097685, 2097685, 2097685, 4277635, 4277635, 4277635, 4277635, 5706075, 2922919, 3005657, 2497528, 2241602]⟩,
⟨53888,89937441756,17419284519,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 91163937, 91163937, 72923522, 103842346, 103842346, 164084864, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 74797713, 133179726, 129410489, 155213470, 169722927],[4245750, 4245750, 4245750, 4245750, 4245750, 4361779, 4361779, 5500241, 3796962, 3796962, 2335452, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5351486, 2922919, 3005657, 2483125, 2241602]⟩,
⟨49888,92839984914,14583854653,0,0,0,0,[110385909, 110385909, 110385909, 110385909, 110385909, 110194924, 110194924, 83214991, 118497292, 118497292, 170772461, 103542993, 194492918, 194492918, 194492918, 194492918, 103542993, 103542993, 103542993, 103542993, 76932553, 135373172, 131701553, 155627541, 170781753],[3568830, 3568830, 3568830, 3568830, 3568830, 3575468, 3575468, 4796729, 3309414, 3309414, 2225576, 3809611, 1939202, 1939202, 1939202, 1939202, 3809611, 3809611, 3809611, 3809611, 5203874, 2874772, 2955366, 2476232, 2225464]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 162748300, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 74371049, 133179726, 129410489, 155130715, 169722927],[4416512, 4416512, 4416512, 4416512, 4416512, 4288718, 4288718, 5663905, 3920723, 3920723, 2357701, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5385060, 2922919, 3005657, 2484503, 2241602]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 167577887, 103130960, 193718965, 193718965, 193718965, 193718965, 103130960, 103130960, 103130960, 103130960, 75912769, 135398510, 131566476, 155429745, 170618047],[3862064, 3862064, 3862064, 3862064, 3862064, 3824339, 3824339, 5109398, 3530220, 3530220, 2277308, 3827022, 1948546, 1948546, 1948546, 1948546, 3827022, 3827022, 3827022, 3827022, 5274386, 2874216, 2958331, 2479525, 2227441]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 160711856, 99386702, 192879317, 192879317, 192879317, 192879317, 99386702, 99386702, 99386702, 99386702, 73720968, 133211231, 131419934, 155004626, 170266197],[4694988, 4694988, 4694988, 4694988, 4694988, 4514019, 4514018, 5936997, 4109289, 4109289, 2391599, 3985235, 1958683, 1958683, 1958683, 1958683, 3985235, 3985235, 3985235, 3985235, 5436788, 2922228, 2961548, 2486601, 2232558]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 177822348, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 79183045, 133179726, 129410489, 156064044, 169722927],[3037123, 3037123, 3037123, 3037123, 3037123, 3794625, 3794625, 4215366, 3295980, 3295980, 2140464, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5048264, 2922919, 3005657, 2468966, 2241602]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 168153500, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76096518, 133179726, 129410489, 155465385, 169722927],[3800512, 3800512, 3800512, 3800512, 3800512, 3794625, 3794625, 5048150, 3486381, 3486381, 2267726, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5261681, 2922919, 3005657, 2478932, 2241602]⟩,
⟨48940,90616649900,15353715437,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 159565423, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 73354999, 133179726, 129410489, 154933643, 169722927],[4867463, 4867463, 4867463, 4867463, 4867463, 4652786, 4652786, 6097065, 4221696, 4221696, 2410683, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5465908, 2922919, 3005657, 2487783, 2241602]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 167898779, 96554423, 181365739, 181365739, 181365739, 181365739, 96554422, 96554423, 96554423, 96554423, 76015205, 133179726, 129410489, 155449613, 169722927],[3827750, 3827750, 3827750, 3827750, 3827750, 3794625, 3794625, 5075254, 3505780, 3505780, 2271966, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5267303, 2922919, 3005657, 2479194, 2241602]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 160402633, 99195474, 200742204, 200742204, 200742204, 200742204, 99195474, 99195474, 99195474, 99195474, 73622257, 133179726, 132792231, 154985480, 170250351],[4741509, 4741509, 4741509, 4741509, 4741509, 4548229, 4548229, 5980171, 4137922, 4137922, 2396747, 3993316, 1863756, 1863756, 1863756, 1863756, 3993316, 3993316, 3993316, 3993316, 5444642, 2922919, 2931425, 2486920, 2232822]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 164285780, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 74861850, 133179726, 129410489, 155225910, 169722927],[4220081, 4220081, 4220081, 4220081, 4220081, 4129175, 4129175, 5475639, 3780951, 3780951, 2332108, 4104913, 2097685, 2097685, 2097685, 2097685, 4104913, 4104913, 4104913, 4104913, 5347051, 2922919, 3005657, 2482918, 2241602]⟩]
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg mn ≤ 102671453179765133 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 ![5000000000000,1490000000000,0,0] 102671453179765133 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_23_7_0_0 102671453179765133 ≤ 105017695441360075 := by decide +kernel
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
  | none => ![1088228432641,95403766021,16738598999,528385107]
  | some i => match i.val with
    | 1 => ![440467522994,130328854160,16768606487,407526438]
    | 3 => ![440467522994,130328854160,16768606487,407526438]
    | 4 => ![440467522994,130328854160,16768606487,407526438]
    | 5 => ![1118581337681,95403766021,16738598999,517828859]
    | 7 => ![1215197888081,96960848454,17803508699,490875447]
    | 9 => ![1135074084761,96524676977,16824843553,512890375]
    | 10 => ![1172989269395,102153405677,18284016124,499813830]
    | 12 => ![1088228469395,95403766021,17669813699,528385107]
    | 13 => ![1377888055401,95403766021,16738598999,514251415]
    | 15 => ![1108680326261,95403766021,16738598999,521272227]
    | 16 => ![1156495984181,95807860376,17014964699,508184823]
    | 17 => ![1197915231841,95403766021,16763371210,514251415]
    | 18 => ![1206824869395,95854973845,18005869553,490337119]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165291, 133283254, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043875, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946601,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 2428954, 4043875, 1799473, 1799473, 1799473, 1799473, 4043876, 4043875, 4043875, 4043875, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨66736,130328074157,16767530775,135946600,2862185,100334165,3945200,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 137165290, 133283254, 159592557, 175429710],[6207840, 6207840, 6207840, 6207840, 6207840, 4847310, 4847310, 4347140, 4847310, 4847310, 2428954, 4043876, 1799473, 1799473, 1799473, 1799473, 4043876, 4043876, 4043876, 4043876, 5706075, 2835434, 2920647, 2410231, 2169350]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 180139463, 110485302, 202924354, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77254855, 137165290, 133283254, 160934387, 175429710],[3667189, 3667189, 3667189, 3667189, 3667189, 3498839, 3498839, 3206441, 3498839, 3498839, 2112490, 3565376, 1837411, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5181588, 2835434, 2920647, 2387895, 2169350]⟩,
⟨49888,96960068451,13691246227,0,0,0,0,[116845898, 116845898, 116845898, 116845898, 116845898, 118932298, 118932298, 129949688, 118932298, 118932298, 184852923, 114315912, 214728537, 214728537, 214728537, 214728537, 114315912, 114315912, 114315912, 114315912, 78759504, 138457656, 134539043, 161226227, 176612943],[3355632, 3355632, 3355632, 3355632, 3355632, 3297240, 3297240, 2993821, 3297240, 3297240, 2055585, 3432242, 1740245, 1740245, 1740245, 1740245, 3432242, 3432242, 3432242, 3432242, 5077550, 2807065, 2893081, 2383037, 2155065]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 180944060, 110708331, 207952134, 207952134, 207952134, 170456466, 110708331, 110708331, 110708331, 110708331, 77511702, 137240535, 133356369, 160984205, 175498601],[3612074, 3612074, 3612074, 3612074, 3612074, 3460083, 3460083, 3193775, 3460083, 3460083, 2102776, 3557624, 1796025, 1796025, 1796025, 2229391, 3557624, 3557624, 3557624, 3557624, 5163829, 2833782, 2919042, 2387066, 2168518]⟩,
⟨58946,102152625674,18282969768,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 182793759, 113042493, 202924354, 217795359, 217795359, 217795359, 113042493, 113042493, 113042493, 113042493, 78102169, 139008493, 135074291, 161098731, 176676295],[3485367, 3485367, 3485367, 3485367, 3485367, 3377111, 3377111, 3018584, 3377111, 3377111, 2080445, 3476500, 1837411, 1715000, 1715000, 1715000, 3476500, 3476500, 3476500, 3476500, 5123001, 2794974, 2881332, 2385159, 2154300]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[104637303, 104637303, 104637303, 104637303, 104637303, 110347485, 110347485, 122525473, 110347485, 110347485, 170456466, 110485302, 213825194, 213825194, 213825194, 213825194, 110485302, 110485302, 110485302, 110485302, 76782157, 137165290, 134381385, 160842703, 176464393],[3768624, 3768624, 3768624, 3768624, 3768624, 3570165, 3570165, 3196677, 3570165, 3570165, 2229391, 3565376, 1747681, 1747681, 1747681, 1747681, 3565376, 3565376, 3565376, 3565376, 5214273, 2835434, 2896542, 2389421, 2156858]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 192789809, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 81293147, 137165291, 133283254, 161717649, 175429710],[3206441, 3206441, 3206441, 3206441, 3206441, 3474643, 3474643, 3206441, 3474643, 3474643, 1959764, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 4910982, 2835434, 2920647, 2374857, 2169350]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 170456466, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 77100663, 137165290, 133283254, 160904480, 175429710],[3700277, 3700277, 3700277, 3700277, 3700277, 3522105, 3522105, 3206441, 3522105, 3522105, 2229391, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5192250, 2835434, 2920647, 2388393, 2169350]⟩,
⟨48940,95807080373,14274048717,0,0,0,0,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 181989132, 111479423, 209400538, 202924354, 209400538, 209400538, 111479423, 111479423, 111479423, 111479423, 77845314, 137500686, 133609157, 161048912, 175736783],[3540485, 3540485, 3540485, 3540485, 3540485, 3409743, 3409743, 3149983, 3409743, 3409743, 2090159, 3530825, 1784102, 1837411, 1784102, 1784102, 3530825, 3530825, 3530825, 3530825, 5140761, 2828071, 2913493, 2385989, 2165643]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 122176627, 113095932, 113095932, 184009793, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78490356, 137165290, 133283254, 161174023, 175429710],[3402140, 3402140, 3402140, 3402140, 3402140, 3474643, 3474643, 3206441, 3474643, 3474643, 2065764, 3565376, 1799473, 1799473, 1799473, 1799473, 3565376, 3565376, 3565376, 3565376, 5096160, 2835434, 2920647, 2383906, 2169350]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 184444441, 114063300, 216097993, 202924354, 202924354, 216097993, 114063300, 114063300, 114063300, 114063300, 78629107, 137539789, 134778052, 161200935, 176760884],[3378165, 3378165, 3378165, 3378165, 3378165, 3313084, 3313084, 2961347, 3313084, 3313084, 2060516, 3441022, 1728972, 1837411, 1837411, 1728972, 3441022, 3441022, 3441022, 3441022, 5086566, 2827213, 2887835, 2383458, 2153279]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[104637303, 104637303, 104637303, 104637303, 104637303, 110347485, 110347485, 122176627, 110347485, 110347485, 178658690, 110485302, 207533203, 202924354, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 76782157, 137165290, 133283254, 160842703, 175429710],[3768624, 3768624, 3768624, 3768624, 3768624, 3570165, 3570165, 3206441, 3570165, 3570165, 2130367, 3565376, 1799473, 1837411, 1837411, 1799473, 3565376, 3565376, 3565376, 3565376, 5214273, 2835434, 2920647, 2389421, 2169350]⟩]
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg mn ≤ 110660850351826147 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 ![5000000000000,1490000000000,0,0] 110660850351826147 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_3_1_0_0 110660850351826147 ≤ 113007092613421089 := by decide +kernel
end p_23_3_1_0_0_v
end
end Band78A1.Early80

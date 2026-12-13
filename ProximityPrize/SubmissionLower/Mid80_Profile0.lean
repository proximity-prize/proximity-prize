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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571224438423,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1597343869404,15135349779,8850229299,509265392],
![0,88239468985,3758816196,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,199580228930,0,432219185],
![9771123378534,271930575320,86791397362,830931578],
![40830829859250,0,0,137837362],
![0,557171639154,46113838313,0],
![18056788425802,234427679831,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023887390398,131122435275,21353710077,398637503]
  | some i => match i.val with
    | 1 => ![440573356398,119769339691,19162783360,406453821]
    | 3 => ![440573356398,119769339691,19162783360,406453821]
    | 4 => ![440573356398,119769339691,19162783360,406453821]
    | 5 => ![1844331396601,110319886143,19132768943,446730642]
    | 7 => ![1867170747050,110319886143,19132768943,446730642]
    | 9 => ![1690133308638,110319886143,20577007898,480268219]
    | 10 => ![2018200471946,110319886143,19132768943,446730642]
    | 12 => ![1923779370238,111670830256,22339690169,418035872]
    | 13 => ![2434545088219,110319886143,19132768943,446730642]
    | 15 => ![1948989014582,110319886143,19132768943,446730642]
    | 16 => ![2173192815102,115099019417,23066191191,374698129]
    | 17 => ![2102605932036,110319886143,19132768943,446730642]
    | 18 => ![2480424132926,116096562095,26382780325,354900608]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 195723311, 114150349, 170456466, 170456466, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 80647816, 143815982, 139745719, 168453964, 182896826],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 1924801, 3438805, 2229916, 2229916, 1743215, 1743215, 3438805, 3438805, 3438805, 3438805, 4950512, 2690080, 2779446, 2263257, 2079690]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 143815982, 139745719, 168522936, 182896826],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4929367, 2690080, 2779446, 2262109, 2079690]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 170456466, 116387349, 214178052, 214178052, 214178052, 214178052, 116387349, 116387349, 116387349, 116387349, 78246998, 143815982, 141448777, 167988304, 184166660],[3505581, 3505581, 3505581, 3505581, 3505581, 3113682, 3113682, 2567843, 3113682, 3113682, 2229916, 3369259, 1745187, 1745187, 1745187, 1745187, 3369259, 3369259, 3369259, 3369259, 5114190, 2690080, 2742054, 2271011, 2064356]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 204203522, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 143815982, 139745719, 168979027, 182896826],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 1827311, 3438806, 1743215, 2229916, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 4789539, 2690080, 2779446, 2254515, 2079690]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 199598254, 123434653, 227146624, 227146624, 227146624, 227146624, 123434653, 123434653, 123434653, 123434653, 81884790, 145463802, 143526913, 168693886, 184750635],[3051338, 3051338, 3051338, 3051338, 3051338, 2807110, 2807110, 2353673, 2807110, 2807110, 1878008, 3171979, 1638411, 1638411, 1638411, 1638411, 3171979, 3171979, 3171979, 3171979, 4876957, 2653900, 2696426, 2259263, 2057304]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 204203522, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 89837253, 143815982, 139745719, 170236336, 182896826],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 1827311, 3438805, 1743215, 1743215, 1743215, 1743215, 3438805, 3438805, 3438805, 3438805, 4429802, 2690080, 2779446, 2233581, 2079690]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 200827831, 114150349, 214417546, 214417546, 170456466, 214417546, 114150349, 114150349, 114150349, 114150349, 82277301, 143815982, 139745719, 168770017, 182896826],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 1863160, 3438805, 1743215, 1743215, 2229916, 1743215, 3438805, 3438805, 3438805, 3438805, 4853617, 2690080, 2779446, 2257995, 2079690]⟩,
⟨48940,115070622277,10267019777,0,0,0,0,[144305974, 144305974, 144305974, 144305974, 144305974, 152329454, 152329454, 168325227, 152329454, 152329454, 170456466, 128297037, 170456466, 240990380, 240990380, 240990380, 128297037, 128297037, 128297037, 128297037, 85768079, 148588773, 144383430, 169447084, 185374019],[2679321, 2679321, 2679321, 2679321, 2679321, 2531728, 2531728, 2265401, 2531728, 2531728, 2229916, 3035863, 2229916, 1524429, 1524429, 1524429, 3035863, 3035863, 3035863, 3035863, 4646042, 2594010, 2677621, 2246722, 2049776]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 204203522, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 143815982, 139745719, 169233921, 182896826],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 1827311, 3438806, 1743215, 1743215, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 4711394, 2690080, 2779446, 2250271, 2079690]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 226747795, 140224350, 170456466, 258043321, 258043321, 258043321, 140224350, 140224350, 140224350, 140224350, 90551571, 149329403, 148293564, 170374885, 186141913],[2325644, 2325644, 2325644, 2325644, 2325644, 2397936, 2397936, 1963386, 2397936, 2397936, 1641695, 2768937, 2229916, 1406955, 1406955, 1406955, 2768937, 2768937, 2768937, 2768937, 4393730, 2581678, 2598925, 2231274, 2040503]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 170456466, 122029746, 229218037, 229218037, 229218037, 229218037, 122029746, 122029746, 122029746, 122029746, 83443442, 146474323, 142328823, 168996200, 185000845],[2896998, 2896998, 2896998, 2896998, 2896998, 2685112, 2685112, 2477146, 2685112, 2685112, 2229916, 3211307, 1621356, 1621356, 1621356, 1621356, 3211307, 3211307, 3211307, 3211307, 4784274, 2631714, 2722731, 2254229, 2054282]⟩]
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg mn ≤ 127385540792458086 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 ![5000000000000,1490000000000,0,0] 127385540792458086 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_0_0_0_0_0 127385540792458086 ≤ 129915216876789075 := by decide +kernel
end p_0_0_0_0_0_v

namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985781096256,11296842527,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![674850205448,82341163218,11483654077,537346074],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,484555220537,80518954213,1396867938],
![8995101789321,0,0,0],
![41820983067241,0,0,116945040],
![0,799769760556,29194818588,0],
![18056788425802,0,25132915261,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563398692560,133130302537,20976297960,428403239]
  | some i => match i.val with
    | 1 => ![440573087070,123385315426,18346722392,406453761]
    | 3 => ![415824867842,123385315426,18346722392,430989331]
    | 4 => ![415824867842,123385315426,18346722392,430989331]
    | 5 => ![1397963076839,112395393357,18316707975,486126033]
    | 7 => ![1410502996837,112395393357,18316707975,486126033]
    | 9 => ![1293878661253,112399311082,18333323261,522375996]
    | 10 => ![1529883406101,112576595675,19085207070,469256961]
    | 12 => ![1323384908832,112550427045,22089786481,510672566]
    | 13 => ![1820891076604,112395393357,18316707975,486126033]
    | 15 => ![1461523970553,112395393357,18316707975,486126033]
    | 16 => ![1614559075985,113623314001,19551158872,459029323]
    | 17 => ![1577940681700,112395393357,18316707975,486126033]
    | 18 => ![1650620626560,115055025143,24281233363,404034739]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 125498240, 94994938, 142819394, 142819394, 142819394, 142819394, 94994938, 94994938, 94994938, 94994938, 67388104, 133850054, 130061845, 166528777, 182896826],[5497168, 5497168, 5497168, 5497168, 5497168, 3744329, 3744329, 2912984, 3744329, 3744329, 3114211, 4171791, 2711961, 2711961, 2711961, 2711961, 4171791, 4171791, 4171791, 4171791, 5969679, 2908890, 2992063, 2295311, 2079690]⟩,
⟨66736,123354930052,18341244523,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 3792083, 3792083, 2912984, 3792083, 3792083, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,123354930052,18341244523,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850055, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 3792083, 3792083, 2912984, 3792083, 3792083, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,112367644932,12443495005,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 133850054, 130061845, 167994968, 182896826],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 2908890, 2992063, 2270900, 2079690]⟩,
⟨49888,112367644932,10353223473,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 149790076, 107168382, 170463967, 170463967, 170463967, 170463967, 107168382, 107168382, 107168383, 107168383, 75142637, 133850054, 130061845, 168032837, 182896826],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 2574008, 3681522, 2229826, 2229826, 2229826, 2229826, 3681522, 3681522, 3681522, 3681522, 5328891, 2908890, 2992063, 2270269, 2079690]⟩,
⟨53272,112371561716,13482918576,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841373, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 133854833, 130081434, 167680646, 182915283],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 2683802, 3679445, 2337570, 2337570, 2337570, 2337570, 3679445, 3679445, 3679445, 3679445, 5469437, 2908785, 2991633, 2276133, 2079467]⟩,
⟨58946,112548803771,15982205689,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 155612677, 109932106, 177090198, 177090198, 170456466, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 134071077, 130967877, 168393351, 183750509],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2149809, 2149809, 2229916, 2149809, 3585446, 3585446, 3585446, 3585446, 5200341, 2904037, 2972170, 2264267, 2069381]⟩,
⟨51784,112522641420,10779217396,0,0,0,0,[105845341, 105845341, 105845341, 105845341, 105845341, 128170738, 128170738, 161200531, 128170738, 128170738, 145541009, 110166160, 165628448, 165628448, 165628448, 165628448, 110166160, 110166160, 110166160, 110166160, 73786234, 134039157, 134039157, 167769751, 183985774],[3727516, 3727516, 3727516, 3727516, 3727516, 3039398, 3039398, 2384026, 3039398, 3039398, 2652205, 3577309, 2310302, 2310302, 2310302, 2310302, 3577309, 3577309, 3577309, 3577309, 5432873, 2904738, 2904738, 2274649, 2066540]⟩,
⟨46746,112367644932,8306100068,0,0,0,0,[133663588, 133663588, 133663588, 133663588, 133663588, 123729132, 123729132, 133663588, 123729132, 123729132, 169806158, 107168382, 193242650, 193242650, 170456466, 193242650, 107168382, 107168382, 107168382, 107168382, 81532247, 133850054, 130061845, 169272158, 182896826],[2912984, 2912984, 2912984, 2912984, 2912984, 3163735, 3163735, 2912984, 3163735, 3163735, 2240744, 3681522, 1954757, 1954757, 2229916, 1954757, 3681522, 3681522, 3681522, 3681522, 4897921, 2908890, 2992063, 2249635, 2079690]⟩,
⟨49416,112367644932,10189367219,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 170456466, 107168383, 107168382, 107168382, 107168382, 75937018, 133850055, 130061845, 168186914, 182896826],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2195628, 2195628, 2195628, 2229916, 3681522, 3681522, 3681522, 3681522, 5273951, 2908890, 2992063, 2267704, 2079690]⟩,
⟨48940,113595270945,10573909108,0,0,0,0,[129133696, 129133696, 129133696, 129133696, 129133696, 132068018, 132068018, 142672019, 132068018, 132068018, 159742611, 111607789, 181790142, 181790142, 170456466, 181790142, 111607789, 111607789, 111607789, 111607789, 78319724, 135347815, 131517217, 168649061, 184268109],[3012441, 3012441, 3012441, 3012441, 3012441, 2948016, 2948016, 2715196, 2948016, 2948016, 2408300, 3527193, 2093054, 2093054, 2229916, 2093054, 3527193, 3527193, 3527193, 3527193, 5109161, 2876005, 2960109, 2260009, 2063131]⟩,
⟨54848,112367644932,12982988336,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 170456466, 179757626, 170456466, 170456466, 107168382, 107168383, 107168383, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2229916, 2117598, 2229916, 2229916, 3681522, 3681522, 3681522, 3681522, 5148592, 2908890, 2992063, 2261850, 2079690]⟩,
⟨50132,115026638559,9750340500,0,0,0,0,[132017925, 132017925, 132017925, 132017925, 132017925, 146334035, 146334035, 177192018, 146334035, 146334035, 161501459, 122247301, 170456466, 170456466, 183791745, 183791745, 122247301, 122247301, 122247301, 122247301, 78881190, 137094151, 137094151, 168757962, 184803667],[2949116, 2949116, 2949116, 2949116, 2949116, 2634794, 2634794, 2148580, 2634794, 2634794, 2379016, 3205217, 2229916, 2229916, 2068883, 2068883, 3205217, 3205217, 3205217, 3205217, 5070329, 2837663, 2837663, 2258196, 2056663]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 157247331, 116625275, 170456466, 170456466, 178950466, 170456466, 116625275, 116625275, 116625275, 116625275, 77523171, 137040608, 133162100, 168494563, 184585664],[3126988, 3126988, 3126988, 3126988, 3126988, 2741088, 2741088, 2523003, 2741088, 2741088, 2449846, 3362598, 2229916, 2229916, 2127345, 2229916, 3362598, 3362598, 3362598, 3362598, 5164251, 2838839, 2923994, 2262581, 2059296]⟩]
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg mn ≤ 121852687472275262 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 ![5000000000000,1490000000000,0,0] 121852687472275262 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_10_0_0_0_0 121852687472275262 ≤ 124382363556606251 := by decide +kernel
end p_10_0_0_0_0_v

namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![450668392117,0,0,365157718],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![691424649600,82341163218,11483654077,0],
![0,0,0,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,223173511929,80518954213,1513812977],
![8995101789320,261381708609,0,0],
![0,0,0,0],
![41820983067241,799769760556,29194818588,0],
![18056788425802,0,25132915261,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322486369,111502783733,19932413319,462164433]
  | some i => match i.val with
    | 1 => ![440573170580,123385315426,18346722392,406453817]
    | 3 => ![437032777708,123385315426,18346722392,409963737]
    | 4 => ![437032777708,123385315426,18346722392,409963737]
    | 5 => ![1397963076840,100536561657,18316707975,482264553]
    | 7 => ![1410502996838,100536561657,18316707975,477487724]
    | 9 => ![1293878661254,100540479380,18333323261,522375996]
    | 10 => ![1529883406102,100717763973,19085207070,451370121]
    | 12 => ![1386196780065,100806869553,21330241711,486746488]
    | 13 => ![1820891076605,100536561657,18316707975,468239193]
    | 15 => ![1461523970554,100536561657,18316707975,468239193]
    | 16 => ![1521874136118,102677439268,20468670504,441137012]
    | 17 => ![1577940681701,100536561657,18316707975,468239193]
    | 18 => ![1746338793409,103427523469,23491983381,386487530]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71282180, 71282180, 71282180, 71282180, 71282180, 103264565, 103264565, 133663588, 103264565, 103264565, 124463855, 94211968, 141642244, 141642244, 141642244, 141642244, 94211968, 94211968, 94211968, 94211968, 67057904, 133850054, 130061845, 166464732, 182896826],[5632170, 5632170, 5632170, 5632170, 5632170, 3822276, 3822276, 2912984, 3822276, 3822276, 3143167, 4208885, 2737806, 2737806, 2737806, 2737806, 4208885, 4208885, 4208885, 4208885, 5999645, 2908890, 2992063, 2296378, 2079690]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,123354930052,18341244523,134854092,2886845,99527849,3980208,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002778, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729132, 133663588, 123729132, 123729133, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 133850054, 130061845, 167994968, 182896826],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 2908890, 2992063, 2270900, 2079690]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729132, 123729132, 133663588, 123729132, 123729132, 149790076, 107168382, 170463967, 170463967, 170463967, 170463967, 107168382, 107168382, 107168382, 107168382, 75142637, 133850055, 130061845, 168032837, 182896826],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 2574008, 3681522, 2229826, 2229826, 2229826, 2229826, 3681522, 3681522, 3681522, 3681522, 5328891, 2908890, 2992063, 2270269, 2079690]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841373, 123841372, 144101885, 107228136, 163990697, 163990697, 163990697, 163990697, 107228136, 107228136, 107228136, 107228136, 73326831, 133854833, 130081434, 167680646, 182915283],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 2683802, 3679445, 2337570, 2337570, 2337570, 2337570, 3679445, 3679445, 3679445, 3679445, 5469437, 2908785, 2991633, 2276133, 2079467]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 155612677, 109932106, 177090198, 170456466, 177090198, 177090198, 109932106, 109932106, 109932106, 109932106, 77001350, 134071077, 130967877, 168393351, 183750509],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2149809, 2229916, 2149809, 2149809, 3585446, 3585446, 3585446, 3585446, 5200341, 2904037, 2972170, 2264267, 2069381]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 129702140, 129702140, 155657105, 129702140, 129702140, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 134179764, 133615043, 167959435, 184142766],[3552873, 3552873, 3552873, 3552873, 3552873, 2999961, 2999961, 2476323, 2999961, 2999961, 2593747, 3496695, 2252254, 2252254, 2252254, 2252254, 3496695, 3496695, 3496695, 3496695, 5355064, 2901651, 2914050, 2271491, 2064644]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 169806158, 107168382, 193242650, 193242650, 193242650, 170456466, 107168382, 107168382, 107168382, 107168382, 81532247, 133850054, 130061845, 169272158, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2240744, 3681522, 1954757, 1954757, 1954757, 2229916, 3681522, 3681522, 3681522, 3681522, 4897921, 2908890, 2992063, 2249635, 2079690]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168383, 170456466, 173295900, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 133850054, 130061845, 168186914, 182896826],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2229916, 2195628, 2195628, 2229916, 3681522, 3681522, 3681522, 3681522, 5273951, 2908890, 2992063, 2267704, 2079690]⟩,
⟨48940,102652022592,12850225325,0,0,0,0,[121720680, 121720680, 121720680, 121720680, 121720680, 138267966, 138267966, 149369773, 138267966, 138267966, 155222039, 114908481, 170456466, 176645644, 176645644, 176645644, 114908481, 114908481, 114908481, 114908481, 76876649, 136461398, 132599283, 168369164, 184481878],[3219959, 3219959, 3219959, 3219959, 3219959, 2811891, 2811891, 2581006, 2811891, 2811891, 2483567, 3412450, 2229916, 2155177, 2155177, 2155177, 3412450, 3412450, 3412450, 3412450, 5208965, 2851556, 2936352, 2264669, 2060549]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 157956599, 107168382, 179757626, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2117598, 2117598, 2117598, 2117598, 3681522, 3681522, 3681522, 3681522, 5148592, 2908890, 2992063, 2261850, 2079690]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 147545180, 147545180, 171432456, 147545180, 147545180, 166169974, 125781098, 189104604, 170456466, 170456466, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 137376316, 136163655, 169047019, 185042905],[2781030, 2781030, 2781030, 2781030, 2781030, 2611385, 2611385, 2218130, 2611385, 2611385, 2301285, 3106293, 2004727, 2229916, 2229916, 2004727, 3106293, 3106293, 3106293, 3106293, 4967259, 2831468, 2858093, 2253383, 2053775]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 151878527, 112882808, 172840664, 172840664, 172840664, 172840664, 112882808, 112882808, 112882808, 112882808, 75809321, 135777980, 131935207, 168162146, 184310540],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 2539236, 3482870, 2201125, 2201125, 2201125, 2201125, 3482870, 3482870, 3482870, 3482870, 5282782, 2866561, 2950932, 2268116, 2062618]⟩]
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg mn ≤ 118543625769461786 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 ![5000000000000,1490000000000,0,0] 118543625769461786 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_0_0_0_0 118543625769461786 ≤ 120990312040744985 := by decide +kernel
end p_11_0_0_0_0_v

namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1474461523498,32302289573,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41463966500,8874939543,626348421],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1931179148047,307928932510,0,540798328],
![7449438404693,1017424413611,76112611411,1051953831],
![889798780018,0,0,0],
![42749886036960,0,35512007279,0],
![18009515347122,0,26018979353,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749612425852,96688311592,18298964236,588308955]
  | some i => match i.val with
    | 1 => ![440573279556,126226133886,17705600540,406961275]
    | 3 => ![440573279556,126226133886,17705600540,406961275]
    | 4 => ![440573279556,126226133886,17705600540,406961275]
    | 5 => ![757225653048,91238778001,17675585950,581807978]
    | 7 => ![914185092155,92673702533,19116474084,509419822]
    | 9 => ![716479605463,91741119800,17842200786,616601311]
    | 10 => ![828842886003,97441822315,19336544199,529233536]
    | 12 => ![663612529290,91238778001,19511590186,667959727]
    | 13 => ![1019957987819,91238778001,17675585950,527706042]
    | 15 => ![825693040059,91238778001,17675585950,531481282]
    | 16 => ![634924924937,92170867469,17675585950,699511685]
    | 17 => ![835421917229,91238778001,17700364007,527706298]
    | 18 => ![652139687411,91238778001,20848353844,679495703]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126195066879,17700276503,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 94872825, 95481128, 107967087, 107967087, 107967087, 107967087, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 121035499, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 3653757, 3653757, 3016604, 3653757, 3653757, 4176952, 4151242, 3653757, 3653757, 3653757, 3653757, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3239140, 2304300, 2085766]⟩,
⟨66736,126195066879,17700276503,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 94872825, 95481128, 107967087, 107967087, 107967087, 107967087, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 121035499, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 3653757, 3653757, 3016604, 3653757, 3653757, 4176952, 4151242, 3653757, 3653757, 3653757, 3653757, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3239140, 2304300, 2085766]⟩,
⟨66736,126195066879,17700276503,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 94872825, 95481128, 107967087, 107967087, 107967087, 107967087, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 121035499, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 3653757, 3653757, 3016604, 3653757, 3653757, 4176952, 4151242, 3653757, 3653757, 3653757, 3653757, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3239140, 2304300, 2085766]⟩,
⟨53888,91216105945,17135632882,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 119398268, 119398268, 128984990, 119398268, 119398268, 108847265, 95481128, 123870267, 123870267, 123870267, 123870267, 95481128, 95481128, 95481128, 95481128, 64814475, 116878265, 121035499, 166854141, 182393695],[4246750, 4246750, 4246750, 4246750, 4246750, 3284972, 3284972, 3016604, 3284972, 3284972, 3623159, 4151242, 3159784, 3159784, 3159784, 3159784, 4151242, 4151242, 4151242, 4151242, 6212106, 3355516, 3239140, 2289894, 2085766]⟩,
⟨49888,92650686178,14624865872,0,0,0,0,[112835209, 112835209, 112835209, 112835209, 112835209, 129133696, 129133696, 139502095, 129133696, 129133696, 116502729, 100664018, 132582330, 132582330, 132582330, 132582330, 100664018, 100664018, 100664018, 100664018, 67258281, 118458066, 122734606, 167328139, 183502119],[3484524, 3484524, 3484524, 3484524, 3484524, 3012441, 3012441, 2784795, 3012441, 3012441, 3366029, 3932188, 2936724, 2936724, 2936724, 2936724, 3932188, 3932188, 3932188, 3932188, 5981461, 3311292, 3191575, 2282002, 2072381]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[88433006, 88433006, 88433006, 88433006, 88433006, 120359971, 120359971, 130023911, 120359971, 120359971, 106859942, 95993115, 121608655, 121608655, 121608655, 121608655, 95993115, 95993115, 95993115, 95993115, 64180074, 116468155, 121203343, 166731093, 182551842],[4500714, 4500714, 4500714, 4500714, 4500714, 3258050, 3258050, 2992896, 3258050, 3258050, 3692245, 4129603, 3223095, 3223095, 3223095, 3223095, 4129603, 4129603, 4129603, 4129603, 6277224, 3366996, 3234441, 2291943, 2083856]⟩,
⟨58946,97417661885,19330858185,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 127845393, 127845393, 140911572, 127845393, 127845393, 112340288, 101358617, 127845393, 127845393, 127845393, 127845393, 101358617, 101358617, 101358617, 101358617, 65929531, 117599094, 122962317, 167070416, 183288815],[3862973, 3862973, 3862973, 3862973, 3862973, 3048506, 3048506, 2753848, 3048506, 3048506, 3501729, 3902831, 3048506, 3048506, 3048506, 3048506, 3902831, 3902831, 3902831, 3902831, 6102046, 3335337, 3185201, 2286293, 2074956]⟩,
⟨51784,91216105945,15533159345,0,0,0,0,[81907753, 81907753, 81907753, 81907753, 81907753, 118674247, 118674247, 142385458, 118674247, 118674247, 104281420, 95481128, 118674247, 118674247, 118674247, 118674247, 95481128, 95481128, 95481128, 95481128, 63356948, 115936045, 123200433, 166571441, 182875838],[4875592, 4875592, 4875592, 4875592, 4875592, 3305240, 3305240, 2721488, 3305240, 3305240, 3781883, 4151242, 3305240, 3305240, 3305240, 3305240, 4151242, 4151242, 4151242, 4151242, 6361712, 3381892, 3178535, 2294601, 2079943]⟩,
⟨46746,91216105945,12866165380,0,0,0,0,[125890453, 125890453, 125890453, 125890453, 125890453, 119398268, 119398268, 128984990, 119398268, 119398268, 121661646, 95481128, 138453276, 138453276, 138453276, 138453276, 95481128, 95481128, 95481128, 95481128, 68905130, 119522674, 121035499, 167647560, 182393695],[3103232, 3103232, 3103232, 3103232, 3103232, 3284972, 3284972, 3016604, 3284972, 3284972, 3221612, 4151242, 2807822, 2807822, 2807822, 2807822, 4151242, 4151242, 4151242, 4151242, 5832008, 3281489, 3239140, 2276684, 2085766]⟩,
⟨49416,91216105945,14745389688,0,0,0,0,[101912909, 101912909, 101912909, 101912909, 101912909, 119398268, 119398268, 128984990, 119398268, 119398268, 112186667, 95481128, 127670570, 127670570, 127670570, 127670570, 95481128, 95481128, 95481128, 95481128, 65880491, 117567392, 121035499, 167060904, 182393695],[3879403, 3879403, 3879403, 3879403, 3879403, 3284972, 3284972, 3016604, 3284972, 3284972, 3507070, 4151242, 3053400, 3053400, 3053400, 3053400, 4151242, 4151242, 4151242, 4151242, 6106496, 3336225, 3239140, 2286452, 2085766]⟩,
⟨48940,91216105945,15229021976,0,0,0,0,[78366912, 78366912, 78366912, 78366912, 78366912, 117081931, 117081931, 128984990, 117081931, 117081931, 102882219, 95481128, 117081931, 117081931, 117081931, 117081931, 95481128, 95481128, 95481128, 95481128, 62910290, 115647302, 121035499, 166484808, 182393695],[5105897, 5105897, 5105897, 5105897, 5105897, 3349815, 3349815, 3016604, 3349815, 3349815, 3838436, 4151242, 3349815, 3349815, 3349815, 3349815, 4151242, 4151242, 4151242, 4151242, 6407559, 3389975, 3239140, 2296044, 2085766]⟩,
⟨54848,91216105945,17695090734,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 128984990, 119398268, 119398268, 112661181, 95481128, 128210575, 128210575, 128210575, 128210575, 95481128, 95481128, 95481128, 95481128, 66031967, 117665314, 121035499, 167090284, 182393695],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 3016604, 3284972, 3284972, 3490574, 4151242, 3038283, 3038283, 3038283, 3038283, 4151242, 4151242, 4151242, 4151242, 6092750, 3333484, 3239140, 2285962, 2085766]⟩,
⟨50132,91216105945,14943617917,0,0,0,0,[80491693, 80491693, 80491693, 80491693, 80491693, 118037445, 118037445, 152140519, 118037445, 118037445, 103721849, 95481128, 118037445, 118037445, 118037445, 118037445, 95481128, 95481128, 95481128, 95481128, 63178320, 115820570, 124776427, 166536794, 182847163],[4959796, 4959796, 4959796, 4959796, 4959796, 3323066, 3323066, 2534874, 3323066, 3323066, 3802949, 4151242, 3323066, 3323066, 3323066, 3323066, 4151242, 4151242, 4151242, 4151242, 6380047, 3385125, 3134417, 2295178, 2080290]⟩,
⟨51867,96664331962,18293519973,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 123447695, 123447695, 133359554, 123447695, 123447695, 108475944, 97636939, 123447695, 123447695, 123447695, 123447695, 97636939, 97636939, 97636939, 97636939, 64695940, 116801638, 121742238, 166831150, 183059601],[4294202, 4294202, 4294202, 4294202, 4294202, 3171613, 3171613, 2919659, 3171613, 3171613, 3636067, 4060127, 3171613, 3171613, 3171613, 3171613, 4060127, 4060127, 4060127, 4060127, 6224273, 3357661, 3219355, 2290277, 2077724]⟩]
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg mn ≤ 107393851299533513 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 ![5000000000000,1490000000000,0,0] 107393851299533513 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_11_10_0_0 107393851299533513 ≤ 109768706839975348 := by decide +kernel
end p_11_11_10_0_0_v

namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23199178783,490653621,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![847517950299,3657447686,3328941146,0],
![0,78640210977,8154712932,555232913],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,484555220537,0,451356807],
![8995101789320,0,80518954213,935941689],
![41820983067241,0,0,126514484],
![0,565325346752,29196278747,0],
![18056788425802,234444413806,25131455101,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460039141240,100578318162,18187655818,460301703]
  | some i => match i.val with
    | 1 => ![440573356397,125559407383,17856068772,406453841]
    | 3 => ![440573356397,125559407383,17856068772,406453841]
    | 4 => ![440573356397,125559407383,17856068772,406453841]
    | 5 => ![1397963076840,100536561657,17826054354,482264553]
    | 7 => ![1471393581992,101008726525,18355157208,456624741]
    | 9 => ![1418053307538,100536561657,17842669641,474611815]
    | 10 => ![1529883406102,100674259417,18621177926,451370120]
    | 12 => ![1385430196129,100805430406,20962160285,487038505]
    | 13 => ![1821477855718,100536561657,17826054354,468239192]
    | 15 => ![1461523970554,100536561657,17826054354,468239192]
    | 16 => ![1605382208287,102084181193,19381904869,434087125]
    | 17 => ![1577940681701,100536561657,17826054354,468239192]
    | 18 => ![1746338793409,103427523469,23371709702,403830780]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125528500352,17850708631,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,125528500352,17850708631,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,125528500352,17850708631,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 149178449, 107168382, 169767924, 169767924, 169767924, 169767924, 107168382, 107168382, 107168382, 107168382, 74947391, 133850054, 130061845, 167994968, 182896826],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 2584192, 3681522, 2241380, 2241380, 2241380, 2241380, 3681522, 3681522, 3681522, 3681522, 5342394, 2908890, 2992063, 2270900, 2079690]⟩,
⟨49888,100983710244,12819531725,0,0,0,0,[117683196, 117683196, 117683196, 117683196, 117683196, 126802032, 126802032, 137524725, 126802032, 126802032, 152759918, 109071173, 173843704, 173843704, 173843704, 173843704, 109071173, 109071173, 109071173, 109071173, 76090682, 134425979, 130685638, 168216719, 183484577],[3332983, 3332983, 3332983, 3332983, 3332983, 3077713, 3077713, 2828209, 3077713, 3077713, 2524561, 3615375, 2189013, 2189013, 2189013, 2189013, 3615375, 3615375, 3615375, 3615375, 5263323, 2896245, 2978367, 2267208, 2072592]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841373, 123841373, 150158328, 107168382, 170883044, 170883044, 170883044, 170883044, 107168383, 107168383, 107168383, 107168383, 75260192, 133850055, 130081434, 168055638, 182915283],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 2567877, 3681522, 2224765, 2224765, 2224765, 2224765, 3681522, 3681522, 3681522, 3681522, 5320760, 2908890, 2991633, 2269889, 2079467]⟩,
⟨58946,100649323389,18615663559,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 155612677, 109876777, 177090198, 170456466, 177090198, 177090198, 109876777, 109876777, 109876777, 109876777, 77001350, 134018012, 130967877, 168393351, 183750509],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3587369, 2149809, 2229916, 2149809, 2149809, 3587369, 3587369, 3587369, 3587369, 5200341, 2905202, 2972170, 2264267, 2069381]⟩,
⟨51784,100780462904,13399147562,0,0,0,0,[110807775, 110807775, 110807775, 110807775, 110807775, 122030615, 122030615, 156551575, 122030615, 122030615, 148567179, 112456796, 169072287, 169072287, 169072287, 169072287, 112456796, 112456796, 112456796, 112456796, 74752259, 134178008, 133759551, 167957120, 184140850],[3555005, 3555005, 3555005, 3555005, 3555005, 3211283, 3211283, 2461430, 3211283, 3211283, 2594369, 3497679, 2252962, 2252962, 2252962, 2252962, 3497679, 3497679, 3497679, 3497679, 5355987, 2901689, 2910877, 2271530, 2064667]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168383, 193275212, 193275212, 193275212, 193275212, 107168382, 107168382, 107168382, 107168382, 81541381, 133850054, 130061845, 169273930, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 1954364, 1954364, 1954364, 1954364, 3681522, 3681522, 3681522, 3681522, 4897377, 2908890, 2992063, 2249605, 2079690]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 173295900, 173295900, 173295900, 107168382, 107168382, 107168382, 107168383, 75937018, 133850054, 130061845, 168186914, 182896826],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2195628, 2195628, 2195628, 2195628, 3681522, 3681522, 3681522, 3681522, 5273951, 2908890, 2992063, 2267704, 2079690]⟩,
⟨48940,102058906865,12973599931,0,0,0,0,[128399732, 128399732, 128399732, 128399732, 128399732, 134239113, 134239113, 145017436, 134239113, 134239113, 159295029, 112763624, 181280785, 181280785, 181280785, 181280785, 112763624, 112763624, 112763624, 112763624, 78176845, 135737769, 131896135, 168621348, 184625134],[3032988, 3032988, 3032988, 3032988, 3032988, 2900348, 2900348, 2663701, 2900348, 2900348, 2415752, 3487013, 2099205, 2099205, 2099205, 2099205, 3487013, 3487013, 3487013, 3487013, 5119042, 2867443, 2951790, 2260471, 2058819]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 157956599, 107168382, 170456466, 179757626, 179757626, 170456466, 107168382, 107168382, 107168382, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2229916, 2117598, 2117598, 2229916, 3681522, 3681522, 3681522, 3681522, 5148592, 2908890, 2992063, 2261850, 2079690]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 142062932, 142062932, 174135306, 142062932, 142062932, 166169974, 125781098, 189104604, 189104604, 189104604, 189104604, 125781098, 125781098, 125781098, 125781098, 80371491, 137376316, 136600319, 169047019, 185042905],[2781030, 2781030, 2781030, 2781030, 2781030, 2728569, 2728569, 2185492, 2728569, 2728569, 2301285, 3106293, 2004727, 2004727, 2004727, 2004727, 3106293, 3106293, 3106293, 3106293, 4967259, 2831468, 2848505, 2253383, 2053775]⟩,
⟨51867,100553405154,17556154050,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171801, 126171801, 152206122, 107989697, 173213473, 173213473, 173213473, 173213473, 107989697, 107989697, 107989697, 107989697, 75913897, 133900987, 130488160, 168182430, 183298509],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 2533781, 3652971, 2196623, 2196623, 2196623, 2196623, 3652971, 3652971, 3652971, 3652971, 5275550, 2907772, 2982703, 2267778, 2074839]⟩]
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg mn ≤ 116540047376482720 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 ![5000000000000,1490000000000,0,0] 116540047376482720 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_0_0_0 116540047376482720 ≤ 118914902916924555 := by decide +kernel
end p_11_1_0_0_0_v

namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![867841732462,82341163218,4956718222,555232913],
![0,0,6526935855,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141502,220956758482,0,449991006],
![8995101789321,263598462055,80518954213,1063821972],
![0,0,0,0],
![41820983067241,565957539655,29196307399,0],
![18056788425802,233812220902,25131426449,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314605341982,100536561657,17816426421,514016853]
  | some i => match i.val with
    | 1 => ![440573356396,125602068872,17846440838,406453841]
    | 3 => ![440573356396,125602068872,17846440838,406453841]
    | 4 => ![440573356396,125602068872,17846440838,406453841]
    | 5 => ![1418286760852,100536561657,17816426421,474522881]
    | 7 => ![1483175854918,100648557186,18428966695,457468490]
    | 9 => ![1438376991551,100540479380,17833041708,467874465]
    | 10 => ![1529883406101,100717763973,18611549992,451370121]
    | 12 => ![1386196780064,100806869553,20945482931,486746488]
    | 13 => ![1821489445598,100536561657,17816426421,468239193]
    | 15 => ![1461523970553,100536561657,17816426421,468239193]
    | 16 => ![1614848491869,101995438504,19283061929,436045628]
    | 17 => ![1577940681700,100536561657,17816426421,468239193]
    | 18 => ![1746338793408,103427523469,23365308334,407496435]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081254, 94081255, 94081255, 94081255, 67002779, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 124291168, 94081255, 141445723, 141445723, 141445723, 141445723, 94081255, 94081255, 94081255, 94081255, 67002778, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 150169712, 107168383, 170896000, 170896000, 170896000, 170896000, 107168383, 107168383, 107168383, 107168383, 75263826, 133850055, 130061845, 168056343, 182896826],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 2567687, 3681522, 2224608, 2224608, 2224608, 2224608, 3681522, 3681522, 3681522, 3681522, 5320509, 2908890, 2992063, 2269878, 2079690]⟩,
⟨49888,100623627325,12897543019,0,0,0,0,[118625571, 118625571, 118625571, 118625571, 118625571, 126327947, 126327947, 138133614, 126327947, 126327947, 153334593, 109371237, 174497695, 174497695, 174497695, 174497695, 109371237, 109371237, 109371237, 109371237, 76274132, 133986661, 130784008, 168252300, 183577263],[3306602, 3306602, 3306602, 3306602, 3306602, 3090985, 3090985, 2814841, 3090985, 3090985, 2514993, 3604944, 2181115, 2181115, 2181115, 2181115, 3604944, 3604944, 3604944, 3604944, 5250636, 2905891, 2976207, 2266615, 2071473]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 151149590, 107228136, 172011120, 172011120, 172011120, 172011120, 107228136, 107228136, 107228136, 107228136, 75576627, 133854833, 130081434, 168117013, 182915283],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 2551372, 3679445, 2211143, 2211143, 2211143, 2211143, 3679445, 3679445, 3679445, 3679445, 5298876, 2908785, 2991633, 2268868, 2079467]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 155612677, 109932106, 177090198, 170456466, 177090198, 170456466, 109932106, 109932106, 109932106, 109932106, 77001350, 134071077, 130967877, 168393351, 183750509],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2477063, 3585446, 2149809, 2229916, 2149809, 2229916, 3585446, 3585446, 3585446, 3585446, 5200341, 2904037, 2972170, 2264267, 2069381]⟩,
⟨51784,100781901706,13398826535,0,0,0,0,[110869098, 110869098, 110869098, 110869098, 110869098, 120945097, 120945097, 156500132, 120945097, 120945097, 148604575, 112485103, 169114845, 169114845, 169114845, 169114845, 112485103, 112485103, 112485103, 112485103, 74764197, 134179764, 133751240, 167959435, 184142766],[3552873, 3552873, 3552873, 3552873, 3552873, 3241670, 3241670, 2462287, 3241670, 3241670, 2593747, 3496695, 2252254, 2252254, 2252254, 2252254, 3496695, 3496695, 3496695, 3496695, 5355064, 2901651, 2911059, 2271491, 2064644]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729133, 123729133, 169835332, 107168382, 170456466, 193275851, 193275851, 170456466, 107168382, 107168382, 107168382, 107168382, 81541560, 133850054, 130061845, 169273965, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2240258, 3681522, 2229916, 1954356, 1954356, 2229916, 3681522, 3681522, 3681522, 3681522, 4897367, 2908890, 2992063, 2249605, 2079690]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 152278552, 107168382, 173295900, 170456466, 173295900, 170456466, 107168382, 107168382, 107168382, 107168382, 75937018, 133850054, 130061845, 168186914, 182896826],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2532575, 3681522, 2195628, 2229916, 2195628, 2229916, 3681522, 3681522, 3681522, 3681522, 5273951, 2908890, 2992063, 2267704, 2079690]⟩,
⟨48940,101970185469,12992054959,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 159756725, 112442785, 170456466, 170456466, 181806204, 181806204, 112442785, 112442785, 112442785, 112442785, 78324229, 135629525, 131790954, 168649935, 184526030],[3011933, 3011933, 3011933, 3011933, 3011933, 2913580, 2913580, 2677995, 2913580, 2913580, 2408065, 3498166, 2229916, 2229916, 2092860, 2092860, 3498166, 3498166, 3498166, 3498166, 5108849, 2869820, 2954099, 2259995, 2060016]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 157956599, 107168382, 179757626, 179757626, 179757626, 179757626, 107168382, 107168382, 107168382, 107168382, 77749586, 133850054, 130061845, 168538478, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2438037, 3681522, 2117598, 2117598, 2117598, 2117598, 3681522, 3681522, 3681522, 3681522, 5148592, 2908890, 2992063, 2261850, 2079690]⟩,
⟨50132,103401926816,12285787898,0,0,0,0,[139673542, 139673542, 139673542, 139673542, 139673542, 140934856, 140934856, 174158851, 140934856, 140934856, 166169974, 125781098, 189104604, 189104604, 189104604, 170456466, 125781098, 125781098, 125781098, 125781098, 80371491, 137376316, 136604123, 169047019, 185042905],[2781030, 2781030, 2781030, 2781030, 2781030, 2753337, 2753337, 2185207, 2753337, 2753337, 2301285, 3106293, 2004727, 2004727, 2004727, 2229916, 3106293, 3106293, 3106293, 3106293, 4967259, 2831468, 2848422, 2253383, 2053775]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 145112810, 107168382, 165141149, 165141149, 165141149, 165141149, 107168382, 107168382, 107168382, 107168382, 73649543, 133850054, 130061845, 167743238, 182896826],[3751926, 3751926, 3751926, 3751926, 3751926, 3352909, 3352909, 2912984, 3352909, 3352909, 2661607, 3681522, 2318415, 2318415, 2318415, 2318415, 3681522, 3681522, 3681522, 3681522, 5443752, 2908890, 2992063, 2275091, 2079690]⟩]
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg mn ≤ 116089570890531996 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 ![5000000000000,1490000000000,0,0] 116089570890531996 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_1_0_0 116089570890531996 ≤ 118435825421957361 := by decide +kernel
end p_11_1_1_0_0_v

namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1104082055759,31836238789,540414532,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![769733179914,82351868230,3456419994,0],
![0,0,8072635245,495891327],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1755083141503,484555220537,80518954213,520048499],
![8995101789320,0,0,993764479],
![0,0,0,0],
![41820983067241,799769760556,28620686627,0],
![18056788425802,0,25707047221,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1067163044620,91845292084,17730892282,527580780]
  | some i => match i.val with
    | 1 => ![440573356396,125981071640,17760906700,407624245]
    | 3 => ![440573356396,125981071640,17760906700,407624245]
    | 4 => ![440573356396,125981071640,17760906700,407624245]
    | 5 => ![1106994153893,91845292084,17730892282,527580780]
    | 7 => ![1204483264966,93637235263,19532064977,488037531]
    | 9 => ![1127084715731,91859914819,17817157263,526219413]
    | 10 => ![1173270722273,94291073009,20033832256,477613958]
    | 12 => ![1029001540477,91845292084,20900802516,548818956]
    | 13 => ![1377037054398,91845292084,17730892282,527580780]
    | 15 => ![1108946552116,91845292084,17730892282,527580780]
    | 16 => ![1137798732778,91845292084,17730892282,527580780]
    | 17 => ![1198202874073,91845292084,17730892282,527580780]
    | 18 => ![1232548731280,92502265314,21565178279,454953810]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125950063434,17755569393,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2920258, 4014288, 4014288, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,125950063434,17755569393,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2920258, 4014288, 4014288, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,125950063434,17755569393,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 98721512, 98721512, 133332273, 98721512, 98721512, 124291168, 94081254, 141445723, 141445723, 141445723, 141445723, 94081254, 94081254, 94081254, 94081254, 67002779, 133850054, 130061845, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4014288, 4014288, 2920258, 4014288, 4014288, 3148002, 4215486, 2742121, 2742121, 2742121, 2742121, 4215486, 4215486, 4215486, 4215486, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[106416165, 106416165, 106416165, 106416165, 106416165, 122726252, 122726252, 133332273, 122726252, 122726252, 145384611, 107168382, 165450463, 165450463, 165450463, 165450463, 107168382, 107168383, 107168383, 107168383, 73736308, 133850054, 130061845, 167760067, 182896826],[3707672, 3707672, 3707672, 3707672, 3707672, 3191809, 3191809, 2920258, 3191809, 3191809, 2655639, 3681522, 2313265, 2313265, 2313265, 2313265, 3681522, 3681522, 3681522, 3681522, 5436847, 2908890, 2992063, 2274811, 2079690]⟩,
⟨49888,93613987715,14416168387,0,0,0,0,[115787858, 115787858, 115787858, 115787858, 115787858, 128137401, 128137401, 146478559, 128137401, 128137401, 150139494, 113646948, 170861612, 170861612, 170861612, 170861612, 113646948, 113646948, 113646948, 113646948, 75254180, 136035784, 132185715, 168054472, 184221423],[3386041, 3386041, 3386041, 3386041, 3386041, 3040331, 3040331, 2631621, 3040331, 3040331, 2568190, 3456305, 2225024, 2225024, 2225024, 2225024, 3456305, 3456305, 3456305, 3456305, 5321176, 2860900, 2945432, 2269909, 2063695]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[108347467, 108347467, 108347467, 108347467, 108347467, 123841372, 123841373, 133784840, 123841372, 123841372, 146364489, 107391411, 166565583, 166565583, 166565583, 166565583, 107391411, 107391411, 107391411, 107391411, 74049108, 133867891, 130134961, 167820738, 182965717],[3640533, 3640533, 3640533, 3640533, 3640533, 3160593, 3160593, 2910322, 3160593, 3160593, 2634125, 3673769, 2294699, 2294699, 2294699, 2294699, 3673769, 3673769, 3673769, 3673769, 5411951, 2908498, 2990458, 2273801, 2078858]⟩,
⟨58946,94267668578,20027978933,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 126404937, 126404937, 149943730, 126404937, 126404937, 148617144, 112494617, 169129148, 169129148, 169129148, 169129148, 112494617, 112494617, 112494617, 112494617, 74768209, 136611911, 132745536, 167960214, 184143410],[3486187, 3486187, 3486187, 3486187, 3486187, 3088829, 3088829, 2571450, 3088829, 3088829, 2593537, 3496364, 2252016, 2252016, 2252016, 2252016, 3496364, 3496364, 3496364, 3496364, 5354786, 2848251, 2933140, 2271478, 2064637]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[98918669, 98918669, 98918669, 98918669, 98918669, 118397252, 118397252, 156466946, 118397252, 118397252, 141580632, 107168382, 161121463, 161121463, 161121463, 161121463, 107168382, 107168382, 107168382, 107168382, 72521987, 133850054, 133799405, 167524539, 183782824],[4005955, 4005955, 4005955, 4005955, 4005955, 3312994, 3312994, 2462839, 3312994, 3312994, 2739159, 3681522, 2385342, 2385342, 2385342, 2385342, 3681522, 3681522, 3681522, 3681522, 5533494, 2908890, 2910002, 2278732, 2068991]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 158555562, 107168382, 180439258, 170456466, 180439258, 170456466, 107168382, 107168382, 107168382, 107168382, 77940789, 133850054, 130061845, 168575563, 182896826],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2428064, 3681522, 2109367, 2229916, 2109367, 2229916, 3681522, 3681522, 3681522, 3681522, 5135368, 2908890, 2992063, 2261233, 2079690]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122834610, 122834610, 133332273, 122834610, 122834610, 145479827, 107168382, 165558821, 165558821, 165558821, 165558821, 107168383, 107168383, 107168383, 107168383, 73766703, 133850054, 130061845, 167765963, 182896826],[3701148, 3701148, 3701148, 3701148, 3701148, 3188776, 3188776, 2920258, 3188776, 3188776, 2653549, 3681522, 2311461, 2311461, 2311461, 2311461, 3681522, 3681522, 3681522, 3681522, 5434427, 2908890, 2992063, 2274713, 2079690]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[109377441, 109377441, 109377441, 109377441, 109377441, 123422442, 123422442, 133332273, 123422442, 123422442, 146887063, 107168383, 167160283, 167160283, 167160283, 167160283, 107168383, 107168383, 107168383, 107168383, 74215926, 133850054, 130061845, 167853093, 182896826],[3604728, 3604728, 3604728, 3604728, 3604728, 3172320, 3172320, 2920258, 3172320, 3172320, 2622652, 3681522, 2284797, 2284797, 2284797, 2284797, 3681522, 3681522, 3681522, 3681522, 5398674, 2908890, 2992063, 2273262, 2079690]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 149833178, 107168382, 170513018, 170513018, 170513018, 170513018, 107168382, 107168382, 107168382, 107168382, 75156396, 133850054, 130061845, 168035506, 182896826],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2573291, 3681522, 2229233, 2229233, 2229233, 2229233, 3681522, 3681522, 3681522, 3681522, 5327939, 2908890, 2992063, 2270225, 2079690]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 129695169, 129695169, 161315242, 129695169, 129695169, 151508336, 114683083, 172419380, 172419380, 172419380, 172419380, 114683083, 114683083, 114683083, 114683083, 75691147, 134651400, 134582679, 168139225, 184291570],[3310515, 3310515, 3310515, 3310515, 3310515, 3000114, 3000114, 2382116, 3000114, 3000114, 2545399, 3420286, 2206213, 2206213, 2206213, 2206213, 3420286, 3420286, 3420286, 3420286, 5290955, 2891296, 2892804, 2268498, 2062847]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[102587170, 102587170, 102587170, 102587170, 102587170, 120515418, 120515418, 133332273, 120515418, 120515418, 143441907, 107168382, 163239629, 163239629, 163239629, 163239629, 107168382, 107168382, 107168382, 107168382, 73116150, 133850054, 130061845, 167639782, 182896826],[3850906, 3850906, 3850906, 3850906, 3850906, 3253699, 3253699, 2920258, 3253699, 3253699, 2698293, 3681522, 2350075, 2350075, 2350075, 2350075, 3681522, 3681522, 3681522, 3681522, 5486205, 2908890, 2992063, 2276813, 2079690]⟩]
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg mn ≤ 113207282195312281 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 ![5000000000000,1490000000000,0,0] 113207282195312281 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_3_1_0_0 113207282195312281 ≤ 115553536726737646 := by decide +kernel
end p_11_3_1_0_0_v

namespace p_11_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![453374629687,0,0,362797610],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,3579742425,331529165,685815684],
![0,37733055765,7902288527,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2019441880940,301467636959,0,1544203295],
![7449438404693,218984494121,75145210154,0],
![902745618387,0,2702088895,0],
![42736939198590,804901215043,34732939459,0],
![18009515347122,0,25063359536,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322409528,111502783733,19932413319,470143250]
  | some i => match i.val with
    | 1 => ![440573350448,123385315426,18346722392,406453808]
    | 3 => ![434326463297,123385315426,18346722392,412646707]
    | 4 => ![434326463297,123385315426,18346722392,412646707]
    | 5 => ![1397963091516,100536561657,18316707802,482995790]
    | 7 => ![1410503011515,100536561657,18316707802,480084723]
    | 9 => ![1293878675930,100540479380,18333323088,522375996]
    | 10 => ![1529883420778,100717763973,19085206897,460546228]
    | 12 => ![1357308171640,102013292178,21679612913,497750639]
    | 13 => ![1820891091281,100536561657,18316707802,468239017]
    | 15 => ![1461523985230,100536561657,18316707802,468239353]
    | 16 => ![1644751723836,101467964118,19252176260,442871891]
    | 17 => ![1577940696377,100536561657,18316707802,468239017]
    | 18 => ![1731807292980,103995737161,23358240759,405487408]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[71498627, 71498627, 71498627, 71498627, 71498627, 103414776, 103414776, 133663588, 103414776, 103414776, 90872619, 95481129, 103414776, 103414776, 103414776, 103414776, 95481129, 95481129, 95481129, 95481129, 60450761, 114057337, 123080630, 166007761, 182393695],[5614943, 5614943, 5614943, 5614943, 5614943, 3815927, 3815927, 2912984, 3815927, 3815927, 4377517, 4151242, 3815927, 3815927, 3815927, 3815927, 4151242, 4151242, 4151242, 4151242, 6676537, 3442039, 3181889, 2303986, 2085766]⟩,
⟨66736,123354930052,18341244523,134019033,2905180,98911542,4006256,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481129, 103068045, 103068045, 103068045, 103068045, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 123080630, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4392903, 4151242, 3830582, 3830582, 3830582, 3830582, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3181889, 2304300, 2085766]⟩,
⟨66736,123354930052,18341244523,134019033,2905180,98911542,4006256,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 90567939, 95481129, 103068045, 103068045, 103068045, 103068045, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123080630, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 4392903, 4151242, 3830582, 3830582, 3830582, 3830582, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3181889, 2304300, 2085766]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 115455220, 95481128, 131390246, 131390246, 131390246, 131390246, 95481129, 95481129, 95481129, 95481129, 68298113, 119130267, 123080630, 167529824, 182393695],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 3395352, 4151242, 2962897, 2962897, 2962897, 2962897, 4151242, 4151242, 4151242, 4151242, 5887095, 3292474, 3181889, 2278644, 2085766]⟩,
⟨49888,100511658668,12921800820,0,0,0,0,[112813130, 112813130, 112813130, 112813130, 112813130, 123729133, 123729133, 133663588, 123729133, 123729133, 116066847, 95481128, 132086289, 132086289, 132086289, 132086289, 95481129, 95481129, 95481129, 95481129, 68493359, 119256484, 123080630, 167567693, 182393695],[3485292, 3485292, 3485292, 3485292, 3485292, 3163735, 3163735, 2912984, 3163735, 3163735, 3378231, 4151242, 2947615, 2947615, 2947615, 2947615, 4151242, 4151242, 4151242, 4151242, 5869376, 3288941, 3181889, 2278014, 2085766]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[103485406, 103485406, 103485406, 103485406, 103485406, 123841372, 123841373, 133784840, 123841372, 123841372, 110378656, 95495279, 125613018, 125613018, 125613018, 125613018, 95495279, 95495279, 95495279, 95495279, 66677553, 118082654, 123100219, 167215502, 182412152],[3812942, 3812942, 3812942, 3812942, 3812942, 3160593, 3160593, 2910322, 3160593, 3160593, 3569922, 4150644, 3110998, 3110998, 3110998, 3110998, 4150644, 4150644, 4150644, 4150644, 6034162, 3321801, 3181341, 2283878, 2085543]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 121889448, 96135624, 138712520, 138712520, 138712520, 138712520, 96135624, 96135624, 96135624, 96135624, 70352072, 120458051, 123986662, 167928207, 183247378],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3215235, 4123580, 2802130, 2802130, 2802130, 2802130, 4123580, 4123580, 4123580, 4123580, 5706197, 3255305, 3156526, 2272011, 2075457]⟩,
⟨51784,101988034859,13129712534,0,0,0,0,[108558562, 108558562, 108558562, 108558562, 108558562, 129133696, 129133696, 158206649, 129133696, 129133696, 113472345, 100815020, 129133696, 129133696, 129133696, 129133696, 100815020, 100815020, 100815020, 100815020, 67665132, 118721076, 127045723, 167407051, 183567431],[3633195, 3633195, 3633195, 3633195, 3633195, 3012441, 3012441, 2433874, 3012441, 3012441, 3462375, 3925806, 3012441, 3012441, 3012441, 3012441, 3925806, 3925806, 3925806, 3925806, 5944539, 3303929, 3070891, 2280688, 2071592]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 136082929, 95481128, 154864972, 154864972, 154864972, 154864972, 95481128, 95481128, 95481128, 95481128, 74882969, 123387055, 123080630, 168807014, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2859865, 4151242, 2489512, 2489512, 2489512, 2489512, 4151242, 4151242, 4151242, 4151242, 5346850, 3173311, 3181889, 2257379, 2085766]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 118555323, 95481129, 134918222, 134918222, 134918222, 134918222, 95481129, 95481129, 95481129, 95481129, 69287740, 119770013, 123080630, 167721770, 182393695],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3308569, 4151242, 2885437, 2885437, 2885437, 2885437, 4151242, 4151242, 4151242, 4151242, 5797286, 3274565, 3181889, 2275448, 2085766]⟩,
⟨48940,101442837646,13101749116,0,0,0,0,[131548526, 131548526, 131548526, 131548526, 131548526, 130048351, 130048351, 140490190, 130048351, 130048351, 127491984, 98845317, 145088312, 145088312, 145088312, 145088312, 98845317, 98845317, 98845317, 98845317, 72140535, 121614205, 124183512, 168275095, 183432855],[2959422, 2959422, 2959422, 2959422, 2959422, 2992359, 2992359, 2763100, 2992359, 2992359, 3058399, 4009055, 2662145, 2662145, 2662145, 2662145, 4009055, 4009055, 4009055, 4009055, 5563854, 3222940, 3151015, 2266236, 2073217]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 124233370, 95481128, 141379947, 141379947, 141379947, 141379947, 95481128, 95481128, 95481128, 95481128, 71100308, 120941749, 123080630, 168073334, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3149620, 4151242, 2743565, 2743565, 2743565, 2743565, 4151242, 4151242, 4151242, 4151242, 5646645, 3241764, 3181889, 2269595, 2085766]⟩,
⟨50132,103970004169,12161885450,0,0,0,0,[138511295, 138511295, 138511295, 138511295, 138511295, 149920347, 149920347, 170456466, 149920347, 149920347, 131737988, 106705700, 149920347, 149920347, 149920347, 149920347, 106705700, 106705700, 106705700, 106705700, 73495961, 122490422, 129024762, 168537992, 184503454],[2806548, 2806548, 2806548, 2806548, 2806548, 2571839, 2571839, 2229916, 2571839, 2571839, 2955262, 3697607, 2571839, 2571839, 2571839, 2571839, 3697607, 3697607, 3697607, 3697607, 5455976, 3198411, 3015491, 2261858, 2060289]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 118155298, 101195554, 134462985, 134462985, 134462985, 134462985, 101195554, 101195554, 101195554, 101195554, 69160043, 119687462, 124953991, 167697002, 183807409],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 3319767, 3909722, 2895432, 2895432, 2895432, 2895432, 3909722, 3909722, 3909722, 3909722, 5808874, 3276876, 3129447, 2275861, 2068694]⟩]
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg mn ≤ 114100640952959162 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 ![5000000000000,1490000000000,0,0] 114100640952959162 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_8_8_0_0 114100640952959162 ≤ 116547327224242361 := by decide +kernel
end p_11_8_8_0_0_v

namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![305371313288,2307279267,1197402805,0],
![0,61968933120,8784554176,611948028],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2151093324622,251552927891,0,448526856],
![8391580899205,246532931127,75633210980,1182584648],
![0,0,0,0],
![42590964193411,804304072908,60715174177,0],
![18056788425802,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1314605341982,100536561657,17816426421,514016853]
  | some i => match i.val with
    | 1 => ![440573356396,126478878923,17846440838,406453841]
    | 3 => ![440573356396,126478877931,17846440838,406453841]
    | 4 => ![440573356396,126478877931,17846440838,406453841]
    | 5 => ![1418286760852,100536561657,17816426421,474523643]
    | 7 => ![1483572228845,100697401452,18418728539,457377448]
    | 9 => ![1438376991551,100540479380,17833041708,467773930]
    | 10 => ![1529883406101,100717763973,18611549992,446730849]
    | 12 => ![1360314569824,101887739752,21003502213,496605455]
    | 13 => ![1821489445598,100536561657,17816426421,468238746]
    | 15 => ![1461523970553,100536561657,17816426421,468238746]
    | 16 => ![1614848491869,101372070008,19283061929,431212466]
    | 17 => ![1577940681700,100536561657,17816426421,468238746]
    | 18 => ![1750016875936,103283713734,23324844401,406833088]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680763, 110225678, 110225678, 110225678, 110225678, 88680763, 88680763, 88680763, 88680763, 64411047, 126100167, 122531294, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488202, 3575240, 3575240, 3575240, 3575240, 4488202, 4488202, 4488202, 4488202, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 96857494, 88680762, 110225678, 110225678, 110225678, 110225678, 88680762, 88680762, 88680762, 88680762, 64411046, 126100166, 122531294, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4093070, 4488203, 3575240, 3575240, 3575240, 3575240, 4488203, 4488203, 4488203, 4488203, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 122736038, 101767890, 139675955, 139675955, 139675955, 139675955, 101767890, 101767890, 101767890, 101767890, 72672094, 126100166, 122531294, 168056343, 182896826],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 3191535, 3885533, 2780977, 2780977, 2780977, 2780977, 3885533, 3885533, 3885533, 3885533, 5521547, 3097361, 3197267, 2269878, 2079690]⟩,
⟨49888,100672459871,12886963539,0,0,0,0,[118657264, 118657264, 118657264, 118657264, 118657264, 126349942, 126349942, 138058904, 126349942, 126349942, 125920246, 103933927, 143299644, 143299644, 143299644, 143299644, 103933927, 103933927, 103933927, 103933927, 73688569, 126830941, 123241386, 168253497, 183565890],[3305715, 3305715, 3305715, 3305715, 3305715, 3090369, 3090369, 2816481, 3090369, 3090369, 3102398, 3793985, 2701416, 2701416, 2701416, 2701416, 3793985, 3793985, 3793985, 3793985, 5440646, 3076904, 3177389, 2266595, 2071611]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841373, 123841372, 123715916, 101827644, 140791075, 140791075, 140791075, 140791075, 101827644, 101827644, 101827644, 101827644, 72984895, 126117967, 122550883, 168117013, 182915283],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 3164105, 3883007, 2756494, 2756494, 2756494, 2756494, 3883007, 3883007, 3883007, 3883007, 5496651, 3096863, 3196719, 2268868, 2079467]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 128179003, 104317418, 145870153, 145870153, 145870153, 145870153, 104317418, 104317418, 104317418, 104317418, 74409618, 126923458, 123437326, 168393351, 183750509],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3039167, 3780632, 2644979, 2644979, 2644979, 2644979, 3780632, 3780632, 3780632, 3780632, 5383258, 3074314, 3171904, 2264267, 2069381]⟩,
⟨51784,101862512558,13157719234,0,0,0,0,[108799020, 108799020, 108799020, 108799020, 108799020, 119508500, 119508500, 156923530, 119508500, 119508500, 119908534, 109785829, 136458202, 136458202, 136458202, 136458202, 109785829, 109785829, 109785829, 109785829, 71769488, 129967414, 126289091, 167881274, 184078076],[3624836, 3624836, 3624836, 3624836, 3624836, 3281886, 3281886, 2455237, 3281886, 3281886, 3270688, 3590531, 2851626, 2851626, 2851626, 2851626, 3590531, 3590531, 3590531, 3590531, 5593386, 2994136, 3092072, 2272793, 2065426]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729133, 123729132, 142401658, 101767890, 162055806, 162055806, 162055806, 162055806, 101767890, 101767890, 101767890, 101767890, 78949828, 126100166, 122531294, 169273965, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2721132, 3885533, 2369786, 2369786, 2369786, 2369786, 3885533, 3885533, 3885533, 3885533, 5065582, 3097361, 3197267, 2249605, 2079690]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729133, 133663588, 123729133, 123729133, 124844877, 101767890, 142075855, 142075855, 142075855, 142075855, 101767890, 101767890, 101767890, 101767890, 73345286, 126100166, 122531294, 168186914, 182896826],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3132501, 3885533, 2728286, 2728286, 2728286, 2728286, 3885533, 3885533, 3885533, 3885533, 5467968, 3097361, 3197267, 2267704, 2079690]⟩,
⟨48940,101346966545,13121691361,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 132323050, 107042293, 150586159, 150586159, 150586159, 150586159, 107042293, 107042293, 107042293, 107042293, 75732497, 127879637, 124260402, 168649935, 184526030],[3011933, 3011933, 3011933, 3011933, 3011933, 2913580, 2913580, 2677995, 2913580, 2913580, 2942416, 3685906, 2560753, 2560753, 2560753, 2560753, 3685906, 3685906, 3685906, 3685906, 5288095, 3047547, 3148863, 2259995, 2060016]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 130522924, 101767890, 148537580, 148537580, 148537580, 148537580, 101767890, 101767890, 101767890, 101767890, 75157854, 126100166, 122531294, 168538478, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2981940, 3885533, 2594862, 2594862, 2594862, 2594862, 3885533, 3885533, 3885533, 3885533, 5327838, 3097361, 3197267, 2261850, 2079690]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 173863568, 141138994, 141138994, 138915679, 115838982, 158088696, 158088696, 158088696, 158088696, 115838982, 115838982, 115838982, 115838982, 77837021, 131670159, 129025866, 169058126, 185052098],[2774572, 2774572, 2774572, 2774572, 2774572, 2748855, 2748855, 2188773, 2748855, 2748855, 2797670, 3384609, 2435837, 2435837, 2435837, 2435837, 3384609, 3384609, 3384609, 3384609, 5142545, 2956751, 3015460, 2253198, 2053664]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105143163, 105143163, 105143163, 105143163, 105143163, 116971401, 116971401, 133663588, 116971401, 116971401, 117679136, 101767890, 133921104, 133921104, 133921104, 133921104, 101767891, 101767891, 101767891, 101767891, 71057811, 126100166, 122531294, 167743238, 182896826],[3751926, 3751926, 3751926, 3751926, 3751926, 3352909, 3352909, 2912984, 3352909, 3352909, 3333097, 3885533, 2907330, 2907330, 2907330, 2907330, 3885533, 3885533, 3885533, 3885533, 5650028, 3097361, 3197267, 2275091, 2079690]⟩]
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg mn ≤ 114260682749002111 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 ![5000000000000,1490000000000,0,0] 114260682749002111 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_1_0_0 114260682749002111 ≤ 116606937280427476 := by decide +kernel
end p_11_9_1_0_0_v

namespace p_11_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23159591952,499414529,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,41308880466,0,685815684],
![0,0,8233817692,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2195858963801,299254725316,0,460327175],
![7449438404693,221198728555,75150163660,1075529069],
![43639684816976,804899892252,2995381941,0],
![0,0,34436179138,0],
![18009515347122,0,25061873305,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1480362839932,100617904994,18178894736,472212388]
  | some i => match i.val with
    | 1 => ![440573279557,125598227069,17847307864,406453841]
    | 3 => ![440573279557,125598227069,17847307864,406453841]
    | 4 => ![440573279557,125598227069,17847307864,406453841]
    | 5 => ![1418286775531,100536561657,17817293273,486624310]
    | 7 => ![1490218543513,100965816887,18248422919,469924415]
    | 9 => ![1438377006229,100536561657,17833908560,481960175]
    | 10 => ![1529883420779,100713846250,18612417017,460714830]
    | 12 => ![1392597439033,100536561657,19637014687,492589030]
    | 13 => ![1821488135719,100536561657,17817293273,468238899]
    | 15 => ![1461523985231,100536561657,17817293273,476586406]
    | 16 => ![1682120480127,102112550602,18617360243,445847174]
    | 17 => ![1577940696378,100536561657,17817293273,468238899]
    | 18 => ![1750016799097,103283713734,23325420908,409607151]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125567310724,17841949825,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 81963453, 95481128, 93275975, 93275975, 93275975, 93275975, 95481128, 95481128, 95481128, 95481128, 60353501, 113994462, 123432251, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4872279, 4151242, 4256152, 4256152, 4256152, 4256152, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3172046, 2304300, 2085766]⟩,
⟨66736,125567310724,17841949825,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 81963453, 95481129, 93275975, 93275975, 93275975, 93275975, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123432251, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4872279, 4151242, 4256152, 4256152, 4256152, 4256152, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3172046, 2304300, 2085766]⟩,
⟨66736,125567310724,17841949825,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 81963453, 95481128, 93275975, 93275975, 93275975, 93275975, 95481128, 95481128, 95481128, 95481128, 60353500, 113994462, 123432251, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 4872279, 4151242, 4256152, 4256152, 4256152, 4256152, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3172046, 2304300, 2085766]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481128, 95481128, 95481128, 68614548, 119334827, 123432251, 167591199, 182393695],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5858378, 3286748, 3172046, 2277622, 2085766]⟩,
⟨49888,100940810902,12828825788,0,0,0,0,[119188833, 119188833, 119188833, 119188833, 119188833, 126641469, 126641469, 136809762, 126641469, 126641469, 111350364, 97031581, 126718841, 126718841, 126718841, 126718841, 97031581, 97031581, 97031581, 97031581, 69734502, 120058823, 123940537, 167808424, 182872613],[3290835, 3290835, 3290835, 3290835, 3290835, 3082208, 3082208, 2843907, 3082208, 3082208, 3536142, 4085713, 3080042, 3080042, 3080042, 3080042, 4085713, 4085713, 4085713, 4085713, 5756742, 3266480, 3157817, 2274006, 2079982]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841373, 133784840, 123841373, 123841373, 108821875, 95481128, 123841372, 123841372, 123841372, 123841372, 95481128, 95481128, 95481128, 95481128, 68927349, 119537037, 123451840, 167651869, 182412152],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4151242, 3160593, 3160593, 3160593, 3160593, 4151242, 4151242, 4151242, 4151242, 5829991, 3281087, 3171497, 2276612, 2085543]⟩,
⟨58946,100688900723,18606904752,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 113284962, 96121473, 128920450, 128920450, 128920450, 128920450, 96121473, 96121473, 96121473, 96121473, 70352072, 120458051, 124338283, 167928207, 183247378],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 3468889, 4124178, 3018411, 3018411, 3018411, 3018411, 4124178, 4124178, 4124178, 4124178, 5706197, 3255305, 3146683, 2272011, 2075457]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111381021, 111381021, 111381021, 111381021, 111381021, 121300361, 121300361, 146945236, 121300361, 121300361, 106589038, 95481128, 121300361, 121300361, 121300361, 121300361, 95481128, 95481128, 95481128, 95481128, 68214574, 119076263, 125577989, 167513620, 183655633],[3535077, 3535077, 3535077, 3535077, 3535077, 3231725, 3231725, 2621374, 3231725, 3231725, 3701662, 4151242, 3231725, 3231725, 3231725, 3231725, 4151242, 4151242, 4151242, 4151242, 5894676, 3293986, 3111979, 2278914, 2070527]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 127507567, 95481128, 145106046, 145106046, 145106046, 145106046, 95481128, 95481128, 95481128, 95481128, 74892266, 123393065, 123432251, 168808817, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3057963, 4151242, 2661755, 2661755, 2661755, 2661755, 4151242, 4151242, 4151242, 4151242, 5346207, 3173143, 3172046, 2257349, 2085766]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 109950837, 95481128, 125126152, 125126152, 125126152, 125126152, 95481128, 95481128, 95481128, 95481128, 69287740, 119770013, 123432251, 167721770, 182393695],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 3584795, 4151242, 3124627, 3124627, 3124627, 3124627, 4151242, 4151242, 4151242, 4151242, 5797286, 3274565, 3172046, 2275448, 2085766]⟩,
⟨48940,102087269467,12967700197,0,0,0,0,[134537310, 134537310, 134537310, 134537310, 134537310, 129133696, 129133696, 139502095, 129133696, 129133696, 120710105, 98358378, 137370405, 137370405, 137370405, 137370405, 98358378, 98358378, 98358378, 98358378, 72722355, 121990323, 124375501, 168387944, 183282445],[2893801, 2893801, 2893801, 2893801, 2893801, 3012441, 3012441, 2784795, 3012441, 3012441, 3248249, 4029636, 2831598, 2831598, 2831598, 2831598, 4029636, 4029636, 4029636, 4029636, 5517547, 3212411, 3145641, 2264357, 2075033]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 115628884, 95481128, 131587878, 131587878, 131587878, 131587878, 95481128, 95481128, 95481128, 95481128, 71100308, 120941749, 123432251, 168073334, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3390491, 4151242, 2958558, 2958558, 2958558, 2958558, 4151242, 4151242, 4151242, 4151242, 5646645, 3241764, 3172046, 2269595, 2085766]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 173861447, 141138994, 141138994, 124021639, 104942525, 141138994, 141138994, 141138994, 141138994, 104942525, 104942525, 104942525, 104942525, 73779475, 122673700, 129926481, 168592982, 184548967],[2774572, 2774572, 2774572, 2774572, 2774572, 2748855, 2748855, 2188799, 2748855, 2748855, 3155547, 3758901, 2748855, 2748855, 2748855, 2748855, 3758901, 3758901, 3758901, 3758901, 5433411, 3193280, 2995035, 2260943, 2059739]⟩,
⟨51867,100592982488,17548650212,0,0,0,0,[118400571, 118400571, 118400571, 118400571, 118400571, 126171801, 126171802, 136302384, 126171802, 126171802, 110869670, 95774937, 126171801, 126171801, 126171801, 126171801, 95774937, 95774937, 95774937, 95774937, 69581053, 119959625, 123858566, 167778661, 182795378],[3312901, 3312901, 3312901, 3312901, 3312901, 3095356, 3095356, 2855047, 3095356, 3095356, 3552853, 4138825, 3095356, 3095356, 3095356, 3095356, 4138825, 4138825, 4138825, 4138825, 5770667, 3269257, 3160112, 2274501, 2080915]⟩]
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg mn ≤ 112001067255592331 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 ![5000000000000,1490000000000,0,0] 112001067255592331 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_8_0_0 112001067255592331 ≤ 114375922796034166 := by decide +kernel
end p_11_9_8_0_0_v

namespace p_11_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![737715962073,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,5450074525,8233817692,20390578],
![0,35862723666,0,665425107],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2250932570971,1325353346121,78596472318,451388542],
![7449438404693,0,0,1071847573],
![990499605314,0,0,0],
![42649185211664,0,33985255002,0],
![18009515347122,0,25061870725,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1369679146158,100536561657,17816426246,510530177]
  | some i => match i.val with
    | 1 => ![440573279556,125602068872,17846440838,406453841]
    | 3 => ![440573279556,125602068872,17846440838,406453841]
    | 4 => ![440573279556,125602068872,17846440838,406453841]
    | 5 => ![1473360233888,100536561657,17816426246,486458658]
    | 7 => ![1534493875402,100888879884,18170282251,472265148]
    | 9 => ![1493450795726,100540479380,17833041533,481793698]
    | 10 => ![1584956879137,100717763973,18611549992,460549177]
    | 12 => ![1462695458520,100536561657,20863294913,488934548]
    | 13 => ![1821489460275,100536561657,17816426246,468239454]
    | 15 => ![1461523985230,100536561657,17816426246,489206533]
    | 16 => ![1682161541418,102113260190,18616493216,445847729]
    | 17 => ![1577940696377,100536561657,17816426246,468239454]
    | 18 => ![1750016799096,103283713734,22201184137,422227278]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353501, 113994462, 123963877, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3157164, 2304300, 2085766]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123963877, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3157164, 2304300, 2085766]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 90219102, 90219102, 121998984, 90219102, 90219102, 79277319, 95481129, 90219102, 90219102, 90219102, 90219102, 95481129, 95481129, 95481129, 95481129, 60353500, 113994462, 123963877, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4410519, 4410519, 3212168, 4410519, 4410519, 5042933, 4151242, 4410519, 4410519, 4410519, 4410519, 4151242, 4151242, 4151242, 4151242, 6687748, 3444225, 3157164, 2304300, 2085766]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[117840504, 117840504, 117840504, 117840504, 117840504, 122726252, 122726252, 133663588, 122726252, 122726252, 107841997, 95481128, 122726252, 122726252, 122726252, 122726252, 95481128, 95481129, 95481128, 95481128, 69472026, 119889145, 123963877, 167757514, 182393695],[3328579, 3328579, 3328579, 3328579, 3328579, 3191809, 3191809, 2912984, 3191809, 3191809, 3658105, 4151242, 3191809, 3191809, 3191809, 3191809, 4151242, 4151242, 4151242, 4151242, 5780562, 3271230, 3157164, 2274853, 2085766]⟩,
⟨49888,100863892359,12845490047,0,0,0,0,[122730010, 122730010, 122730010, 122730010, 122730010, 126119480, 126119480, 136245862, 126119480, 126119480, 110823694, 96753688, 126119480, 126119480, 126119480, 126119480, 96753688, 96753688, 96753688, 96753688, 70423855, 120504456, 124381060, 167942130, 182786774],[3191704, 3191704, 3191704, 3191704, 3191704, 3096820, 3096820, 2856288, 3096820, 3096820, 3554451, 4097458, 3096820, 3096820, 3096820, 3096820, 4097458, 4097458, 4097458, 4097458, 5700484, 3254006, 3145485, 2271779, 2081019]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[119447348, 119447348, 119447348, 119447348, 119447348, 123841372, 123841372, 133784840, 123841372, 123841372, 108821875, 95495279, 123841372, 123841372, 123841372, 123841372, 95495279, 95495279, 95495279, 95495279, 69784827, 120091355, 123983466, 167818185, 182412152],[3283598, 3283598, 3283598, 3283598, 3283598, 3160593, 3160593, 2910322, 3160593, 3160593, 3624041, 4150644, 3160593, 3160593, 3160593, 3160593, 4150644, 4150644, 4150644, 4150644, 5752175, 3265570, 3156615, 2273843, 2085543]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[126766096, 126766096, 126766096, 126766096, 126766096, 128920450, 128920451, 139271728, 128920451, 128920451, 113284962, 96135624, 128920450, 128920450, 128920450, 128920450, 96135624, 96135624, 96135624, 96135624, 71209550, 121012369, 124869909, 168094522, 183247378],[3078719, 3078719, 3078719, 3078719, 3078719, 3018411, 3018411, 2789852, 3018411, 3018411, 3468889, 4123580, 3018411, 3018411, 3018411, 3018411, 4123580, 4123580, 4123580, 4123580, 5637951, 3239787, 3131800, 2269242, 2075457]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[116987504, 116987504, 116987504, 116987504, 116987504, 122134286, 122134286, 155900365, 122134286, 122134286, 107321825, 95481128, 122134286, 122134286, 122134286, 122134286, 95481128, 95481128, 95481128, 95481128, 69305975, 119781801, 127556375, 167725307, 183830836],[3352458, 3352458, 3352458, 3352458, 3352458, 3208381, 3208381, 2472273, 3208381, 3208381, 3676188, 4151242, 3208381, 3208381, 3208381, 3208381, 4151242, 4151242, 4151242, 4151242, 5795631, 3274235, 3056596, 2275389, 2068411]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729133, 123729133, 133663588, 123729133, 123729133, 124821482, 95481129, 142049231, 142049231, 142049231, 142049231, 95481129, 95481128, 95481128, 95481128, 74892282, 123393076, 123963877, 168808821, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3133156, 4151242, 2728870, 2728870, 2728870, 2728870, 4151242, 4151242, 4151242, 4151242, 5346205, 3173142, 3157164, 2257349, 2085766]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 122069279, 122069279, 133663588, 122069279, 122069279, 107264702, 95481128, 122069279, 122069279, 122069279, 122069279, 95481128, 95481128, 95481128, 95481128, 69287740, 119770013, 123963877, 167721770, 182393695],[3355080, 3355080, 3355080, 3355080, 3355080, 3210200, 3210200, 2912984, 3210200, 3210200, 3678174, 4151242, 3210200, 3210200, 3210200, 3210200, 4151242, 4151242, 4151242, 4151242, 5797286, 3274565, 3157164, 2275448, 2085766]⟩,
⟨48940,102087978884,12967552631,0,0,0,0,[134540600, 134540600, 134540600, 134540600, 134540600, 129133696, 129133696, 139502095, 129133696, 129133696, 118025976, 98358378, 134315815, 134315815, 134315815, 134315815, 98358378, 98358378, 98358378, 98358378, 72722995, 121990737, 124907126, 168388068, 183282445],[2893728, 2893728, 2893728, 2893728, 2893728, 3012441, 3012441, 2784795, 3012441, 3012441, 3323387, 4029636, 2898664, 2898664, 2898664, 2898664, 4029636, 4029636, 4029636, 4029636, 5517496, 3212399, 3130759, 2264355, 2075033]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729133, 133663588, 123729133, 123729133, 112942749, 95481128, 128531005, 128531005, 128531005, 128531005, 95481128, 95481128, 95481128, 95481128, 71100308, 120941749, 123963877, 168073334, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 3480786, 4151242, 3029313, 3029313, 3029313, 3029313, 4151242, 4151242, 4151242, 4151242, 5646645, 3241764, 3157164, 2269595, 2085766]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 138082121, 138082121, 165663634, 138082121, 138082121, 121335504, 104942525, 138082121, 138082121, 138082121, 138082121, 104942525, 104942525, 104942525, 104942525, 73779475, 122673700, 129133696, 168592982, 184548967],[2774572, 2774572, 2774572, 2774572, 2774572, 2815971, 2815971, 2309716, 2815971, 2815971, 3230741, 3758901, 2815971, 2815971, 2815971, 2815971, 3758901, 3758901, 3758901, 3758901, 5433411, 3193280, 3012441, 2260943, 2059739]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[109547994, 109547994, 109547994, 109547994, 109547994, 116971401, 116971401, 133663588, 116971401, 116971401, 102785095, 95481128, 116971401, 116971401, 116971401, 116971401, 95481128, 95481128, 95481128, 95481128, 67857743, 118845589, 123963877, 167444410, 182393695],[3598799, 3598799, 3598799, 3598799, 3598799, 3352909, 3352909, 2912984, 3352909, 3352909, 3842540, 4151242, 3352909, 3352909, 3352909, 3352909, 4151242, 4151242, 4151242, 4151242, 5927059, 3300443, 3157164, 2280066, 2085766]⟩]
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg mn ≤ 111518942341547604 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 ![5000000000000,1490000000000,0,0] 111518942341547604 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_9_0_0 111518942341547604 ≤ 113865196872972969 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383097199018,7665587877,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1194533268226,93506842298,11486609494,0],
![0,0,0,556109499],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,222969058586,81538081533,1353810579],
![8995101789321,261684425042,0,0],
![41820983067241,0,0,123678279],
![0,799769760556,29197860253,0],
![18056788425802,0,25129873596,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322308546,119601982253,18403723040,479927699]
  | some i => match i.val with
    | 1 => ![440573087070,127914176041,17324639655,406453761]
    | 3 => ![415824867842,127914176041,17324639655,430989331]
    | 4 => ![415824867842,127914176041,17324639655,430989331]
    | 5 => ![1397963076839,104762705838,17294625238,503686727]
    | 7 => ![1405867706755,104762705838,17294625238,503686727]
    | 9 => ![1296191008063,104762705838,17600505131,521305084]
    | 10 => ![1529883406101,105190631269,17621665795,497091945]
    | 12 => ![1364900126875,105136267648,18721147287,494858834]
    | 13 => ![1822113312330,104762705838,17294625238,503686727]
    | 15 => ![1461523970553,104762705838,17294625238,503686727]
    | 16 => ![1565276584405,107060292723,19497006680,455336582]
    | 17 => ![1577940681700,104762705838,17294625238,503686727]
    | 18 => ![1729647588480,106890080404,22465599404,440074315]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 121449995, 91930650, 168321974, 168321974, 168321974, 168321974, 91930650, 91930650, 91930650, 91930650, 67388104, 133850054, 130061845, 166528777, 182896826],[5497168, 5497168, 5497168, 5497168, 5497168, 4544038, 4544038, 4076908, 4544038, 4544038, 3227536, 4324088, 2265455, 2265455, 2265455, 2265455, 4324088, 4324088, 4324088, 4324088, 5969679, 2908890, 2992063, 2295311, 2079690]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002778, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,104736788818,14136281002,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204920, 115173299, 115173299, 145130205, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 74947391, 133850054, 130061845, 167994968, 182896826],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 2661225, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5342394, 2908890, 2992063, 2270900, 2079690]⟩,
⟨49888,104736788818,12006434241,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 145515745, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75070465, 133850055, 130061845, 168018839, 182896826],[3498180, 3498180, 3498180, 3498180, 3498180, 3403244, 3403244, 3094429, 3403244, 3403244, 2652760, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5333882, 2908890, 2992063, 2270502, 2079690]⟩,
⟨53272,104736788818,15092427246,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 140166429, 104603362, 194261762, 194261762, 194261762, 194261762, 104603362, 104603362, 104603362, 104603362, 73362836, 133850055, 130422467, 167687629, 183236611],[3805125, 3805125, 3805125, 3805125, 3805125, 3460897, 3460897, 3098978, 3460897, 3460897, 2770209, 3770691, 1942450, 1942450, 1942450, 1942450, 3770691, 3770691, 3770691, 3770691, 5466571, 2908890, 2984145, 2276017, 2075587]⟩,
⟨58946,105164611572,17616391253,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 128397215, 118593941, 118593941, 151564432, 104583712, 196447783, 196447783, 196447783, 196447783, 104583712, 104583712, 104583712, 104583712, 77001350, 134214550, 130416025, 168393351, 183230542],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 3033058, 3307488, 3307488, 2544465, 3771374, 1916053, 1916053, 1916053, 1916053, 3771374, 3771374, 3771374, 3771374, 5200341, 2900887, 2984287, 2264267, 2075660]⟩,
⟨51784,105110260995,12433077372,0,0,0,0,[109165759, 109165759, 109165759, 109165759, 109165759, 118159382, 118159382, 131199494, 118159382, 118159382, 143517607, 108634561, 198906282, 198906282, 198906282, 198906282, 108634561, 108634561, 108634561, 108634561, 74432612, 134305708, 131744016, 167895122, 184089537],[3612087, 3612087, 3612087, 3612087, 3612087, 3319653, 3319653, 2967085, 3319653, 3319653, 2696631, 3630553, 1886364, 1886364, 1886364, 1886364, 3630553, 3630553, 3630553, 3630553, 5381428, 2898886, 2955130, 2272562, 2065287]⟩,
⟨46746,104736788818,9951238149,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 165817517, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 81551274, 133850054, 130061845, 169275849, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2307154, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 4896789, 2908890, 2992063, 2249573, 2079690]⟩,
⟨49416,104736788818,11833046761,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 148230307, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75937018, 133850055, 130061845, 168186914, 182896826],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 2599978, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5273951, 2908890, 2992063, 2267704, 2079690]⟩,
⟨48940,107033824414,11938762273,0,0,0,0,[125192038, 125192038, 125192038, 125192038, 125192038, 131704243, 131704243, 142279036, 131704243, 131704243, 153290682, 111424753, 209297847, 209297847, 209297847, 209297847, 111424753, 111424753, 111424753, 111424753, 77552410, 136522571, 132658725, 168500234, 184590358],[3122783, 3122783, 3122783, 3122783, 3122783, 2956003, 2956003, 2723825, 2956003, 2956003, 2515724, 3533556, 1785368, 1785368, 1785368, 1785368, 3533556, 3533556, 3533556, 3533556, 5162229, 2850213, 2935046, 2262487, 2059239]⟩,
⟨54848,104736788818,14682976947,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 153908354, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 77749586, 133850054, 130061845, 168538478, 182896826],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 2505439, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5148592, 2908890, 2992063, 2261850, 2079690]⟩,
⟨50132,106863652937,11530756317,0,0,0,0,[138338550, 138338550, 138338550, 138338550, 138338550, 130910346, 130910346, 158576363, 130910346, 130910346, 161307630, 122100584, 223562123, 223562123, 202924354, 202924354, 122100584, 122100584, 122100584, 122100584, 80111611, 136444928, 136158584, 168996613, 185001187],[2810341, 2810341, 2810341, 2810341, 2810341, 2973434, 2973434, 2427718, 2973434, 2973434, 2382243, 3209324, 1667924, 1667924, 1837843, 1837843, 3209324, 3209324, 3209324, 3209324, 4985232, 2851917, 2858204, 2254222, 2054278]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136475, 124136476, 147830282, 107395870, 201730079, 201730079, 201730079, 201730079, 107395870, 107395870, 107395870, 107395870, 75809321, 135163312, 131337935, 168162146, 184099186],[3373443, 3373443, 3373443, 3373443, 3373443, 3152332, 3152332, 2903322, 3152332, 3152332, 2606638, 3673614, 1852265, 1852265, 1852265, 1852265, 3673614, 3673614, 3673614, 3673614, 5282782, 2880056, 2964045, 2268116, 2065171]⟩]
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg mn ≤ 116241956054045957 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 ![5000000000000,1490000000000,0,0] 116241956054045957 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_0_0_0_0 116241956054045957 ≤ 118688642325329156 := by decide +kernel
end p_15_0_0_0_0_v

namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674927,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![849151879982,20712824318,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![23196710658,52238679622,8484244700,679182786],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,303868315247,77131738731,1543092367],
![7449438404693,1022098098090,0,0],
![43639684816976,0,0,0],
![0,0,61530986632,0],
![18009515347122,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![780293820860,91502460234,17047153474,563927517]
  | some i => match i.val with
    | 1 => ![440573279557,129010725570,17077168063,406961275]
    | 3 => ![440573279557,129010725570,17077168063,406961275]
    | 4 => ![440573279557,129010725570,17077168063,406961275]
    | 5 => ![757225653048,91550950122,17071518104,581807978]
    | 7 => ![954005936105,92555495458,18044167900,497000222]
    | 9 => ![778634149915,95397436858,17071401958,565113673]
    | 10 => ![828842886003,99724680427,18831327965,529230380]
    | 12 => ![700473684787,91455133597,17564124117,630895759]
    | 13 => ![1032976073190,91614276603,17047153474,524531468]
    | 15 => ![835421917229,91614276603,17047153474,524531724]
    | 16 => ![682104018702,92933571786,17047153474,649366558]
    | 17 => ![835421917229,94059666195,17071931530,524531724]
    | 18 => ![687473776095,92465521885,20041773182,643967189]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,128978990422,17071994814,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 121035499, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3239140, 2304300, 2085766]⟩,
⟨66736,128978990422,17071994814,135946601,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994463, 121035499, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3239140, 2304300, 2085766]⟩,
⟨66736,128978990422,17071994814,135946601,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 89218632, 89218632, 99064832, 89218632, 89218632, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 121035499, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 4461041, 4461041, 3999777, 4461041, 4461041, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3239140, 2304300, 2085766]⟩,
⟨53888,91528203163,17066398998,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 108586317, 108586317, 120569943, 108586317, 108586317, 79480085, 91816083, 110154346, 110154346, 110154346, 110154346, 91816083, 91816083, 91816083, 91816083, 64814475, 116878265, 121035499, 166854141, 182393695],[4246750, 4246750, 4246750, 4246750, 4246750, 3632230, 3632230, 3252172, 3632230, 3632230, 5028909, 4329874, 3577720, 3577720, 3577720, 3577720, 4329874, 4329874, 4329874, 4329874, 6212106, 3355516, 3239140, 2289894, 2085766]⟩,
⟨49888,92532507466,14650469069,0,0,0,0,[117750204, 117750204, 117750204, 117750204, 117750204, 121888086, 121888086, 131674720, 121888086, 121888086, 89077761, 95401603, 123456114, 123456114, 123456114, 123456114, 95401603, 95401603, 95401603, 95401603, 67878281, 118858866, 122210941, 167448393, 183501223],[3331107, 3331107, 3331107, 3331107, 3331107, 3215273, 3215273, 2956651, 3215273, 3215273, 4468155, 4154603, 3171378, 3171378, 3171378, 3171378, 4154603, 4154603, 4154603, 4154603, 5925195, 3300072, 3206235, 2280000, 2072391]⟩,
⟨53272,95373766963,17066273102,0,0,0,0,[96104538, 96104538, 96104538, 96104538, 96104538, 110033461, 110033461, 122176794, 110033461, 110033461, 80524248, 91816083, 111601490, 111601490, 111601490, 111601490, 91816083, 91816083, 91816083, 91816083, 65147796, 117093741, 121035499, 166918792, 182393695],[4124894, 4124894, 4124894, 4124894, 4124894, 3581922, 3581922, 3207191, 3581922, 3581922, 4957860, 4329874, 3527412, 3527412, 3527412, 3527412, 4329874, 4329874, 4329874, 4329874, 6177893, 3349484, 3239140, 2288818, 2085766]⟩,
⟨58946,99699972243,18825763174,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 113427425, 113427425, 125945317, 113427425, 113427425, 82973108, 98136689, 114995454, 114995454, 114995454, 114995454, 98136689, 98136689, 98136689, 98136689, 65929531, 117599094, 123107584, 167070416, 183288815],[3862973, 3862973, 3862973, 3862973, 3862973, 3463937, 3463937, 3101696, 3463937, 3463937, 4812242, 4039005, 3409427, 3409427, 3409427, 3409427, 4039005, 4039005, 4039005, 4039005, 6102046, 3335337, 3181134, 2286293, 2074956]⟩,
⟨51784,91432409628,15484897386,0,0,0,0,[86457401, 86457401, 86457401, 86457401, 86457401, 104750039, 104750039, 116310292, 104750039, 104750039, 76712081, 91922780, 106318068, 106318068, 106318068, 106318068, 91922780, 91922780, 91922780, 91922780, 63930862, 116307052, 121644987, 166682757, 182967969],[4605053, 4605053, 4605053, 4605053, 4605053, 3765592, 3765592, 3371416, 3765592, 3765592, 5220347, 4324486, 3711082, 3711082, 3711082, 3711082, 4324486, 4324486, 4324486, 4324486, 6302804, 3371506, 3222078, 2292748, 2078831]⟩,
⟨46746,91591514449,12785230971,0,0,0,0,[124398992, 124398992, 124398992, 124398992, 124398992, 111121767, 111121767, 124398992, 111121767, 111121767, 92929412, 91816083, 128794259, 128794259, 128794259, 128794259, 91816083, 91816083, 91816083, 91816083, 69107820, 119653703, 121035499, 167686873, 182393695],[3144983, 3144983, 3144983, 3144983, 3144983, 3544089, 3544089, 3144983, 3544089, 3544089, 4273653, 4329874, 3021943, 3021943, 3021943, 3021943, 4329874, 4329874, 4329874, 4329874, 5813614, 3277821, 3239140, 2276029, 2085766]⟩,
⟨49416,91591514449,14664527034,0,0,0,0,[103113721, 103113721, 103113721, 103113721, 103113721, 111121767, 111121767, 124398992, 111121767, 111121767, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 117665314, 121035499, 167090284, 182393695],[3828651, 3828651, 3828651, 3828651, 3828651, 3544089, 3544089, 3144983, 3544089, 3544089, 4793160, 4329874, 3395773, 3395773, 3395773, 3395773, 4329874, 4329874, 4329874, 4329874, 6092750, 3333484, 3239140, 2285962, 2085766]⟩,
⟨48940,91448941402,15180589636,0,0,0,0,[84190090, 84190090, 84190090, 84190090, 84190090, 103508307, 103508307, 114931521, 103508307, 103508307, 75816129, 91816082, 105076336, 105076336, 105076336, 105076336, 91816082, 91816082, 91816082, 91816082, 63644853, 116122161, 121035499, 166627283, 182393695],[4739875, 4739875, 4739875, 4739875, 4739875, 3811974, 3811974, 3411649, 3811974, 3811974, 5282311, 4329874, 3754249, 3754249, 3754249, 3754249, 4329874, 4329874, 4329874, 4329874, 6332160, 3376682, 3239140, 2293671, 2085766]⟩,
⟨54848,94036317288,17066809045,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 113872162, 113872162, 124398992, 113872162, 113872162, 83294000, 91816082, 115440190, 115440190, 115440190, 115440190, 91816082, 91816082, 91816082, 91816082, 66031967, 117665314, 121035499, 167090284, 182393695],[3828651, 3828651, 3828651, 3828651, 3828651, 3448476, 3448476, 3144983, 3448476, 3448476, 4793160, 4329874, 3395773, 3395773, 3395773, 3395773, 4329874, 4329874, 4329874, 4329874, 6092750, 3333484, 3239140, 2285962, 2085766]⟩,
⟨50132,91417742471,14899639295,0,0,0,0,[84852869, 84852869, 84852869, 84852869, 84852869, 103871289, 103871289, 115334562, 103871289, 103871289, 76078033, 91816082, 105439318, 105439318, 105439318, 105439318, 91816083, 91816083, 91816083, 91816083, 63728459, 116176208, 124566397, 166643499, 182935477],[4700464, 4700464, 4700464, 4700464, 4700464, 3796633, 3796633, 3398730, 3796633, 3796633, 5264198, 4329874, 3741630, 3741630, 3741630, 3741630, 4329874, 4329874, 4329874, 4329874, 6323579, 3375169, 3140297, 2293401, 2079223]⟩,
⟨45067,91479724909,14340948170,0,0,0,0,[96309389, 96309389, 96309389, 96309389, 96309389, 106644891, 106644891, 122301365, 106644891, 106644891, 80605197, 91816083, 111713680, 111713680, 111713680, 111713680, 91816083, 91816083, 91816083, 91816083, 65173637, 117110446, 121035499, 166923804, 182393695],[4116236, 4116236, 4116236, 4116236, 4116236, 3699721, 3699721, 3203703, 3699721, 3699721, 4953046, 4329874, 3523512, 3523512, 3523512, 3523512, 4329874, 4329874, 4329874, 4329874, 6175241, 3349016, 3239140, 2288734, 2085766]⟩]
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg mn ≤ 103935996068045327 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 ![5000000000000,1490000000000,0,0] 103935996068045327 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_11_0_0 103935996068045327 ≤ 106282250599470692 := by decide +kernel
end p_15_11_11_0_0_v

namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,16949745568,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![698783207512,14754579827,10536921100,608875669],
![0,60668846928,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2219713069153,498254472040,76652338300,437882831],
![8391580899205,0,0,1150165430],
![42590964193411,0,0,0],
![0,804304072908,35011068014,0],
![18056788425802,0,25704106164,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033714979471,95426662925,16742616536,547561871]
  | some i => match i.val with
    | 1 => ![440573356396,130360133085,16772630953,407624245]
    | 3 => ![440573356396,130360133085,16772630953,407624245]
    | 4 => ![440573356396,130360133085,16772630953,407624245]
    | 5 => ![1118849939779,95426662925,16742616536,517953681]
    | 7 => ![1207492329188,95881174490,18014095135,490348955]
    | 9 => ![1135346313979,96547842900,16828881516,512638923]
    | 10 => ![1173270722273,99833871941,18807162939,499933071]
    | 12 => ![1045321007408,95426662925,19760027026,543525534]
    | 13 => ![1378218891111,95426662925,16742616536,514374348]
    | 15 => ![1108946552116,95426662925,16742616536,521397333]
    | 16 => ![1184688741800,95426662925,16742616536,514374348]
    | 17 => ![1198202874073,95426662925,16767394420,514374348]
    | 18 => ![1186850566352,96670337212,21410863484,496129890]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 93510666, 85616474, 129599840, 129599840, 129599840, 129599840, 85616474, 85616474, 85616474, 85616474, 64411046, 126100166, 122531294, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 4244300, 4655057, 3002207, 3002207, 3002207, 3002207, 4655057, 4655057, 4655057, 4655057, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 115182346, 98102844, 159635411, 159635411, 159635411, 159635411, 98102844, 98102844, 98102844, 98102844, 71329163, 126100166, 122531294, 167795870, 182896826],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3207195, 3499663, 3499663, 3402991, 4040436, 2410085, 2410085, 2410085, 2410085, 4040436, 4040436, 4040436, 4040436, 5628431, 3097361, 3197267, 2274215, 2079690]⟩,
⟨49888,95857388526,13930139779,0,0,0,0,[116077121, 116077121, 116077121, 116077121, 116077121, 118391711, 118391711, 131457463, 118391711, 118391711, 119505754, 102676494, 165627380, 165627380, 165627380, 165627380, 102676494, 102676494, 102676494, 102676494, 72709298, 127643218, 124030674, 168063559, 184228944],[3377943, 3377943, 3377943, 3377943, 3377943, 3313149, 3313149, 2961421, 3313149, 3313149, 3281963, 3847130, 2310320, 2310320, 2310320, 2310320, 3847130, 3847130, 3847130, 3847130, 5518586, 3054165, 3155294, 2269758, 2063604]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 115986943, 98325873, 160750531, 160750531, 160750531, 160750531, 98325873, 98325873, 98325873, 98325873, 71586010, 126175411, 122604409, 167845687, 182965717],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3194526, 3460897, 3460897, 3380467, 4031009, 2391518, 2391518, 2391518, 2391518, 4031009, 4031009, 4031009, 4031009, 5607989, 3095255, 3195220, 2273385, 2078858]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 117836642, 105431741, 163314096, 163314096, 163314096, 163314096, 105431741, 105431741, 105431741, 105431741, 72176477, 128572780, 124933927, 167960214, 184143410],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3019295, 3377906, 3377906, 3328688, 3741894, 2348835, 2348835, 2348835, 2348835, 3741894, 3741894, 3741894, 3741894, 5560993, 3028143, 3130008, 2271478, 2064637]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 111596082, 98102844, 154665077, 154665077, 154665077, 154665077, 98102844, 98102844, 98102844, 98102844, 70184342, 126100166, 126089062, 167573821, 183823613],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 3527600, 4040436, 2492840, 2492840, 2492840, 2492840, 4040436, 4040436, 4040436, 4040436, 5719547, 3097361, 3097672, 2277912, 2068498]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095931, 122176627, 113095931, 113095931, 127832692, 98102844, 177167986, 177167986, 177167986, 177167986, 98102844, 98102844, 98102844, 98102844, 75367455, 126100166, 122531294, 168579132, 182896826],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 3048861, 4040436, 2148870, 2148870, 2148870, 2148870, 4040436, 4040436, 4040436, 4040436, 5313342, 3097361, 3197267, 2261173, 2079690]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 114699324, 98102845, 158965974, 158965974, 158965974, 158965974, 98102845, 98102845, 98102845, 98102845, 71174971, 126100166, 122531294, 167765963, 182896826],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3207195, 3522934, 3522934, 3419721, 4040436, 2421231, 2421231, 2421231, 2421231, 4040436, 4040436, 4040436, 4040436, 5640703, 3097361, 3197267, 2274713, 2079690]⟩,
⟨48940,95402986018,14358104794,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095931, 113095931, 122176627, 113095931, 113095931, 118393546, 98102844, 164085930, 164085930, 164085930, 164085930, 98102844, 98102844, 98102844, 98102844, 72354255, 126100166, 122531294, 167994695, 182896826],[3448030, 3448030, 3448030, 3448030, 3448030, 3475461, 3475461, 3207195, 3475461, 3475461, 3313098, 4040436, 2335984, 2335984, 2335984, 2335984, 4040436, 4040436, 4040436, 4040436, 5546844, 3097361, 3197267, 2270904, 2079690]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 119052676, 98102844, 164999442, 164999442, 164999442, 164999442, 98102844, 98102844, 98102844, 98102844, 72564664, 126100166, 122531294, 168035506, 182896826],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 3294646, 4040436, 2320775, 2320775, 2320775, 2320775, 4040436, 4040436, 4040436, 4040436, 5530098, 3097361, 3197267, 2270225, 2079690]⟩,
⟨50132,96646361894,13759233424,0,0,0,0,[114092813, 114092813, 114092813, 114092813, 114092813, 116996390, 116996390, 129908154, 116996390, 116996390, 118498983, 108495272, 164232059, 164232059, 164232059, 164232059, 108495272, 108495272, 108495272, 108495272, 72387912, 129836286, 128035336, 168001223, 184177352],[3440806, 3440806, 3440806, 3440806, 3440806, 3352209, 3352209, 2995438, 3352209, 3352209, 3310146, 3635395, 2333551, 2333551, 2333551, 2333551, 3635395, 3635395, 3635395, 3635395, 5544165, 2997015, 3043189, 2270795, 2064227]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 111030027, 98102844, 153880560, 153880560, 153880560, 153880560, 98102845, 98102845, 98102845, 98102845, 70003644, 126100166, 122531294, 167538773, 182896826],[3986804, 3986804, 3986804, 3986804, 3986804, 3699721, 3699721, 3312518, 3699721, 3699721, 3547278, 4040436, 2505902, 2505902, 2505902, 2505902, 4040436, 4040436, 4040436, 4040436, 5733929, 3097361, 3197267, 2278495, 2079690]⟩]
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg mn ≤ 109090652446474721 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 ![5000000000000,1490000000000,0,0] 109090652446474721 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_1_0_0 109090652446474721 ≤ 111436906977900086 := by decide +kernel
end p_15_11_1_0_0_v

namespace p_15_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663777897562,15839028993,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![4762488545,29681546170,8788781811,689339872],
![0,22334012195,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,520556820863,0,1526906427],
![7449438404693,0,77710074627,0],
![767297011868,668555780,0,0],
![42872387805110,572835137051,35318100296,0],
![18009515347122,231905899645,25634550440,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985531239,101883223943,17314011999,537138548]
  | some i => match i.val with
    | 1 => ![440573279555,130360133085,16772630953,407624245]
    | 3 => ![440573279555,130360133085,16772630953,407624245]
    | 4 => ![440573279555,130360133085,16772630953,407624245]
    | 5 => ![1072010609770,96537379499,16742616362,524878901]
    | 7 => ![1122861135751,97289598883,17878564952,511144127]
    | 9 => ![1015510271502,96547842900,16828881516,556328495]
    | 10 => ![1173270831175,96717473856,19496848773,499440518]
    | 12 => ![951842901223,96933644936,17543694202,595373685]
    | 13 => ![1378218905788,96537379499,16742616362,514374902]
    | 15 => ![1108946566793,96537379499,16742616362,514374982]
    | 16 => ![1184688756476,96537379499,16742616362,514374902]
    | 17 => ![1198202888750,96537379499,16742616362,514374902]
    | 18 => ![1177979560999,97755705743,18943095994,498347632]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353501, 113994462, 121717335, 165988896, 182393695],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3220053, 2304300, 2085766]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 121717335, 165988896, 182393695],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3220053, 2304300, 2085766]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841801, 90464731, 90464731, 100448451, 90464731, 90464731, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 121717335, 165988896, 182393695],[6209301, 6209301, 6209301, 6209301, 6209302, 4398115, 4398115, 3941299, 4398115, 4398115, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3220053, 2304300, 2085766]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095931, 122176627, 113095932, 113095932, 84892811, 91816083, 117656041, 117656041, 117656041, 117656041, 91816083, 91816083, 91816083, 91816083, 66542346, 117995249, 121717335, 167189277, 182393695],[3831211, 3831211, 3831211, 3831211, 3831211, 3475461, 3475461, 3207195, 3475461, 3475461, 4698089, 4329874, 3333743, 3333743, 3333743, 3333743, 4329874, 4329874, 4329874, 4329874, 6046432, 3324248, 3220053, 2284314, 2085766]⟩,
⟨49888,97265474978,13625080471,0,0,0,0,[107941456, 107941456, 107941456, 107941456, 107941456, 120771452, 120771452, 130468430, 120771452, 120771452, 87372969, 95902331, 121093382, 121093382, 121093382, 121093382, 95902331, 95902331, 95902331, 95902331, 67334071, 118507061, 123056930, 167342839, 183514286],[3654648, 3654648, 3654648, 3654648, 3654648, 3246531, 3246531, 2983136, 3246531, 3246531, 4554244, 4133440, 3237519, 3237519, 3237519, 3237519, 4133440, 4133440, 4133440, 4133440, 5974583, 3309920, 3182552, 2281757, 2072234]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 82137095, 91892181, 113836793, 113836793, 113836793, 113836793, 91892181, 91892181, 91892181, 91892181, 65662655, 117426572, 121790450, 167018653, 182462586],[4060769, 4060769, 4060769, 4060769, 4060769, 3460897, 3460897, 3194526, 3460897, 3460897, 4861954, 4326031, 3449706, 3449706, 3449706, 3449706, 4326031, 4326031, 4326031, 4326031, 6126265, 3340167, 3218006, 2287155, 2084934]⟩,
⟨58946,96693487228,19491124296,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116198145, 116198145, 137883425, 116198145, 116198145, 89831621, 93125876, 124500917, 124500917, 124500917, 124500917, 93125876, 93125876, 93125876, 93125876, 68118931, 119014435, 124933082, 167495070, 183640280],[3486187, 3486187, 3486187, 3486187, 3486187, 3374555, 3374555, 2820334, 3374555, 3374555, 4430086, 4263731, 3142130, 3142130, 3142130, 3142130, 4263731, 4263731, 4263731, 4263731, 5903356, 3295717, 3130032, 2279223, 2070712]⟩,
⟨51784,96909606440,14262818099,0,0,0,0,[91501327, 91501327, 91501327, 91501327, 91501327, 109211118, 109211118, 121263696, 109211118, 109211118, 79031797, 94698049, 109533048, 109533048, 109533048, 109533048, 94698049, 94698049, 94698049, 94698049, 64671370, 116785755, 122662130, 166826385, 183086843],[4345769, 4345769, 4345769, 4345769, 4345769, 3610510, 3610510, 3232752, 3610510, 3610510, 5059913, 4184339, 3599319, 3599319, 3599319, 3599319, 4184339, 4184339, 4184339, 4184339, 6226795, 3358106, 3193604, 2290356, 2077395]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 99827671, 91816083, 138354808, 138354808, 138354808, 138354808, 91816083, 91816083, 91816083, 91816083, 71309909, 121077246, 121717335, 168113988, 182393695],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 3967536, 4329874, 2809984, 2809984, 2809984, 2809984, 4329874, 4329874, 4329874, 4329874, 5629963, 3237971, 3220053, 2268918, 2085766]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095932, 113095932, 122176627, 113095932, 113095932, 86694304, 91816083, 120152795, 120152795, 120152795, 120152795, 91816083, 91816083, 91816083, 91816083, 67117425, 118367010, 121717335, 167300819, 182393695],[3701148, 3701148, 3701148, 3701148, 3701148, 3475461, 3475461, 3207195, 3475461, 3475461, 4590966, 4329874, 3263850, 3263850, 3263850, 3263850, 4329874, 4329874, 4329874, 4329874, 5994243, 3313841, 3220053, 2282457, 2085766]⟩,
⟨48940,96513436084,14127118947,0,0,0,0,[113885002, 113885002, 113885002, 113885002, 113885002, 113095932, 113095932, 122176627, 113095932, 113095932, 90388526, 91816083, 125272752, 125272752, 125272752, 125272752, 91816083, 91816083, 91816083, 91816083, 68296709, 119129359, 121717335, 167529551, 182393695],[3448030, 3448030, 3448030, 3448030, 3448030, 3475461, 3475461, 3207195, 3475461, 3475461, 4401963, 4329874, 3120523, 3120523, 3120523, 3120523, 4329874, 4329874, 4329874, 4329874, 5887223, 3292500, 3220053, 2278649, 2085766]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095931, 91047655, 91816082, 126186263, 126186263, 126186263, 126186263, 91816082, 91816083, 91816083, 91816083, 68507118, 119265379, 121717335, 167570362, 182393695],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 4368678, 4329874, 3094951, 3094951, 3094951, 3094951, 4329874, 4329874, 4329874, 4329874, 5868128, 3288692, 3220053, 2277969, 2085766]⟩,
⟨50132,97731469999,13522562220,0,0,0,0,[113240040, 113240040, 113240040, 113240040, 113240040, 124497299, 124497299, 138236865, 124497299, 124497299, 90061294, 97667300, 124819229, 124819229, 124819229, 124819229, 97667300, 97667300, 97667300, 97667300, 68192248, 119061831, 124311972, 167509290, 183652049],[3470451, 3470451, 3470451, 3470451, 3470451, 3142231, 3142231, 2812574, 3142231, 3142231, 4418488, 4058844, 3133219, 3133219, 3133219, 3133219, 4058844, 4058844, 4058844, 4058844, 5896702, 3294390, 3147419, 2278986, 2070570]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 83818578, 93784950, 116167222, 116167222, 116167222, 116167222, 93784950, 93784950, 93784950, 93784950, 66199425, 117773567, 122362789, 167122764, 183001856],[3920697, 3920697, 3920697, 3920697, 3920697, 3384433, 3384433, 3095354, 3384433, 3384433, 4761967, 4230449, 3375421, 3375421, 3375421, 3375421, 4230449, 4230449, 4230449, 4230449, 6077553, 3330453, 3201984, 2285422, 2078422]⟩]
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg mn ≤ 107166474419914525 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 ![5000000000000,1490000000000,0,0] 107166474419914525 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_8_0_0 107166474419914525 ≤ 109541329960356360 := by decide +kernel
end p_15_11_8_0_0_v

namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136670244650,0,0,0],
![0,0,0,0],
![77678993246,22926359887,0,146720664],
![0,0,0,0],
![0,0,0,0],
![570499373469,37493131292,0,0],
![0,13597450895,4044411962,720247610],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2620792060182,520127187169,0,1318095178],
![7449438404693,0,81005452839,0],
![43639684816976,806501011824,0,0],
![0,0,61530986632,0],
![18009515347122,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761345027861,90380119697,17613272103,611265256]
  | some i => match i.val with
    | 1 => ![440573279556,126502247276,17643286692,406961275]
    | 3 => ![440573279556,126502247276,17643286692,406961275]
    | 4 => ![440573279556,126502247276,17643286692,406961275]
    | 5 => ![757225653048,90251204677,17613272103,616873730]
    | 7 => ![940919967146,93928175505,18353155132,541035976]
    | 9 => ![729822207500,92712029040,17637520587,634883287]
    | 10 => ![828842886003,96845061257,19468612578,566138700]
    | 12 => ![688069164834,89758480415,19317390021,668235838]
    | 13 => ![1038884263335,91518490465,17613272103,561743169]
    | 15 => ![840644648704,91518490465,17613272103,561743169]
    | 16 => ![664563892942,90639178087,17613272103,688778341]
    | 17 => ![835421917229,91518490465,17638050159,561743425]
    | 18 => ![681729187187,89713239130,20043393708,673300133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 61237961, 74161393, 134194540, 134194540, 134194540, 134194540, 74161393, 74161393, 74161393, 74161393, 60353501, 113994462, 121035499, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3239140, 2304300, 2085766]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353500, 113994462, 121035499, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3239140, 2304300, 2085766]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 61237961, 74161392, 134194540, 134194540, 134194540, 134194540, 74161392, 74161392, 74161392, 74161392, 60353501, 113994462, 121035499, 165988896, 182393695],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 6585798, 5403014, 2901326, 2901326, 2901326, 2901326, 5403014, 5403014, 5403014, 5403014, 6687748, 3444225, 3239140, 2304300, 2085766]⟩,
⟨53888,90228769582,17354658001,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 95083650, 95083650, 72923522, 103842346, 103842346, 75212401, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64814475, 116878265, 121035499, 166854141, 182393695],[4246750, 4246750, 4246750, 4246750, 4246750, 4168042, 4168042, 5501536, 3797856, 3797856, 5324066, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6212106, 3355516, 3239140, 2289894, 2085766]⟩,
⟨49888,93904858148,14353151850,0,0,0,0,[116135011, 116135011, 116135011, 116135011, 116135011, 115173299, 115173299, 86711066, 123475667, 123475667, 84171816, 80546012, 151295887, 151295887, 151295887, 151295887, 80546012, 80546012, 80546012, 80546012, 67674533, 118727153, 121907792, 167408875, 183215590],[3376322, 3376322, 3376322, 3376322, 3376322, 3403244, 3403244, 4589969, 3170830, 3170830, 4740962, 4956566, 2548937, 2548937, 2548937, 2548937, 4956566, 4956566, 4956566, 4956566, 5943685, 3303759, 3214721, 2280658, 2075841]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 73875837, 77885203, 146297880, 146297880, 146297880, 146297880, 77885203, 77885203, 77885203, 77885203, 64387811, 116602448, 121035499, 166771386, 182393695],[4417552, 4417552, 4417552, 4417552, 4417552, 4289728, 4289728, 5665238, 3921645, 3921645, 5425742, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6255901, 3363237, 3239140, 2291272, 2085766]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 78705424, 84461740, 158651106, 158651106, 158651106, 158651106, 84461740, 84461740, 84461740, 84461740, 65929531, 117599094, 123191486, 167070416, 183288815],[3862973, 3862973, 3862973, 3862973, 3862973, 3825239, 3825239, 5110601, 3531051, 3531051, 5082485, 4723722, 2426473, 2426473, 2426473, 2426473, 4723722, 4723722, 4723722, 4723722, 6102046, 3335337, 3178786, 2286293, 2074956]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 71839393, 84014733, 157426114, 157426114, 157426114, 157426114, 84014733, 84014733, 84014733, 84014733, 63737730, 116182202, 123044944, 166645297, 182936965],[4696094, 4696094, 4696094, 4696094, 4696094, 4515081, 4515081, 5938394, 4110257, 4110257, 5587822, 4750303, 2446869, 2446869, 2446869, 2446869, 4750303, 4750303, 4750303, 4750303, 6322627, 3375001, 3182888, 2293371, 2079205]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 88949885, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 69199807, 119713168, 121035499, 167704715, 182393695],[3037838, 3037838, 3037838, 3037838, 3037838, 3795518, 3795518, 4216358, 3296755, 3296755, 4474612, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 5805266, 3276157, 3239140, 2275732, 2085766]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 79281038, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66113280, 117717879, 121035499, 167106056, 182393695],[3801407, 3801407, 3801407, 3801407, 3801407, 3795518, 3795518, 5049338, 3487201, 3487201, 5042675, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6085370, 3332012, 3239140, 2285700, 2085766]⟩,
⟨48940,90616649900,15353715437,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 70692960, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 63371761, 115945621, 121035499, 166574314, 182393695],[4868609, 4868609, 4868609, 4868609, 4868609, 4653882, 4653882, 6098500, 4222689, 4222689, 5679066, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6360192, 3381624, 3239140, 2294553, 2085766]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 79026316, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 66031967, 117665314, 121035499, 167090284, 182393695],[3828651, 3828651, 3828651, 3828651, 3828651, 3795518, 3795518, 5076448, 3506606, 3506606, 5060292, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6092750, 3333484, 3239140, 2285962, 2085766]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 71530171, 86625631, 156748496, 156748496, 156748496, 156748496, 86625631, 86625631, 86625631, 86625631, 63639019, 116118390, 123900875, 166626151, 182921119],[4742625, 4742625, 4742625, 4742625, 4742625, 4549300, 4549300, 5981579, 4138896, 4138896, 5612433, 4595049, 2458152, 2458152, 2458152, 2458152, 4595049, 4595049, 4595049, 4595049, 6332759, 3376788, 3158927, 2293690, 2079397]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 75413317, 77885202, 146297880, 146297880, 146297880, 146297880, 77885202, 77885202, 77885202, 77885202, 64878612, 116919726, 121035499, 166866581, 182393695],[4221074, 4221074, 4221074, 4221074, 4221074, 4130147, 4130147, 5476928, 3781841, 3781841, 5310170, 5139213, 2635588, 2635588, 2635588, 2635588, 5139213, 5139213, 5139213, 5139213, 6205523, 3354355, 3239140, 2289687, 2085766]⟩]
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg mn ≤ 100917504674553824 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 ![5000000000000,1490000000000,0,0] 100917504674553824 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_15_0_0 100917504674553824 ≤ 103263759205979189 := by decide +kernel
end p_15_15_15_0_0_v

namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![145769453545,0,0,0],
![0,0,0,0],
![68579784350,21606302247,0,155211841],
![0,0,0,0],
![0,0,0,601285261],
![1116447920441,17919712540,0,0],
![0,58610200025,5793807992,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2335449187317,496393960797,80526052408,277598919],
![8391580899205,0,0,1115704544],
![42590964193411,0,0,0],
![0,572198152075,34657644004,0],
![18056788425802,232105920833,26057530174,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749612411175,100185315199,17635934469,613025694]
  | some i => match i.val with
    | 1 => ![440573356396,126507815904,17642029953,406961275]
    | 3 => ![440573356396,126507815904,17642029953,406961275]
    | 4 => ![440573356396,126507815904,17642029953,406961275]
    | 5 => ![757225638371,91524131681,17612015535,607935789]
    | 7 => ![932614312673,93951694072,18389388060,539741291]
    | 9 => ![720723142894,92717990438,17636263847,634883287]
    | 10 => ![828842962844,98646756915,19069881755,560311460]
    | 12 => ![678970202012,91524131681,19120774772,668235838]
    | 13 => ![1032414777137,91524131681,17612015535,561497712]
    | 15 => ![835512634762,91524131681,17612015535,561497712]
    | 16 => ![655464828337,92492783774,17612015535,689225544]
    | 17 => ![835422233691,91524131681,17636793419,561497712]
    | 18 => ![672630280796,91524131681,20580650931,673300133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126476681310,17636721169,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 65889449, 65889449, 51418412, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 6105683, 6105683, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,126476681310,17636721169,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098201, 65889449, 65889449, 51418412, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 6105683, 6105683, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨66736,126476681310,17636721169,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 65889449, 65889449, 51418411, 73219290, 73219290, 87865806, 80448154, 158106798, 158106798, 158106798, 158106798, 80448154, 80448154, 80448154, 80448154, 64411046, 126100166, 122531294, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 6105683, 6105683, 7883552, 5477996, 5477996, 4529357, 4962385, 2435536, 2435536, 2435536, 2435536, 4962385, 4962385, 4962385, 4962385, 6253516, 3097361, 3197267, 2296556, 2079690]⟩,
⟨53888,91501391156,17072346823,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 96512506, 96512506, 72923522, 103842346, 103842346, 101840245, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68872021, 126100166, 122531294, 167319285, 182896826],[4246750, 4246750, 4246750, 4246750, 4246750, 4107651, 4107651, 5501536, 3797856, 3797856, 3882475, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5835013, 3097361, 3197267, 2282150, 2079690]⟩,
⟨49888,93928371072,14348057819,0,0,0,0,[115109873, 115109873, 115109873, 115109873, 115109873, 115258119, 115258119, 86087671, 122587960, 122587960, 110394566, 86967597, 163358054, 163358054, 163358054, 163358054, 86967597, 86967597, 86967597, 86967597, 71602764, 127043353, 123447787, 167848937, 183760366],[3405449, 3405449, 3405449, 3405449, 3405449, 3400870, 3400870, 4627038, 3195681, 3195681, 3569369, 4574715, 2348104, 2348104, 2348104, 2348104, 4574715, 4574715, 4574715, 4574715, 5606655, 3070958, 3171611, 2273331, 2069262]⟩,
⟨53272,92694963456,17630999457,0,0,0,0,[88956738, 88956738, 88956738, 88956738, 88956738, 92611081, 92611081, 70183738, 99940922, 99940922, 100059880, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 68303686, 126100166, 122531294, 167209052, 182896826],[4474266, 4474266, 4474266, 4474266, 4474266, 4289728, 4289728, 5719595, 3962749, 3962749, 3957722, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5886589, 3097361, 3197267, 2283985, 2079690]⟩,
⟨58946,98622307371,19064259725,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 104166983, 104166983, 78298896, 111496824, 111496824, 105333268, 89319082, 167775032, 167775032, 167775032, 167775032, 89319082, 89319082, 89319082, 89319082, 69987077, 127836694, 124218674, 167535560, 183791946],[3862973, 3862973, 3862973, 3862973, 3862973, 3785861, 3785861, 5110601, 3531051, 3531051, 3745317, 4455968, 2274562, 2274562, 2274562, 2274562, 4455968, 4455968, 4455968, 4455968, 5735247, 3048749, 3150031, 2278549, 2068881]⟩,
⟨51784,91501391156,15469506137,0,0,0,0,[83803278, 83803278, 83803278, 83803278, 83803278, 88148495, 88148496, 67049877, 95478336, 95478336, 98023436, 89598937, 168300706, 168300706, 168300706, 168300706, 89598937, 89598937, 89598937, 89598937, 67653604, 126100166, 124310419, 167082963, 183417354],[4762877, 4762877, 4762877, 4762877, 4762877, 4515081, 4515081, 6000373, 4151360, 4151360, 4043792, 4441836, 2265809, 2265809, 2265809, 2265809, 4441836, 4441836, 4441836, 4441836, 5945585, 3097361, 3147463, 2286084, 2073404]⟩,
⟨46746,91501391156,12804660674,0,0,0,0,[127427973, 127427973, 127427973, 127427973, 127427973, 103936882, 103936882, 93578407, 118968840, 118968840, 115262193, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 73156626, 126100166, 122531294, 168150322, 182896826],[3060191, 3060191, 3060191, 3060191, 3060191, 3793860, 3793860, 4240879, 3296993, 3296993, 3400756, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5482983, 3097361, 3197267, 2268313, 2079690]⟩,
⟨49416,91501391156,14683939510,0,0,0,0,[103124881, 103124881, 103124881, 103124881, 103124881, 103936882, 103936882, 78799500, 112209679, 112209679, 105658571, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 70090921, 126100166, 122531294, 167555702, 182896826],[3828179, 3828179, 3828179, 3828179, 3828179, 3793860, 3793860, 5075979, 3506270, 3506270, 3734008, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5726982, 3097361, 3197267, 2278213, 2079690]⟩,
⟨48940,92427107941,14977120219,0,0,0,0,[80902094, 80902094, 80902094, 80902094, 80902094, 85636245, 85636245, 65285644, 92966086, 92966086, 96877003, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 67287635, 126100166, 122531294, 167011980, 182896826],[4935392, 4935392, 4935392, 4935392, 4935392, 4653882, 4653882, 6163744, 4271801, 4271801, 4092246, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5978797, 3097361, 3197267, 2287266, 2079690]⟩,
⟨54848,91501391156,17631535400,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103936882, 103936882, 78792714, 112200015, 112200015, 105654161, 84171964, 158106798, 158106798, 158106798, 158106798, 84171964, 84171964, 84171964, 84171964, 70089513, 126100166, 122531294, 167555429, 182896826],[3828651, 3828651, 3828651, 3828651, 3828651, 3793860, 3793860, 5076448, 3506606, 3506606, 3734162, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5727095, 3097361, 3197267, 2278218, 2079690]⟩,
⟨50132,91501391156,14881394813,0,0,0,0,[83020754, 83020754, 83020754, 83020754, 83020754, 87470877, 87470877, 66574018, 94800718, 94800718, 97714214, 89465158, 178162366, 178162366, 178162366, 178162366, 89465158, 89465158, 89465158, 89465158, 67554893, 126100166, 126031558, 167063817, 183401508],[4809408, 4809408, 4809408, 4809408, 4809408, 4549300, 4549300, 6043558, 4180000, 4180000, 4056861, 4448592, 2136862, 2136862, 2136862, 2136862, 4448592, 4448592, 4448592, 4448592, 5954543, 3097361, 3099282, 2286403, 2073596]⟩,
⟨51867,100160496489,17630649295,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 95698805, 95698805, 72352099, 103028646, 103028646, 101468924, 84171965, 158106798, 158106798, 158106798, 158106798, 84171965, 84171965, 84171965, 84171965, 68753486, 126100166, 122531294, 167296294, 182896826],[4294202, 4294202, 4294202, 4294202, 4294202, 4142042, 4142042, 5547016, 3832247, 3832247, 3898168, 4740953, 2435536, 2435536, 2435536, 2435536, 4740953, 4740953, 4740953, 4740953, 5845770, 3097361, 3197267, 2282532, 2079690]⟩]
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg mn ≤ 104718681318884117 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 ![5000000000000,1490000000000,0,0] 104718681318884117 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_6_0_0 104718681318884117 ≤ 107093536859325952 := by decide +kernel
end p_15_15_6_0_0_v

namespace p_15_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![663777897562,15839028993,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1127036503650,14512008518,4438265192,545421431],
![0,79046719002,7600353006,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,484653483626,81538081533,467292809],
![8995101789320,0,0,889719834],
![0,0,0,120476216],
![41820983067241,799769760556,28623627684,0],
![18056788425802,0,25704106164,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985516564,101883223943,17314011999,537138548]
  | some i => match i.val with
    | 1 => ![440573356397,130360133085,16772630953,407624245]
    | 3 => ![440573356397,130360133085,16772630953,407624245]
    | 4 => ![440573356397,130360133085,16772630953,407624245]
    | 5 => ![1072010595094,96537379499,16742616536,524878901]
    | 7 => ![1123017660953,97663597128,17874523014,500618052]
    | 9 => ![1015510256827,96547842900,16828881516,556328495]
    | 10 => ![1173270722274,99508350487,18879203650,477610506]
    | 12 => ![1012729187249,96537379499,17503593427,557876693]
    | 13 => ![1378218891112,96537379499,16742616536,514374795]
    | 15 => ![1108946552117,96537379499,16742616536,514374795]
    | 16 => ![1153633490349,96843276779,17050140224,507623943]
    | 17 => ![1198202874074,96537379499,16742616536,514374795]
    | 18 => ![1183913875478,97523664828,19004132183,472741209]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 133850054, 130061845, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002779, 133850054, 130061845, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 90464731, 90464731, 100448451, 90464731, 90464731, 120242924, 91016967, 166649050, 166649050, 166649050, 166649050, 91016967, 91016967, 91016967, 91016967, 67002778, 133850054, 130061845, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4398115, 4398115, 3941299, 4398115, 4398115, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,96513436084,15960503100,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 113095932, 113095932, 122176627, 113095932, 113095932, 139630090, 103503336, 193518430, 193518430, 193518430, 193518430, 103503337, 103503337, 103503337, 103503337, 73191624, 133850054, 130061845, 167654421, 182896826],[3831211, 3831211, 3831211, 3831211, 3831211, 3475461, 3475461, 3207195, 3475461, 3475461, 2781984, 3812184, 1951427, 1951427, 1951427, 1951427, 3812184, 3812184, 3812184, 3812184, 5480198, 2908890, 2992063, 2276570, 2079690]⟩,
⟨49888,97639383485,13544073890,0,0,0,0,[107956497, 107956497, 107956497, 107956497, 107956497, 120744146, 120744146, 130438931, 120744146, 120744146, 142117879, 107575048, 196966348, 196966348, 196966348, 196966348, 107575048, 107575048, 107575048, 107575048, 73985785, 135223763, 131396675, 167808456, 184017808],[3654125, 3654125, 3654125, 3654125, 3654125, 3247296, 3247296, 2983784, 3247296, 3247296, 2727363, 3667385, 1909791, 1909791, 1909791, 1909791, 3667385, 3667385, 3667385, 3667385, 5416991, 2878729, 2962756, 2274005, 2066153]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[97621749, 97621749, 97621749, 97621749, 97621749, 113514862, 113514862, 122629194, 113514862, 113514862, 136874373, 103606016, 189699182, 189699182, 189699182, 189699182, 103606016, 103606016, 103606016, 103606016, 72311933, 133862817, 130134961, 167483797, 182965717],[4060769, 4060769, 4060769, 4060769, 4060769, 3460897, 3460897, 3194526, 3460897, 3460897, 2842488, 3807844, 1997547, 1997547, 1997547, 1997547, 3807844, 3807844, 3807844, 3807844, 5550212, 2908610, 2990458, 2279411, 2078858]⟩,
⟨58946,99483694210,18873627372,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 124178987, 124178987, 137574121, 124178987, 124178987, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 136410075, 132549412, 167960214, 184143410],[3486187, 3486187, 3486187, 3486187, 3486187, 3151142, 3151142, 2827125, 3151142, 3151142, 2673549, 3602889, 1868770, 1868770, 1868770, 1868770, 3602889, 3602889, 3602889, 3602889, 5354786, 2852682, 2937447, 2271478, 2064637]⟩,
⟨51784,96513436084,14351212144,0,0,0,0,[97354388, 97354388, 97354388, 97354388, 97354388, 113095931, 113095931, 125833654, 113095931, 113095931, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 72268631, 133850054, 130959009, 167475398, 183742153],[4072069, 4072069, 4072069, 4072069, 4072069, 3475461, 3475461, 3104822, 3475461, 3475461, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5553659, 2908890, 2972365, 2279550, 2069482]⟩,
⟨46746,96513436084,11724112718,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095931, 113095932, 122176627, 113095931, 113095931, 154564950, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 133850054, 130061845, 168579132, 182896826],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 2494507, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5134096, 2908890, 2992063, 2261173, 2079690]⟩,
⟨49416,96513436084,13604349542,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 113095931, 113095931, 122176627, 113095931, 113095931, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 133850054, 130061845, 167765963, 182896826],[3701148, 3701148, 3701148, 3701148, 3701148, 3475461, 3475461, 3207195, 3475461, 3475461, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 2908890, 2992063, 2274713, 2079690]⟩,
⟨48940,96819259966,14063504210,0,0,0,0,[110899640, 110899640, 110899640, 110899640, 110899640, 115173299, 115173299, 124420790, 115173299, 115173299, 143611132, 104609273, 196495796, 196495796, 196495796, 196495796, 104609273, 104609273, 104609273, 104609273, 74462467, 134223174, 130424405, 167900912, 183238437],[3551811, 3551811, 3551811, 3551811, 3551811, 3403244, 3403244, 3144373, 3403244, 3403244, 2694577, 3770486, 1915473, 1915473, 1915473, 1915473, 3770486, 3770486, 3770486, 3770486, 5379052, 2900698, 2984103, 2272466, 2075565]⟩,
⟨54848,96513436084,16514960907,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095931, 122176627, 113095931, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503336, 103503336, 75156396, 133850054, 130061845, 168035506, 182896826],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 2908890, 2992063, 2270225, 2079690]⟩,
⟨50132,97499484761,13573160152,0,0,0,0,[113810504, 113810504, 113810504, 113810504, 113810504, 122642469, 122642469, 138682273, 122642469, 122642469, 145088006, 109823263, 201082755, 201082755, 201082755, 201082755, 109823263, 109823263, 109823263, 109823263, 74933921, 135053080, 132728442, 167992355, 184170012],[3450620, 3450620, 3450620, 3450620, 3450620, 3194155, 3194155, 2802794, 3194155, 3194155, 2662151, 3589230, 1860082, 1860082, 1860082, 1860082, 3589230, 3589230, 3589230, 3589230, 5343326, 2882476, 2933516, 2270943, 2064315]⟩,
⟨51867,101857997833,17308804068,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 115845291, 115845292, 126171847, 115845292, 115845292, 138555856, 104878802, 192029611, 192029611, 192029611, 192029611, 104878802, 104878802, 104878802, 104878802, 72848703, 134514308, 130707300, 167587908, 183504987],[3920697, 3920697, 3920697, 3920697, 3920697, 3384433, 3384433, 3095354, 3384433, 3384433, 2805570, 3761116, 1969405, 1969405, 1969405, 1969405, 3761116, 3761116, 3761116, 3761116, 5507491, 2894306, 2977892, 2277677, 2072346]⟩]
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg mn ≤ 111774586844865860 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 ![5000000000000,1490000000000,0,0] 111774586844865860 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_0_0_0 111774586844865860 ≤ 114149442385307695 := by decide +kernel
end p_15_3_0_0_0_v

namespace p_15_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879460,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,16949745568,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1246872536757,14512008518,4438265192,545421431],
![0,79046719002,7600353006,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1838083975962,484653483626,81538081533,443992191],
![8995101789321,0,0,907108762],
![0,0,0,126387906],
![41820983067241,799769760556,28623627684,0],
![18056788425802,0,25704106164,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1033714979471,95426662925,16742616536,547561871]
  | some i => match i.val with
    | 1 => ![440573356397,130360133085,16772630953,407624245]
    | 3 => ![440573356397,130360133085,16772630953,407624245]
    | 4 => ![440573356397,130360133085,16772630953,407624245]
    | 5 => ![1118849939779,95426662925,16742616536,517953693]
    | 7 => ![1198090463280,96933338344,18257004347,492982063]
    | 9 => ![1135346313979,96547842900,16828881516,513013427]
    | 10 => ![1173270722273,99833871941,18807162939,499933071]
    | 12 => ![1045321007408,95426662925,19760027410,543525534]
    | 13 => ![1378218891111,95426662925,16742616536,514374794]
    | 15 => ![1108946552116,95426662925,16742616536,521397333]
    | 16 => ![1172514730898,95546579612,16863170762,511728399]
    | 17 => ![1198202874073,95426662925,16767394420,514374794]
    | 18 => ![1207114628560,95877979039,18737851411,490458707]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841801, 64841801, 64841801, 64841801, 64841801, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[6209302, 6209302, 6209302, 6209302, 6209302, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,130328074157,16767530775,135946601,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,130328074157,16767530775,135946601,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 120242924, 91016966, 166649050, 166649050, 166649050, 166649050, 91016966, 91016966, 91016966, 91016966, 67002779, 133850054, 130061845, 166454040, 182896826],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 3261327, 4370228, 2293309, 2293309, 2293309, 2293309, 4370228, 4370228, 4370228, 4370228, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 141914604, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73920895, 133850054, 130061845, 167795870, 182896826],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3207195, 3499663, 3499663, 2731826, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5422155, 2908890, 2992063, 2274215, 2079690]⟩,
⟨49888,96909299921,13702245134,0,0,0,0,[115173299, 115173299, 115173299, 115173299, 115173299, 117756164, 117756164, 130751776, 117756164, 117756164, 145779443, 108950549, 202041043, 202041043, 202041043, 202041043, 108950549, 108950549, 108950549, 108950549, 75154644, 135687828, 131847606, 168035166, 184205445],[3403244, 3403244, 3403244, 3403244, 3403244, 3330940, 3330940, 2976915, 3330940, 3330940, 2646970, 3619568, 1848510, 1848510, 1848510, 1848510, 3619568, 3619568, 3619568, 3619568, 5328060, 2868540, 2952855, 2270230, 2063887]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 142719201, 103726365, 194837360, 194837360, 194837360, 194837360, 103726365, 103726365, 103726365, 103726365, 74177742, 133925299, 130134961, 167845687, 182965717],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3194526, 3460897, 3460897, 2714160, 3802758, 1935500, 1935500, 1935500, 1935500, 3802758, 3802758, 3802758, 3802758, 5401713, 2907238, 2990458, 2273385, 2078858]⟩,
⟨58946,99809137557,18801603946,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 144568900, 109430329, 200363306, 200363306, 200363306, 200363306, 109430329, 109430329, 109430329, 109430329, 74768209, 136322668, 132464479, 167960214, 184143410],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3019295, 3377906, 3377906, 2673549, 3602889, 1868770, 1868770, 1868770, 1868770, 3602889, 3602889, 3602889, 3602889, 5354786, 2854602, 2939311, 2271478, 2064637]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[100487462, 100487462, 100487462, 100487462, 100487462, 107429408, 107429408, 119285357, 107429408, 107429408, 138328340, 104706585, 191714287, 191714287, 191714287, 191714287, 104706585, 104706585, 104706585, 104706585, 72776074, 133850055, 133619614, 167573821, 183823613],[3939650, 3939650, 3939650, 3939650, 3939650, 3672448, 3672448, 3288133, 3672448, 3672448, 2810565, 3767103, 1973213, 1973213, 1973213, 1973213, 3767103, 3767103, 3767103, 3767103, 5513271, 2908890, 2913949, 2277912, 2068498]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 154564950, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 77959187, 133850054, 130061845, 168579132, 182896826],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 2494507, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5134096, 2908890, 2992063, 2261173, 2079690]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 141431582, 103503336, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 73766703, 133850054, 130061845, 167765963, 182896826],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3207195, 3522934, 3522934, 2742431, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5434427, 2908890, 2992063, 2274713, 2079690]⟩,
⟨48940,95522873932,14333166787,0,0,0,0,[112714692, 112714692, 112714692, 112714692, 112714692, 113910293, 113910293, 123056375, 113910293, 113910293, 144532028, 103936882, 195232791, 195232791, 195232791, 195232791, 103936882, 103936882, 103936882, 103936882, 74756439, 133996323, 130203975, 167957931, 183030743],[3488714, 3488714, 3488714, 3488714, 3488714, 3447151, 3447151, 3182568, 3447151, 3447151, 2674358, 3793860, 1930724, 1930724, 1930724, 1930724, 3793860, 3793860, 3793860, 3793860, 5355655, 2905678, 2988943, 2271516, 2078073]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 122176627, 113095932, 113095932, 145784934, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 75156396, 133850054, 130061845, 168035506, 182896826],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 2646850, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5327939, 2908890, 2992063, 2270225, 2079690]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 146219582, 110679800, 202651047, 202651047, 202651047, 202651047, 110679800, 110679800, 110679800, 110679800, 75295147, 134400549, 132414507, 168062418, 184228000],[3378960, 3378960, 3378960, 3378960, 3378960, 3313864, 3313864, 2962044, 3313864, 3313864, 2637307, 3559454, 1841144, 1841144, 1841144, 1841144, 3559454, 3559454, 3559454, 3559454, 5318343, 2896803, 2940408, 2269777, 2063615]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[99371788, 99371788, 99371788, 99371788, 99371788, 106644891, 106644891, 118414260, 106644891, 106644891, 137762284, 103503336, 190929770, 190929770, 190929770, 190929770, 103503337, 103503337, 103503337, 103503337, 72595376, 133850054, 130061845, 167538773, 182896826],[3986804, 3986804, 3986804, 3986804, 3986804, 3699721, 3699721, 3312518, 3699721, 3699721, 2822994, 3812184, 1982686, 1982686, 1982686, 1982686, 3812184, 3812184, 3812184, 3812184, 5527653, 2908890, 2992063, 2278495, 2079690]⟩]
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg mn ≤ 110983506042595505 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 ![5000000000000,1490000000000,0,0] 110983506042595505 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_1_0_0 110983506042595505 ≤ 113329760574020870 := by decide +kernel
end p_15_3_1_0_0_v

namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![923851852694,14175183526,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1163211912705,14221935189,12634338887,524717033],
![0,79437301827,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1745642816309,484653483626,81538081533,495214612],
![8995101789320,0,0,841929324],
![0,0,0,140344923],
![41820983067241,799769760556,28259617712,0],
![18056788425802,0,26068116135,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749612411176,104751049769,16770273959,588308955]
  | some i => match i.val with
    | 1 => ![440573356397,132999778464,16176910262,406961275]
    | 3 => ![440573356397,132999778464,16176910262,406961275]
    | 4 => ![440573356397,132999778464,16176910262,406961275]
    | 5 => ![757225638372,98100715471,16146895846,581807978]
    | 7 => ![871662437053,99685371737,17739679355,502379809]
    | 9 => ![716479921926,98992527214,16313510509,616601311]
    | 10 => ![828842823872,109234704843,16726677355,529230380]
    | 12 => ![716480002205,98100715471,16865017823,616601311]
    | 13 => ![1028161621986,98100715471,16146895846,535079192]
    | 15 => ![830749855990,98100715471,16146895846,535079192]
    | 16 => ![716479921926,98100715471,16146895846,616601311]
    | 17 => ![835422233692,98100715471,16171673729,535079192]
    | 18 => ![716480002205,98100715471,19124079819,616601311]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,132967086173,16171953023,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 94268128, 94268128, 104671593, 94268128, 94268128, 124751606, 94429780, 172897798, 172897798, 172897798, 172897798, 94429780, 94429780, 94429780, 94429780, 67002779, 133850054, 130061845, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 4206050, 4206050, 3768319, 4206050, 4206050, 3135112, 4197886, 2200435, 2200435, 2200435, 2200435, 4197886, 4197886, 4197886, 4197886, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,132967086173,16171953023,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 94268128, 94268128, 104671593, 94268128, 94268128, 124751606, 94429780, 172897798, 172897798, 172897798, 172897798, 94429780, 94429780, 94429780, 94429780, 67002779, 133850054, 130061845, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 4206050, 4206050, 3768319, 4206050, 4206050, 3135112, 4197886, 2200435, 2200435, 2200435, 2200435, 4197886, 4197886, 4197886, 4197886, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨66736,132967086173,16171953023,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 94268128, 94268128, 104671593, 94268128, 94268128, 124751606, 94429780, 172897798, 172897798, 172897798, 172897798, 94429780, 94429780, 94429780, 94429780, 67002778, 133850054, 130061845, 166454040, 182896826],[6951416, 6951416, 6951416, 6951416, 6951416, 4206050, 4206050, 3768319, 4206050, 4206050, 3135112, 4197886, 2200435, 2200435, 2200435, 2200435, 4197886, 4197886, 4197886, 4197886, 6004648, 2908890, 2992063, 2296556, 2079690]⟩,
⟨53888,98076396945,15613784695,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 109071757, 109071757, 117829344, 109071757, 109071757, 138726046, 103503336, 192265483, 192265483, 192265483, 192265483, 103503336, 103503336, 103503336, 103503336, 71463753, 133850055, 130061845, 167319285, 182896826],[4246750, 4246750, 4246750, 4246750, 4246750, 3615355, 3615355, 3328892, 3615355, 3615355, 2801833, 3812184, 1966557, 1966557, 1966557, 1966557, 3812184, 3812184, 3812184, 3812184, 5617719, 2908890, 2992063, 2282150, 2079690]⟩,
⟨49888,99660672985,13106165283,0,0,0,0,[107586736, 107586736, 107586736, 107586736, 107586736, 119833257, 119833257, 129454905, 119833257, 119833257, 144307521, 109232480, 200001052, 200001052, 200001052, 200001052, 109232480, 109232480, 109232480, 109232480, 73245492, 135782945, 131940032, 167664869, 183898969],[3666979, 3666979, 3666979, 3666979, 3666979, 3272795, 3272795, 3005389, 3272795, 3272795, 2679287, 3609767, 1873144, 1873144, 1873144, 1873144, 3609767, 3609767, 3609767, 3609767, 5475911, 2866452, 2950826, 2276396, 2067588]⟩,
⟨53272,98967994705,16308563503,0,0,0,0,[88433006, 88433006, 88433006, 88433006, 88433006, 110033461, 110033461, 118868265, 110033461, 110033461, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 134022788, 130229690, 167196238, 183054973],[4500714, 4500714, 4500714, 4500714, 4500714, 3581922, 3581922, 3299809, 3581922, 3581922, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5668211, 2905097, 2988378, 2284198, 2077780]⟩,
⟨58946,109207714801,16721617559,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 112808411, 112808411, 121866020, 112808411, 112808411, 142219069, 105492634, 197106591, 197106591, 197106591, 197106591, 105492634, 105492634, 105492634, 105492634, 72578809, 134521201, 130713997, 167535560, 183511298],[3862973, 3862973, 3862973, 3862973, 3862973, 3485456, 3485456, 3215890, 3485456, 3485456, 2725141, 3739777, 1908097, 1908097, 1908097, 1908097, 3739777, 3739777, 3739777, 3739777, 5528972, 2894154, 2977745, 2278549, 2072270]⟩,
⟨51784,98076396945,14002482281,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 109071758, 109071758, 123072046, 109071758, 109071758, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 133850055, 130908839, 167196238, 183511106],[4500714, 4500714, 4500714, 4500714, 4500714, 3615355, 3615355, 3182129, 3615355, 3615355, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5668211, 2908890, 2973467, 2284198, 2072272]⟩,
⟨46746,98076396945,11387153614,0,0,0,0,[117829344, 117829344, 117829344, 117829344, 117829344, 109071757, 109071758, 117829344, 109071758, 109071758, 151940553, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 75682138, 133850054, 130061845, 168137478, 182896826],[3328892, 3328892, 3328892, 3328892, 3328892, 3615355, 3615355, 3328892, 3615355, 3615355, 2538203, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5291578, 2908890, 2992063, 2268527, 2079690]⟩,
⟨49416,98076396945,13267689178,0,0,0,0,[102537057, 102537057, 102537057, 102537057, 102537057, 109071758, 109071757, 117829344, 109071757, 109071757, 142312087, 103503337, 194418429, 194418429, 194418429, 194418429, 103503337, 103503337, 103503337, 103503337, 72608502, 133850055, 130061845, 167541319, 182896826],[3853024, 3853024, 3853024, 3853024, 3853024, 3615355, 3615355, 3328892, 3615355, 3615355, 2723099, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5526609, 2908890, 2992063, 2278453, 2079690]⟩,
⟨48940,98076396945,13802005869,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 109071757, 109071757, 117829344, 109071757, 109071757, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 133850054, 130061845, 167196238, 182896826],[4500714, 4500714, 4500714, 4500714, 4500714, 3615355, 3615355, 3328892, 3615355, 3615355, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5668211, 2908890, 2992063, 2284198, 2079690]⟩,
⟨54848,98076396945,16166767254,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 109071757, 109071757, 117829344, 109071757, 109071757, 142539962, 103503336, 194418429, 194418429, 194418429, 194418429, 103503336, 103503336, 103503336, 103503336, 72681245, 133850054, 130061845, 167555429, 182896826],[3828651, 3828651, 3828651, 3828651, 3828651, 3615355, 3615355, 3328892, 3615355, 3615355, 2718096, 3812184, 1940558, 1940558, 1940558, 1940558, 3812184, 3812184, 3812184, 3812184, 5520819, 2908890, 2992063, 2278218, 2079690]⟩,
⟨50132,98076396945,13447330753,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 109071757, 109071757, 123118434, 109071757, 109071757, 136738723, 103503336, 189511180, 189511180, 189511180, 189511180, 103503336, 103503336, 103503336, 103503336, 70829352, 133850055, 133572188, 167196238, 183511106],[4500714, 4500714, 4500714, 4500714, 4500714, 3615355, 3615355, 3180831, 3615355, 3615355, 2845467, 3812184, 1999817, 1999817, 1999817, 1999817, 3812184, 3812184, 3812184, 3812184, 5668211, 2908890, 2914991, 2284198, 2072272]⟩,
⟨51867,104725135546,16765196493,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 113121185, 113121185, 122203908, 113121185, 113121185, 138354725, 104726556, 191750855, 191750855, 191750855, 191750855, 104726556, 104726556, 104726556, 104726556, 71345218, 134577379, 130768585, 167296294, 183562732],[4294202, 4294202, 4294202, 4294202, 4294202, 3474583, 3474583, 3206432, 3474583, 3474583, 2809986, 3766408, 1972771, 1972771, 1972771, 1972771, 3766408, 3766408, 3766408, 3766408, 5627153, 2892921, 2976546, 2282532, 2071649]⟩]
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg mn ≤ 109858724522464934 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 ![5000000000000,1490000000000,0,0] 109858724522464934 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_2_0_0 109858724522464934 ≤ 112233580062906769 := by decide +kernel
end p_15_3_2_0_0_v

namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![383097199018,7817104952,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![72259253122,25090938226,8236773109,97204138],
![0,26872734919,0,602823802],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,521140566326,79110910895,1494543505],
![7449438404693,0,0,0],
![43639684816976,0,0,0],
![0,804825847011,34491496596,0],
![18009515347122,0,25060317872,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322323224,119601982253,18403723040,505590784]
  | some i => match i.val with
    | 1 => ![440573101748,127914176041,17324639655,406453761]
    | 3 => ![415824791002,127914176041,17324639655,430989331]
    | 4 => ![415824791002,127914176041,17324639655,430989331]
    | 5 => ![1397963091516,104611188764,17294625065,518443324]
    | 7 => ![1405867721432,104611188764,17294625065,516608660]
    | 9 => ![1296191022740,104611188764,17600505858,542072250]
    | 10 => ![1529883420778,105090413247,17643844909,487815815]
    | 12 => ![1366139090552,105007454200,18371110559,525832257]
    | 13 => ![1822113327007,104611188764,17294625065,503683843]
    | 15 => ![1461523985230,104611188764,17294625065,503686887]
    | 16 => ![1677510356642,105740013212,18385911010,466301981]
    | 17 => ![1577940696377,104611188764,17294625065,503683843]
    | 18 => ![1682970711896,108614499716,21387166678,452273431]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87575074, 87575074, 97239891, 87575074, 87575074, 66712717, 80791520, 92459585, 92459585, 92459585, 92459585, 80791520, 80791520, 80791520, 80791520, 60738826, 114243557, 123368868, 166063633, 182393695],[5497168, 5497168, 5497168, 5497168, 5497168, 4544038, 4544038, 4076908, 4544038, 4544038, 6030971, 4941967, 4297378, 4297378, 4297378, 4297378, 4941967, 4941967, 4941967, 4941967, 6643332, 3435565, 3173820, 2303056, 2085766]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 123368868, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3173820, 2304300, 2085766]⟩,
⟨66736,127882704001,17319407027,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85902150, 85902150, 95382342, 85902150, 85902150, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329712, 79329712, 79329712, 79329712, 60353500, 113994462, 123368868, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4638070, 4638070, 4155418, 4638070, 4638070, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3173820, 2304300, 2085766]⟩,
⟨53888,104585308099,14169884628,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115173299, 115173299, 126204921, 115173299, 115173299, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816083, 91816083, 91816083, 91816083, 68298113, 119130267, 123368868, 167529824, 182393695],[3520158, 3520158, 3520158, 3520158, 3520158, 3403244, 3403244, 3094429, 3403244, 3403244, 4401741, 4329874, 3120353, 3120353, 3120353, 3120353, 4329874, 4329874, 4329874, 4329874, 5887095, 3292474, 3173820, 2278644, 2085766]⟩,
⟨49888,104585308099,12039252256,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 115173299, 115173299, 126204920, 115173299, 115173299, 90778466, 91816082, 125813185, 125813185, 125813185, 125813185, 91816082, 91816082, 91816082, 91816082, 68421187, 119209828, 123368868, 167553695, 182393695],[3498180, 3498180, 3498180, 3498180, 3498180, 3403244, 3403244, 3094429, 3403244, 3403244, 4382272, 4329874, 3105395, 3105395, 3105395, 3105395, 4329874, 4329874, 4329874, 4329874, 5875926, 3290247, 3173820, 2278247, 2085766]⟩,
⟨53272,104585308099,15124361336,0,0,0,0,[103670363, 103670363, 103670363, 103670363, 103670363, 113514862, 113514862, 126042404, 113514862, 113514862, 85429151, 91816082, 118399373, 118399373, 118399373, 118399373, 91816083, 91816083, 91816083, 91816083, 66713558, 118105930, 123729489, 167222485, 182733481],[3805125, 3805125, 3805125, 3805125, 3805125, 3460897, 3460897, 3098978, 3460897, 3460897, 4666196, 4329874, 3312935, 3312935, 3312935, 3312935, 4329874, 4329874, 4329874, 4329874, 6030895, 3321149, 3163725, 2283761, 2081662]⟩,
⟨58946,105064417596,17638565046,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 119004002, 119004002, 128559068, 119004002, 119004002, 96827154, 92976220, 134196281, 134196281, 134196281, 134196281, 92976220, 92976220, 92976220, 92976220, 70352072, 120458051, 123749196, 167928207, 182752049],[3202027, 3202027, 3202027, 3202027, 3202027, 3296009, 3296009, 3028527, 3296009, 3296009, 4094353, 4271289, 2901288, 2901288, 2901288, 2901288, 4271289, 4271289, 4271289, 4271289, 5706197, 3255305, 3163173, 2272011, 2081438]⟩,
⟨51784,104981478454,12461811500,0,0,0,0,[109264846, 109264846, 109264846, 109264846, 109264846, 118243127, 118243127, 131292481, 118243127, 118243127, 88840754, 94698049, 123127638, 123127638, 123127638, 123127638, 94698049, 94698049, 94698049, 94698049, 67802623, 118809957, 124638003, 167433719, 183589503],[3608642, 3608642, 3608642, 3608642, 3608642, 3317308, 3317308, 2965043, 3317308, 3317308, 4480123, 4184339, 3180573, 3180573, 3180573, 3180573, 4184339, 4184339, 4184339, 4184339, 5932061, 3301441, 3138292, 2280244, 2071325]⟩,
⟨46746,104585308099,9983895913,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 115173299, 115173299, 126204921, 115173299, 115173299, 111080238, 91816083, 153950150, 153950150, 153950150, 153950150, 91816083, 91816083, 91816083, 91816083, 74901996, 123399355, 123368868, 168810705, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3545533, 4329874, 2504744, 2504744, 2504744, 2504744, 4329874, 4329874, 4329874, 4329874, 5345534, 3172967, 3173820, 2257318, 2085766]⟩,
⟨49416,104585308099,11865675572,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115173299, 115173299, 126204921, 115173299, 115173299, 93493029, 91816083, 129575396, 129575396, 129575396, 129575396, 91816083, 91816083, 91816083, 91816083, 69287740, 119770013, 123368868, 167721770, 182393695],[3355080, 3355080, 3355080, 3355080, 3355080, 3403244, 3403244, 3094429, 3403244, 3403244, 4245191, 4329874, 3002744, 3002744, 3002744, 3002744, 4329874, 4329874, 4329874, 4329874, 5797286, 3274565, 3173820, 2275448, 2085766]⟩,
⟨48940,105713861694,12213329060,0,0,0,0,[134168599, 134168599, 134168599, 134168599, 134168599, 124196609, 124196609, 134168599, 124196609, 124196609, 104027451, 95740629, 144175435, 144175435, 144175435, 144175435, 95740629, 95740629, 95740629, 95740629, 72650579, 121943924, 124655453, 168374022, 183605944],[2901896, 2901896, 2901896, 2901896, 2901896, 3150649, 3150649, 2901896, 3150649, 3150649, 3790712, 4140275, 2682188, 2682188, 2682188, 2682188, 4140275, 4140275, 4140275, 4140275, 5523260, 3213710, 3137804, 2264588, 2071127]⟩,
⟨54848,104585308099,14716723554,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115173299, 115173299, 126204920, 115173299, 115173299, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 120941749, 123368868, 168073334, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3403244, 3403244, 3094429, 3403244, 3403244, 3995287, 4329874, 2829964, 2829964, 2829964, 2829964, 4329874, 4329874, 4329874, 4329874, 5646645, 3241764, 3173820, 2269595, 2085766]⟩,
⟨50132,108587658487,11154736207,0,0,0,0,[134605292, 134605292, 134605292, 134605292, 134605292, 139660002, 139660002, 155072930, 139660002, 139660002, 104293753, 106535005, 144544513, 144544513, 144544513, 144544513, 106535005, 106535005, 106535005, 106535005, 72735589, 121998878, 128194175, 168390511, 184381392],[2892308, 2892308, 2892308, 2892308, 2892308, 2781328, 2781328, 2486049, 2781328, 2781328, 3781454, 3703541, 2674084, 2674084, 2674084, 2674084, 3703541, 3703541, 3703541, 3703541, 5516494, 3212171, 3038742, 2264314, 2061763]⟩,
⟨57995,119572504661,18398219937,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 124136475, 124136475, 134103638, 124136476, 124136476, 93093004, 95708616, 129020986, 129020986, 129020986, 129020986, 95708616, 95708616, 95708616, 95708616, 69160043, 119687462, 124644958, 167697002, 183596055],[3373443, 3373443, 3373443, 3373443, 3373443, 3152332, 3152332, 2903322, 3152332, 3152332, 4265391, 4141628, 3015597, 3015597, 3015597, 3015597, 4141628, 4141628, 4141628, 4141628, 5808874, 3276876, 3138098, 2275861, 2071246]⟩]
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg mn ≤ 111627505223775405 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 ![5000000000000,1490000000000,0,0] 111627505223775405 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_8_8_0_0 111627505223775405 ≤ 114074191495058604 := by decide +kernel
end p_15_8_8_0_0_v

namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![307207007912,11975798948,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![148149444229,22706855346,8236773109,99804726],
![0,29172750910,0,603007337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2533292080905,521067905469,78410438794,1507305271],
![7449438404693,0,0,0],
![43639684816976,0,0,0],
![0,804898507868,35191968697,0],
![18009515347122,0,25060317872,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1406556491497,100536561657,17569338354,500902877]
  | some i => match i.val with
    | 1 => ![440573279556,127914176041,17324639655,406453841]
    | 3 => ![440573279556,127914176041,17324639655,406453841]
    | 4 => ![440573279556,127914176041,17324639655,406453841]
    | 5 => ![1397963091516,100536561657,17294625065,503305764]
    | 7 => ![1423861839384,100788898525,17804933209,496884913]
    | 9 => ![1372081231760,100536561657,17294625065,512215874]
    | 10 => ![1529883420778,101401129258,18460315346,472269423]
    | 12 => ![1395765799256,100932827093,18437770654,503978585]
    | 13 => ![1822113327007,100536561657,17294625065,500902733]
    | 15 => ![1461523985230,100536561657,17294625065,500902733]
    | 16 => ![1675653657721,102001000365,18404298822,469845761]
    | 17 => ![1577940696377,100536561657,17294625065,500902733]
    | 18 => ![1730538925528,104045338845,21046643688,425684117]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 122543038, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3196938, 2304300, 2085766]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329712, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 122543038, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3196938, 2304300, 2085766]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 80772198, 80772198, 89686247, 80772198, 80772198, 65505645, 79329713, 90786661, 90786661, 90786661, 90786661, 79329713, 79329713, 79329713, 79329713, 60353500, 113994462, 122543038, 165988896, 182393695],[5654708, 5654708, 5654708, 5654708, 5654708, 4943116, 4943116, 4437427, 4943116, 4943116, 6141162, 5039309, 4381858, 4381858, 4381858, 4381858, 5039309, 5039309, 5039309, 5039309, 6687748, 3444225, 3196938, 2304300, 2085766]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 115264388, 115264388, 126204920, 115264388, 115264388, 90392926, 91816082, 125278851, 125278851, 125278851, 125278851, 91816082, 91816082, 91816082, 91816082, 68298113, 119130267, 122543038, 167529824, 182393695],[3520158, 3520158, 3520158, 3520158, 3520158, 3400694, 3400694, 3094429, 3400694, 3400694, 4401741, 4329874, 3120353, 3120353, 3120353, 3120353, 4329874, 4329874, 4329874, 4329874, 5887095, 3292474, 3196938, 2278644, 2085766]⟩,
⟨49888,100763934990,12867145625,0,0,0,0,[113881576, 113881576, 113881576, 113881576, 113881576, 117015078, 117015078, 129928904, 117015078, 117015078, 91656108, 93651283, 127029540, 127029540, 127029540, 127029540, 93651283, 93651283, 93651283, 93651283, 68701351, 119390941, 123144672, 167608035, 182960568],[3448149, 3448149, 3448149, 3448149, 3448149, 3351686, 3351686, 2994982, 3351686, 3351686, 4337952, 4237199, 3071344, 3071344, 3071344, 3071344, 4237199, 4237199, 4237199, 4237199, 5850501, 3285177, 3180096, 2277342, 2078920]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[109740122, 109740122, 109740122, 109740122, 109740122, 113514862, 113514862, 126042404, 113514862, 113514862, 89130584, 91816082, 123529325, 123529325, 123529325, 123529325, 91816083, 91816083, 91816083, 91816083, 67895144, 118869767, 122543038, 167451664, 182393695],[3592120, 3592120, 3592120, 3592120, 3592120, 3460897, 3460897, 3098978, 3460897, 3460897, 4465487, 4329874, 3169328, 3169328, 3169328, 3169328, 4329874, 4329874, 4329874, 4329874, 5923665, 3299767, 3196938, 2279946, 2085766]⟩,
⟨58946,101376018823,18454839577,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 122756252, 122756252, 134517276, 122756252, 122756252, 96827154, 95912459, 134196281, 134196281, 134196281, 134196281, 95912459, 95912459, 95912459, 95912459, 70352072, 120458051, 123885954, 167928207, 183659020],[3202027, 3202027, 3202027, 3202027, 3202027, 3190970, 3190970, 2894240, 3190970, 3190970, 4094353, 4133012, 2901288, 2901288, 2901288, 2901288, 4133012, 4133012, 4133012, 4133012, 5706197, 3255305, 3159345, 2272011, 2070486]⟩,
⟨51784,100907829023,13370729468,0,0,0,0,[111634428, 111634428, 111634428, 111634428, 111634428, 115115865, 115115865, 127820093, 115115865, 115115865, 90285762, 94698049, 125130327, 125130327, 125130327, 125130327, 94698049, 94698049, 94698049, 94698049, 68263904, 119108153, 123890763, 167523188, 183663552],[3526267, 3526267, 3526267, 3526267, 3526267, 3405241, 3405241, 3049214, 3405241, 3405241, 4407153, 4184339, 3124510, 3124510, 3124510, 3124510, 4184339, 4184339, 4184339, 4184339, 5890200, 3293093, 3159210, 2278755, 2070431]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204921, 115845292, 115845292, 126204920, 115845292, 115845292, 111080238, 91816082, 153950150, 153950150, 153950150, 153950150, 91816082, 91816082, 91816082, 91816082, 74901996, 123399355, 122543038, 168810705, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3384433, 3384433, 3094429, 3384433, 3384433, 3545533, 4329874, 2504744, 2504744, 2504744, 2504744, 4329874, 4329874, 4329874, 4329874, 5345534, 3172967, 3196938, 2257318, 2085766]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115845292, 115845292, 126204920, 115845292, 115845292, 93493029, 91816082, 129575396, 129575396, 129575396, 129575396, 91816082, 91816083, 91816083, 91816083, 69287740, 119770013, 122543038, 167721770, 182393695],[3355080, 3355080, 3355080, 3355080, 3355080, 3384433, 3384433, 3094429, 3384433, 3384433, 4245191, 4329874, 3002744, 3002744, 3002744, 3002744, 4329874, 4329874, 4329874, 4329874, 5797286, 3274565, 3196938, 2275448, 2085766]⟩,
⟨48940,101975745995,12990898308,0,0,0,0,[134020080, 134020080, 134020080, 134020080, 134020080, 124320824, 124320824, 134302788, 124320824, 124320824, 103936882, 95806758, 144049912, 144049912, 144049912, 144049912, 95806758, 95806758, 95806758, 95806758, 72621667, 121925233, 123851302, 168368415, 183626370],[2905157, 2905157, 2905157, 2905157, 2905157, 3147171, 3147171, 2898950, 3147171, 3147171, 3793860, 4137480, 2684944, 2684944, 2684944, 2684944, 4137480, 4137480, 4137480, 4137480, 5525561, 3214233, 3160315, 2264682, 2070880]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115845291, 115845291, 126204920, 115845291, 115845291, 99171075, 91816082, 137444807, 137444807, 137444807, 137444807, 91816082, 91816082, 91816082, 91816082, 71100308, 120941749, 122543038, 168073334, 182393695],[3094429, 3094429, 3094429, 3094429, 3094429, 3384433, 3384433, 3094429, 3384433, 3384433, 3995287, 4329874, 2829964, 2829964, 2829964, 2829964, 4329874, 4329874, 4329874, 4329874, 5646645, 3241764, 3196938, 2269595, 2085766]⟩,
⟨50132,104019593952,12151069501,0,0,0,0,[138409838, 138409838, 138409838, 138409838, 138409838, 137745522, 137745522, 152947167, 137745522, 137745522, 106613824, 105310397, 147759984, 147759984, 147759984, 147759984, 105310397, 105310397, 105310397, 105310397, 73476210, 122477654, 126966881, 168534161, 184500284],[2808776, 2808776, 2808776, 2808776, 2808776, 2823362, 2823362, 2521443, 2823362, 2823362, 3700801, 3746112, 2607809, 2607809, 2607809, 2607809, 3746112, 3746112, 3746112, 3746112, 5457548, 3198768, 3073099, 2261922, 2060327]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[112497485, 112497485, 112497485, 112497485, 112497485, 115845291, 115845291, 128035096, 115845291, 115845291, 90812068, 91816082, 125859754, 125859754, 125859754, 125859754, 91816083, 91816083, 91816083, 91816083, 68431913, 119216762, 122838715, 167555775, 182672288],[3496265, 3496265, 3496265, 3496265, 3496265, 3384433, 3384433, 3043195, 3384433, 3384433, 4380575, 4329874, 3104091, 3104091, 3104091, 3104091, 4329874, 4329874, 4329874, 4329874, 5874953, 3290053, 3188661, 2278212, 2082401]⟩]
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg mn ≤ 109607070910535809 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 ![5000000000000,1490000000000,0,0] 109607070910535809 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_9_8_0_0 109607070910535809 ≤ 111981926450977644 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571224438423,13553552057,0,0],
![0,0,0,2],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1597343869404,103374818762,7840810582,509265392],
![0,0,4768234913,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,416290195801,81309911913,432219185],
![6702797411715,0,0,957157059],
![41627048231650,0,0,131934112],
![0,629624179785,20775674468,0],
![17341332898281,217195747646,24097632271,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023887318360,131122435275,21353710077,398637180]
  | some i => match i.val with
    | 1 => ![440573235203,119769339691,19162783360,406453821]
    | 3 => ![440573235203,119769339691,19162783360,406453821]
    | 4 => ![440573235203,119769339691,19162783360,406453821]
    | 5 => ![1844331585164,110319886143,19132768670,446731168]
    | 7 => ![1867170935613,110319886143,19132768670,446731168]
    | 9 => ![1690133187442,110319886143,21381409489,480268218]
    | 10 => ![2018200660510,110319886143,19132768670,446731168]
    | 12 => ![1923779249042,111670830256,22339672504,418039507]
    | 13 => ![2102605789460,110319886143,19132768670,446731168]
    | 15 => ![1948989203145,110319886143,19132768670,446731168]
    | 16 => ![2201666325938,115659397470,22784213425,370803611]
    | 17 => ![2102605789460,110319886143,19132768670,446731168]
    | 18 => ![2439240530066,117706925910,26037349590,338309370]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 170456466, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165291, 133283254, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 2347025, 3915315, 2042479, 2229916, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165291, 133283254, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618809, 128920451, 128920451, 195723311, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 80647816, 137165290, 133283254, 161592482, 175429710],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 1924801, 3438805, 1743215, 1743215, 1743215, 1743215, 3438805, 3438805, 3438805, 3438805, 4950512, 2836101, 2921334, 2377500, 2169861]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985281, 123985280, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 137165290, 133283254, 161661454, 175429710],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4929367, 2836101, 2921334, 2376352, 2169861]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229483, 112229483, 112229483, 112229482, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 170456466, 116387349, 170456466, 214178052, 170456466, 170456466, 116387349, 116387349, 116387349, 116387349, 78246998, 137165290, 135934692, 161126822, 176699544],[3505581, 3505581, 3505581, 3505581, 3505581, 3113682, 3113682, 2567843, 3113682, 3113682, 2229916, 3369259, 2229916, 1745187, 2229916, 2229916, 3369259, 3369259, 3369259, 3369259, 5114190, 2836101, 2863120, 2385253, 2154527]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 137165290, 133283254, 162117545, 175429710],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4789539, 2836101, 2921334, 2368758, 2169861]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 199598254, 123434653, 227146624, 227146624, 227146624, 227146624, 123434653, 123434653, 123434653, 123434653, 81884790, 138286294, 137064448, 161832404, 177283519],[3051338, 3051338, 3051338, 3051338, 3051338, 2807110, 2807110, 2353673, 2807110, 2807110, 1878008, 3171979, 1638411, 1638411, 1638411, 1638411, 3171979, 3171979, 3171979, 3171979, 4876957, 2811489, 2838315, 2373505, 2147475]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84669064, 137165290, 133283254, 162372438, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4711394, 2836101, 2921334, 2364514, 2169861]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618809, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 137165290, 133283254, 161908535, 175429710],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4853617, 2836101, 2921334, 2372238, 2169861]⟩,
⟨48940,115630865871,10150482937,0,0,0,0,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 213151797, 127283035, 170456466, 170456466, 239085700, 239085700, 127283035, 127283035, 127283035, 127283035, 86211404, 141595978, 137588545, 162671588, 177978070],[2637809, 2637809, 2637809, 2637809, 2637809, 2505414, 2505414, 2299660, 2505414, 2505414, 1753636, 3064248, 2229916, 2229916, 1540111, 1540111, 3064248, 3064248, 3064248, 3064248, 4619681, 2738822, 2826808, 2359533, 2139087]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 137165290, 133283254, 162372438, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438806, 1743215, 1743215, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 4711394, 2836101, 2921334, 2364514, 2169861]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 190007438, 167096486, 167096486, 170456466, 138982155, 250671240, 255757412, 170456466, 255757412, 138982155, 138982155, 138982155, 138982155, 89910354, 143295003, 141423870, 163389032, 178571863],[2371177, 2371177, 2371177, 2371177, 2371177, 2285859, 2285859, 1993824, 2285859, 2285859, 2229916, 2796210, 1444722, 1418666, 2229916, 1418666, 2796210, 2796210, 2796210, 2796210, 4426110, 2701518, 2742600, 2347588, 2131917]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 204480884, 122029746, 229218037, 229218037, 229218037, 170456466, 122029746, 122029746, 122029746, 122029746, 83443442, 139823631, 135866358, 162134718, 177533729],[2896998, 2896998, 2896998, 2896998, 2896998, 2685112, 2685112, 2477146, 2685112, 2685112, 1825028, 3211307, 1621356, 1621356, 1621356, 2229916, 3211307, 3211307, 3211307, 3211307, 4784274, 2777735, 2864620, 2368472, 2144453]⟩]
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg mn ≤ 124604313622602351 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 ![5000000000000,1490000000000,0,0] 124604313622602351 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_0_0_0_0 124604313622602351 ≤ 127133989706933340 := by decide +kernel
end p_16_0_0_0_0_v

namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![571224438423,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1597343869404,103374818762,7840810582,509265392],
![0,0,4768234913,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119409,380742320391,78025018992,432219185],
![4975917666356,0,0,1036203679],
![41617322543063,0,0,124993065],
![0,678342675787,19738200213,0],
![16794677047302,204025127056,23282661557,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2023887502958,131122435275,21353710077,398637391]
  | some i => match i.val with
    | 1 => ![440573468958,119769339691,19162783360,406453821]
    | 3 => ![440573468958,119769339691,19162783360,406453821]
    | 4 => ![440573468958,119769339691,19162783360,406453821]
    | 5 => ![1844331450797,110319886143,19132769195,446731378]
    | 7 => ![1867170801246,110319886143,19132769195,446731378]
    | 9 => ![1690133052461,110319886143,21381395803,480268219]
    | 10 => ![2018200526142,110319886143,19132769195,446731378]
    | 12 => ![1923779090975,111670830256,22339658819,418035872]
    | 13 => ![2102605655093,110319886143,19132769195,446731378]
    | 15 => ![1948989068778,110319886143,19132769195,446731378]
    | 16 => ![2201666559694,116682392603,22784202594,370803611]
    | 17 => ![2102605655093,110319886143,19132769195,446731378]
    | 18 => ![2439240368738,117706925910,26037335905,338312925]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 170456466, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 2347025, 3915315, 2042479, 2229916, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 97317394, 97317394, 116424077, 97317394, 97317394, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4073633, 4073633, 3368230, 4073633, 4073633, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 195723311, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 80647816, 133179726, 129410489, 156348149, 169722927],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 1924801, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4950512, 2923607, 3006364, 2464817, 2242129]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985281, 123985280, 123985281, 123985281, 123985281, 128920450, 128920450, 139618808, 128920450, 128920450, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 133179726, 129410489, 156417121, 169722927],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4929367, 2923607, 3006364, 2463669, 2242129]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112229482, 112229483, 112229483, 112229483, 112229483, 125517126, 125517126, 150160366, 125517126, 125517126, 170456466, 116387349, 170456466, 214178052, 170456466, 170456466, 116387349, 116387349, 116387349, 116387349, 78246998, 133179726, 132061927, 155882489, 170992760],[3505581, 3505581, 3505581, 3505581, 3505581, 3113682, 3113682, 2567843, 3113682, 3113682, 2229916, 3369259, 2229916, 1745187, 2229916, 2229916, 3369259, 3369259, 3369259, 3369259, 5114190, 2923607, 2948150, 2472570, 2223440]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 133179726, 129410489, 156873212, 169722927],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4789539, 2923607, 3006364, 2456075, 2242129]⟩,
⟨51784,111643255684,10975427087,0,0,0,0,[127744223, 127744223, 127744223, 127744223, 127744223, 138485699, 138485699, 163023574, 138485699, 138485699, 199598254, 123434653, 227146624, 227146624, 227146624, 227146624, 123434653, 123434653, 123434653, 123434653, 81884790, 134120490, 133191683, 156588071, 171576735],[3051338, 3051338, 3051338, 3051338, 3051338, 2807110, 2807110, 2353673, 2807110, 2807110, 1878008, 3171979, 1638411, 1638411, 1638411, 1638411, 3171979, 3171979, 3171979, 3171979, 4876957, 2902952, 2923345, 2460823, 2216388]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84669064, 133179726, 129410489, 157128105, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4711394, 2923607, 3006364, 2451831, 2242129]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 133179726, 129410489, 156664202, 169722927],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4853617, 2923607, 3006364, 2459555, 2242129]⟩,
⟨48940,116653615545,9937739738,0,0,0,0,[146196702, 146196702, 146196702, 146196702, 146196702, 153909889, 153909889, 166267618, 153909889, 153909889, 213151797, 127283035, 170456466, 170456466, 239085700, 239085700, 127283035, 127283035, 127283035, 127283035, 86211404, 137610414, 133715780, 157427256, 172271287],[2637809, 2637809, 2637809, 2637809, 2637809, 2505414, 2505414, 2299660, 2505414, 2505414, 1753636, 3064248, 2229916, 2229916, 1540111, 1540111, 3064248, 3064248, 3064248, 3064248, 4619681, 2826328, 2911838, 2446850, 2208001]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 133179726, 129410489, 157128105, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438806, 1743215, 1743215, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 4711394, 2923607, 3006364, 2451831, 2242129]⟩,
⟨50132,117677903023,9172077422,0,0,0,0,[161972272, 161972272, 161972272, 161972272, 161972272, 167096486, 167096486, 190007438, 167096486, 167096486, 170456466, 138982155, 202924354, 255757412, 170456466, 255757412, 138982155, 138982155, 138982155, 138982155, 89910354, 138323873, 137551105, 158144700, 172865079],[2371177, 2371177, 2371177, 2371177, 2371177, 2285859, 2285859, 1993824, 2285859, 2285859, 2229916, 2796210, 1837843, 1418666, 2229916, 1418666, 2796210, 2796210, 2796210, 2796210, 4426110, 2810663, 2827630, 2434905, 2200830]⟩,
⟨65075,131090193438,21347460207,0,0,0,0,[134391683, 134391683, 134391683, 134391683, 134391683, 144042225, 144042225, 155607660, 144042225, 144042225, 204480884, 122029746, 229218037, 229218037, 229218037, 170456466, 122029746, 122029746, 122029746, 122029746, 83443442, 135838067, 131993593, 156890385, 171826946],[2896998, 2896998, 2896998, 2896998, 2896998, 2685112, 2685112, 2477146, 2685112, 2685112, 1825028, 3211307, 1621356, 1621356, 1621356, 2229916, 3211307, 3211307, 3211307, 3211307, 4784274, 2865241, 2949650, 2455789, 2213367]⟩]
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg mn ≤ 122528352564203582 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 ![5000000000000,1490000000000,0,0] 122528352564203582 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_16_0_0_0 122528352564203582 ≤ 125058028648534571 := by decide +kernel
end p_16_16_0_0_0_v

namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,2],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1637342014657,103374818762,8387648688,0],
![0,0,4221396807,509265392],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,416290195801,0,432384880],
![6702797411715,0,81309911913,957535136],
![41627048231650,0,0,131390342],
![0,846819927431,20775674468,0],
![17341332898281,0,24097632271,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302723351,111502783733,19932413319,429764552]
  | some i => match i.val with
    | 1 => ![440573235202,119769339691,19162783360,406453821]
    | 3 => ![440573235202,119769339691,19162783360,406453821]
    | 4 => ![440573235202,119769339691,19162783360,406453821]
    | 5 => ![1844331585163,110319886143,19132768670,446731167]
    | 7 => ![1867170935612,110319886143,19132768670,446731167]
    | 9 => ![1699940340593,110319886143,21264054594,477166695]
    | 10 => ![2018200660509,110319886143,19132768670,446731167]
    | 12 => ![1930191987729,111403025998,22262118712,421516172]
    | 13 => ![2102605789459,110319886143,19132768670,446731167]
    | 15 => ![1948989203144,110319886143,19132768670,446731167]
    | 16 => ![2173192800117,116071672174,23066173639,380168930]
    | 17 => ![2102605789459,110319886143,19132768670,446731167]
    | 18 => ![2480424011729,116096562095,26382762661,354896898]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165291, 133283254, 159592557, 175429710],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618809, 128920450, 128920450, 195723311, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 80647816, 137165290, 133283254, 161592482, 175429710],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 1924801, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4950512, 2836101, 2921334, 2377500, 2169861]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920450, 128920450, 139618809, 128920450, 128920450, 196837270, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 81003419, 137165290, 133283254, 161661454, 175429710],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4929367, 2836101, 2921334, 2376352, 2169861]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 188680844, 116683158, 170456466, 214722404, 214722404, 214722404, 116683158, 116683158, 116683158, 116683158, 78399693, 137165290, 135796335, 161156438, 176724056],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 2009844, 3360978, 2229916, 1740705, 1740705, 1740705, 3360978, 3360978, 3360978, 3360978, 5103630, 2836101, 2866158, 2384760, 2154231]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618809, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 137165291, 133283254, 162117545, 175429710],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4789539, 2836101, 2921334, 2368758, 2169861]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 162457621, 136621534, 136621534, 170456466, 123628077, 170456466, 227502566, 170456466, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 138064072, 136973015, 161851769, 177299547],[3039417, 3039417, 3039417, 3039417, 3039417, 2848040, 2848040, 2363096, 2848040, 2848040, 2229916, 3166564, 2229916, 1635480, 2229916, 1635480, 3166564, 3166564, 3166564, 3166564, 4871020, 2816368, 2840323, 2373183, 2147281]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920450, 128920450, 139618809, 128920450, 128920450, 170456466, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84669064, 137165291, 133283254, 162372438, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4711394, 2836101, 2921334, 2364514, 2169861]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920450, 128920450, 139618809, 128920450, 128920450, 200827831, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 137165290, 133283254, 161908535, 175429710],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 1863160, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4853617, 2836101, 2921334, 2372238, 2169861]⟩,
⟨48940,116043041653,10064745834,0,0,0,0,[144305974, 144305974, 144305974, 144305974, 144305974, 150109348, 150109348, 168325227, 150109348, 150109348, 211763036, 128297037, 240990380, 240990380, 170456466, 240990380, 128297037, 128297037, 128297037, 128297037, 85768079, 141938081, 137920965, 162585602, 177906903],[2679321, 2679321, 2679321, 2679321, 2679321, 2568692, 2568692, 2265401, 2568692, 2568692, 1765071, 3035863, 1524429, 1524429, 2229916, 1524429, 3035863, 3035863, 3035863, 3035863, 4646042, 2731311, 2819510, 2360965, 2139947]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920450, 128920450, 139618808, 128920450, 128920450, 200827831, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84669064, 137165290, 133283254, 162372438, 175429710],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 1863160, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4711394, 2836101, 2921334, 2364514, 2169861]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 170456466, 140224350, 250671240, 202924354, 250671240, 202924354, 140224350, 140224350, 140224350, 140224350, 90551571, 141958734, 141831099, 163513402, 178674797],[2325644, 2325644, 2325644, 2325644, 2325644, 2397936, 2397936, 1963386, 2397936, 2397936, 2229916, 2768937, 1444722, 1837843, 1444722, 1837843, 2768937, 2768937, 2768937, 2768937, 4393730, 2730857, 2733659, 2345517, 2130674]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 198014267, 116930007, 170456466, 170456466, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 138103088, 134194510, 161734329, 176288316],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 1897136, 3354068, 2229916, 2229916, 1700226, 1700226, 3354068, 3354068, 3354068, 3354068, 4907025, 2815511, 2901327, 2375138, 2159492]⟩]
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg mn ≤ 121289047490426965 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 ![5000000000000,1490000000000,0,0] 121289047490426965 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_0_0_0_0 121289047490426965 ≤ 123735733761710164 := by decide +kernel
end p_17_0_0_0_0_v

namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448176,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1637342014657,103374818762,8387648688,0],
![0,0,4221396807,509265392],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,380742320391,0,432384880],
![4975917666356,0,78025018992,1161031049],
![41617322543063,0,0,0],
![0,882367802841,19738200213,0],
![16794677047302,0,23282661557,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302920124,111502783733,19932413319,429764762]
  | some i => match i.val with
    | 1 => ![440573468959,119769339691,19162783360,406453821]
    | 3 => ![440573468959,119769339691,19162783360,406453821]
    | 4 => ![440573468959,119769339691,19162783360,406453821]
    | 5 => ![1844331450797,110319886143,19132769195,446731377]
    | 7 => ![1867170801246,110319886143,19132769195,446731377]
    | 9 => ![1699940574350,110319886143,21264040909,477166696]
    | 10 => ![2018200526142,110319886143,19132769195,446731377]
    | 12 => ![1930191937649,111403025998,22262105027,421512438]
    | 13 => ![2102605655093,110319886143,19132769195,446731377]
    | 15 => ![1948989068778,110319886143,19132769195,446731377]
    | 16 => ![2173192927662,117173654876,23066163120,380168930]
    | 17 => ![2102605655093,110319886143,19132769195,446731377]
    | 18 => ![2480424245486,116096562095,26382748976,354896898]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,119739821943,19157109683,135946601,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 195723311, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 80647816, 133179726, 129410489, 156348149, 169722927],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 1924801, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4950512, 2923607, 3006364, 2464817, 2242129]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618809, 128920451, 128920451, 196837270, 114150349, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 81003419, 133179727, 129410489, 156417121, 169722927],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438805, 2229916, 1743215, 1743215, 2229916, 3438805, 3438805, 3438805, 3438805, 4929367, 2923607, 3006364, 2463669, 2242129]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 188680844, 116683158, 170456466, 214722404, 214722404, 214722404, 116683158, 116683158, 116683158, 116683158, 78399693, 133179726, 131923570, 155912106, 171017273],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 2009844, 3360978, 2229916, 1740705, 1740705, 1740705, 3360978, 3360978, 3360978, 3360978, 5103630, 2923607, 2951187, 2472077, 2223144]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 133179726, 129410489, 156873212, 169722927],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4789539, 2923607, 3006364, 2456075, 2242129]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 162457621, 136621534, 136621534, 170456466, 123628077, 170456466, 227502566, 170456466, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 133933998, 133100250, 156607437, 171592763],[3039417, 3039417, 3039417, 3039417, 3039417, 2848040, 2848040, 2363096, 2848040, 2848040, 2229916, 3166564, 2229916, 1635480, 2229916, 1635480, 3166564, 3166564, 3166564, 3166564, 4871020, 2907047, 2925352, 2460500, 2216195]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618809, 139618809, 139618809, 139618809, 139618809, 128920451, 128920451, 139618809, 128920451, 128920451, 170456466, 114150349, 214417546, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 84669064, 133179727, 129410489, 157128105, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438805, 1743215, 1743215, 1743215, 2229916, 3438805, 3438805, 3438805, 3438805, 4711394, 2923607, 3006364, 2451831, 2242129]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 200827831, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 133179726, 129410489, 156664202, 169722927],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 1863160, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4853617, 2923607, 3006364, 2459555, 2242129]⟩,
⟨48940,117144759943,9835576292,0,0,0,0,[144305974, 144305974, 144305974, 144305974, 144305974, 150109348, 150109348, 168325227, 150109348, 150109348, 211763036, 128297037, 240990380, 240990380, 170456466, 240990380, 128297037, 128297037, 128297037, 128297037, 85768079, 137952517, 134048200, 157341269, 172200120],[2679321, 2679321, 2679321, 2679321, 2679321, 2568692, 2568692, 2265401, 2568692, 2568692, 1765071, 3035863, 1524429, 1524429, 2229916, 1524429, 3035863, 3035863, 3035863, 3035863, 4646042, 2818817, 2904539, 2448282, 2208860]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 200827831, 114150349, 170456466, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 84669064, 133179726, 129410489, 157128105, 169722927],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 1863160, 3438805, 2229916, 1743215, 1743215, 1743215, 3438805, 3438805, 3438805, 3438805, 4711394, 2923607, 3006364, 2451831, 2242129]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 170456466, 140224350, 250671240, 202924354, 250671240, 202924354, 140224350, 140224350, 140224350, 140224350, 90551571, 137202457, 137958334, 158269069, 172968014],[2325644, 2325644, 2325644, 2325644, 2325644, 2397936, 2397936, 1963386, 2397936, 2397936, 2229916, 2768937, 1444722, 1837843, 1444722, 1837843, 2768937, 2768937, 2768937, 2768937, 4393730, 2835285, 2818689, 2432834, 2199587]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 198014267, 116930007, 170456466, 170456466, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 134003466, 130321745, 156489997, 170581532],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 1897136, 3354068, 2229916, 2229916, 1700226, 1700226, 3354068, 3354068, 3354068, 3354068, 4907025, 2905522, 2986357, 2462456, 2228406]⟩]
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg mn ≤ 119213086669097987 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 ![5000000000000,1490000000000,0,0] 119213086669097987 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_0_0_0 119213086669097987 ≤ 121659772940381186 := by decide +kernel
end p_17_16_0_0_0_v

namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1637342014657,103374818762,8674941168,509265392],
![0,0,3934104327,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,380742320391,78025018992,1472123709],
![4975917666356,0,0,0],
![39529346870543,0,0,121292219],
![0,882367802841,36843609258,0],
![16137207159945,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302604966,111502783733,19932413319,429764763]
  | some i => match i.val with
    | 1 => ![440573480003,119769339691,19162783360,406453821]
    | 3 => ![440573480003,119769339691,19162783360,406453821]
    | 4 => ![440573480003,119769339691,19162783360,406453821]
    | 5 => ![1844331466778,110319886143,19132769221,446731378]
    | 7 => ![1867170817226,110319886143,19132769221,446731378]
    | 9 => ![1699940585395,110319886143,20302242559,477165971]
    | 10 => ![2018200542123,110319886143,19132769221,446731378]
    | 12 => ![1930191953630,111403025998,22262088889,421512438]
    | 13 => ![2434545158395,110319886143,19132769221,446731378]
    | 15 => ![1948989084759,110319886143,19132769221,446731378]
    | 16 => ![2212939019303,116487903400,22672575722,374732622]
    | 17 => ![2102605671074,110319886143,19132769221,446731378]
    | 18 => ![2480424256531,116096562095,26382732838,354900531]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 133179726, 129410489, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920451, 128920451, 139618808, 128920451, 128920451, 195723311, 114150349, 214417546, 170456466, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 80647816, 133179726, 129410489, 150042722, 162860960],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 1924801, 3438805, 1743215, 2229916, 2229916, 2229916, 3438805, 3438805, 3438805, 3438805, 4950512, 2923607, 3006364, 2569802, 2356380]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920451, 196837270, 114150349, 214417546, 214417546, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 81003419, 133179726, 129410489, 150111694, 162860960],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 1911349, 3438805, 1743215, 1743215, 1743215, 1743215, 3438805, 3438805, 3438805, 3438805, 4929367, 2923607, 3006364, 2568653, 2356380]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 170456466, 116683158, 214722404, 214722404, 214722404, 170456466, 116683158, 116683158, 116683158, 116683158, 78399693, 133179726, 130789665, 149606679, 164155306],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 2229916, 3360978, 1740705, 1740705, 1740705, 2229916, 3360978, 3360978, 3360978, 3360978, 5103630, 2923607, 2976083, 2577062, 2334829]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 202924354, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 133179726, 129410489, 150567785, 162860960],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 1837843, 3438806, 1743215, 1743215, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 4789539, 2923607, 3006364, 2561059, 2356380]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 162457621, 136621534, 136621534, 199911027, 123628077, 227502566, 227502566, 227502566, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 133933998, 133100250, 150302010, 164730796],[3039417, 3039417, 3039417, 3039417, 3039417, 2848040, 2848040, 2363096, 2848040, 2848040, 1874231, 3166564, 1635480, 1635480, 1635480, 1635480, 3166564, 3166564, 3166564, 3166564, 4871020, 2907047, 2925352, 2565485, 2325248]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150349, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 89837253, 133179726, 129410489, 151825094, 162860960],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438805, 2229916, 1743215, 1743215, 2229916, 3438805, 3438805, 3438805, 3438805, 4429802, 2923607, 3006364, 2540125, 2356380]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 200827831, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 133179726, 129410489, 150358775, 162860960],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 1863160, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4853617, 2923607, 3006364, 2564539, 2356380]⟩,
⟨48940,116459173008,9978185928,0,0,0,0,[146945236, 146945236, 146945236, 146945236, 146945236, 152315473, 152315473, 165453016, 152315473, 152315473, 213701602, 126881595, 238331644, 170456466, 238331644, 170456466, 126881595, 126881595, 126881595, 126881595, 86386915, 137474977, 133584176, 151155871, 165437494],[2621374, 2621374, 2621374, 2621374, 2621374, 2531961, 2531961, 2313223, 2531961, 2531961, 1749110, 3075486, 1546320, 2229916, 1546320, 2229916, 3075486, 3075486, 3075486, 3075486, 4609244, 2829302, 2914727, 2551268, 2313481]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 202924354, 114150349, 214417546, 214417546, 170456466, 170456466, 114150349, 114150349, 114150349, 114150349, 84669064, 133179726, 129410489, 150822678, 162860960],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 1837843, 3438805, 1743215, 1743215, 2229916, 2229916, 3438805, 3438805, 3438805, 3438805, 4711394, 2923607, 3006364, 2556815, 2356380]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 226747795, 140224350, 258043321, 250671240, 170456466, 258043321, 140224350, 140224350, 140224350, 140224350, 90551571, 137202457, 137958334, 151963642, 166106047],[2325644, 2325644, 2325644, 2325644, 2325644, 2397936, 2397936, 1963386, 2397936, 2397936, 1641695, 2768937, 1406955, 1444722, 2229916, 1406955, 2768937, 2768937, 2768937, 2768937, 4393730, 2835285, 2818689, 2537819, 2302350]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 170456466, 116930007, 219638797, 219638797, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 134003466, 130321745, 150184569, 163719565],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 2229916, 3354068, 1700226, 1700226, 1700226, 1700226, 3354068, 3354068, 3354068, 3354068, 4907025, 2905522, 2986357, 2567440, 2342084]⟩]
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg mn ≤ 117254894638291377 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 ![5000000000000,1490000000000,0,0] 117254894638291377 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_16_0_0 117254894638291377 ≤ 119701580909574576 := by decide +kernel
end p_17_16_16_0_0_v

namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![985781096256,11296842527,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1477163846319,103556021078,7711099740,0],
![0,0,5714006722,469870487],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,380742320391,0,1498722187],
![4975917666356,0,78025018992,0],
![0,0,0,94693742],
![39529346870543,882367802841,14572796834,0],
![16137207159945,0,22270812426,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563398621880,133130302537,20976297960,428403489]
  | some i => match i.val with
    | 1 => ![440573157250,123385315426,18346722392,406453761]
    | 3 => ![415824991450,123385315426,18346722392,430989331]
    | 4 => ![415824991450,123385315426,18346722392,430989331]
    | 5 => ![1397962815879,112395393357,18316708253,486126283]
    | 7 => ![1431287366012,112395393357,18316708253,486126283]
    | 9 => ![1321591130092,112399311082,18333323539,511355948]
    | 10 => ![1529883476281,112576595675,19085207348,469257211]
    | 12 => ![1323385032440,112550427045,22089826268,510672566]
    | 13 => ![1820891146784,112395393357,18316708253,486126283]
    | 15 => ![1461524040733,112395393357,18316708253,486126283]
    | 16 => ![1547706456664,115699616200,20212838591,444497302]
    | 17 => ![1577940751879,112395393357,18316708253,486126283]
    | 18 => ![1650620750168,115055025143,24750988473,406967509]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 105361683, 105361683, 133663588, 105361683, 105361683, 164629918, 101809692, 187351990, 187351990, 187351990, 187351990, 101809692, 101809692, 101809692, 101809692, 70722064, 133179726, 129410489, 148117535, 162860960],[5497168, 5497168, 5497168, 5497168, 5497168, 3744329, 3744329, 2912984, 3744329, 3744329, 2326927, 3883766, 2025891, 2025891, 2025891, 2025891, 3883766, 3883766, 3883766, 3883766, 5676750, 2923607, 3006364, 2601856, 2356380]⟩,
⟨66736,123354930052,18341244523,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3792083, 3792083, 2912984, 3792083, 3792083, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,123354930052,18341244523,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 103988013, 103988013, 133663588, 103988013, 103988013, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3792083, 3792083, 2912984, 3792083, 3792083, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,112367644932,12443495005,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729133, 123729133, 133663588, 123729133, 123729133, 188310127, 114150348, 214300521, 214300521, 170456466, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 133179726, 129410489, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2014321, 3438806, 1744178, 1744178, 2229916, 1744178, 3438806, 3438806, 3438806, 3438806, 5111815, 2923607, 3006364, 2577444, 2356380]⟩,
⟨49888,112367644932,10353223473,0,0,0,0,[114475483, 114475483, 114475483, 114475483, 114475483, 123729132, 123729132, 133663588, 123729132, 123729132, 189935483, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78800204, 133179726, 129410489, 149684361, 162860960],[3427503, 3427503, 3427503, 3427503, 3427503, 3163735, 3163735, 2912984, 3163735, 3163735, 1994693, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5075930, 2923607, 3006364, 2575768, 2356380]⟩,
⟨53272,112371561716,13482918576,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841373, 133784840, 123841373, 123841373, 170456466, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133182455, 129430078, 149353092, 162879417],[3732503, 3732503, 3732503, 3732503, 3732503, 3160593, 3160593, 2910322, 3160593, 3160593, 2229916, 3438806, 1779080, 2229916, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5194053, 2923548, 3005934, 2581284, 2356073]⟩,
⟨58946,112548803771,15982205689,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920451, 170456466, 116914072, 170456466, 170456466, 170456466, 219608864, 116914072, 116914072, 116914072, 116914072, 80335310, 133305911, 130316521, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2229916, 3354514, 2229916, 2229916, 2229916, 1700472, 3354514, 3354514, 3354514, 3354514, 4969761, 2920837, 2986471, 2570811, 2342166]⟩,
⟨51784,112522641420,10779217396,0,0,0,0,[105845341, 105845341, 105845341, 105845341, 105845341, 128170738, 128170738, 161200531, 128170738, 128170738, 184672687, 114204451, 210161045, 210161045, 210161045, 210161045, 114204451, 114204451, 114204451, 114204451, 77120194, 133287688, 133859264, 149358509, 163949908],[3727516, 3727516, 3727516, 3727516, 3727516, 3039398, 3039398, 2384026, 3039398, 3039398, 2058245, 3436925, 1778261, 1778261, 1778261, 1778261, 3436925, 3436925, 3436925, 3436925, 5192121, 2921237, 2908688, 2581194, 2338249]⟩,
⟨46746,112367644932,8306100068,0,0,0,0,[133663588, 133663588, 133663588, 133663588, 133663588, 123729133, 123729133, 133663588, 123729133, 123729133, 189935483, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84866207, 133179726, 129410489, 150860916, 162860960],[2912984, 2912984, 2912984, 2912984, 2912984, 3163735, 3163735, 2912984, 3163735, 3163735, 1994693, 3438806, 2229916, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4699671, 2923607, 3006364, 2556179, 2356380]⟩,
⟨49416,112367644932,10189367219,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 2229916, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5043371, 2923607, 3006364, 2574248, 2356380]⟩,
⟨48940,115671074951,10142119006,0,0,0,0,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 170456466, 120970510, 222612065, 170456466, 222612065, 222612065, 120970510, 120970510, 120970510, 120970510, 80612809, 135480703, 131646344, 150035932, 164510577],[3162122, 3162122, 3162122, 3162122, 3162122, 2849830, 2849830, 2612087, 2849830, 2849830, 2229916, 3240959, 1675746, 2229916, 1675746, 1675746, 3240959, 3240959, 3240959, 3240959, 4952594, 2873088, 2957274, 2569915, 2328914]⟩,
⟨54848,112367644932,12982988336,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 189935483, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1994693, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2923607, 3006364, 2568394, 2356380]⟩,
⟨50132,115026638559,9750340500,0,0,0,0,[132017925, 132017925, 132017925, 132017925, 132017925, 146334035, 146334035, 180620411, 146334035, 146334035, 200633137, 124074641, 170456466, 228324342, 228324342, 170456466, 124074641, 124074641, 124074641, 124074641, 82215150, 135031827, 136996674, 150346720, 164767801],[2949116, 2949116, 2949116, 2949116, 2949116, 2634794, 2634794, 2107179, 2634794, 2634794, 1865511, 3154063, 2229916, 1628714, 1628714, 2229916, 3154063, 3154063, 3154063, 3154063, 4857313, 2882943, 2839803, 2564740, 2324631]⟩,
⟨65075,133097578927,20970138647,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 141492755, 141492755, 152853488, 141492755, 141492755, 196379009, 121443822, 223483063, 223483063, 223483063, 223483063, 121443822, 121443822, 121443822, 121443822, 80857131, 136370280, 132510744, 150083320, 164549798],[3126988, 3126988, 3126988, 3126988, 3126988, 2741088, 2741088, 2523003, 2741088, 2741088, 1916883, 3227709, 1668575, 1668575, 1668575, 1668575, 3227709, 3227709, 3227709, 3227709, 4938065, 2853556, 2938296, 2569126, 2328261]⟩]
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg mn ≤ 117584996009544392 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 ![5000000000000,1490000000000,0,0] 117584996009544392 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_18_16_16_0_0 117584996009544392 ≤ 120114672093875381 := by decide +kernel
end p_18_16_16_0_0_v

namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1493738290472,15370036757,13425106462,0],
![0,88185984322,0,487757327],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,416290195801,81309911913,1521310354],
![6702797411715,0,0,0],
![0,0,0,0],
![41627048231650,846819927431,20807189938,0],
![17341332898281,0,24066116801,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322497112,111502783733,19932413319,462164433]
  | some i => match i.val with
    | 1 => ![440573235202,123385315426,18346722392,406453841]
    | 3 => ![440573235202,123385315426,18346722392,406453841]
    | 4 => ![440573235202,123385315426,18346722392,406453841]
    | 5 => ![1397962934264,100536561657,18316707703,482264553]
    | 7 => ![1429992066852,100544452227,18350172332,470064105]
    | 9 => ![1321590917338,100540479380,18333322989,511355948]
    | 10 => ![1529883263527,100717763973,19085207698,451370163]
    | 12 => ![1388152328118,100725207273,21306575765,486001577]
    | 13 => ![1820891265169,100536561657,18316707703,468239235]
    | 15 => ![1461524159118,100536561657,18316707703,468239235]
    | 16 => ![1547706611958,103309515271,20212849557,433213360]
    | 17 => ![1577940539125,100536561657,18316707703,468239235]
    | 18 => ![1750009553014,103283998028,23542883006,387965813]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729133, 133663588, 123729132, 123729132, 188310127, 114150348, 214300521, 214300521, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78281351, 137165290, 133283254, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2014321, 3438806, 1744178, 1744178, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5111815, 2836101, 2921334, 2385142, 2169861]⟩,
⟨49888,100519547345,12920091753,0,0,0,0,[114371885, 114371885, 114371885, 114371885, 114371885, 123955192, 123955192, 133907798, 123955192, 123955192, 189872307, 114270697, 214643605, 214643605, 214643605, 214643605, 114270697, 114270697, 114270697, 114270697, 78780036, 137171838, 133322708, 161230209, 175466884],[3431104, 3431104, 3431104, 3431104, 3431104, 3157407, 3157407, 2907622, 3157407, 3157407, 1995456, 3434622, 1741354, 1741354, 1741354, 1741354, 3434622, 3434622, 3434622, 3434622, 5077325, 2835957, 2920468, 2383532, 2169412]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841372, 133784840, 123841372, 123841372, 170456466, 114150348, 210061484, 170456466, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 77092266, 137168541, 133302843, 160902851, 175448167],[3732503, 3732503, 3732503, 3732503, 3732503, 3160593, 3160593, 2910322, 3160593, 3160593, 2229916, 3438806, 1779080, 2229916, 1779080, 2229916, 3438806, 3438806, 3438806, 3438806, 5194053, 2836030, 2920904, 2388982, 2169638]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 194744355, 116914072, 219608864, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 137315651, 134189286, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 1936623, 3354514, 1700472, 1700472, 1700472, 2229916, 3354514, 3354514, 3354514, 3354514, 4969761, 2832800, 2901442, 2378509, 2159552]⟩,
⟨51784,100700259020,13417042757,0,0,0,0,[111025498, 111025498, 111025498, 111025498, 111025498, 129133696, 129133696, 155484528, 129133696, 129133696, 187831628, 116157989, 213755980, 213755980, 213755980, 213755980, 116157989, 116157989, 116157989, 116157989, 78128603, 137321827, 136808571, 161103858, 176680538],[3547436, 3547436, 3547436, 3547436, 3547436, 3012441, 3012441, 2479196, 3012441, 3012441, 2020099, 3375679, 1748662, 1748662, 1748662, 1748662, 3375679, 3375679, 3375679, 3375679, 5122379, 2832664, 2843933, 2385636, 2154756]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 208937835, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84866207, 137165291, 133283254, 162410676, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1788332, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4699671, 2836101, 2921334, 2363877, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729133, 123729133, 191410230, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 137165290, 133283254, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 1976885, 3438806, 2229916, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5043371, 2836101, 2921334, 2381946, 2169861]⟩,
⟨48940,103283946933,12718778101,0,0,0,0,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 195613646, 120970510, 222612065, 222612065, 222612065, 170456466, 120970510, 120970510, 120970510, 120970510, 80612809, 139466267, 135519109, 161585692, 177079328],[3162122, 3162122, 3162122, 3162122, 3162122, 2849830, 2849830, 2612087, 2849830, 2849830, 1926125, 3240959, 1675746, 1675746, 1675746, 2229916, 3240959, 3240959, 3240959, 3240959, 4952594, 2785581, 2872244, 2377613, 2149940]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 137165290, 133283254, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2836101, 2921334, 2376093, 2169861]⟩,
⟨50132,103258435813,12317084493,0,0,0,0,[139967115, 139967115, 139967115, 139967115, 139967115, 146945236, 146945236, 171804025, 146945236, 146945236, 205480677, 127072435, 233840935, 233840935, 170456466, 233840935, 127072435, 127072435, 127072435, 127072435, 83762600, 139445093, 139445093, 162196621, 177584964],[2774585, 2774585, 2774585, 2774585, 2774585, 2621374, 2621374, 2213643, 2621374, 2621374, 1816796, 3070144, 1583294, 1583294, 2229916, 1583294, 3070144, 3070144, 3070144, 3070144, 4765296, 2786046, 2786046, 2367441, 2143834]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 170456466, 118123670, 217373261, 170456466, 170456466, 217373261, 118123670, 118123670, 118123670, 118123670, 79143281, 139093216, 135156615, 161300664, 176843424],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 2229916, 3320653, 1718879, 2229916, 2229916, 1718879, 3320653, 3320653, 3320653, 3320653, 5052203, 2793772, 2880203, 2382359, 2152789]⟩]
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg mn ≤ 118309776288704492 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 ![5000000000000,1490000000000,0,0] 118309776288704492 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_0_0_0_0 118309776288704492 ≤ 120756462559987691 := by decide +kernel
end p_19_0_0_0_0_v

namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1493738290472,15370036757,13425106462,0],
![0,88185984322,0,487757327],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,380742320391,78025018992,1593415928],
![4975917666356,0,0,0],
![0,0,0,0],
![41617322543063,882367802841,19769715683,0],
![16794677047302,0,23251146087,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322598931,111502783733,19932413319,462164433]
  | some i => match i.val with
    | 1 => ![440573468959,123385315426,18346722392,406453841]
    | 3 => ![440573468959,123385315426,18346722392,406453841]
    | 4 => ![440573468959,123385315426,18346722392,406453841]
    | 5 => ![1397962799898,100536561657,18316708228,482264553]
    | 7 => ![1429992263625,100544452227,18350172857,470064105]
    | 9 => ![1321591114112,100540479380,18333323514,511355948]
    | 10 => ![1529883460300,100717763973,19085207323,451370371]
    | 12 => ![1388152561875,100725207273,21306562079,486001577]
    | 13 => ![1820891130803,100536561657,18316708228,468239443]
    | 15 => ![1461524024752,100536561657,18316708228,468239443]
    | 16 => ![1547706445619,103840784498,20212838591,433213360]
    | 17 => ![1577940735899,100536561657,18316708228,468239443]
    | 18 => ![1750009406031,103283998028,23358209477,387965813]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 133179726, 129410489, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 188310127, 114150348, 214300521, 214300521, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78281351, 133179727, 129410489, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2014321, 3438806, 1744178, 1744178, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5111815, 2923607, 3006364, 2472460, 2242129]⟩,
⟨49888,100519547345,12920091753,0,0,0,0,[114371885, 114371885, 114371885, 114371885, 114371885, 123955192, 123955192, 133907798, 123955192, 123955192, 189872307, 114270697, 214643605, 214643605, 214643605, 214643605, 114270697, 114270697, 114270697, 114270697, 78780036, 133185221, 129449943, 155985877, 169760101],[3431104, 3431104, 3431104, 3431104, 3431104, 3157407, 3157407, 2907622, 3157407, 3157407, 1995456, 3434622, 1741354, 1741354, 1741354, 1741354, 3434622, 3434622, 3434622, 3434622, 5077325, 2923487, 3005498, 2470849, 2241510]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841373, 133784840, 123841373, 123841373, 170456466, 114150348, 210061484, 170456466, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 77092266, 133182455, 129430078, 155658519, 169741384],[3732503, 3732503, 3732503, 3732503, 3732503, 3160593, 3160593, 2910322, 3160593, 3160593, 2229916, 3438806, 1779080, 2229916, 1779080, 2229916, 3438806, 3438806, 3438806, 3438806, 5194053, 2923548, 3005934, 2476300, 2241822]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 194744355, 116914072, 219608864, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 133305911, 130316521, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 1936623, 3354514, 1700472, 1700472, 1700472, 2229916, 3354514, 3354514, 3354514, 3354514, 4969761, 2920837, 2986471, 2465826, 2228465]⟩,
⟨51784,100700259020,13417042757,0,0,0,0,[111025498, 111025498, 111025498, 111025498, 111025498, 129133696, 129133696, 155484528, 129133696, 129133696, 187831628, 116157989, 213755980, 213755980, 213755980, 213755980, 116157989, 116157989, 116157989, 116157989, 78128603, 133311095, 132935806, 155859525, 170973755],[3547436, 3547436, 3547436, 3547436, 3547436, 3012441, 3012441, 2479196, 3012441, 3012441, 2020099, 3375679, 1748662, 1748662, 1748662, 1748662, 3375679, 3375679, 3375679, 3375679, 5122379, 2920723, 2928963, 2472953, 2223669]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204921, 126204921, 126204921, 126204921, 126204921, 123729132, 123729132, 133663588, 123729132, 123729132, 208937835, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84866207, 133179727, 129410489, 157166343, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1788332, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4699671, 2923607, 3006364, 2451194, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 170456466, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 1976885, 3438806, 2229916, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5043371, 2923607, 3006364, 2469264, 2242129]⟩,
⟨48940,103815088686,12608294765,0,0,0,0,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 195613646, 120970510, 202924354, 222612065, 202924354, 170456466, 120970510, 120970510, 120970510, 120970510, 80612809, 135480703, 131646344, 156341359, 171372544],[3162122, 3162122, 3162122, 3162122, 3162122, 2849830, 2849830, 2612087, 2849830, 2849830, 1926125, 3240959, 1837843, 1675746, 1837843, 2229916, 3240959, 3240959, 3240959, 3240959, 4952594, 2873088, 2957274, 2464930, 2218854]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729133, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2923607, 3006364, 2463410, 2242129]⟩,
⟨50132,103258435813,12317084493,0,0,0,0,[139967115, 139967115, 139967115, 139967115, 139967115, 146945236, 146945236, 170456466, 146945236, 146945236, 205480677, 127072435, 233840935, 233840935, 170456466, 233840935, 127072435, 127072435, 127072435, 127072435, 83762600, 135092971, 135354621, 156952289, 171878180],[2774585, 2774585, 2774585, 2774585, 2774585, 2621374, 2621374, 2229916, 2621374, 2621374, 1816796, 3070144, 1583294, 1583294, 2229916, 1583294, 3070144, 3070144, 3070144, 3070144, 4765296, 2881601, 2875856, 2454758, 2212748]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 170456466, 118123670, 217373261, 170456466, 170456466, 217373261, 118123670, 118123670, 118123670, 118123670, 79143281, 135107652, 131283850, 156056331, 171136641],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 2229916, 3320653, 1718879, 2229916, 2229916, 1718879, 3320653, 3320653, 3320653, 3320653, 5052203, 2881278, 2965233, 2469676, 2221703]⟩]
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg mn ≤ 116233815457839235 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 ![5000000000000,1490000000000,0,0] 116233815457839235 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_0_0_0 116233815457839235 ≤ 118680501729122434 := by decide +kernel
end p_19_16_0_0_0_v

namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![969206652104,23155674228,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1493738290472,103556021078,13425106462,0],
![0,0,0,487757327],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,380742320391,0,1593415928],
![4975917666356,0,78025018992,0],
![39529346870543,0,0,0],
![0,694736691301,36843609258,0],
![16137207159945,187631111541,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1453322609976,111502783733,19932413319,462164433]
  | some i => match i.val with
    | 1 => ![440573480004,123385315426,18346722392,406453841]
    | 3 => ![440573480004,123385315426,18346722392,406453841]
    | 4 => ![440573480004,123385315426,18346722392,406453841]
    | 5 => ![1397962815879,100536561657,18316708254,482264553]
    | 7 => ![1429992279606,100544452227,18350172883,470064105]
    | 9 => ![1321591130092,100540479380,18333323540,511355948]
    | 10 => ![1529883476281,100717763973,19085207349,451370371]
    | 12 => ![1388152572920,100725207273,21306545942,486001577]
    | 13 => ![1577940751879,100536561657,18316708254,468239443]
    | 15 => ![1461524040733,100536561657,18316708254,468239443]
    | 16 => ![1547706456664,103840784498,20212838591,433213360]
    | 17 => ![1577940751879,100536561657,18316708254,468239443]
    | 18 => ![1750009422011,103283998028,23657505701,387965813]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,123354930052,18341244523,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 103068045, 103068045, 133663588, 103068045, 103068045, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 3830582, 3830582, 2912984, 3830582, 3830582, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 214300521, 214300521, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 78281351, 133179726, 129410489, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3163735, 3163735, 2912984, 3163735, 3163735, 2229916, 3438806, 1744178, 1744178, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5111815, 2923607, 3006364, 2577444, 2356380]⟩,
⟨49888,100519547345,12920091753,0,0,0,0,[114371885, 114371885, 114371885, 114371885, 114371885, 123955192, 123955192, 133907798, 123955192, 123955192, 189872307, 114270697, 170456466, 214643605, 214643605, 170456466, 114270697, 114270697, 114270697, 114270697, 78780036, 133185221, 129449943, 149680450, 162898134],[3431104, 3431104, 3431104, 3431104, 3431104, 3157407, 3157407, 2907622, 3157407, 3157407, 1995456, 3434622, 2229916, 1741354, 1741354, 2229916, 3434622, 3434622, 3434622, 3434622, 5077325, 2923487, 3005498, 2575833, 2355761]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 123841372, 123841373, 133784840, 123841373, 123841373, 184585201, 114150348, 170456466, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133182455, 129430078, 149353092, 162879417],[3732503, 3732503, 3732503, 3732503, 3732503, 3160593, 3160593, 2910322, 3160593, 3160593, 2059302, 3438806, 2229916, 1779080, 2229916, 1779080, 3438806, 3438806, 3438806, 3438806, 5194053, 2923548, 3005934, 2581284, 2356073]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920450, 128920450, 194744355, 116914072, 219608864, 170456466, 170456466, 219608864, 116914072, 116914072, 116914072, 116914072, 80335310, 133305911, 130316521, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 1936623, 3354514, 1700472, 2229916, 2229916, 1700472, 3354514, 3354514, 3354514, 3354514, 4969761, 2920837, 2986471, 2570811, 2342166]⟩,
⟨51784,100700259020,13417042757,0,0,0,0,[111025498, 111025498, 111025498, 111025498, 111025498, 129133696, 129133696, 155484528, 129133696, 129133696, 187831628, 116157989, 213755980, 170456466, 213755980, 213755980, 116157989, 116157989, 116157989, 116157989, 78128603, 133311095, 132935806, 149554098, 164111788],[3547436, 3547436, 3547436, 3547436, 3547436, 3012441, 3012441, 2479196, 3012441, 3012441, 2020099, 3375679, 1748662, 2229916, 1748662, 1748662, 3375679, 3375679, 3375679, 3375679, 5122379, 2920723, 2928963, 2577937, 2335554]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2923607, 3006364, 2568394, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729133, 123729132, 191410230, 114150348, 214417546, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 1976885, 3438806, 1743215, 1743215, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5043371, 2923607, 3006364, 2574248, 2356380]⟩,
⟨48940,103815088686,12608294765,0,0,0,0,[123786763, 123786763, 123786763, 123786763, 123786763, 136539977, 136539977, 147503040, 136539977, 136539977, 195613646, 120970510, 222612065, 222612065, 170456466, 170456466, 120970510, 120970510, 120970510, 120970510, 80612809, 135480703, 131646344, 150035932, 164510577],[3162122, 3162122, 3162122, 3162122, 3162122, 2849830, 2849830, 2612087, 2849830, 2849830, 1926125, 3240959, 1675746, 1675746, 2229916, 2229916, 3240959, 3240959, 3240959, 3240959, 4952594, 2873088, 2957274, 2569915, 2328914]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2923607, 3006364, 2568394, 2356380]⟩,
⟨50132,103258435813,12317084493,0,0,0,0,[139967115, 139967115, 139967115, 139967115, 139967115, 146945236, 146945236, 172640700, 146945236, 146945236, 205480677, 127072435, 233840935, 233840935, 233840935, 233840935, 127072435, 127072435, 127072435, 127072435, 83762600, 135092971, 135707499, 150646862, 165016213],[2774585, 2774585, 2774585, 2774585, 2774585, 2621374, 2621374, 2203540, 2621374, 2621374, 1816796, 3070144, 1583294, 1583294, 1583294, 1583294, 3070144, 3070144, 3070144, 3070144, 4765296, 2881601, 2868108, 2559743, 2320495]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[116237855, 116237855, 116237855, 116237855, 116237855, 134462985, 134462985, 145259284, 134462985, 134462985, 191010205, 118123670, 170456466, 217373261, 170456466, 170456466, 118123670, 118123670, 118123670, 118123670, 79143281, 135107652, 131283850, 149750904, 164274674],[3373443, 3373443, 3373443, 3373443, 3373443, 2895432, 2895432, 2658391, 2895432, 2895432, 1981715, 3320653, 2229916, 1718879, 2229916, 2229916, 3320653, 3320653, 3320653, 3320653, 5052203, 2881278, 2965233, 2574660, 2332842]⟩]
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg mn ≤ 114275624497363490 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 ![5000000000000,1490000000000,0,0] 114275624497363490 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_16_0_0 114275624497363490 ≤ 116722310768646689 := by decide +kernel
end p_19_16_16_0_0_v

namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23240935290,481412546,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1649831591171,11936590695,13425106462,0],
![0,91534169324,0,487757327],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119409,380742320391,0,454708155],
![4975917666356,0,78025018992,1028820768],
![0,0,0,109887005],
![41617322543063,882367802841,19165017868,0],
![16794677047302,0,23855843901,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460039195437,100536561657,18196897146,460301954]
  | some i => match i.val with
    | 1 => ![440573468958,125518460068,17865309847,406453841]
    | 3 => ![440573468958,125518460068,17865309847,406453841]
    | 4 => ![440573468958,125518460068,17865309847,406453841]
    | 5 => ![1397962799897,100536561657,17835295682,482264553]
    | 7 => ![1468299469127,100552565546,18450055889,457571137]
    | 9 => ![1418053361735,100536561657,17851910969,474611815]
    | 10 => ![1529883460299,100632502912,18630419001,451370371]
    | 12 => ![1391099272426,100536561657,20900673576,484879004]
    | 13 => ![1577940735898,100536561657,17835295682,468239443]
    | 15 => ![1461524024751,100536561657,17835295682,468239443]
    | 16 => ![1605142848658,103243906341,19389176524,434130635]
    | 17 => ![1577940735898,100536561657,17835295682,468239443]
    | 18 => ![1750016691098,103283713734,22876796931,403171156]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 170456466, 114150348, 214300521, 214300521, 214300521, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 133179726, 129410489, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 2229916, 3438806, 1744178, 1744178, 1744178, 1744178, 3438806, 3438806, 3438806, 3438806, 5111815, 2923607, 3006364, 2472460, 2242129]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 191740693, 116361187, 218204570, 170456466, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 133190871, 130135269, 156101560, 170405830],[3339910, 3339910, 3339910, 3339910, 3339910, 3082521, 3082521, 2814485, 3082521, 3082521, 1972894, 3369991, 1712035, 2229916, 1712035, 1712035, 3369991, 3369991, 3369991, 3369991, 5036075, 2923363, 2990451, 2468923, 2230759]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841372, 123841372, 170456466, 114210102, 214529786, 214529786, 214529786, 214529786, 114210102, 114210102, 114210102, 114210102, 78594152, 133179726, 129430078, 155949823, 169741384],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 2229916, 3436728, 1742291, 1742291, 1742291, 1742291, 3436728, 3436728, 3436728, 3436728, 5090181, 2923607, 3005934, 2471449, 2241822]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 194744355, 116914072, 170456466, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 133246538, 130316521, 156287536, 170576610],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 1936623, 3354514, 2229916, 1700472, 1700472, 2229916, 3354514, 3354514, 3354514, 3354514, 4969761, 2922141, 2986471, 2465826, 2228465]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 156035667, 122345288, 122345288, 187975366, 116246879, 213919557, 213919557, 170456466, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 133179726, 133024846, 155868425, 170981120],[3539242, 3539242, 3539242, 3539242, 3539242, 3202474, 3202474, 2470020, 3202474, 3202474, 2018363, 3373191, 1747315, 1747315, 2229916, 1747315, 3373191, 3373191, 3373191, 3373191, 5119205, 2923607, 2927008, 2472805, 2223581]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2923607, 3006364, 2463410, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729133, 123729133, 133663588, 123729133, 123729133, 191410230, 114150349, 214417546, 170456466, 214417546, 214417546, 114150349, 114150349, 114150349, 114150349, 79270978, 133179726, 129410489, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 1976885, 3438805, 1743215, 2229916, 1743215, 1743215, 3438805, 3438805, 3438805, 3438805, 5043371, 2923607, 3006364, 2469264, 2242129]⟩,
⟨48940,103218353745,12732422206,0,0,0,0,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 198415019, 119738509, 224914226, 224914226, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 135065053, 131242457, 156514810, 171449047],[3033524, 3033524, 3033524, 3033524, 3033524, 2900640, 2900640, 2664016, 2900640, 2900640, 1892297, 3275447, 1656791, 1656791, 1656791, 1656791, 3275447, 3275447, 3275447, 3275447, 4899417, 2882214, 2966142, 2462042, 2217930]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2229916, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2923607, 3006364, 2463410, 2242129]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 205481032, 127072654, 233841338, 233841338, 233841338, 233841338, 127072654, 127072654, 127072654, 127072654, 83762713, 135092773, 135354621, 156952311, 171878198],[2774572, 2774572, 2774572, 2774572, 2774572, 2724087, 2724087, 2229916, 2724087, 2724087, 1816793, 3070138, 1583290, 1583290, 1583290, 1583290, 3070138, 3070138, 3070138, 3070138, 4765289, 2881605, 2875856, 2454758, 2212748]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171802, 136302384, 126171802, 126171802, 191337800, 115450762, 216860215, 216860215, 216860215, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 133179726, 129836804, 156076615, 170124610],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 1977759, 3395477, 1723103, 1723103, 1723103, 1723103, 3395477, 3395477, 3395477, 3395477, 5044970, 2923607, 2997004, 2469338, 2235441]⟩]
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg mn ≤ 114215528013377277 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 ![5000000000000,1490000000000,0,0] 114215528013377277 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_0_0_0 114215528013377277 ≤ 116590383553819112 := by decide +kernel
end p_19_17_0_0_0_v

namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23240935290,481412546,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1649831591171,11936590695,13425106462,0],
![0,91534169324,0,487757327],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,184047784067,0,1483528923],
![4975917666356,196694536325,78025018992,0],
![39529346870543,0,0,109887005],
![0,882367802841,14574229492,0],
![16137207159945,0,22269379767,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460039211419,100536561657,18196897171,460301954]
  | some i => match i.val with
    | 1 => ![440573480004,125518460068,17865309847,406453841]
    | 3 => ![440573480004,125518460068,17865309847,406453841]
    | 4 => ![440573480004,125518460068,17865309847,406453841]
    | 5 => ![1397962815879,100536561657,17835295707,482264553]
    | 7 => ![1468299485109,100552565546,18450055914,457570406]
    | 9 => ![1418053377717,100536561657,17851910994,474611815]
    | 10 => ![1529883476281,100632502912,18630419001,451370371]
    | 12 => ![1391099288408,100536561657,20900657438,484879004]
    | 13 => ![1821466667155,100536561657,17835295707,468239443]
    | 15 => ![1461524040733,100536561657,17835295707,468239443]
    | 16 => ![1605142864640,103243906341,19389176549,434130635]
    | 17 => ![1577940751879,100536561657,17835295707,468239443]
    | 18 => ![1750016707079,103283713734,21428210340,403171156]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 148042798, 162860960],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 188310127, 114150348, 214300521, 214300521, 170456466, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 133179727, 129410489, 149583725, 162860960],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 2014321, 3438806, 1744178, 1744178, 2229916, 1744178, 3438806, 3438806, 3438806, 3438806, 5111815, 2923607, 3006364, 2577444, 2356380]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 191740693, 116361187, 218204570, 218204570, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 133190871, 130135269, 149796133, 163543863],[3339910, 3339910, 3339910, 3339910, 3339910, 3082521, 3082521, 2814485, 3082521, 3082521, 1972894, 3369991, 1712035, 1712035, 1712035, 1712035, 3369991, 3369991, 3369991, 3369991, 5036075, 2923363, 2990451, 2573907, 2345010]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841373, 133784840, 123841372, 123841372, 189290005, 114210102, 170456466, 214529786, 214529786, 170456466, 114210102, 114210102, 114210102, 114210102, 78594152, 133179727, 129430078, 149644396, 162879417],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 2002488, 3436728, 2229916, 1742291, 1742291, 2229916, 3436728, 3436728, 3436728, 3436728, 5090181, 2923607, 3005934, 2576434, 2356073]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920451, 139271728, 128920451, 128920451, 170456466, 116914072, 219608864, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 133246538, 130316521, 149982109, 163714643],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2229916, 3354514, 1700472, 1700472, 1700472, 2229916, 3354514, 3354514, 3354514, 3354514, 4969761, 2922141, 2986471, 2570811, 2342166]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 156035667, 122345288, 122345288, 187975366, 116246879, 213919557, 213919557, 213919557, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 133179727, 133024846, 149562998, 164119153],[3539242, 3539242, 3539242, 3539242, 3539242, 3202474, 3202474, 2470020, 3202474, 3202474, 2018363, 3373191, 1747315, 1747315, 1747315, 1747315, 3373191, 3373191, 3373191, 3373191, 5119205, 2923607, 2927008, 2577789, 2335431]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 170456466, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 84875169, 133179726, 129410489, 150862654, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2229916, 3438806, 2229916, 2229916, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4699138, 2923607, 3006364, 2556150, 2356380]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 133179726, 129410489, 149775672, 162860960],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 1976885, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5043371, 2923607, 3006364, 2574248, 2356380]⟩,
⟨48940,103218353745,12732422206,0,0,0,0,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 170456466, 119738509, 170456466, 224914226, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 135065053, 131242457, 150209383, 164587080],[3033524, 3033524, 3033524, 3033524, 3033524, 2900640, 2900640, 2664016, 2900640, 2900640, 2229916, 3275447, 2229916, 1656791, 1656791, 1656791, 3275447, 3275447, 3275447, 3275447, 4899417, 2882214, 2966142, 2567027, 2327640]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 133179726, 129410489, 150127236, 162860960],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2923607, 3006364, 2568394, 2356380]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 159885493, 142267070, 142267070, 170456466, 127072654, 233841338, 170456466, 170456466, 170456466, 127072654, 127072654, 127072654, 127072654, 83762713, 135092773, 133646811, 150646884, 165016231],[2774572, 2774572, 2774572, 2774572, 2774572, 2724087, 2724087, 2405921, 2724087, 2724087, 2229916, 3070138, 1583290, 2229916, 2229916, 2229916, 3070138, 3070138, 3070138, 3070138, 4765289, 2881605, 2913352, 2559742, 2320495]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171802, 191337800, 115450762, 216860215, 216860215, 216860215, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 133179726, 129836804, 149771188, 163262643],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 1977759, 3395477, 1723103, 1723103, 1723103, 1723103, 3395477, 3395477, 3395477, 3395477, 5044970, 2923607, 2997004, 2574323, 2349692]⟩]
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg mn ≤ 112257337152891349 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 ![5000000000000,1490000000000,0,0] 112257337152891349 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_16_0_0 112257337152891349 ≤ 114632192693333184 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879460,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1223166744394,31836238789,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1553369361539,11463738211,13470507624,437662951],
![0,92102987881,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1066493890020,380742320391,0,1499427882],
![4975917666356,0,78025018992,0],
![39529346870543,0,0,93988046],
![0,695502109303,36843609258,0],
![16137207159945,186865693539,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1049985586742,94561382606,18702228684,537138548]
  | some i => match i.val with
    | 1 => ![440573480004,123586488507,18301321231,407624245]
    | 3 => ![440573480004,123586488507,18301321231,407624245]
    | 4 => ![440573480004,123586488507,18301321231,407624245]
    | 5 => ![1072010665272,91845292084,18271307092,524878901]
    | 7 => ![1151324165639,93939685354,19473055762,491947055]
    | 9 => ![1007999753039,91859914819,18333322972,560509094]
    | 10 => ![1173270631527,93150688130,20286209287,477611335]
    | 12 => ![1008000176135,91845292084,21348843086,560509094]
    | 13 => ![1216274548837,91845292084,18271307092,518333819]
    | 15 => ![1108946291155,91845292084,18271307092,518333819]
    | 16 => ![1083433320752,92340889768,18555755543,518740924]
    | 17 => ![1198202944252,91845292084,18271307092,518333819]
    | 18 => ![1232548454791,92502265314,21924443325,463699692]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841801, 64841801, 64841801, 64841801, 64841801, 105331334, 105331334, 133332273, 105331334, 105331334, 168320062, 104091735, 191551446, 191551446, 191551446, 191551446, 104091735, 104091735, 104091735, 104091735, 70336738, 133179726, 129410489, 148042798, 162860960],[6209302, 6209302, 6209302, 6209302, 6209302, 3745384, 3745384, 2920258, 3745384, 3745384, 2265487, 3788477, 1975179, 1975179, 1975179, 1975179, 3788477, 3788477, 3788477, 3788477, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,123556054863,18295854255,135946601,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 168320062, 104091735, 191551446, 191551446, 191551446, 191551446, 104091735, 104091735, 104091735, 104091735, 70336738, 133179726, 129410489, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 2265487, 3788477, 1975179, 1975179, 1975179, 1975179, 3788477, 3788477, 3788477, 3788477, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,123556054863,18295854255,135946601,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 105331334, 105331334, 133332273, 105331334, 105331334, 168320062, 104091735, 191551446, 170456466, 191551446, 191551446, 104091735, 104091735, 104091735, 104091735, 70336738, 133179726, 129410489, 148042798, 162860960],[6209301, 6209301, 6209301, 6209301, 6209301, 3745384, 3745384, 2920258, 3745384, 3745384, 2265487, 3788477, 1975179, 2229916, 1975179, 1975179, 3788477, 3788477, 3788477, 3788477, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[103053160, 103053160, 103053160, 103053160, 103053160, 123422442, 123422442, 133332273, 123422442, 123422442, 187707229, 114150348, 170456466, 213614411, 213614411, 213614411, 114150348, 114150348, 114150348, 114150348, 76525584, 133179726, 129410489, 149243179, 162860960],[3831211, 3831211, 3831211, 3831211, 3831211, 3172320, 3172320, 2920258, 3172320, 3172320, 2021601, 3438806, 2229916, 1749827, 1749827, 1749827, 3438806, 3438806, 3438806, 3438806, 5233245, 2923607, 3006364, 2583114, 2356380]⟩,
⟨49888,93916365236,14350658861,0,0,0,0,[110677611, 110677611, 110677611, 110677611, 110677611, 131542640, 131542640, 142104458, 131542640, 131542640, 191575620, 118473332, 170456466, 218016714, 218016714, 170456466, 118473332, 118473332, 118473332, 118473332, 77760466, 134638209, 130827693, 149482695, 164052691],[3559530, 3559530, 3559530, 3559530, 3559530, 2959551, 2959551, 2727658, 2959551, 2959551, 1974887, 3310864, 2229916, 1713581, 1713581, 2229916, 3310864, 3310864, 3310864, 3310864, 5147839, 2891585, 2975248, 2579126, 2336538]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123841372, 123841373, 133784840, 123841372, 123841373, 170456466, 114150348, 210061484, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 75528958, 133189909, 129483604, 149049874, 162929850],[4091284, 4091284, 4091284, 4091284, 4091284, 3160593, 3160593, 2910322, 3160593, 3160593, 2229916, 3438806, 1779080, 1779080, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5302172, 2923384, 3004759, 2586332, 2355233]⟩,
⟨58946,93127557326,20280295408,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 133014760, 133014760, 147841771, 133014760, 133014760, 170456466, 119135295, 219234871, 219234871, 219234871, 219234871, 119135295, 119135295, 119135295, 119135295, 78102169, 134088771, 131754594, 149548971, 164107544],[3486187, 3486187, 3486187, 3486187, 3486187, 2927229, 2927229, 2606447, 2927229, 2927229, 2229916, 3292333, 1703552, 1703552, 1703552, 1703552, 3292333, 3292333, 3292333, 3292333, 5124207, 2903649, 2954897, 2578023, 2335625]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[96899764, 96899764, 96899764, 96899764, 96899764, 123422442, 123422442, 155793190, 123422442, 123422442, 170456466, 114150348, 210061484, 210061484, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 75528958, 133179727, 133039199, 149049874, 163694467],[4091284, 4091284, 4091284, 4091284, 4091284, 3172320, 3172320, 2474057, 3172320, 3172320, 2229916, 3438806, 1779080, 1779080, 1779080, 2229916, 3438806, 3438806, 3438806, 3438806, 5302172, 2923607, 2926693, 2586332, 2342502]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422442, 123422442, 133332273, 123422442, 123422442, 194743489, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78771726, 133179726, 129410489, 149678838, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 1936633, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5077900, 2923607, 3006364, 2575860, 2356380]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 123422442, 123422442, 133332273, 123422442, 123422442, 170456466, 114150348, 214417546, 170456466, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 77100663, 133179726, 129410489, 149354720, 162860960],[3701148, 3701148, 3701148, 3701148, 3701148, 3172320, 3172320, 2920258, 3172320, 3172320, 2229916, 3438806, 1743215, 2229916, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5193472, 2923607, 3006364, 2581257, 2356380]⟩,
⟨48940,92317953269,14999825593,0,0,0,0,[104151242, 104151242, 104151242, 104151242, 104151242, 125343930, 125343930, 135408041, 125343930, 125343930, 188264359, 115173299, 214248436, 214248436, 214248436, 214248436, 115173299, 115173299, 115173299, 115173299, 76703433, 133524848, 129745843, 149277674, 163176938],[3786408, 3786408, 3786408, 3786408, 3786408, 3118531, 3118531, 2874683, 3118531, 3118531, 2014873, 3403244, 1744607, 1744607, 1744607, 1744607, 3403244, 3403244, 3403244, 3403244, 5220945, 2916030, 2999001, 2582540, 2351119]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78490356, 133179726, 129410489, 149624264, 162860960],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5097360, 2923607, 3006364, 2576769, 2356380]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 132319170, 132319170, 159993644, 132319170, 132319170, 195537230, 120923253, 222525102, 222525102, 222525102, 222525102, 120923253, 120923253, 120923253, 120923253, 79025107, 133637226, 133717810, 149727983, 164255703],[3310515, 3310515, 3310515, 3310515, 3310515, 2942502, 2942502, 2404120, 2942502, 2942502, 1927048, 3242282, 1676462, 1676462, 1676462, 1676462, 3242282, 3242282, 3242282, 3242282, 5060376, 2913563, 2911793, 2575042, 2333158]⟩,
⟨51867,94537913316,18696687661,0,0,0,0,[100935887, 100935887, 100935887, 100935887, 100935887, 126171801, 126171801, 136302384, 126171801, 126171801, 186632995, 115416736, 212391913, 212391913, 170456466, 170456466, 115416736, 115416736, 115416736, 115416736, 76182663, 133673544, 129890330, 149176666, 163313077],[3920697, 3920697, 3920697, 3920697, 3920697, 3095356, 3095356, 2855047, 3095356, 3095356, 2034573, 3396430, 1759893, 1759893, 2229916, 2229916, 3396430, 3396430, 3396430, 3396430, 5256962, 2912765, 2995829, 2584221, 2348852]⟩]
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg mn ≤ 109720981588887693 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 ![5000000000000,1490000000000,0,0] 109720981588887693 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_16_0_0 109720981588887693 ≤ 112095837129329528 := by decide +kernel
end p_19_19_16_0_0_v

namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1474461523498,32302289573,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1593594719532,13412399280,14066228314,404833241],
![0,90294790110,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![978781957455,380742320391,78025018992,532568262],
![4975917666356,0,0,920502744],
![39529346870543,0,0,140344923],
![0,882367802841,13760592569,0],
![16137207159945,0,23083016690,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![749612481354,96688311592,18298964236,588308955]
  | some i => match i.val with
    | 1 => ![440573480003,126226133886,17705600540,406961275]
    | 3 => ![440573480003,126226133886,17705600540,406961275]
    | 4 => ![440573480003,126226133886,17705600540,406961275]
    | 5 => ![757225708550,91238778001,17675586400,581807978]
    | 7 => ![907844489384,94035190677,19280258981,515932547]
    | 9 => ![716479660965,91741119800,17842200786,616601311]
    | 10 => ![828843086450,100312500153,18701238378,529234074]
    | 12 => ![716479725714,91238778001,18383575953,616601311]
    | 13 => ![1077578295223,91238778001,17675586400,551163528]
    | 15 => ![871391995964,91238778001,17675586400,551163528]
    | 16 => ![716479660965,91238778001,17675586400,616601311]
    | 17 => ![835421972730,91238778001,17700364007,551163528]
    | 18 => ![716479725714,91238778001,20136381742,616601311]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126195066879,17700276503,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 107967087, 107967087, 128984990, 107967087, 107967087, 172598084, 106737330, 196419916, 196419916, 196419916, 196419916, 106737330, 106737330, 106737330, 106737330, 70336739, 133179726, 129410489, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3653757, 3653757, 3016604, 3653757, 3653757, 2204055, 3696507, 1916389, 1916389, 1916389, 1916389, 3696507, 3696507, 3696507, 3696507, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,126195066879,17700276503,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 172598084, 106737330, 196419916, 196419916, 196419916, 196419916, 106737330, 106737330, 106737330, 106737330, 70336738, 133179726, 129410489, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3653757, 3653757, 3016604, 3653757, 3653757, 2204055, 3696507, 1916389, 1916389, 1916389, 1916389, 3696507, 3696507, 3696507, 3696507, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨66736,126195066879,17700276503,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 107967087, 107967087, 128984990, 107967087, 107967087, 172598084, 106737330, 196419916, 196419916, 196419916, 196419916, 106737330, 106737330, 106737330, 106737330, 70336739, 133179726, 129410489, 148042798, 162860960],[6951416, 6951416, 6951416, 6951416, 6951416, 3653757, 3653757, 3016604, 3653757, 3653757, 2204055, 3696507, 1916389, 1916389, 1916389, 1916389, 3696507, 3696507, 3696507, 3696507, 5707418, 2923607, 3006364, 2603100, 2356380]⟩,
⟨53888,91216105945,17135632882,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 119398268, 119398268, 128984990, 119398268, 119398268, 186572524, 114150348, 212323095, 170456466, 170456466, 212323095, 114150348, 114150348, 114150348, 114150348, 74797713, 133179726, 129410489, 148908043, 162860960],[4246750, 4246750, 4246750, 4246750, 4246750, 3284972, 3284972, 3016604, 3284972, 3284972, 2035303, 3438806, 1760459, 2229916, 2229916, 1760459, 3438806, 3438806, 3438806, 3438806, 5352746, 2923607, 3006364, 2588694, 2356380]⟩,
⟨49888,94011847643,14329972775,0,0,0,0,[112052616, 112052616, 112052616, 112052616, 112052616, 130240274, 130240274, 140697523, 130240274, 130240274, 193918737, 119922352, 170456466, 220683227, 220683227, 220683227, 119922352, 119922352, 119922352, 119922352, 77142799, 135127077, 131302726, 149362893, 163953536],[3511730, 3511730, 3511730, 3511730, 3511730, 2988146, 2988146, 2758548, 2988146, 2988146, 1946593, 3270301, 2229916, 1691627, 1691627, 1691627, 3270301, 3270301, 3270301, 3270301, 5190558, 2880852, 2964819, 2581121, 2338189]⟩,
⟨53272,91718327211,17836886983,0,0,0,0,[88433006, 88433006, 88433006, 88433006, 88433006, 120359971, 120359971, 130023911, 120359971, 120359971, 184585201, 114150348, 170456466, 210061484, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 74163312, 133352460, 129578334, 148784995, 163019106],[4500714, 4500714, 4500714, 4500714, 4500714, 3258050, 3258050, 2992896, 3258050, 3258050, 2059302, 3438806, 2229916, 1779080, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5402861, 2919815, 3002679, 2590743, 2353747]⟩,
⟨58946,100287650926,18695704801,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 126146838, 126146838, 136275416, 126146838, 126146838, 170456466, 117539479, 170456466, 216298222, 216298222, 216298222, 117539479, 117539479, 117539479, 117539479, 75912769, 134391848, 130588306, 149124318, 163756080],[3862973, 3862973, 3862973, 3862973, 3862973, 3096055, 3096055, 2855639, 3096055, 3096055, 2229916, 3337006, 2229916, 1727730, 1727730, 1727730, 3337006, 3337006, 3337006, 3337006, 5275628, 2896994, 2980504, 2585093, 2341476]⟩,
⟨51784,91216105945,15533159345,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 119398268, 119398268, 134154102, 119398268, 119398268, 184585201, 114150348, 210061484, 210061484, 170456466, 210061484, 114150348, 114150348, 114150348, 114150348, 74163312, 133179726, 130245593, 148784995, 163475239],[4500714, 4500714, 4500714, 4500714, 4500714, 3284972, 3284972, 2902214, 3284972, 3284972, 2059302, 3438806, 1779080, 1779080, 2229916, 1779080, 3438806, 3438806, 3438806, 3438806, 5402861, 2923607, 2988029, 2590743, 2346152]⟩,
⟨46746,91216105945,12866165380,0,0,0,0,[128984990, 128984990, 128984990, 128984990, 128984990, 119398267, 119398268, 128984990, 119398268, 119398268, 202197252, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79785498, 133179727, 129410489, 149875468, 162860960],[3016604, 3016604, 3016604, 3016604, 3016604, 3284972, 3284972, 3016604, 3284972, 3284972, 1846624, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5007787, 2923607, 3006364, 2572586, 2356380]⟩,
⟨49416,91216105945,14745389688,0,0,0,0,[107553393, 107553393, 107553393, 107553393, 107553393, 119398268, 119398268, 128984990, 119398268, 119398268, 192140822, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 76575246, 133179726, 129410489, 149252811, 162860960],[3668138, 3668138, 3668138, 3668138, 3668138, 3284972, 3284972, 3016604, 3284972, 3284972, 1968062, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5229810, 2923607, 3006364, 2582954, 2356380]⟩,
⟨48940,91216105945,15229021976,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 119398267, 119398267, 128984990, 119398267, 119398267, 184585201, 114150348, 170456466, 210061484, 210061484, 170456466, 114150348, 114150348, 114150348, 114150348, 74163312, 133179726, 129410489, 148784995, 162860960],[4500714, 4500714, 4500714, 4500714, 4500714, 3284972, 3284972, 3016604, 3284972, 3284972, 2059302, 3438806, 2229916, 1779080, 1779080, 2229916, 3438806, 3438806, 3438806, 3438806, 5402861, 2923607, 3006364, 2590743, 2356380]⟩,
⟨54848,91216105945,17695090734,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 119398267, 119398268, 128984990, 119398268, 119398268, 170456466, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 76015205, 133179727, 129410489, 149144186, 162860960],[3828651, 3828651, 3828651, 3828651, 3828651, 3284972, 3284972, 3016604, 3284972, 3284972, 2229916, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5268543, 2923607, 3006364, 2584762, 2356380]⟩,
⟨50132,91216105945,14943617917,0,0,0,0,[88433007, 88433007, 88433007, 88433007, 88433007, 119398268, 119398268, 146945236, 119398268, 119398268, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 74163312, 133179726, 132312085, 148784995, 163475239],[4500714, 4500714, 4500714, 4500714, 4500714, 3284972, 3284972, 2621374, 3284972, 3284972, 2059302, 3438806, 1779080, 2229916, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5402861, 2923607, 2942657, 2590743, 2346152]⟩,
⟨51867,96664331962,18293519973,0,0,0,0,[92522487, 92522487, 92522487, 92522487, 92522487, 123447695, 123447695, 133359554, 123447695, 123447695, 186201202, 115149709, 211900524, 211900524, 170456466, 211900524, 115149709, 115149709, 115149709, 115149709, 74679178, 133907051, 130117229, 148885052, 163526865],[4294202, 4294202, 4294202, 4294202, 4294202, 3171613, 3171613, 2919659, 3171613, 3171613, 2039787, 3404064, 1763939, 1763939, 2229916, 1763939, 3404064, 3404064, 3404064, 3404064, 5361804, 2907638, 2990847, 2589077, 2345293]⟩]
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg mn ≤ 107636709714729508 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 ![5000000000000,1490000000000,0,0] 107636709714729508 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_18_0_0 107636709714729508 ≤ 110011565255171343 := by decide +kernel
end p_19_19_18_0_0_v

namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1102669153036,31836238789,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1573459723509,12170213316,8814427925,0],
![0,91396512775,4656079700,461546915],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119409,182768418550,0,1593415928],
![4975917666356,197973901841,78025018992,0],
![0,0,0,0],
![41617322543063,882367802841,19193975476,0],
![16794677047302,0,23826886292,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136498402337,91845292084,18271307067,494449855]
  | some i => match i.val with
    | 1 => ![440573468957,123586488507,18301321231,407624245]
    | 3 => ![440573468957,123586488507,18301321231,407624245]
    | 4 => ![440573468957,123586488507,18301321231,407624245]
    | 5 => ![1108407180142,91845292084,18271307067,507307175]
    | 7 => ![1244156143776,93828992422,19409852552,469457538]
    | 9 => ![1128497410840,91859914819,18333322947,498109117]
    | 10 => ![1174683417382,98505226712,19101203612,476964294]
    | 12 => ![1108407180142,91845292084,19245149033,507307175]
    | 13 => ![1376391055520,91845292084,18271307067,494449855]
    | 15 => ![1108946275174,91845292084,18271307067,507060242]
    | 16 => ![1112158327881,91845292084,18271307067,505589742]
    | 17 => ![1198202928270,91845292084,18271307067,494449855]
    | 18 => ![1232548443745,92502265314,21924459463,463381569]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 98643089, 98643089, 133332273, 98643089, 98643089, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 133179726, 129410489, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4017602, 4017602, 2920258, 4017602, 4017602, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 98643089, 98643089, 133332273, 98643089, 98643089, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4017602, 4017602, 2920258, 4017602, 4017602, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,123556054863,18295854255,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 98643089, 98643089, 133332273, 98643089, 98643089, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 133179726, 129410489, 154348225, 169722927],[6209301, 6209301, 6209301, 6209301, 6209301, 4017602, 4017602, 2920258, 4017602, 4017602, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,91822474499,17001119508,0,0,0,0,[106551988, 106551988, 106551988, 106551988, 106551988, 122726252, 122726252, 133332273, 122726252, 122726252, 184585201, 114150348, 170456466, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133179726, 129410489, 155658519, 169722927],[3702950, 3702950, 3702950, 3702950, 3702950, 3191809, 3191809, 2920258, 3191809, 3191809, 2059302, 3438806, 2229916, 2229916, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5194053, 2923607, 3006364, 2476300, 2242129]⟩,
⟨49888,93805698864,14374634524,0,0,0,0,[119601648, 119601648, 119601648, 119601648, 119601648, 130261033, 130261033, 141640830, 130261033, 130261033, 191206162, 118244854, 170456466, 217596264, 217596264, 217596264, 118244854, 118244854, 118244854, 118244854, 79205835, 134561125, 130752791, 156068464, 170987674],[3279278, 3279278, 3279278, 3279278, 3279278, 2987690, 2987690, 2737837, 2987690, 2987690, 1979349, 3317260, 2229916, 1717043, 1717043, 1717043, 3317260, 3317260, 3317260, 3317260, 5047876, 2893278, 2976893, 2469474, 2223501]⟩,
⟨53272,91837093726,17811849469,0,0,0,0,[108483291, 108483291, 108483291, 108483291, 108483291, 123841372, 123841372, 133784840, 123841372, 123841372, 185565079, 114373377, 211176604, 170456466, 211176604, 211176604, 114373377, 114373377, 114373377, 114373377, 77405067, 133189909, 129483604, 155719189, 169791817],[3635812, 3635812, 3635812, 3635812, 3635812, 3160593, 3160593, 2910322, 3160593, 3160593, 2047469, 3431052, 1769899, 2229916, 1769899, 1769899, 3431052, 3431052, 3431052, 3431052, 5172419, 2923384, 3004759, 2475289, 2240982]⟩,
⟨58946,98480811127,19095574067,0,0,0,0,[112923188, 112923188, 112923188, 112923188, 112923188, 126404937, 126404937, 139194170, 126404937, 126404937, 187817734, 116149397, 170456466, 213740169, 170456466, 213740169, 116149397, 116149397, 116149397, 116149397, 78124168, 134154338, 130357517, 155858665, 170615238],[3481466, 3481466, 3481466, 3481466, 3481466, 3088829, 3088829, 2791555, 3088829, 3088829, 2020266, 3375920, 2229916, 1748792, 2229916, 1748792, 3375920, 3375920, 3375920, 3375920, 5122685, 2902209, 2985571, 2472967, 2227999]⟩,
⟨51784,91822474499,15397865604,0,0,0,0,[106551988, 106551988, 106551988, 106551988, 106551988, 122726252, 122726252, 140438904, 122726252, 122726252, 184585201, 114150348, 210061484, 170456466, 210061484, 210061484, 114150348, 114150348, 114150348, 114150348, 77092266, 133179726, 130558612, 155658519, 170804714],[3702950, 3702950, 3702950, 3702950, 3702950, 3191809, 3191809, 2764226, 3191809, 3191809, 2059302, 3438806, 1779080, 2229916, 1779080, 1779080, 3438806, 3438806, 3438806, 3438806, 5194053, 2923607, 2981156, 2476300, 2225711]⟩,
⟨46746,91822474499,12735438239,0,0,0,0,[115184121, 115184121, 115184121, 115184121, 115184121, 123422441, 123422441, 133332273, 123422441, 123422441, 197655725, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81264689, 133179726, 129410489, 156467797, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 1901466, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4913831, 2923607, 3006364, 2462825, 2242129]⟩,
⟨49416,91822474499,14614778447,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 122756187, 122756187, 133332273, 122756187, 122756187, 184611505, 114150348, 170456466, 210091418, 210091418, 210091418, 114150348, 114150348, 114150348, 114150348, 77100663, 133179726, 129410489, 155660147, 169722927],[3701148, 3701148, 3701148, 3701148, 3701148, 3190971, 3190971, 2920258, 3190971, 3190971, 2058984, 3438806, 2229916, 1778834, 1778834, 1778834, 3438806, 3438806, 3438806, 3438806, 5193472, 2923607, 3006364, 2476272, 2242129]⟩,
⟨48940,91822474499,15102890636,0,0,0,0,[106912591, 106912591, 106912591, 106912591, 106912591, 122934462, 122934462, 133332273, 122934462, 122934462, 184768159, 114150349, 210269693, 210269693, 210269693, 210269693, 114150349, 114150349, 114150349, 114150349, 77150671, 133179726, 129410489, 155669847, 169722927],[3690415, 3690415, 3690415, 3690415, 3690415, 3185981, 3185981, 2920258, 3185981, 3185981, 2057092, 3438805, 1777366, 1777366, 1777366, 1777366, 3438805, 3438805, 3438805, 3438805, 5190013, 2923607, 3006364, 2476111, 2242129]⟩,
⟨54848,91822474499,17560005021,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 123422441, 123422442, 133332273, 123422442, 123422442, 188964856, 114150348, 202924354, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 78490356, 133179726, 129410489, 155929691, 169722927],[3402941, 3402941, 3402941, 3402941, 3402941, 3172320, 3172320, 2920258, 3172320, 3172320, 2006414, 3438806, 1837843, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5097360, 2923607, 3006364, 2471785, 2242129]⟩,
⟨50132,92479290094,14668106830,0,0,0,0,[118485792, 118485792, 118485792, 118485792, 118485792, 129616746, 129616746, 159993644, 129616746, 129616746, 190640014, 117894739, 170456466, 216951977, 216951977, 170456466, 117894739, 117894739, 117894739, 117894739, 79025107, 133637226, 133717810, 156033410, 171117670],[3310515, 3310515, 3310515, 3310515, 3310515, 3001836, 3001836, 2404120, 3001836, 3001836, 1986185, 3327061, 2229916, 1722348, 1722348, 2229916, 3327061, 3327061, 3327061, 3327061, 5060376, 2913563, 2911793, 2470058, 2221932]⟩,
⟨45067,91822474499,14275540691,0,0,0,0,[109252438, 109252438, 109252438, 109252438, 109252438, 123422442, 123422442, 133332273, 123422442, 123422442, 185955319, 114150349, 211620704, 211620704, 211620704, 170456466, 114150349, 114150349, 114150349, 114150349, 77529640, 133179726, 129410489, 155743351, 169722927],[3609073, 3609073, 3609073, 3609073, 3609073, 3172320, 3172320, 2920258, 3172320, 3172320, 2042756, 3438805, 1766243, 1766243, 1766243, 2229916, 3438805, 3438805, 3438805, 3438805, 5163804, 2923607, 3006364, 2474887, 2242129]⟩]
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg mn ≤ 110895644017913387 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 ![5000000000000,1490000000000,0,0] 110895644017913387 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_1_0_0 110895644017913387 ≤ 113241898549338752 := by decide +kernel
end p_19_19_1_0_0_v

namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![813113351405,23240935290,481412546,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1649831591172,11936590695,13425106462,0],
![0,91534169324,0,487757327],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,416290195801,0,454708155],
![6702797411715,0,81309911913,950084231],
![0,0,0,116517970],
![41627048231650,846819927431,20202492124,0],
![17341332898281,0,24670814615,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1460038998664,100536561657,18196896620,460301745]
  | some i => match i.val with
    | 1 => ![440573235201,125518460068,17865309847,406453841]
    | 3 => ![440573235201,125518460068,17865309847,406453841]
    | 4 => ![440573235201,125518460068,17865309847,406453841]
    | 5 => ![1397962934263,100536561657,17835295156,482264553]
    | 7 => ![1468299603494,100552565546,18450056264,457571137]
    | 9 => ![1418053164962,100536561657,17851910443,474611815]
    | 10 => ![1529883263526,100632502912,18630419001,451370162]
    | 12 => ![1391099435253,100536561657,18967941526,484879004]
    | 13 => ![1577940539124,100536561657,17835295156,468239234]
    | 15 => ![1461524159117,100536561657,17835295156,468239234]
    | 16 => ![1605142651885,102808606124,19389176898,434130426]
    | 17 => ![1577940539124,100536561657,17835295156,468239234]
    | 18 => ![1750016754741,103283713734,22876810617,403171257]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 137165290, 133283254, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,125487562862,17859947489,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 94404051, 94404051, 127658091, 94404051, 94404051, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4199186, 4199186, 3053749, 4199186, 4199186, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 122726252, 122726252, 133663588, 122726252, 122726252, 170456466, 114150348, 214300521, 214300521, 214300521, 214300521, 114150348, 114150348, 114150348, 114150348, 78281351, 137165290, 133283254, 161133485, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3191809, 3191809, 2912984, 3191809, 3191809, 2229916, 3438806, 1744178, 1744178, 1744178, 1744178, 3438806, 3438806, 3438806, 3438806, 5111815, 2836101, 2921334, 2385142, 2169861]⟩,
⟨49888,100527658717,12918334439,0,0,0,0,[117435739, 117435739, 117435739, 117435739, 117435739, 126630302, 126630302, 138149816, 126630302, 126630302, 191740693, 116361187, 218204570, 170456466, 218204570, 218204570, 116361187, 116361187, 116361187, 116361187, 79376470, 137178570, 134008034, 161345893, 176112614],[3339910, 3339910, 3339910, 3339910, 3339910, 3082521, 3082521, 2814485, 3082521, 3082521, 1972894, 3369991, 1712035, 2229916, 1712035, 1712035, 3369991, 3369991, 3369991, 3369991, 5036075, 2835810, 2905421, 2381606, 2161614]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113417004, 113417004, 113417004, 113417004, 113417004, 123841372, 123841372, 133784840, 123841373, 123841372, 170456466, 114210102, 214529786, 214529786, 214529786, 214529786, 114210102, 114210102, 114210102, 114210102, 78594152, 137165290, 133302843, 161194155, 175448167],[3464299, 3464299, 3464299, 3464299, 3464299, 3160593, 3160593, 2910322, 3160593, 3160593, 2229916, 3436728, 1742291, 1742291, 1742291, 1742291, 3436728, 3436728, 3436728, 3436728, 5090181, 2836101, 2920904, 2384132, 2169638]⟩,
⟨58946,100607576903,18624902417,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920450, 194744355, 116914072, 170456466, 219608864, 219608864, 170456466, 116914072, 116914072, 116914072, 116914072, 80335310, 137244902, 134189286, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 1936623, 3354514, 2229916, 1700472, 1700472, 2229916, 3354514, 3354514, 3354514, 3354514, 4969761, 2834353, 2901442, 2378509, 2159552]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111261206, 111261206, 111261206, 111261206, 111261206, 122345288, 122345288, 141929096, 122345288, 122345288, 187975366, 116246879, 213919557, 213919557, 170456466, 213919557, 116246879, 116246879, 116246879, 116246879, 78174488, 137165290, 134618601, 161112758, 176687904],[3539242, 3539242, 3539242, 3539242, 3539242, 3202474, 3202474, 2731508, 3202474, 3202474, 2018363, 3373191, 1747315, 1747315, 2229916, 1747315, 3373191, 3373191, 3373191, 3373191, 5119205, 2836101, 2892016, 2385487, 2154667]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 197088276, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 137165291, 133283254, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2836101, 2921334, 2376093, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 214417546, 170456466, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 137165291, 133283254, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 1976885, 3438806, 1743215, 2229916, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5043371, 2836101, 2921334, 2381946, 2169861]⟩,
⟨48940,102783157975,12822947721,0,0,0,0,[128380567, 128380567, 128380567, 128380567, 128380567, 134225813, 134225813, 145003068, 134225813, 134225813, 198415019, 119738509, 224914226, 224914226, 224914226, 224914226, 119738509, 119738509, 119738509, 119738509, 81507074, 139050617, 135115222, 161759142, 177155831],[3033524, 3033524, 3033524, 3033524, 3033524, 2900640, 2900640, 2664016, 2900640, 2900640, 1892297, 3275447, 1656791, 1656791, 1656791, 1656791, 3275447, 3275447, 3275447, 3275447, 4899417, 2794707, 2881112, 2374725, 2149017]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 81083546, 137165291, 133283254, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2229916, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4924602, 2836101, 2921334, 2376093, 2169861]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 142267070, 142267070, 170456466, 142267070, 142267070, 205481032, 127072654, 233841338, 233841338, 233841338, 233841338, 127072654, 127072654, 127072654, 127072654, 83762713, 139444857, 139227386, 162196643, 177584982],[2774572, 2774572, 2774572, 2774572, 2774572, 2724087, 2724087, 2229916, 2724087, 2724087, 1816793, 3070138, 1583290, 1583290, 1583290, 1583290, 3070138, 3070138, 3070138, 3070138, 4765289, 2786051, 2790826, 2367441, 2143834]⟩,
⟨51867,100511658668,17564069159,0,0,0,0,[116775059, 116775059, 116775059, 116775059, 116775059, 126171801, 126171801, 136302384, 126171802, 126171802, 191337800, 115450762, 216860215, 216860215, 216860215, 216860215, 115450762, 115450762, 115450762, 115450762, 79247857, 137165290, 133709569, 161320947, 175831393],[3358405, 3358405, 3358405, 3358405, 3358405, 3095356, 3095356, 2855047, 3095356, 3095356, 1977759, 3395477, 1723103, 1723103, 1723103, 1723103, 3395477, 3395477, 3395477, 3395477, 5044970, 2836101, 2911974, 2382021, 2165010]⟩]
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg mn ≤ 116291488299692859 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 ![5000000000000,1490000000000,0,0] 116291488299692859 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_0_0_0 116291488299692859 ≤ 118666343840134694 := by decide +kernel
end p_19_1_0_0_0_v

namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![447127813428,0,0,368245456],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![792789569243,23155674228,500281555,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1670155373333,12021851756,13425106462,487757327],
![0,91534169324,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,183964175262,81309911913,1521310354],
![6702797411715,232326020540,0,0],
![0,0,0,0],
![41627048231650,630186659069,44873306738,0],
![17341332898281,216633268363,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1321590917337,100536561657,17816426148,511355948]
  | some i => match i.val with
    | 1 => ![440573235201,125602068872,17846440838,406453841]
    | 3 => ![440573235201,125602068872,17846440838,406453841]
    | 4 => ![440573235201,125602068872,17846440838,406453841]
    | 5 => ![1418286618277,100536561657,17816426148,474522881]
    | 7 => ![1483000539572,100626933086,18433499010,457508903]
    | 9 => ![1438377180115,100540479380,17833041435,467874507]
    | 10 => ![1529883263526,100717763973,18611549992,451370163]
    | 12 => ![1392669812053,100536561657,20867185892,484280855]
    | 13 => ![1821489303023,100536561657,17816426148,468239235]
    | 15 => ![1461524159117,100536561657,17816426148,468239235]
    | 16 => ![1614848349293,102681037709,19283061656,436045670]
    | 17 => ![1577940539124,100536561657,17816426148,468239235]
    | 18 => ![1750016754741,103283713734,21409371154,406833088]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999002, 70999002, 70999002, 70999002, 70999002, 93275975, 93275975, 126132647, 93275975, 93275975, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336738, 137165291, 133283254, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,125571151605,17841083007,135946600,2862858,100334165,3946129,[70999001, 70999001, 70999001, 70999001, 70999001, 93275975, 93275975, 126132647, 93275975, 93275975, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 137165290, 133283254, 159592557, 175429710],[5654708, 5654708, 5654708, 5654708, 5654708, 4256152, 4256152, 3096452, 4256152, 4256152, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[113435673, 113435673, 113435673, 113435673, 113435673, 122726252, 122726252, 133663588, 122726252, 122726252, 170456466, 114150348, 214417546, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 78597786, 137165290, 133283254, 161194860, 175429710],[3463650, 3463650, 3463650, 3463650, 3463650, 3191809, 3191809, 2912984, 3191809, 3191809, 2229916, 3438806, 1743215, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 5089930, 2836101, 2921334, 2384120, 2169861]⟩,
⟨49888,100602008413,12902226716,0,0,0,0,[118611540, 118611540, 118611540, 118611540, 118611540, 126318210, 126318210, 138166689, 126318210, 126318210, 192457714, 116369503, 218585957, 170456466, 218585957, 218585957, 116369503, 116369503, 116369503, 116369503, 79605360, 137240280, 134010760, 161390288, 176115182],[3306995, 3306995, 3306995, 3306995, 3306995, 3091257, 3091257, 2814115, 3091257, 3091257, 1964235, 3369758, 1708895, 2229916, 1708895, 1708895, 3369758, 3369758, 3369758, 3369758, 5020245, 2834455, 2905361, 2380866, 2161583]⟩,
⟨53272,100515575451,15982313507,0,0,0,0,[115042516, 115042516, 115042516, 115042516, 115042516, 123841372, 123841372, 133784840, 123841372, 123841372, 190281268, 114210102, 214529786, 214529786, 170456466, 170456466, 114210102, 114210102, 114210102, 114210102, 78910587, 137168541, 133302843, 161255531, 175448167],[3407791, 3407791, 3407791, 3407791, 3407791, 3160593, 3160593, 2910322, 3160593, 3160593, 1990518, 3436728, 1742291, 1742291, 2229916, 2229916, 3436728, 3436728, 3436728, 3436728, 5068296, 2836030, 2920904, 2383110, 2169638]⟩,
⟨58946,100692817506,18606037935,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 128920450, 128920450, 139271728, 128920451, 128920451, 170456466, 116914072, 170456466, 219608864, 219608864, 219608864, 116914072, 116914072, 116914072, 116914072, 80335310, 137315651, 134189286, 161531868, 176283394],[3202027, 3202027, 3202027, 3202027, 3202027, 3018411, 3018411, 2789852, 3018411, 3018411, 2229916, 3354514, 2229916, 1700472, 1700472, 1700472, 3354514, 3354514, 3354514, 3354514, 4969761, 2832800, 2901442, 2378509, 2159552]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[111386791, 111386791, 111386791, 111386791, 111386791, 121304366, 121304366, 155928888, 121304366, 121304366, 188051950, 116294240, 170456466, 170456466, 214006711, 214006711, 116294240, 116294240, 116294240, 116294240, 78198935, 137165290, 136880360, 161117500, 176691829],[3534876, 3534876, 3534876, 3534876, 3534876, 3231613, 3231613, 2471798, 3231613, 3231613, 2017438, 3371865, 2229916, 2229916, 1746597, 1746597, 3371865, 3371865, 3371865, 3371865, 5117515, 2836101, 2842357, 2385408, 2154620]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729132, 123729132, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 84875520, 137165290, 133283254, 162412482, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4699117, 2836101, 2921334, 2363847, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 123729132, 123729132, 133663588, 123729132, 123729132, 191410230, 114150348, 170456466, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 79270978, 137165290, 133283254, 161325432, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3163735, 3163735, 2912984, 3163735, 3163735, 1976885, 3438806, 2229916, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 5043371, 2836101, 2921334, 2381946, 2169861]⟩,
⟨48940,102655620169,12849476990,0,0,0,0,[129156840, 129156840, 129156840, 129156840, 129156840, 133636456, 133636456, 144366390, 133636456, 133636456, 198888403, 119424751, 224324870, 224324870, 224324870, 224324870, 119424751, 119424751, 119424751, 119424751, 81658189, 138944761, 135012362, 161788452, 177058914],[3011933, 3011933, 3011933, 3011933, 3011933, 2913580, 2913580, 2677995, 2913580, 2913580, 1886580, 3284230, 1661644, 1661644, 1661644, 1661644, 3284230, 3284230, 3284230, 3284230, 4890432, 2797031, 2883370, 2374237, 2150187]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 123729132, 123729132, 133663588, 123729133, 123729133, 197088276, 114150348, 170456466, 214417546, 214417546, 170456466, 114150348, 114150348, 114150348, 114150348, 81083546, 137165290, 133283254, 161676995, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3163735, 3163735, 2912984, 3163735, 3163735, 1908318, 3438806, 2229916, 1743215, 1743215, 2229916, 3438806, 3438806, 3438806, 3438806, 4924602, 2836101, 2921334, 2376093, 2169861]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 141138994, 141138994, 159885493, 141138994, 141138994, 205481032, 127072654, 233841338, 233841338, 233841338, 170456466, 127072654, 127072654, 127072654, 127072654, 83762713, 139444857, 137519576, 162196643, 177584982],[2774572, 2774572, 2774572, 2774572, 2774572, 2748855, 2748855, 2405921, 2748855, 2748855, 1816793, 3070138, 1583290, 1583290, 1583290, 2229916, 3070138, 3070138, 3070138, 3070138, 4765289, 2786051, 2828322, 2367441, 2143834]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[105701877, 105701877, 105701877, 105701877, 105701877, 117359139, 117359139, 133663588, 117359139, 117359139, 184585201, 114150348, 210061484, 210061484, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 77092266, 137165290, 133283254, 160902851, 175429710],[3732503, 3732503, 3732503, 3732503, 3732503, 3342055, 3342055, 2912984, 3342055, 3342055, 2059302, 3438806, 1779080, 1779080, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 5194053, 2836101, 2921334, 2388982, 2169861]⟩]
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg mn ≤ 115841201522881300 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 ![5000000000000,1490000000000,0,0] 115841201522881300 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_1_0_0 115841201522881300 ≤ 118187456054306665 := by decide +kernel
end p_19_1_1_0_0_v

namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![741504448177,0,0,291861430],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![531226293172,13553552057,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1637342014657,103374818762,12609045494,0],
![0,0,0,509265392],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1166901119408,199580228930,0,432384880],
![9771123378534,271930575320,86791397362,830765883],
![0,0,0,137837362],
![40830829859250,557097259924,21775596405,0],
![18056788425802,234502059060,24338241910,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1891302865927,111502783733,19932413319,429764875]
  | some i => match i.val with
    | 1 => ![440573356397,119769339691,19162783360,406453821]
    | 3 => ![440573356397,119769339691,19162783360,406453821]
    | 4 => ![440573356397,119769339691,19162783360,406453821]
    | 5 => ![1844331396600,110319886143,19132768942,446730642]
    | 7 => ![1867170747049,110319886143,19132768942,446730642]
    | 9 => ![1699940461789,110319886143,21264071410,477166696]
    | 10 => ![2018200471945,110319886143,19132768942,446730642]
    | 12 => ![1930192108925,111403025998,21767908542,421512438]
    | 13 => ![2434545088218,110319886143,19132768942,446730642]
    | 15 => ![1948989014581,110319886143,19132768942,446730642]
    | 16 => ![2219804799293,114262016023,22604615512,373793484]
    | 17 => ![2102605932035,110319886143,19132768942,446730642]
    | 18 => ![2480424132925,116096562095,26382780325,354900608]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493194, 78493194, 78493194, 78493194, 78493194, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063221, 185978320, 185978320, 185978320, 185978320, 101063221, 101063221, 101063221, 101063221, 70336739, 143815982, 139745719, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336739, 143815982, 139745719, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨66736,119739821943,19157109683,135946600,2862858,100334165,3946129,[78493193, 78493193, 78493193, 78493193, 78493193, 95097288, 95097288, 113768089, 95097288, 95097288, 163422846, 101063220, 185978320, 185978320, 185978320, 185978320, 101063220, 101063220, 101063220, 101063220, 70336738, 143815982, 139745719, 166454040, 182896826],[5097163, 5097163, 5097163, 5097163, 5097163, 4167465, 4167465, 3452094, 4167465, 4167465, 2347025, 3915315, 2042479, 2042479, 2042479, 2042479, 3915315, 3915315, 3915315, 3915315, 5707418, 2690080, 2779446, 2296556, 2079690]⟩,
⟨53888,110292635720,12903803322,0,0,0,0,[122468680, 122468680, 122468680, 122468680, 122468680, 128920450, 128920450, 139618808, 128920450, 128920450, 195723311, 114150348, 214417546, 170456466, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 80647816, 143815982, 139745719, 168453964, 182896826],[3199020, 3199020, 3199020, 3199020, 3199020, 3018411, 3018411, 2782232, 3018411, 3018411, 1924801, 3438806, 1743215, 2229916, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 4950512, 2690080, 2779446, 2263257, 2079690]⟩,
⟨49888,110292635720,10802770355,0,0,0,0,[123985280, 123985281, 123985281, 123985281, 123985281, 128920451, 128920451, 139618808, 128920451, 128920450, 170456466, 114150348, 214417546, 214417546, 170456466, 214417546, 114150348, 114150348, 114150348, 114150348, 81003419, 143815982, 139745719, 168522936, 182896826],[3156564, 3156564, 3156564, 3156564, 3156564, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 1743215, 1743215, 2229916, 1743215, 3438806, 3438806, 3438806, 3438806, 4929367, 2690080, 2779446, 2262109, 2079690]⟩,
⟨53272,110292635720,13921183009,0,0,0,0,[112880710, 112880710, 112880710, 112880710, 112880710, 123841372, 123841372, 148155606, 123841372, 123841372, 188680844, 116683158, 214722404, 170456466, 214722404, 170456466, 116683158, 116683158, 116683158, 116683158, 78399693, 143815982, 142258799, 168017921, 184191172],[3482942, 3482942, 3482942, 3482942, 3482942, 3160593, 3160593, 2601222, 3160593, 3160593, 2009844, 3360978, 1740705, 2229916, 1740705, 2229916, 3360978, 3360978, 3360978, 3360978, 5103630, 2690080, 2724269, 2270517, 2064060]⟩,
⟨58946,110292635720,16481515181,0,0,0,0,[134014069, 134014069, 134014069, 134014069, 134014069, 128920450, 128920451, 139618808, 128920451, 128920451, 204203522, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 83354902, 143815982, 139745719, 168979027, 182896826],[2905289, 2905289, 2905289, 2905289, 2905289, 3018411, 3018411, 2782232, 3018411, 3018411, 1827311, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4789539, 2690080, 2779446, 2254515, 2079690]⟩,
⟨51784,111375515684,11035165585,0,0,0,0,[128170048, 128170048, 128170048, 128170048, 128170048, 136621534, 136621534, 158850987, 136621534, 136621534, 199911027, 123628077, 227502566, 227502566, 227502566, 227502566, 123628077, 123628077, 123628077, 123628077, 81984635, 145137147, 142852804, 168713252, 184766663],[3039417, 3039417, 3039417, 3039417, 3039417, 2848040, 2848040, 2423145, 2848040, 2848040, 1874231, 3166564, 1635480, 1635480, 1635480, 1635480, 3166564, 3166564, 3166564, 3166564, 4871020, 2661072, 2711227, 2258940, 2057110]⟩,
⟨46746,110292635720,8753451797,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 170456466, 214417546, 170456466, 170456466, 114150348, 114150348, 114150348, 114150348, 89837253, 143815982, 139745719, 170236336, 182896826],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 2229916, 1743215, 2229916, 2229916, 3438806, 3438806, 3438806, 3438806, 4429802, 2690080, 2779446, 2233581, 2079690]⟩,
⟨49416,110292635720,10636322337,0,0,0,0,[129418232, 129418232, 129418232, 129418232, 129418232, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150348, 214417546, 214417546, 214417546, 214417546, 114150348, 114150348, 114150348, 114150348, 82277301, 143815982, 139745719, 168770017, 182896826],[3006194, 3006194, 3006194, 3006194, 3006194, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438806, 1743215, 1743215, 1743215, 1743215, 3438806, 3438806, 3438806, 3438806, 4853617, 2690080, 2779446, 2257995, 2079690]⟩,
⟨48940,114233819716,10441083929,0,0,0,0,[147401144, 147401144, 147401144, 147401144, 147401144, 152696561, 152696561, 164956868, 152696561, 152696561, 214036472, 126637090, 237872372, 237872372, 237872372, 237872372, 126637090, 126637090, 126637090, 126637090, 86493813, 147967336, 143839250, 169587847, 185490521],[2613783, 2613783, 2613783, 2613783, 2613783, 2525616, 2525616, 2321484, 2525616, 2525616, 1746352, 3082331, 1550101, 1550101, 1550101, 1550101, 3082331, 3082331, 3082331, 3082331, 4602888, 2604356, 2689569, 2244378, 2048369]⟩,
⟨54848,110292635720,13445255214,0,0,0,0,[139618808, 139618808, 139618808, 139618808, 139618808, 128920451, 128920451, 139618808, 128920451, 128920451, 170456466, 114150349, 170456466, 214417546, 214417546, 170456466, 114150349, 114150349, 114150349, 114150349, 84669064, 143815983, 139745719, 169233921, 182896826],[2782232, 2782232, 2782232, 2782232, 2782232, 3018411, 3018411, 2782232, 3018411, 3018411, 2229916, 3438805, 2229916, 1743215, 1743215, 2229916, 3438805, 3438805, 3438805, 3438805, 4711394, 2690080, 2779446, 2250271, 2079690]⟩,
⟨50132,116067925602,9523227038,0,0,0,0,[164706982, 164706982, 164706982, 164706982, 164706982, 160365071, 160365071, 192528096, 160365071, 160365071, 226747795, 140224350, 202924354, 258043321, 258043321, 250671240, 140224350, 140224350, 140224350, 140224350, 90551571, 149329403, 148293564, 170374885, 186141913],[2325644, 2325644, 2325644, 2325644, 2325644, 2397936, 2397936, 1963386, 2397936, 2397936, 1641695, 2768937, 1837843, 1406955, 1406955, 1444722, 2768937, 2768937, 2768937, 2768937, 4393730, 2581678, 2598925, 2231274, 2040503]⟩,
⟨57995,111475249482,19926543418,0,0,0,0,[125587704, 125587703, 125587704, 125587704, 125587704, 134462985, 134462985, 145259284, 134462985, 134462985, 198014267, 116930007, 170456466, 170456466, 219638797, 219638797, 116930007, 116930007, 116930007, 116930007, 81379144, 144753780, 140656975, 168595812, 183755431],[3111707, 3111707, 3111707, 3111707, 3111707, 2895432, 2895432, 2658391, 2895432, 2895432, 1897136, 3354068, 2229916, 2229916, 1700226, 1700226, 3354068, 3354068, 3354068, 3354068, 4907025, 2669489, 2759438, 2260896, 2069322]⟩]
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg mn ≤ 124070274969770195 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 ![5000000000000,1490000000000,0,0] 124070274969770195 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_0_0_0_0 124070274969770195 ≤ 126516961241053394 := by decide +kernel
end p_1_0_0_0_0_v

namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![471876301982,0,0,346662309],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![377016288250,0,0,10839373],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1984335387745,115434721757,9903553598,481915726],
![0,0,2914977007,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,380155786192,79044146312,1557995943],
![4975917666356,0,0,0],
![41617322543063,0,0,0],
![0,679051673479,19770943414,0],
![16794677047302,203316129363,23249918354,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1563398610833,121507086261,23161075185,428400577]
  | some i => match i.val with
    | 1 => ![440573141267,125213335805,17934170930,406453761]
    | 3 => ![415824980403,125213335805,17934170930,430989331]
    | 4 => ![415824980403,125213335805,17934170930,430989331]
    | 5 => ![1397962799896,112400069403,17904156766,498661657]
    | 7 => ![1405867760952,112400069403,17904156766,498661657]
    | 9 => ![1302272107200,112400069403,17904156766,518714888]
    | 10 => ![1529883460298,112856219146,17904156766,498661657]
    | 12 => ![1330675593902,112461014639,18900848915,507895457]
    | 13 => ![1821384528588,112400069403,17904156766,498661657]
    | 15 => ![1461524024750,112400069403,17904156766,498661657]
    | 16 => ![1584564187263,115406091212,19629135046,460789369]
    | 17 => ![1577940735897,112400069403,17904156766,498661657]
    | 18 => ![1673212559857,114174752318,21087250887,435004628]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,125182511811,17928792049,135946600,2862858,100334165,3946129,[72978406, 72978406, 72978406, 72978406, 72978406, 87164023, 87164023, 96783476, 87164023, 87164023, 159674854, 98745404, 207533203, 207533203, 207533203, 207533203, 98745404, 98745404, 98745404, 98745404, 70722064, 133179726, 129410489, 154422962, 169722927],[5497168, 5497168, 5497168, 5497168, 5497168, 4564795, 4564795, 4096199, 4564795, 4564795, 2409428, 4013278, 1799897, 1799897, 1799897, 1799897, 4013278, 4013278, 4013278, 4013278, 5676750, 2923607, 3006364, 2496871, 2242129]⟩,
⟨66736,125182511811,17928792049,128310011,3035499,94698049,4184339,[70999001, 70999001, 70999001, 70999001, 70999001, 85491098, 85491098, 94925927, 85491098, 85491098, 158467783, 97998933, 207533203, 207533203, 207533203, 170456466, 97998932, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 2429526, 4044827, 1799897, 1799897, 1799897, 2229916, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,125182511811,17928792049,128310011,3035499,94698049,4184339,[70999002, 70999002, 70999002, 70999002, 70999002, 85491098, 85491098, 94925927, 85491098, 85491098, 158467783, 97998933, 202924354, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5654708, 5654708, 5654708, 5654708, 5654708, 4662513, 4662513, 4174708, 4662513, 4662513, 2429526, 4044827, 1837843, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,112372319856,12442457946,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 114043261, 114043261, 130652986, 114043261, 114043261, 183355064, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78281351, 133179726, 129410489, 155889152, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3442528, 3442528, 2979084, 3442528, 3442528, 2074156, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5111815, 2923607, 3006364, 2472460, 2242129]⟩,
⟨49888,112372319856,10352210660,0,0,0,0,[112442384, 112442384, 112442384, 112442384, 112442384, 114043261, 114043261, 130652986, 114043261, 114043261, 183740604, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78404425, 133179726, 129410489, 155913024, 169722927],[3498180, 3498180, 3498180, 3498180, 3498180, 3442528, 3442528, 2979084, 3442528, 3442528, 2069501, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5103303, 2923607, 3006364, 2472062, 2242129]⟩,
⟨53272,112372319856,13482758750,0,0,0,0,[104156719, 104156719, 104156719, 104156719, 104156719, 113514862, 113514862, 126042404, 113514862, 113514862, 178687876, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 76791474, 133179726, 129410489, 155600178, 169722927],[3786218, 3786218, 3786218, 3786218, 3786218, 3460897, 3460897, 3098978, 3460897, 3460897, 2130516, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5214856, 2923607, 3006364, 2477271, 2242129]⟩,
⟨58946,112828360149,15920337446,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 118593940, 118593941, 130652986, 118593941, 118593941, 170456466, 110485302, 207533203, 170456466, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80335310, 133179726, 129410489, 156287536, 169722927],[3202027, 3202027, 3202027, 3202027, 3202027, 3307488, 3307488, 2979084, 3307488, 3307488, 2229916, 3566215, 1799897, 2229916, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4969761, 2923607, 3006364, 2465826, 2242129]⟩,
⟨51784,112433250468,10799162422,0,0,0,0,[106428454, 106428454, 106428454, 106428454, 106428454, 115434855, 115434855, 128174287, 115434855, 115434855, 180073216, 111360067, 214265996, 214265996, 214265996, 214265996, 111360067, 111360067, 111360067, 111360067, 77233707, 133222167, 130585552, 155685953, 170830097],[3707245, 3707245, 3707245, 3707245, 3707245, 3395922, 3395922, 3039299, 3395922, 3395922, 2113787, 3535805, 1744463, 1744463, 1744463, 1744463, 3535805, 3535805, 3535805, 3535805, 5184271, 2922676, 2980565, 2475843, 2225404]⟩,
⟨46746,112372319856,8305092200,0,0,0,0,[130652986, 130652986, 130652986, 130652986, 130652986, 114043261, 114043261, 130652986, 114043261, 114043261, 202924354, 110485302, 207533203, 202924354, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 84873887, 133179726, 129410489, 157167833, 169722927],[2979084, 2979084, 2979084, 2979084, 2979084, 3442528, 3442528, 2979084, 3442528, 3442528, 1837843, 3566215, 1799897, 1837843, 1837843, 1799897, 3566215, 3566215, 3566215, 3566215, 4699214, 2923607, 3006364, 2451170, 2242129]⟩,
⟨49416,112372319856,10188360245,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 114043261, 114043261, 130652986, 114043261, 114043261, 186455166, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 79270978, 133179726, 129410489, 156081099, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3442528, 3442528, 2979084, 3442528, 3442528, 2036720, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5043371, 2923607, 3006364, 2469264, 2242129]⟩,
⟨48940,115377620392,10203160787,0,0,0,0,[126734677, 126734677, 126734677, 126734677, 126734677, 132596977, 132596977, 143243449, 132596977, 132596977, 170456466, 116689955, 219187888, 219187888, 219187888, 219187888, 116689955, 116689955, 116689955, 116689955, 81186672, 135273044, 131444561, 156452665, 171464666],[3079599, 3079599, 3079599, 3079599, 3079599, 2936402, 2936402, 2702650, 2936402, 2936402, 2229916, 3360787, 1703939, 1703939, 1703939, 1703939, 3360787, 3360787, 3360787, 3360787, 4918470, 2877647, 2961704, 2463077, 2217741]⟩,
⟨54848,112372319856,12981946865,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 114043261, 114043261, 130652986, 114043261, 114043261, 192133213, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 81083546, 133179726, 129410489, 156432663, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3442528, 3442528, 2979084, 3442528, 3442528, 1968154, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4924602, 2923607, 3006364, 2463410, 2242129]⟩,
⟨50132,114146576949,9942289339,0,0,0,0,[133824830, 133824830, 133824830, 133824830, 133824830, 129133696, 129133696, 153884100, 129133696, 129133696, 170456466, 121691772, 202924354, 202924354, 202924354, 229037679, 121691772, 121691772, 121691772, 121691772, 82566896, 134415571, 133163629, 156720371, 171686234],[2909444, 2909444, 2909444, 2909444, 2909444, 3012441, 3012441, 2505843, 3012441, 3012441, 2229916, 3220768, 1837843, 1837843, 1837843, 1622841, 3220768, 3220768, 3220768, 3220768, 4836397, 2896473, 2923961, 2458620, 2215066]⟩,
⟨65075,121477151554,23154391651,0,0,0,0,[125041835, 125041835, 125041835, 125041835, 125041835, 131166245, 131166245, 145641800, 131166245, 131166246, 170456466, 118379534, 242842133, 202924354, 242842133, 242842133, 118379534, 118379534, 118379534, 118379534, 80857131, 139521622, 135572897, 156388747, 171411765],[3126988, 3126988, 3126988, 3126988, 3126988, 2967815, 2967815, 2649992, 2967815, 2967815, 2229916, 3313490, 1509183, 1837843, 1509183, 1509183, 3313490, 3313490, 3313490, 3313490, 4938065, 2784366, 2871063, 2464141, 2218380]⟩]
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg mn ≤ 117214000834494073 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 ![5000000000000,1490000000000,0,0] 117214000834494073 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_22_16_0_0_0 117214000834494073 ≤ 119743676918825062 := by decide +kernel
end p_22_16_0_0_0_v

namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489506093515,0,0,331287375],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264828727826,11891661659,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054144668082,115406567847,8751105203,487715275],
![0,0,4676956677,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385989,183251369518,79044146312,1456059877],
![4975917666356,196904416675,0,0],
![41617322543063,0,0,101936066],
![0,679056211769,19059539396,0],
![16794677047302,203311591073,23961322372,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1344051687155,100536561657,17294625492,536702725]
  | some i => match i.val with
    | 1 => ![440573468958,127914176041,17324639655,406453743]
    | 3 => ![440573468958,127914176041,17324639655,406453743]
    | 4 => ![440573468958,127914176041,17324639655,406453743]
    | 5 => ![1397962846028,100536561657,17294625492,517953138]
    | 7 => ![1446317815996,100598567898,18045924160,501631926]
    | 9 => ![1414459551368,100536561657,17294625492,512215874]
    | 10 => ![1529883506430,101305236428,18481537258,478232473]
    | 12 => ![1403488753417,100536561657,20636338760,516031341]
    | 13 => ![1577940450889,100536561657,17294625492,503701480]
    | 15 => ![1461524070882,100536561657,17294625492,503701480]
    | 16 => ![1624720636329,103348719457,18908335425,468272019]
    | 17 => ![1577940450889,100536561657,17294625492,503701480]
    | 18 => ![1750016737229,103283713734,22977876675,430682254]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 133179726, 129410489, 154348225, 169722927],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 181288125, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77621535, 133179726, 129410489, 155761175, 169722927],[3520158, 3520158, 3520158, 3520158, 3520158, 3499663, 3499663, 3133639, 3499663, 3499663, 2099116, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5157448, 2923607, 3006364, 2474590, 2242129]⟩,
⟨49888,100573650031,12908370507,0,0,0,0,[115677619, 115677619, 115677619, 115677619, 115677619, 115668386, 115668386, 128433591, 115668386, 115668386, 170456466, 113187170, 202924354, 212608332, 212608332, 212608332, 113187170, 113187170, 113187170, 113187170, 78374405, 133222906, 130296243, 155907201, 170557503],[3389127, 3389127, 3389127, 3389127, 3389127, 3389385, 3389385, 3032040, 3389385, 3389385, 2229916, 3472289, 1837843, 1758111, 1758111, 1758111, 3472289, 3472289, 3472289, 3472289, 5105379, 2922659, 2986917, 2472159, 2228696]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 182092722, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 77878382, 133179726, 129410489, 155810993, 169722927],[3474291, 3474291, 3474291, 3474291, 3474291, 3460897, 3460897, 3098978, 3460897, 3460897, 2089400, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5139684, 2923607, 3006364, 2473761, 2242129]⟩,
⟨58946,101280149002,18476056397,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134672143, 121317173, 121317173, 187722353, 114657999, 215371105, 215371105, 202924354, 202924354, 114657999, 114657999, 114657999, 114657999, 79675494, 133715012, 130778425, 156159559, 171011826],[3202027, 3202027, 3202027, 3202027, 3202027, 3231255, 3231255, 2890840, 3231255, 3231255, 2021418, 3421158, 1735364, 1735364, 1837843, 1837843, 3421158, 3421158, 3421158, 3421158, 5015394, 2911855, 2976330, 2467957, 2223210]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[112252109, 112252109, 112252109, 112252109, 112252109, 112773262, 112773262, 125218960, 112773262, 112773262, 181557632, 112278053, 230109174, 230109174, 230109174, 230109174, 112278053, 112278053, 112278053, 112278053, 77707568, 133179726, 133350635, 155777862, 170906166],[3504795, 3504795, 3504795, 3504795, 3504795, 3486678, 3486678, 3122029, 3486678, 3486678, 2095862, 3503893, 1614019, 1614019, 1614019, 1614019, 3503893, 3503893, 3503893, 3503893, 5151498, 2923607, 2919855, 2474312, 2224486]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 170456466, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 133179726, 129410489, 156304685, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403342, 3403342, 3094429, 3403342, 3403342, 1993114, 3566215, 2229916, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4963837, 2923607, 3006364, 2465541, 2242129]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115170480, 115170480, 126204920, 115170480, 115170480, 170456466, 110485302, 207533203, 207533203, 207533203, 202924354, 110485302, 110485302, 110485302, 110485302, 78611162, 133179726, 129410489, 155953122, 169722927],[3355080, 3355080, 3355080, 3355080, 3355080, 3403342, 3403342, 3094429, 3403342, 3403342, 2229916, 3566215, 1799897, 1799897, 1799897, 1837843, 3566215, 3566215, 3566215, 3566215, 5089005, 2923607, 3006364, 2471394, 2242129]⟩,
⟨48940,103323141712,12710625155,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 170456466, 116289805, 218436255, 202924354, 218436255, 218436255, 116289805, 116289805, 116289805, 116289805, 81152077, 135138042, 131313380, 156445955, 171459113],[2994598, 2994598, 2994598, 2994598, 2994598, 3051795, 3051795, 2818139, 3051795, 3051795, 2229916, 3371989, 1710127, 1837843, 1710127, 1710127, 3371989, 3371989, 3371989, 3371989, 4920527, 2880611, 2964585, 2463189, 2217808]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 133179726, 129410489, 156304685, 169722927],[3094429, 3094429, 3094429, 3094429, 3094429, 3403342, 3403342, 3094429, 3403342, 3403342, 1993114, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4963837, 2923607, 3006364, 2465541, 2242129]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 133800756, 133800756, 151228333, 133800756, 133800756, 198459029, 122730139, 245926580, 202924354, 245926580, 245926580, 122730139, 122730139, 122730139, 122730139, 83102897, 135092773, 136111220, 156824334, 171772278],[2774572, 2774572, 2774572, 2774572, 2774572, 2909972, 2909972, 2550061, 2909972, 2909972, 1891765, 3191701, 1483787, 1837843, 1483787, 1483787, 3191701, 3191701, 3191701, 3191701, 4804524, 2881605, 2859244, 2456889, 2214027]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[107498308, 107498308, 107498308, 107498308, 107498308, 108755513, 108755513, 120757810, 108755513, 108755513, 178658690, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 76782157, 133179726, 129410489, 155598370, 169722927],[3670053, 3670053, 3670053, 3670053, 3670053, 3626348, 3626348, 3246913, 3626348, 3626348, 2130868, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5215500, 2923607, 3006364, 2477301, 2242129]⟩]
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg mn ≤ 111476053518921351 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 ![5000000000000,1490000000000,0,0] 111476053518921351 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_17_1_0_0 111476053518921351 ≤ 113822308050346716 := by decide +kernel
end p_23_17_1_0_0_v

namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489506093514,0,0,331287375],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264828727826,11891661659,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2054144668082,115406567847,8751105203,487715275],
![0,0,4676956677,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,183251369518,82329039233,1377323340],
![6702797411715,232452292086,0,0],
![41627048231650,0,0,108567031],
![0,630337715769,20097013652,0],
![17341332898281,216482211664,24776293087,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1344051821520,100536561657,17294624965,536702725]
  | some i => match i.val with
    | 1 => ![440573235201,127914176041,17324639655,406453743]
    | 3 => ![440573235201,127914176041,17324639655,406453743]
    | 4 => ![440573235201,127914176041,17324639655,406453743]
    | 5 => ![1397962980393,100536561657,17294624965,517953138]
    | 7 => ![1446317619222,100598567898,18045924533,501631926]
    | 9 => ![1414459354593,100536561657,17294624965,512215874]
    | 10 => ![1529883309656,101305236428,18481537258,478232264]
    | 12 => ![1403488704469,100536561657,20587063339,516031341]
    | 13 => ![1577940585254,100536561657,17294624965,503701271]
    | 15 => ![1461524205247,100536561657,17294624965,503701271]
    | 16 => ![1624720402571,102896566871,18908345944,468271810]
    | 17 => ![1577940585254,100536561657,17294624965,503701271]
    | 18 => ![1750016866507,103283713734,22520600093,430682355]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946600,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772198, 80772198, 89686247, 80772198, 80772198, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 137165291, 133283254, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,127882704001,17319407027,135946601,2862858,100334165,3946129,[74388450, 74388450, 74388450, 74388450, 74388450, 80772199, 80772199, 89686247, 80772199, 80772199, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[5384943, 5384943, 5384943, 5384943, 5384943, 4943116, 4943116, 4437427, 4943116, 4943116, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,100511658668,15073559997,0,0,0,0,[111810160, 111810160, 111810160, 111810160, 111810160, 112399742, 112399742, 124804219, 112399742, 112399742, 181288125, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 77621535, 137165291, 133283254, 161005508, 175429710],[3520158, 3520158, 3520158, 3520158, 3520158, 3499663, 3499663, 3133639, 3499663, 3499663, 2099116, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5157448, 2836101, 2921334, 2387273, 2169861]⟩,
⟨49888,100573650031,12908370507,0,0,0,0,[115677619, 115677619, 115677619, 115677619, 115677619, 115668386, 115668386, 128433591, 115668386, 115668386, 170456466, 113187170, 202924354, 212608332, 212608332, 212608332, 113187170, 113187170, 113187170, 113187170, 78374405, 137216743, 134169008, 161151533, 176264287],[3389127, 3389127, 3389127, 3389127, 3389127, 3389385, 3389385, 3032040, 3389385, 3389385, 2229916, 3472289, 1837843, 1758111, 1758111, 1758111, 3472289, 3472289, 3472289, 3472289, 5105379, 2834971, 2901887, 2384842, 2159783]⟩,
⟨53272,100511658668,15983139216,0,0,0,0,[113129570, 113129570, 113129570, 113129570, 113129570, 113514862, 113514862, 126042404, 113514862, 113514862, 182092722, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77878382, 137165290, 133283254, 161055325, 175429710],[3474291, 3474291, 3474291, 3474291, 3474291, 3460897, 3460897, 3098978, 3460897, 3460897, 2089400, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5139684, 2836101, 2921334, 2386444, 2169861]⟩,
⟨58946,101280149002,18476056397,0,0,0,0,[122361264, 122361264, 122361264, 122361264, 122361264, 121317173, 121317173, 134672143, 121317173, 121317173, 187722353, 114657999, 215371105, 215371105, 202924354, 202924354, 114657999, 114657999, 114657999, 114657999, 79675494, 137803131, 134651190, 161403891, 176718610],[3202027, 3202027, 3202027, 3202027, 3202027, 3231255, 3231255, 2890840, 3231255, 3231255, 2021418, 3421158, 1735364, 1735364, 1837843, 1837843, 3421158, 3421158, 3421158, 3421158, 5015394, 2822097, 2891300, 2380640, 2154296]⟩,
⟨51784,100511658668,13459123513,0,0,0,0,[112252109, 112252109, 112252109, 112252109, 112252109, 112773262, 112773262, 125218960, 112773262, 112773262, 181557632, 112278053, 229776223, 229776223, 229776223, 229776223, 112278053, 112278053, 112278053, 112278053, 77707568, 137165290, 137165290, 161022195, 176612949],[3504795, 3504795, 3504795, 3504795, 3504795, 3486678, 3486678, 3122029, 3486678, 3486678, 2095862, 3503893, 1616760, 1616760, 1616760, 1616760, 3503893, 3503893, 3503893, 3503893, 5151498, 2836101, 2836101, 2386995, 2155572]⟩,
⟨46746,100511658668,10862134961,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 170456466, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 137165290, 133283254, 161549018, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3403342, 3403342, 3094429, 3403342, 3403342, 1993114, 3566215, 2229916, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4963837, 2836101, 2921334, 2378224, 2169861]⟩,
⟨49416,100511658668,12743135994,0,0,0,0,[116893832, 116893832, 116893832, 116893832, 116893832, 115170480, 115170480, 126204920, 115170480, 115170480, 170456466, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78611162, 137165291, 133283254, 161197455, 175429710],[3355080, 3355080, 3355080, 3355080, 3355080, 3403342, 3403342, 3094429, 3403342, 3403342, 2229916, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5089005, 2836101, 2921334, 2384077, 2169861]⟩,
⟨48940,102871097617,12804655307,0,0,0,0,[129946410, 129946410, 129946410, 129946410, 129946410, 127727878, 127727878, 137983401, 127727878, 127727878, 170456466, 116289805, 218436255, 202924354, 218436255, 218436255, 116289805, 116289805, 116289805, 116289805, 81152077, 139123606, 135186145, 161690287, 177165896],[2994598, 2994598, 2994598, 2994598, 2994598, 3051795, 3051795, 2818139, 3051795, 3051795, 2229916, 3371989, 1710127, 1837843, 1710127, 1710127, 3371989, 3371989, 3371989, 3371989, 4920527, 2793105, 2879555, 2375872, 2148895]⟩,
⟨54848,100511658668,15624243960,0,0,0,0,[126204920, 126204920, 126204920, 126204920, 126204920, 115170480, 115170480, 126204920, 115170480, 115170480, 190066274, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 80423730, 137165290, 133283254, 161549018, 175429710],[3094429, 3094429, 3094429, 3094429, 3094429, 3403342, 3403342, 3094429, 3403342, 3403342, 1993114, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4963837, 2836101, 2921334, 2378224, 2169861]⟩,
⟨50132,103258151587,12317146485,0,0,0,0,[139967696, 139967696, 139967696, 139967696, 139967696, 133800756, 133800756, 151228333, 133800756, 133800756, 198459029, 122730139, 242837525, 202924354, 202924354, 242837525, 122730139, 122730139, 122730139, 122730139, 83102897, 139444857, 139444857, 162068666, 177479062],[2774572, 2774572, 2774572, 2774572, 2774572, 2909972, 2909972, 2550061, 2909972, 2909972, 1891765, 3191701, 1509221, 1837843, 1837843, 1509221, 3191701, 3191701, 3191701, 3191701, 4804524, 2786051, 2786051, 2369572, 2145113]⟩,
⟨45067,100511658668,12617369092,0,0,0,0,[107498308, 107498308, 107498308, 107498308, 107498308, 108755513, 108755513, 120757810, 108755513, 108755513, 178658690, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 76782157, 137165291, 133283254, 160842703, 175429710],[3670053, 3670053, 3670053, 3670053, 3670053, 3626348, 3626348, 3246913, 3626348, 3626348, 2130868, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5215500, 2836101, 2921334, 2389984, 2169861]⟩]
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg mn ≤ 113552015257570272 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 ![5000000000000,1490000000000,0,0] 113552015257570272 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_1_1_0_0 113552015257570272 ≤ 115898269788995637 := by decide +kernel
end p_23_1_1_0_0_v

namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![30135674928,0,0,545387722],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![136670244650,0,0,0],
![0,0,0,146720664],
![77678993246,22926359887,0,0],
![0,0,0,0],
![0,0,0,0],
![2392644327688,119013682908,6754637671,0],
![0,0,2481063064,432979735],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1439844634903,191268284864,82917860420,338027371],
![4975917666356,185069010567,0,929596177],
![41617322543063,0,0,140344923],
![0,680595425310,43020861768,0],
![16794677047302,201772377533,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![761345067381,90380119697,17613272529,611265256]
  | some i => match i.val with
    | 1 => ![440573468957,126502247276,17643286692,406961275]
    | 3 => ![440573468957,126502247276,17643286692,406961275]
    | 4 => ![440573468957,126502247276,17643286692,406961275]
    | 5 => ![757225692568,89959806933,17613272529,645698910]
    | 7 => ![894341191181,92863046701,19556228640,529297677]
    | 9 => ![729822247019,92712029040,17637520587,634883287]
    | 10 => ![828843075405,96845061257,19468612578,566138700]
    | 12 => ![688069297805,89758480415,19317358413,668235838]
    | 13 => ![1038884302855,91518490465,17613272529,561743830]
    | 15 => ![840644688223,91518490465,17613272529,561743830]
    | 16 => ![664563932462,90639178087,17613272529,688778341]
    | 17 => ![835421956748,91518490465,17638050159,561743830]
    | 18 => ![681729376589,89713239130,20481345559,673300133]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098202, 58098202, 58098202, 58098202, 58098202, 64916922, 64916922, 51418412, 73219290, 73219290, 150110424, 92830613, 181365739, 181365739, 181365739, 181365739, 92830613, 92830613, 92830613, 92830613, 70336739, 133179726, 129410489, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨66736,126471114018,17637977607,135946600,2862858,100334165,3946129,[58098201, 58098201, 58098201, 58098201, 58098201, 64916922, 64916922, 51418411, 73219290, 73219290, 150110424, 92830612, 181365739, 181365739, 181365739, 181365739, 92830612, 92830612, 92830612, 92830612, 70336738, 133179726, 129410489, 154348225, 169722927],[6951416, 6951416, 6951416, 6951416, 6951416, 6201591, 6201591, 7883552, 5477996, 5477996, 2568674, 4278642, 2098179, 2098179, 2098179, 2098179, 4278642, 4278642, 4278642, 4278642, 5707418, 2923607, 3006364, 2498116, 2242129]⟩,
⟨53888,89937441756,17419284519,0,0,0,0,[93462160, 93462160, 93462160, 93462160, 93462160, 91163937, 91163937, 72923522, 103842346, 103842346, 164084864, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 74797713, 133179726, 129410489, 155213470, 169722927],[4246750, 4246750, 4246750, 4246750, 4246750, 4362806, 4362806, 5501536, 3797856, 3797856, 2336002, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5352746, 2923607, 3006364, 2483710, 2242129]⟩,
⟨49888,92839984914,14583854653,0,0,0,0,[110385909, 110385909, 110385909, 110385909, 110385909, 110194924, 110194924, 83214991, 118497292, 118497292, 170772461, 103542993, 194492918, 194492918, 194492918, 194492918, 103542993, 103542993, 103542993, 103542993, 76932553, 135373172, 131701553, 155627541, 170781753],[3569670, 3569670, 3569670, 3569670, 3569670, 3576309, 3576309, 4797858, 3310193, 3310193, 2226100, 3810508, 1939659, 1939659, 1939659, 1939659, 3810508, 3810508, 3810508, 3810508, 5205099, 2875449, 2956062, 2476815, 2225988]⟩,
⟨53272,92689003488,17632255895,0,0,0,0,[90079828, 90079828, 90079828, 90079828, 90079828, 92611081, 92611081, 70866698, 100913450, 100913450, 162748300, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 74371049, 133179726, 129410489, 155130715, 169722927],[4417552, 4417552, 4417552, 4417552, 4417552, 4289728, 4289728, 5665238, 3921645, 3921645, 2358256, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5386328, 2923607, 3006364, 2485087, 2242129]⟩,
⟨58946,96821044016,19462894876,0,0,0,0,[102301664, 102301664, 102301664, 102301664, 102301664, 103194455, 103194455, 78298896, 111496824, 111496824, 167577887, 103130960, 193718965, 193718965, 193718965, 193718965, 103130960, 103130960, 103130960, 103130960, 75912769, 135398510, 131566476, 155429745, 170618047],[3862973, 3862973, 3862973, 3862973, 3862973, 3825239, 3825239, 5110601, 3531051, 3531051, 2277844, 3827922, 1949005, 1949005, 1949005, 1949005, 3827922, 3827922, 3827922, 3827922, 5275628, 2874892, 2959028, 2480109, 2227965]⟩,
⟨51784,89736163545,15863366021,0,0,0,0,[84926367, 84926367, 84926367, 84926367, 84926367, 88148495, 88148496, 67732837, 96450864, 96450864, 160711856, 99386702, 192879317, 192879317, 192879317, 192879317, 99386702, 99386702, 99386702, 99386702, 73720968, 133211231, 131419934, 155004626, 170266197],[4696094, 4696094, 4696094, 4696094, 4696094, 4515081, 4515081, 5938394, 4110257, 4110257, 2392162, 3986173, 1959144, 1959144, 1959144, 1959144, 3986173, 3986173, 3986173, 3986173, 5438068, 2922916, 2962245, 2487187, 2233084]⟩,
⟨46746,91495751294,12805876573,0,0,0,0,[128226474, 128226474, 128226474, 128226474, 128226474, 103897647, 103897647, 94063983, 118977329, 118977329, 177822348, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 79183045, 133179726, 129410489, 156064044, 169722927],[3037838, 3037838, 3037838, 3037838, 3037838, 3795518, 3795518, 4216358, 3296755, 3296755, 2140968, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5049453, 2923607, 3006364, 2469548, 2242129]⟩,
⟨49416,91495751294,14685154331,0,0,0,0,[103758322, 103758322, 103758322, 103758322, 103758322, 103897647, 103897647, 79184701, 112758201, 112758201, 168153500, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 76096518, 133179726, 129410489, 155465385, 169722927],[3801407, 3801407, 3801407, 3801407, 3801407, 3795518, 3795518, 5049338, 3487201, 3487201, 2268260, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5262919, 2923607, 3006364, 2479515, 2242129]⟩,
⟨48940,90616649900,15353715437,0,0,0,0,[82025184, 82025184, 82025184, 82025184, 82025184, 85636245, 85636245, 65968603, 93938614, 93938614, 159565423, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 73354999, 133179726, 129410489, 154933643, 169722927],[4868609, 4868609, 4868609, 4868609, 4868609, 4653882, 4653882, 6098500, 4222689, 4222689, 2411250, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5467195, 2923607, 3006364, 2488369, 2242129]⟩,
⟨54848,91495751294,17632791838,0,0,0,0,[103113720, 103113720, 103113720, 103113720, 103113720, 103897647, 103897647, 78792714, 112200015, 112200015, 167898779, 96554423, 181365739, 181365739, 181365739, 181365739, 96554422, 96554423, 96554423, 96554423, 76015205, 133179726, 129410489, 155449613, 169722927],[3828651, 3828651, 3828651, 3828651, 3828651, 3795518, 3795518, 5076448, 3506606, 3506606, 2272501, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5268543, 2923607, 3006364, 2479778, 2242129]⟩,
⟨50132,89690933115,15276270938,0,0,0,0,[84143844, 84143844, 84143844, 84143844, 84143844, 87470877, 87470877, 67256978, 95773246, 95773246, 160402633, 99195474, 200742204, 200742204, 200742204, 200742204, 99195474, 99195474, 99195474, 99195474, 73622257, 133179726, 132792231, 154985480, 170250351],[4742625, 4742625, 4742625, 4742625, 4742625, 4549300, 4549300, 5981579, 4138896, 4138896, 2397311, 3994256, 1864194, 1864194, 1864194, 1864194, 3994256, 3994256, 3994256, 3994256, 5445924, 2923607, 2932115, 2487506, 2233348]⟩,
⟨45067,90357653669,14555074908,0,0,0,0,[93970601, 93970601, 93970601, 93970601, 93970601, 95980257, 95980257, 73232709, 104282625, 104282625, 164285780, 96554422, 181365739, 181365739, 181365739, 181365739, 96554422, 96554422, 96554422, 96554422, 74861850, 133179726, 129410489, 155225910, 169722927],[4221074, 4221074, 4221074, 4221074, 4221074, 4130147, 4130147, 5476928, 3781841, 3781841, 2332657, 4105880, 2098179, 2098179, 2098179, 2098179, 4105880, 4105880, 4105880, 4105880, 5348310, 2923607, 3006364, 2483502, 2242129]⟩]
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg mn ≤ 102696094335758462 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 ![5000000000000,1490000000000,0,0] 102696094335758462 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_23_7_0_0 102696094335758462 ≤ 105042348867183827 := by decide +kernel
end p_23_23_7_0_0_v

namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![233943879461,0,0,443054577],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![543941864455,16949745568,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![2030593745507,22294919929,13980070581,477041710],
![0,93163462740,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![1268494385990,183251369518,0,447561861],
![6702797411715,232452292086,82329039233,1038328511],
![0,0,0,0],
![41627048231650,846819927431,44873306738,0],
![17341332898281,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1088489607465,95426662925,16742616263,528511920]
  | some i => match i.val with
    | 1 => ![440573235200,130360133085,16772630953,407624245]
    | 3 => ![440573235200,130360133085,16772630953,407624245]
    | 4 => ![440573235200,130360133085,16772630953,407624245]
    | 5 => ![1118849797203,95426662925,16742616263,517953138]
    | 7 => ![1215489535575,96984119058,17807781542,490993258]
    | 9 => ![1135346502542,96547842900,16828881516,513013469]
    | 10 => ![1173270786820,102177922495,18288404288,499933786]
    | 12 => ![1088489644228,95426662925,17674054455,528511920]
    | 13 => ![1378218748535,95426662925,16742616263,514374836]
    | 15 => ![1108946409540,95426662925,16742616263,521397333]
    | 16 => ![1156773543218,95830854263,17019048291,508306788]
    | 17 => ![1198202731497,95426662925,16767394420,514374836]
    | 18 => ![1207114507364,95877979039,18010190962,490454800]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998933, 97998933, 97998933, 97998933, 70336738, 137165291, 133283254, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946601,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 158467783, 97998933, 207533203, 207533203, 207533203, 207533203, 97998932, 97998933, 97998933, 97998933, 70336738, 137165290, 133283254, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨66736,130328074157,16767530775,135946600,2862858,100334165,3946129,[64841802, 64841802, 64841802, 64841802, 64841802, 82364171, 82364171, 91453910, 82364171, 82364171, 158467783, 97998932, 207533203, 207533203, 207533203, 207533203, 97998932, 97998932, 97998932, 97998932, 70336738, 137165290, 133283254, 159592557, 175429710],[6209301, 6209301, 6209301, 6209301, 6209301, 4848451, 4848451, 4348163, 4848451, 4848451, 2429526, 4044827, 1799897, 1799897, 1799897, 1799897, 4044827, 4044827, 4044827, 4044827, 5707418, 2836101, 2921334, 2410798, 2169861]⟩,
⟨53888,95402986018,16206839067,0,0,0,0,[107555850, 107555850, 107555850, 107555850, 107555850, 112399742, 112399742, 122176627, 112399742, 112399742, 180139463, 110485302, 202924354, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 77254855, 137165290, 133283254, 160934387, 175429710],[3668053, 3668053, 3668053, 3668053, 3668053, 3499663, 3499663, 3207195, 3499663, 3499663, 2112987, 3566215, 1837843, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5182808, 2836101, 2921334, 2388457, 2169861]⟩,
⟨49888,96960068451,13691246227,0,0,0,0,[116845898, 116845898, 116845898, 116845898, 116845898, 118932298, 118932298, 129949688, 118932298, 118932298, 184852923, 114315912, 214728537, 214728537, 214728537, 214728537, 114315912, 114315912, 114315912, 114315912, 78759504, 138457656, 134539043, 161226227, 176612943],[3356422, 3356422, 3356422, 3356422, 3356422, 3298016, 3298016, 2994526, 3298016, 3298016, 2056069, 3433050, 1740654, 1740654, 1740654, 1740654, 3433050, 3433050, 3433050, 3433050, 5078745, 2807726, 2893763, 2383598, 2155572]⟩,
⟨53272,96523896974,16823810851,0,0,0,0,[109141679, 109141679, 109141679, 109141679, 109141679, 113514862, 113514862, 122629194, 113514862, 113514862, 180944060, 110708331, 207952134, 207952134, 207952134, 170456466, 110708331, 110708331, 110708331, 110708331, 77511702, 137240535, 133356369, 160984205, 175498601],[3612924, 3612924, 3612924, 3612924, 3612924, 3460897, 3460897, 3194526, 3460897, 3460897, 2103271, 3558462, 1796447, 1796447, 1796447, 2229916, 3558462, 3558462, 3558462, 3558462, 5165044, 2834449, 2919729, 2387628, 2169029]⟩,
⟨58946,102152625674,18282969768,0,0,0,0,[112787364, 112787364, 112787364, 112787364, 112787364, 116078427, 116078427, 128888885, 116078427, 116078427, 182793759, 113042493, 202924354, 217795359, 217795359, 217795359, 113042493, 113042493, 113042493, 113042493, 78102169, 139008493, 135074291, 161098731, 176676295],[3486187, 3486187, 3486187, 3486187, 3486187, 3377906, 3377906, 3019295, 3377906, 3377906, 2080935, 3477318, 1837843, 1715404, 1715404, 1715404, 3477318, 3477318, 3477318, 3477318, 5124207, 2795632, 2882011, 2385721, 2154807]⟩,
⟨51784,95402986018,14598977210,0,0,0,0,[104637303, 104637303, 104637303, 104637303, 104637303, 110347485, 110347485, 122525473, 110347485, 110347485, 170456466, 110485302, 213825194, 213825194, 213825194, 213825194, 110485302, 110485302, 110485302, 110485302, 76782157, 137165290, 134381385, 160842703, 176464393],[3769511, 3769511, 3769511, 3769511, 3769511, 3571006, 3571006, 3197430, 3571006, 3571006, 2229916, 3566215, 1748092, 1748092, 1748092, 1748092, 3566215, 3566215, 3566215, 3566215, 5215500, 2836101, 2897224, 2389984, 2157366]⟩,
⟨46746,95402986018,11963514911,0,0,0,0,[122176627, 122176627, 122176627, 122176627, 122176627, 113095932, 113095932, 122176627, 113095932, 113095932, 192789809, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 81293147, 137165291, 133283254, 161717649, 175429710],[3207195, 3207195, 3207195, 3207195, 3207195, 3475461, 3475461, 3207195, 3475461, 3475461, 1960225, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 4912138, 2836101, 2921334, 2375416, 2169861]⟩,
⟨49416,95402986018,13843539487,0,0,0,0,[106603832, 106603832, 106603832, 106603832, 106603832, 111730305, 111730305, 122176627, 111730305, 111730305, 170456466, 110485303, 207533203, 207533203, 207533203, 207533203, 110485303, 110485303, 110485303, 110485303, 77100663, 137165290, 133283254, 160904480, 175429710],[3701148, 3701148, 3701148, 3701148, 3701148, 3522934, 3522934, 3207195, 3522934, 3522934, 2229916, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5193472, 2836101, 2921334, 2388955, 2169861]⟩,
⟨48940,95807080373,14274048717,0,0,0,0,[111201476, 111201476, 111201476, 111201476, 111201476, 114963266, 114963266, 124193893, 114963266, 114963266, 181989132, 111479423, 209400538, 202924354, 209400538, 209400538, 111479423, 111479423, 111479423, 111479423, 77845314, 137500686, 133609157, 161048912, 175736783],[3541318, 3541318, 3541318, 3541318, 3541318, 3410546, 3410546, 3150725, 3410546, 3410546, 2090651, 3531656, 1784522, 1837843, 1784522, 1784522, 3531656, 3531656, 3531656, 3531656, 5141971, 2828737, 2914179, 2386550, 2166153]⟩,
⟨54848,95402986018,16762345006,0,0,0,0,[115184120, 115184120, 115184120, 115184120, 115184120, 113095931, 113095932, 122176627, 113095932, 113095932, 184009793, 110485302, 207533203, 207533203, 207533203, 207533203, 110485302, 110485302, 110485302, 110485302, 78490356, 137165290, 133283254, 161174023, 175429710],[3402941, 3402941, 3402941, 3402941, 3402941, 3475461, 3475461, 3207195, 3475461, 3475461, 2066250, 3566215, 1799897, 1799897, 1799897, 1799897, 3566215, 3566215, 3566215, 3566215, 5097360, 2836101, 2921334, 2384467, 2169861]⟩,
⟨50132,95854193842,13932011939,0,0,0,0,[116040796, 116040796, 116040796, 116040796, 116040796, 118366168, 118366168, 131429101, 118366168, 118366168, 184444441, 114063300, 216097993, 202924354, 202924354, 216097993, 114063300, 114063300, 114063300, 114063300, 78629107, 137539789, 134778052, 161200935, 176760884],[3378960, 3378960, 3378960, 3378960, 3378960, 3313864, 3313864, 2962044, 3313864, 3313864, 2061001, 3441832, 1729379, 1837843, 1837843, 1729379, 3441832, 3441832, 3441832, 3441832, 5087763, 2827879, 2888515, 2384019, 2153786]⟩,
⟨45067,95402986018,13592265668,0,0,0,0,[104637303, 104637303, 104637303, 104637303, 104637303, 110347485, 110347485, 122176627, 110347485, 110347485, 178658690, 110485302, 207533203, 202924354, 202924354, 207533203, 110485302, 110485302, 110485302, 110485302, 76782157, 137165290, 133283254, 160842703, 175429710],[3769511, 3769511, 3769511, 3769511, 3769511, 3571006, 3571006, 3207195, 3571006, 3571006, 2130868, 3566215, 1799897, 1837843, 1837843, 1799897, 3566215, 3566215, 3566215, 3566215, 5215500, 2836101, 2921334, 2389984, 2169861]⟩]
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg mn ≤ 110687408962121451 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 ![5000000000000,1490000000000,0,0] 110687408962121451 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_3_1_0_0 110687408962121451 ≤ 113033663493546816 := by decide +kernel
end p_23_3_1_0_0_v
end
end Band78A1.Early80

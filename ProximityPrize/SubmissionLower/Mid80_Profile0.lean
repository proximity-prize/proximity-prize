-- Adapted finite validity checks from RKursatV PR #811 (2e8a9191).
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
def p_0_0_0_0_0 : Profile := ⟨HS0, ML0, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = 1794531189 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_0_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_0_0_0_0_0

section Prof_p_10_0_0_0_0
def p_10_0_0_0_0 : Profile := ⟨HS1, ML3, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_10_0_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 0) i k = p_10_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_seedLimit_eq : p_10_0_0_0_0.seedLimit = 1444849998 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0.history p_10_0_0_0_0_seedTab p_10_0_0_0_0_seedRun]; decide +kernel
private def p_10_0_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 2) i k = p_10_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 2) p_10_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_pointLimit_eq : p_10_0_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 2) (fun _ => p_10_0_0_0_0.initialMass) p_10_0_0_0_0_pointTab p_10_0_0_0_0_pointRun]; decide +kernel
theorem p_10_0_0_0_0_valid : p_10_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_10_0_0_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_10_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_10_0_0_0_0

section Prof_p_11_0_0_0_0
def p_11_0_0_0_0 : Profile := ⟨HS2, ML6, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_11_0_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 0) i k = p_11_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_seedLimit_eq : p_11_0_0_0_0.seedLimit = 1424967220 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0.history p_11_0_0_0_0_seedTab p_11_0_0_0_0_seedRun]; decide +kernel
private def p_11_0_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 2) i k = p_11_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 2) p_11_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_pointLimit_eq : p_11_0_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 2) (fun _ => p_11_0_0_0_0.initialMass) p_11_0_0_0_0_pointTab p_11_0_0_0_0_pointRun]; decide +kernel
theorem p_11_0_0_0_0_valid : p_11_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_0_0_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_0_0_0_0

section Prof_p_11_11_10_0_0
def p_11_11_10_0_0 : Profile := ⟨HS3, ML7, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_11_11_10_0_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 0) i k = p_11_11_10_0_0_seedTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_seedLimit_eq : p_11_11_10_0_0.seedLimit = 1165728623 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0.history p_11_11_10_0_0_seedTab p_11_11_10_0_0_seedRun]; decide +kernel
private def p_11_11_10_0_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 2) i k = p_11_11_10_0_0_pointTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 2) p_11_11_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_pointLimit_eq : p_11_11_10_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 2) (fun _ => p_11_11_10_0_0.initialMass) p_11_11_10_0_0_pointTab p_11_11_10_0_0_pointRun]; decide +kernel
theorem p_11_11_10_0_0_valid : p_11_11_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_11_10_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_11_10_0_0

section Prof_p_11_1_0_0_0
def p_11_1_0_0_0 : Profile := ⟨HS4, ML10, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_11_1_0_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 0) i k = p_11_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_seedLimit_eq : p_11_1_0_0_0.seedLimit = 1412315612 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0.history p_11_1_0_0_0_seedTab p_11_1_0_0_0_seedRun]; decide +kernel
private def p_11_1_0_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 2) i k = p_11_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 2) p_11_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_pointLimit_eq : p_11_1_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 2) (fun _ => p_11_1_0_0_0.initialMass) p_11_1_0_0_0_pointTab p_11_1_0_0_0_pointRun]; decide +kernel
theorem p_11_1_0_0_0_valid : p_11_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_0_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_0_0_0

section Prof_p_11_1_1_0_0
def p_11_1_1_0_0 : Profile := ⟨HS5, ML11, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_11_1_1_0_0_seedTab (i : ℕ) : Mass := ML4.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 0) i k = p_11_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_seedLimit_eq : p_11_1_1_0_0.seedLimit = 1403791062 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0.history p_11_1_1_0_0_seedTab p_11_1_1_0_0_seedRun]; decide +kernel
private def p_11_1_1_0_0_pointTab (i : ℕ) : Mass := ML5.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 2) i k = p_11_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 2) p_11_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_pointLimit_eq : p_11_1_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 2) (fun _ => p_11_1_1_0_0.initialMass) p_11_1_1_0_0_pointTab p_11_1_1_0_0_pointRun]; decide +kernel
theorem p_11_1_1_0_0_valid : p_11_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_1_0_0 W1 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_1_0_0

section Prof_p_11_3_1_0_0
def p_11_3_1_0_0 : Profile := ⟨HS6, ML12, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_11_3_1_0_0_seedTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 0) i k = p_11_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_seedLimit_eq : p_11_3_1_0_0.seedLimit = 1305891859 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0.history p_11_3_1_0_0_seedTab p_11_3_1_0_0_seedRun]; decide +kernel
private def p_11_3_1_0_0_pointTab (i : ℕ) : Mass := ML14.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 2) i k = p_11_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 2) p_11_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_pointLimit_eq : p_11_3_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 2) (fun _ => p_11_3_1_0_0.initialMass) p_11_3_1_0_0_pointTab p_11_3_1_0_0_pointRun]; decide +kernel
theorem p_11_3_1_0_0_valid : p_11_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_3_1_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_3_1_0_0

section Prof_p_11_8_8_0_0
def p_11_8_8_0_0 : Profile := ⟨HS7, ML15, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_11_8_8_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 0) i k = p_11_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_seedLimit_eq : p_11_8_8_0_0.seedLimit = 1391904824 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0.history p_11_8_8_0_0_seedTab p_11_8_8_0_0_seedRun]; decide +kernel
private def p_11_8_8_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 2) i k = p_11_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 2) p_11_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_pointLimit_eq : p_11_8_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 2) (fun _ => p_11_8_8_0_0.initialMass) p_11_8_8_0_0_pointTab p_11_8_8_0_0_pointRun]; decide +kernel
theorem p_11_8_8_0_0_valid : p_11_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_8_8_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_8_8_0_0

section Prof_p_11_9_1_0_0
def p_11_9_1_0_0 : Profile := ⟨HS8, ML18, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_11_9_1_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 0) i k = p_11_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_seedLimit_eq : p_11_9_1_0_0.seedLimit = (87318135076 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0.history p_11_9_1_0_0_seedTab p_11_9_1_0_0_seedRun]; decide +kernel
private def p_11_9_1_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 2) i k = p_11_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 2) p_11_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_pointLimit_eq : p_11_9_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 2) (fun _ => p_11_9_1_0_0.initialMass) p_11_9_1_0_0_pointTab p_11_9_1_0_0_pointRun]; decide +kernel
theorem p_11_9_1_0_0_valid : p_11_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_1_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_1_0_0

section Prof_p_11_9_8_0_0
def p_11_9_8_0_0 : Profile := ⟨HS9, ML19, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_11_9_8_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 0) i k = p_11_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_seedLimit_eq : p_11_9_8_0_0.seedLimit = 1379253216 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0.history p_11_9_8_0_0_seedTab p_11_9_8_0_0_seedRun]; decide +kernel
private def p_11_9_8_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 2) i k = p_11_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 2) p_11_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_pointLimit_eq : p_11_9_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 2) (fun _ => p_11_9_8_0_0.initialMass) p_11_9_8_0_0_pointTab p_11_9_8_0_0_pointRun]; decide +kernel
theorem p_11_9_8_0_0_valid : p_11_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_8_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_8_0_0

section Prof_p_11_9_9_0_0
def p_11_9_9_0_0 : Profile := ⟨HS10, ML20, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_11_9_9_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 0) i k = p_11_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_seedLimit_eq : p_11_9_9_0_0.seedLimit = 1370728666 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0.history p_11_9_9_0_0_seedTab p_11_9_9_0_0_seedRun]; decide +kernel
private def p_11_9_9_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 2) i k = p_11_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 2) p_11_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_pointLimit_eq : p_11_9_9_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 2) (fun _ => p_11_9_9_0_0.initialMass) p_11_9_9_0_0_pointTab p_11_9_9_0_0_pointRun]; decide +kernel
theorem p_11_9_9_0_0_valid : p_11_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_9_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_9_0_0

section Prof_p_15_0_0_0_0
def p_15_0_0_0_0 : Profile := ⟨HS11, ML21, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_0_0_0_0_seedTab (i : ℕ) : Mass := ML22.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 0) i k = p_15_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_seedLimit_eq : p_15_0_0_0_0.seedLimit = 1386602800 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0.history p_15_0_0_0_0_seedTab p_15_0_0_0_0_seedRun]; decide +kernel
private def p_15_0_0_0_0_pointTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 2) i k = p_15_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 2) p_15_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_pointLimit_eq : p_15_0_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 2) (fun _ => p_15_0_0_0_0.initialMass) p_15_0_0_0_0_pointTab p_15_0_0_0_0_pointRun]; decide +kernel
theorem p_15_0_0_0_0_valid : p_15_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_0_0_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_0_0_0_0

section Prof_p_15_11_11_0_0
def p_15_11_11_0_0 : Profile := ⟨HS12, ML24, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_11_11_0_0_seedTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 0) i k = p_15_11_11_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_seedLimit_eq : p_15_11_11_0_0.seedLimit = 1122888567 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0.history p_15_11_11_0_0_seedTab p_15_11_11_0_0_seedRun]; decide +kernel
private def p_15_11_11_0_0_pointTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 2) i k = p_15_11_11_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 2) p_15_11_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_pointLimit_eq : p_15_11_11_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 2) (fun _ => p_15_11_11_0_0.initialMass) p_15_11_11_0_0_pointTab p_15_11_11_0_0_pointRun]; decide +kernel
theorem p_15_11_11_0_0_valid : p_15_11_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_11_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_11_0_0

section Prof_p_15_11_1_0_0
def p_15_11_1_0_0 : Profile := ⟨HS13, ML27, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_11_1_0_0_seedTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 0) i k = p_15_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_seedLimit_eq : p_15_11_1_0_0.seedLimit = 1250208705 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0.history p_15_11_1_0_0_seedTab p_15_11_1_0_0_seedRun]; decide +kernel
private def p_15_11_1_0_0_pointTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 2) i k = p_15_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 2) p_15_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_pointLimit_eq : p_15_11_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 2) (fun _ => p_15_11_1_0_0.initialMass) p_15_11_1_0_0_pointTab p_15_11_1_0_0_pointRun]; decide +kernel
theorem p_15_11_1_0_0_valid : p_15_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_1_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_1_0_0

section Prof_p_15_11_8_0_0
def p_15_11_8_0_0 : Profile := ⟨HS14, ML30, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_11_8_0_0_seedTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 0) i k = p_15_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_seedLimit_eq : p_15_11_8_0_0.seedLimit = 1243534907 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0.history p_15_11_8_0_0_seedTab p_15_11_8_0_0_seedRun]; decide +kernel
private def p_15_11_8_0_0_pointTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 2) i k = p_15_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 2) p_15_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_pointLimit_eq : p_15_11_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 2) (fun _ => p_15_11_8_0_0.initialMass) p_15_11_8_0_0_pointTab p_15_11_8_0_0_pointRun]; decide +kernel
theorem p_15_11_8_0_0_valid : p_15_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_8_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_8_0_0

section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile := ⟨HS15, ML33, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = 1090468047 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_15_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_15_0_0

section Prof_p_15_15_6_0_0
def p_15_15_6_0_0 : Profile := ⟨HS16, ML36, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_15_6_0_0_seedTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 0) i k = p_15_15_6_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_seedLimit_eq : p_15_15_6_0_0.seedLimit = 1117601417 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0.history p_15_15_6_0_0_seedTab p_15_15_6_0_0_seedRun]; decide +kernel
private def p_15_15_6_0_0_pointTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 2) i k = p_15_15_6_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 2) p_15_15_6_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_pointLimit_eq : p_15_15_6_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 2) (fun _ => p_15_15_6_0_0.initialMass) p_15_15_6_0_0_pointTab p_15_15_6_0_0_pointRun]; decide +kernel
theorem p_15_15_6_0_0_valid : p_15_15_6_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_6_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_6_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_6_0_0

section Prof_p_15_3_0_0_0
def p_15_3_0_0_0 : Profile := ⟨HS17, ML39, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_3_0_0_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 0) i k = p_15_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_seedLimit_eq : p_15_3_0_0_0.seedLimit = 1275911717 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0.history p_15_3_0_0_0_seedTab p_15_3_0_0_0_seedRun]; decide +kernel
private def p_15_3_0_0_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 2) i k = p_15_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 2) p_15_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_pointLimit_eq : p_15_3_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 2) (fun _ => p_15_3_0_0_0.initialMass) p_15_3_0_0_0_pointTab p_15_3_0_0_0_pointRun]; decide +kernel
theorem p_15_3_0_0_0_valid : p_15_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_0_0_0

section Prof_p_15_3_1_0_0
def p_15_3_1_0_0 : Profile := ⟨HS18, ML42, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_3_1_0_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 0) i k = p_15_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_seedLimit_eq : p_15_3_1_0_0.seedLimit = 1267387167 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0.history p_15_3_1_0_0_seedTab p_15_3_1_0_0_seedRun]; decide +kernel
private def p_15_3_1_0_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 2) i k = p_15_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 2) p_15_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_pointLimit_eq : p_15_3_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 2) (fun _ => p_15_3_1_0_0.initialMass) p_15_3_1_0_0_pointTab p_15_3_1_0_0_pointRun]; decide +kernel
theorem p_15_3_1_0_0_valid : p_15_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_1_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_1_0_0

section Prof_p_15_3_2_0_0
def p_15_3_2_0_0 : Profile := ⟨HS19, ML43, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_3_2_0_0_seedTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 0) i k = p_15_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_seedLimit_eq : p_15_3_2_0_0.seedLimit = 1163789927 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0.history p_15_3_2_0_0_seedTab p_15_3_2_0_0_seedRun]; decide +kernel
private def p_15_3_2_0_0_pointTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 2) i k = p_15_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 2) p_15_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_pointLimit_eq : p_15_3_2_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 2) (fun _ => p_15_3_2_0_0.initialMass) p_15_3_2_0_0_pointTab p_15_3_2_0_0_pointRun]; decide +kernel
theorem p_15_3_2_0_0_valid : p_15_3_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_2_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_2_0_0

section Prof_p_15_8_8_0_0
def p_15_8_8_0_0 : Profile := ⟨HS20, ML46, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_8_8_0_0_seedTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 0) i k = p_15_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_seedLimit_eq : p_15_8_8_0_0.seedLimit = 1354691686 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0.history p_15_8_8_0_0_seedTab p_15_8_8_0_0_seedRun]; decide +kernel
private def p_15_8_8_0_0_pointTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 2) i k = p_15_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 2) p_15_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_pointLimit_eq : p_15_8_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 2) (fun _ => p_15_8_8_0_0.initialMass) p_15_8_8_0_0_pointTab p_15_8_8_0_0_pointRun]; decide +kernel
theorem p_15_8_8_0_0_valid : p_15_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_8_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_8_8_0_0

section Prof_p_15_9_8_0_0
def p_15_9_8_0_0 : Profile := ⟨HS21, ML49, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_15_9_8_0_0_seedTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 0) i k = p_15_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_seedLimit_eq : p_15_9_8_0_0.seedLimit = 1342040078 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0.history p_15_9_8_0_0_seedTab p_15_9_8_0_0_seedRun]; decide +kernel
private def p_15_9_8_0_0_pointTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 2) i k = p_15_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 2) p_15_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_pointLimit_eq : p_15_9_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 2) (fun _ => p_15_9_8_0_0.initialMass) p_15_9_8_0_0_pointTab p_15_9_8_0_0_pointRun]; decide +kernel
theorem p_15_9_8_0_0_valid : p_15_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_9_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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
def p_16_0_0_0_0 : Profile := ⟨HS22, ML50, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = 1772859445 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0

section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile := ⟨HS23, ML53, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = 1773174023 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS24, ML56, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = 1752976667 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0

section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile := ⟨HS25, ML57, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = 1753291245 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0

section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile := ⟨HS26, ML58, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = 1753446335 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ML60.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0

section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile := ⟨HS27, ML61, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = 1502337921 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]; decide +kernel
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]; decide +kernel
theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_18_16_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_16_0_0

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS28, ML64, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = 1481985475 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile := ⟨HS29, ML67, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = 1482300053 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0

section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile := ⟨HS30, ML70, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = 1482455143 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_16_0_0

section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile := ⟨HS31, ML71, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = 1469648445 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS32, ML72, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML62.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = 1469803535 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile := ⟨HS33, ML73, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = 1371904332 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS34, ML76, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = 1254146102 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS35, ML79, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = 1363224692 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile := ⟨HS36, ML82, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = 1469333867 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_0_0_0

section Prof_p_19_1_1_0_0
def p_19_1_1_0_0 : Profile := ⟨HS37, ML83, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ML65.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = 1460809317 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ML66.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
theorem p_19_1_1_0_0_valid : p_19_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_1_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_1_0_0

section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile := ⟨HS38, ML84, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = 1774648411 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_0_0_0_0

section Prof_p_22_16_0_0_0
def p_22_16_0_0_0 : Profile := ⟨HS39, ML85, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_22_16_0_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 0) i k = p_22_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_seedLimit_eq : p_22_16_0_0_0.seedLimit = 1452733064 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0.history p_22_16_0_0_0_seedTab p_22_16_0_0_0_seedRun]; decide +kernel
private def p_22_16_0_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 2) i k = p_22_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 2) p_22_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_pointLimit_eq : p_22_16_0_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 2) (fun _ => p_22_16_0_0_0.initialMass) p_22_16_0_0_0_pointTab p_22_16_0_0_0_pointRun]; decide +kernel
theorem p_22_16_0_0_0_valid : p_22_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_22_16_0_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_16_0_0_0

section Prof_p_23_17_1_0_0
def p_23_17_1_0_0 : Profile := ⟨HS40, ML88, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_23_17_1_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 0) i k = p_23_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_seedLimit_eq : p_23_17_1_0_0.seedLimit = 1411674128 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0.history p_23_17_1_0_0_seedTab p_23_17_1_0_0_seedRun]; decide +kernel
private def p_23_17_1_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 2) i k = p_23_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 2) p_23_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_pointLimit_eq : p_23_17_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 2) (fun _ => p_23_17_1_0_0.initialMass) p_23_17_1_0_0_pointTab p_23_17_1_0_0_pointRun]; decide +kernel
theorem p_23_17_1_0_0_valid : p_23_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_17_1_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_17_1_0_0

section Prof_p_23_1_1_0_0
def p_23_1_1_0_0 : Profile := ⟨HS41, ML89, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_23_1_1_0_0_seedTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 0) i k = p_23_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_seedLimit_eq : p_23_1_1_0_0.seedLimit = 1411359550 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0.history p_23_1_1_0_0_seedTab p_23_1_1_0_0_seedRun]; decide +kernel
private def p_23_1_1_0_0_pointTab (i : ℕ) : Mass := ML91.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 2) i k = p_23_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 2) p_23_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_pointLimit_eq : p_23_1_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 2) (fun _ => p_23_1_1_0_0.initialMass) p_23_1_1_0_0_pointTab p_23_1_1_0_0_pointRun]; decide +kernel
theorem p_23_1_1_0_0_valid : p_23_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_1_1_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_1_1_0_0

section Prof_p_23_23_7_0_0
def p_23_23_7_0_0 : Profile := ⟨HS42, ML92, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_23_23_7_0_0_seedTab (i : ℕ) : Mass := ML93.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 0) i k = p_23_23_7_0_0_seedTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_seedLimit_eq : p_23_23_7_0_0.seedLimit = 1140720064 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0.history p_23_23_7_0_0_seedTab p_23_23_7_0_0_seedRun]; decide +kernel
private def p_23_23_7_0_0_pointTab (i : ℕ) : Mass := ML94.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 2) i k = p_23_23_7_0_0_pointTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 2) p_23_23_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_pointLimit_eq : p_23_23_7_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 2) (fun _ => p_23_23_7_0_0.initialMass) p_23_23_7_0_0_pointTab p_23_23_7_0_0_pointRun]; decide +kernel
theorem p_23_23_7_0_0_valid : p_23_23_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_23_7_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_23_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_23_7_0_0

section Prof_p_23_3_1_0_0
def p_23_3_1_0_0 : Profile := ⟨HS43, ML95, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_23_3_1_0_0_seedTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 0) i k = p_23_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_seedLimit_eq : p_23_3_1_0_0.seedLimit = 1313320075 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0.history p_23_3_1_0_0_seedTab p_23_3_1_0_0_seedRun]; decide +kernel
private def p_23_3_1_0_0_pointTab (i : ℕ) : Mass := ML97.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 2) i k = p_23_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 2) p_23_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_pointLimit_eq : p_23_3_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 2) (fun _ => p_23_3_1_0_0.initialMass) p_23_3_1_0_0_pointTab p_23_3_1_0_0_pointRun]; decide +kernel
theorem p_23_3_1_0_0_valid : p_23_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_3_1_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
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

private def quote90 (z x y q t f n : Nat) (v w : List (Nat × Nat)) : Ticket :=
  ⟨z,x,y,q,t,f,n,v.map Prod.fst,v.map Prod.snd,w.map Prod.fst,w.map Prod.snd⟩
private def vx0:Vec:=![0,0,0,0]
private def vx1:Vec:=![5000000000000,1490000000000,0,0]
private def vx2:Vec:=![0,58184302085,0,474460520]
private def vx3:Vec:=![588141858073,42300503528,3521843132,272713145]
private def vx4:Vec:=![1338519965038,95737736321,16617081594,456014163]
private def vx5:Vec:=![1807852646605,105928359451,18080706583,417307194]
private def vx6:Vec:=![1807852646605,105928281023,18080706486,417306682]
private def vx7:Vec:=![308363763001,33952894410,2414065640,317616893]
private def vx8:Vec:=![1023401594641,52743908790,5042928470,221582938]
private def vx9:Vec:=![136230175122,26071585324,0,190983075]
private def vx10:Vec:=![25641829913,23328747909,1141339892,379893564]
private def vx11:Vec:=![1338519965038,95737736321,16617081594,456013346]
private def vx12:Vec:=![1338519965038,95737736321,16617081595,456013346]
private def vx13:Vec:=![1032521234472,87647904617,15551151904,488400647]
private def vx14:Vec:=![0,23967624814,0,263923013]
private def vx15:Vec:=![1338519965039,95737736321,16617081594,456014163]
private def vx16:Vec:=![1032521238893,87647904617,15551151903,488401154]
private def vx17:Vec:=![1032521344331,87647904617,15551151904,488401234]
private def vx18:Vec:=![1032521229185,87647904617,15551151903,488400647]
private def vx19:Vec:=![1032521229185,87647904617,15551151903,488400646]
private def vx20:Vec:=![1338519965037,95737736321,16617081488,456014154]
private def vx21:Vec:=![1338519965037,95737736321,16617081487,456014154]
private def vx22:Vec:=![1338519965037,95737736321,16617081665,456013465]
private def vx23:Vec:=![1338519965037,95737736321,16617081770,456013938]
private def vx24:Vec:=![1338519965037,95737736321,16617081664,456013465]
private def vx25:Vec:=![1338519965038,95737736321,16617081769,456013938]
private def vx26:Vec:=![1338519965037,95737736321,16617081666,456013465]
private def vx27:Vec:=![1032521267965,87647904617,15551151904,488400545]
private def vx28:Vec:=![1032521267967,87647904617,15551151903,488401239]
private def vx29:Vec:=![1338519965038,95737736321,16617081768,456014051]
private def vx30:Vec:=![1338519965037,95737736321,16617081767,456014051]
private def vx31:Vec:=![1032521388792,87647938858,15551151520,488400594]
private def vx32:Vec:=![718212128287,77543387789,14326504482,532028776]
private def vx33:Vec:=![0,0,0,3328]
private def vx34:Vec:=![1338519965039,95737736321,16617081636,456014290]
private def vx35:Vec:=![1338519965037,95737736321,16617081507,456014153]
private def vx36:Vec:=![718212128782,77543387789,14326504489,532028777]
private def vx37:Vec:=![133681522815,37361075810,0,333890205]
private def vx38:Vec:=![1807852646605,105928267619,18080706584,417307075]
private def vx39:Vec:=![1807852646605,105928267619,18080706583,417307075]
private def vx40:Vec:=![1807852646605,105928267619,18080706584,417307119]
private def vx41:Vec:=![0,0,0,391298727]
private def vx42:Vec:=![1338519965037,95737761521,16617081491,456013569]
private def vx43:Vec:=![718212193436,77543387789,14326504607,532028974]
private def vx44:Vec:=![1338519965038,95737771835,16617081460,456013682]
private def vx45:Vec:=![718212124400,77543387789,14326504339,532028600]
private def vx46:Vec:=![225326395483,0,0,0]
private def vx47:Vec:=![585363813066,51513258252,11046669230,249721271]
private def vx48:Vec:=![588141858073,42300503528,3521843131,272713145]
private def vx49:Vec:=![0,97634971793,0,0]
private def vx50:Vec:=![0,0,0,504537026]
private def vx51:Vec:=![635935335965,51513249772,12004901819,249721230]
private def vx52:Vec:=![24319682783795,0,0,0]
private def vx53:Vec:=![1338519965037,95737736321,16617081508,456014154]
private def vx54:Vec:=![585363818747,51513487353,11046669220,249721334]
private def vx55:Vec:=![1338519965037,95737736321,16617081554,456014154]
private def vx56:Vec:=![635935335965,51513251478,12004901818,249721277]
private def vx57:Vec:=![718212127114,77543387789,14326504428,532028776]
private def vx58:Vec:=![585363813066,51513310537,11046669528,249721271]
private def vx59:Vec:=![0,533088088392,0,4634]
private def vx60:Vec:=![0,0,0,715150502]
private def vx61:Vec:=![59398302099,0,0,0]
private def vx62:Vec:=![63161971163001,0,100048686326,0]
private def vx63:Vec:=![588141858072,42300503528,3521843132,272713145]
private def vx64:Vec:=![635935335964,51513247379,12004901818,249721244]
private def vx65:Vec:=![0,15915512977,0,297389453]
private def vx66:Vec:=![718212180878,77543387789,14326504459,532028921]
private def vx67:Vec:=![718212176878,77543387789,14326504396,532029230]
private def vx68:Vec:=![24674403423001,303333560994,0,0]
private def vx69:Vec:=![23127303506426,0,0,0]
private def vx70:Vec:=![1338519965037,95737736321,17742281890,456013410]
private def vx71:Vec:=![1338519965038,95737761522,16617081500,456013569]
private def vx72:Vec:=![1338519965038,95737761522,16617081491,456013569]
private def vx73:Vec:=![1338519965038,95737761521,16617081491,456013569]
private def vx74:Vec:=![1338519965038,95737761521,16617081500,456013569]
private def vx75:Vec:=![0,0,0,1441897165]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(202924386,1260521)
private def rt2:Nat×Nat:=(146945252,1797921)
private def rt3:Nat×Nat:=(99503400,2730614)
private def rt4:Nat×Nat:=(129133709,2066143)
private def rt5:Nat×Nat:=(250671290,990891)
private def rt6:Nat×Nat:=(93120600,2924548)
private def rt7:Nat×Nat:=(87236519,3128345)
private def rt8:Nat×Nat:=(89626866,3045554)
private def rt9:Nat×Nat:=(108267600,2498837)
private def rt10:Nat×Nat:=(85787400,3185793)
private def rt11:Nat×Nat:=(90359019,3020196)
private def rt12:Nat×Nat:=(115173309,2334183)
private def rt13:Nat×Nat:=(60375270,4585204)
private def rt14:Nat×Nat:=(86081074,3173815)
private def rt15:Nat×Nat:=(83739881,3269299)
private def rt16:Nat×Nat:=(113815575,2366555)
private def rt17:Nat×Nat:=(74079871,3710215)
private def rt18:Nat×Nat:=(90801279,3004878)
private def rt19:Nat×Nat:=(90668881,3009464)
private def rt20:Nat×Nat:=(57628172,4809233)
private def rt21:Nat×Nat:=(80603135,3397230)
private def rt22:Nat×Nat:=(96344795,2822176)
private def rt23:Nat×Nat:=(72982039,3770144)
private def rt24:Nat×Nat:=(57330238,4835516)
private def rt25:Nat×Nat:=(103936890,2602094)
private def rt26:Nat×Nat:=(188139609,1382974)
private def rt27:Nat×Nat:=(87167741,3130727)
private def rt28:Nat×Nat:=(127462848,2098223)
private def rt29:Nat×Nat:=(113565841,2372510)
private def rt30:Nat×Nat:=(59109266,4685293)
private def rt31:Nat×Nat:=(87975409,3102753)
private def rt32:Nat×Nat:=(189676502,1370245)
private def rt33:Nat×Nat:=(128370911,2080788)
private def rt34:Nat×Nat:=(128371049,2080786)
private def rt35:Nat×Nat:=(113565979,2372506)
private def rt36:Nat×Nat:=(180696484,1444621)
private def rt37:Nat×Nat:=(87689786,3112646)
private def rt38:Nat×Nat:=(83982335,3259411)
private def rt39:Nat×Nat:=(76052258,3611778)
private def rt40:Nat×Nat:=(139196306,1914612)
private def rt41:Nat×Nat:=(327800896,719879)
private def rt42:Nat×Nat:=(103704696,2608825)
private def rt43:Nat×Nat:=(191000869,1359276)
private def rt44:Nat×Nat:=(137925903,1933742)
private def rt45:Nat×Nat:=(127225223,2102786)
private def rt46:Nat×Nat:=(55343022,5010828)
private def rt47:Nat×Nat:=(66261519,4164546)
private def rt48:Nat×Nat:=(94698056,2869912)
private def rt49:Nat×Nat:=(52932145,5246811)
private def rt50:Nat×Nat:=(69359666,3971707)
private def rt51:Nat×Nat:=(78729970,3484759)
private def rt52:Nat×Nat:=(79435903,3451273)
private def rt53:Nat×Nat:=(127350604,2100378)
private def rt54:Nat×Nat:=(112268882,2403433)
private def rt55:Nat×Nat:=(123840401,2167774)
private def rt56:Nat×Nat:=(103553484,2613209)
private def rt57:Nat×Nat:=(79262130,3459516)
private def rt58:Nat×Nat:=(52610033,5278340)
private def rt59:Nat×Nat:=(57426661,4827010)
private def rt60:Nat×Nat:=(62017840,4457580)
private def rt61:Nat×Nat:=(123750539,2169500)
private def rt62:Nat×Nat:=(129264913,2064167)
private def rt63:Nat×Nat:=(132122528,2021134)
private def rt64:Nat×Nat:=(128367718,2080850)
private def rt65:Nat×Nat:=(54082380,5134223)
private def rt66:Nat×Nat:=(113637495,2370801)
private def rt67:Nat×Nat:=(113637633,2370798)
private def rt68:Nat×Nat:=(112269094,2403428)
private def rt69:Nat×Nat:=(90802890,3004822)
private def rt70:Nat×Nat:=(81940337,3342693)
private def rt71:Nat×Nat:=(59820773,4629042)
private def rt72:Nat×Nat:=(59909504,4622027)
private def rt73:Nat×Nat:=(57064753,4858937)
private def rt74:Nat×Nat:=(128404256,2080148)
private def rt75:Nat×Nat:=(128404394,2080145)
private def rt76:Nat×Nat:=(152380677,1735851)
private def rt77:Nat×Nat:=(99784279,2722471)
private def rt78:Nat×Nat:=(182977553,1425728)
private def rt79:Nat×Nat:=(182452737,1430075)
private def rt80:Nat×Nat:=(161410423,1632735)
private def rt81:Nat×Nat:=(62369107,4432851)
private def rt82:Nat×Nat:=(123887930,2166862)
private def rt83:Nat×Nat:=(129997066,2053141)
private def rt84:Nat×Nat:=(109504687,2469340)
private def rt85:Nat×Nat:=(137872500,1934547)
private def rt86:Nat×Nat:=(53838460,5158098)
private def rt87:Nat×Nat:=(60159650,4602251)
private def rt88:Nat×Nat:=(77487858,3543679)
private def rt89:Nat×Nat:=(123909458,2166448)
private def rt90:Nat×Nat:=(129753452,2056810)
private def rt91:Nat×Nat:=(120988496,2222531)
private def rt92:Nat×Nat:=(118780951,2264916)
private def rt93:Nat×Nat:=(106514685,2540632)
private def rt94:Nat×Nat:=(123766744,2169188)
private def rt95:Nat×Nat:=(235974782,1073883)
private def rt96:Nat×Nat:=(60316664,4589837)
private def rt97:Nat×Nat:=(123085160,2182275)
private def rt98:Nat×Nat:=(125719121,2131703)
private def rt99:Nat×Nat:=(145488737,1819855)
private def rt100:Nat×Nat:=(235630687,1075826)
private def rt101:Nat×Nat:=(126738585,2112129)
private def rt102:Nat×Nat:=(137589825,1938803)
private def rt103:Nat×Nat:=(126738723,2112126)
private def rt104:Nat×Nat:=(95916719,2834585)
private def rt105:Nat×Nat:=(111933515,2411429)
private def rt106:Nat×Nat:=(126889145,2109238)
private def rt107:Nat×Nat:=(111933653,2411426)
private def rt108:Nat×Nat:=(121587195,2211036)
private def rt109:Nat×Nat:=(120942710,2223410)
private def rt110:Nat×Nat:=(120988688,2222527)
private def rt111:Nat×Nat:=(118781143,2264912)
private def rt112:Nat×Nat:=(167454098,1563718)
private def rt113:Nat×Nat:=(47006674,5926893)
private def rt114:Nat×Nat:=(123728629,2169920)
private def rt115:Nat×Nat:=(66860568,4127259)
private def rt116:Nat×Nat:=(44277046,6299450)
private def rt117:Nat×Nat:=(85495456,3197699)
private def rt118:Nat×Nat:=(57314961,4836864)
private def rt119:Nat×Nat:=(46897133,5941121)
private def rt120:Nat×Nat:=(45702723,6097642)
private def rt121:Nat×Nat:=(58252131,4754187)
private def rt122:Nat×Nat:=(81180681,3373675)
private def rt123:Nat×Nat:=(48467263,5743736)
private def rt124:Nat×Nat:=(125255303,2140608)
private def rt125:Nat×Nat:=(55213214,5023534)
private def rt126:Nat×Nat:=(71368050,3858249)
private def rt127:Nat×Nat:=(87458206,3120667)
private def rt128:Nat×Nat:=(66400143,4155917)
private def rt129:Nat×Nat:=(125561559,2134728)
private def rt130:Nat×Nat:=(128031640,2087302)
private def rt131:Nat×Nat:=(120942903,2223406)
private def rt132:Nat×Nat:=(125369726,2138411)
private def rt133:Nat×Nat:=(98313725,2765100)
private def rt134:Nat×Nat:=(127107488,2105046)
private def rt135:Nat×Nat:=(66810429,4130380)
private def rt136:Nat×Nat:=(126608852,2114620)
private def rt137:Nat×Nat:=(199368118,1289975)
private def rt138:Nat×Nat:=(198284762,1298948)
private def rt139:Nat×Nat:=(98126691,2770522)
private def rt140:Nat×Nat:=(184672963,1411686)
private def rt141:Nat×Nat:=(78709768,3485718)
private def rt142:Nat×Nat:=(95161493,2856478)
private def rt143:Nat×Nat:=(80634411,3395954)
private def rt144:Nat×Nat:=(121992675,2203251)
private def rt145:Nat×Nat:=(67083048,4113411)
private def rt146:Nat×Nat:=(56715303,4889766)
private def rt147:Nat×Nat:=(54817941,5062224)
private def rt148:Nat×Nat:=(57537441,4817237)
private def rt149:Nat×Nat:=(47119614,5912224)
private def rt150:Nat×Nat:=(47102906,5914394)
private def rt151:Nat×Nat:=(156343198,1690600)
private def rt152:Nat×Nat:=(101381676,2676166)
private def rt153:Nat×Nat:=(131786450,2026195)
private def rt154:Nat×Nat:=(129815035,2055883)
private def rt155:Nat×Nat:=(84993036,3218190)
private def rt156:Nat×Nat:=(89809664,3039223)
private def rt157:Nat×Nat:=(55169047,5027857)
private def rt158:Nat×Nat:=(86967603,3137659)
private def rt159:Nat×Nat:=(84607026,3233934)
private def rt160:Nat×Nat:=(107593058,2514920)
private def rt161:Nat×Nat:=(159567068,1653785)
private def rt162:Nat×Nat:=(182268098,1431604)
private def rt163:Nat×Nat:=(178748801,1460752)
private def rt164:Nat×Nat:=(223707901,1143155)
private def rt165:Nat×Nat:=(201060185,1275961)
private def rt166:Nat×Nat:=(148054935,1785249)
private def rt167:Nat×Nat:=(152948973,1729361)
private def rt168:Nat×Nat:=(131753181,2026696)
private def rt169:Nat×Nat:=(273071042,912184)
private def rt170:Nat×Nat:=(182500129,1429682)
private def rt171:Nat×Nat:=(66676457,4138719)
private def rt172:Nat×Nat:=(115880741,2320600)
private def rt173:Nat×Nat:=(87458230,3120666)
private def rt174:Nat×Nat:=(68112058,4049362)
private def rt175:Nat×Nat:=(201781705,1269985)
private def rt176:Nat×Nat:=(132191923,2020089)
private def rt177:Nat×Nat:=(128437113,2079517)
private def rt178:Nat×Nat:=(110636556,2442353)
private def rt179:Nat×Nat:=(123573380,2172901)
private def rt180:Nat×Nat:=(110636768,2442348)
private def rt181:Nat×Nat:=(143004877,1857259)
private def rt182:Nat×Nat:=(161512265,1631572)
private def rt183:Nat×Nat:=(106347514,2544617)
private def rt184:Nat×Nat:=(121522427,2212279)
private def rt185:Nat×Nat:=(210000718,1220561)
private def rt186:Nat×Nat:=(46736360,5962002)
private def rt187:Nat×Nat:=(123017123,2183581)
private def rt188:Nat×Nat:=(75643782,3631154)
private def rt189:Nat×Nat:=(109874741,2460517)
private def rt190:Nat×Nat:=(60063227,4609874)
private def rt191:Nat×Nat:=(103459629,2615929)
private def rt192:Nat×Nat:=(60767639,4554184)
private def rt193:Nat×Nat:=(75998061,3614348)
private def rt194:Nat×Nat:=(60270430,4593493)
private def rt195:Nat×Nat:=(123000723,2183896)
private def rt196:Nat×Nat:=(119198687,2256895)
private def rt197:Nat×Nat:=(62864967,4397942)
private def rt198:Nat×Nat:=(61535874,4493448)
private def rt199:Nat×Nat:=(122876316,2186285)
private def rt200:Nat×Nat:=(128260343,2082911)
private def rt201:Nat×Nat:=(71055063,3875334)
private def rt202:Nat×Nat:=(60498331,4575475)
private def rt203:Nat×Nat:=(223707882,1143155)
private def rt204:Nat×Nat:=(48869693,5695962)
private def rt205:Nat×Nat:=(136205021,1959657)
private def rt206:Nat×Nat:=(164034089,1602773)
private def rt207:Nat×Nat:=(51912919,5353661)
private def rt208:Nat×Nat:=(58375516,4743302)
private def rt209:Nat×Nat:=(126608676,2114623)
private def rt210:Nat×Nat:=(119356170,2253872)
private def rt211:Nat×Nat:=(119356362,2253868)
private def rt212:Nat×Nat:=(156015120,1694347)
private def rt213:Nat×Nat:=(60838018,4548620)
private def rt214:Nat×Nat:=(123289077,2178360)
private def rt215:Nat×Nat:=(126805788,2110839)
private def rt216:Nat×Nat:=(192326504,1348297)
private def rt217:Nat×Nat:=(127502117,2097469)
private def rt218:Nat×Nat:=(137692822,1937252)
private def rt219:Nat×Nat:=(127502255,2097467)
private def rt220:Nat×Nat:=(45305498,6153870)
private def rt221:Nat×Nat:=(119250878,2255893)
private def rt222:Nat×Nat:=(112697047,2393224)
private def rt223:Nat×Nat:=(126992142,2107261)
private def rt224:Nat×Nat:=(112697185,2393221)
private def rt225:Nat×Nat:=(42575870,6556766)
private def rt226:Nat×Nat:=(84830077,3224837)
private def rt227:Nat×Nat:=(159090413,1659228)
private def rt228:Nat×Nat:=(162085644,1625024)
private def rt229:Nat×Nat:=(71286845,3862682)
private def rt230:Nat×Nat:=(121515541,2212412)
private def rt231:Nat×Nat:=(121515679,2212409)
private def rt232:Nat×Nat:=(125256542,2140584)
private def rt233:Nat×Nat:=(93996495,2894211)
private def rt234:Nat×Nat:=(113599186,2371715)
private def rt235:Nat×Nat:=(122454652,2194381)
private def rt236:Nat×Nat:=(122411278,2195213)
private def rt237:Nat×Nat:=(128442565,2079413)
private def rt238:Nat×Nat:=(128442703,2079410)
private def rt239:Nat×Nat:=(65477182,4214042)
private def rt240:Nat×Nat:=(112223097,2404525)
private def rt241:Nat×Nat:=(201808884,1269760)
private def rt242:Nat×Nat:=(112302227,2402638)
private def rt243:Nat×Nat:=(112340537,2401725)
private def rt244:Nat×Nat:=(112340748,2401720)
private def rt245:Nat×Nat:=(121021840,2221891)
private def rt246:Nat×Nat:=(168822612,1548090)
private def rt247:Nat×Nat:=(98553272,2758156)
private def rt248:Nat×Nat:=(180132726,1449290)
private def rt249:Nat×Nat:=(171960176,1516978)
private def rt250:Nat×Nat:=(150890880,1752864)
private def rt251:Nat×Nat:=(218253636,1173956)
private def rt252:Nat×Nat:=(119883215,2243752)
private def rt253:Nat×Nat:=(121548886,2211771)
private def rt254:Nat×Nat:=(121549024,2211769)
private def rt255:Nat×Nat:=(113599324,2371711)
private def rt256:Nat×Nat:=(68708705,4012225)
private def rt257:Nat×Nat:=(126945615,2108154)
private def rt258:Nat×Nat:=(182203024,1432143)
private def rt259:Nat×Nat:=(128134637,2085325)
private def rt260:Nat×Nat:=(171895102,1517517)
private def rt261:Nat×Nat:=(112223309,2404520)
private def rt262:Nat×Nat:=(183183390,1424023)
private def rt263:Nat×Nat:=(102572168,2641655)
private def rt264:Nat×Nat:=(112302439,2402633)
private def rt265:Nat×Nat:=(121022033,2221887)
private def rt266:Nat×Nat:=(100835389,2692001)
private def rt267:Nat×Nat:=(43681091,6386865)
private def rt268:Nat×Nat:=(85262361,3207206)
private def rt269:Nat×Nat:=(68718308,4011627)
private def rt270:Nat×Nat:=(220407716,1161792)
private def rt271:Nat×Nat:=(156092600,1693462)
private def rt272:Nat×Nat:=(74203335,3703475)
private def rt273:Nat×Nat:=(97530162,2787814)
private def rt274:Nat×Nat:=(99404472,2733481)
private def rt275:Nat×Nat:=(80990837,3381417)
private def rt276:Nat×Nat:=(184937837,1409492)
private def rt277:Nat×Nat:=(110202672,2452698)
private def rt278:Nat×Nat:=(88621535,3080374)
private def rt279:Nat×Nat:=(90339788,3020862)
private def rt280:Nat×Nat:=(224130916,1140766)
private def rt281:Nat×Nat:=(272405663,914522)
private def rt282:Nat×Nat:=(199284291,1290670)
private def rt283:Nat×Nat:=(106819167,2533372)
private def rt284:Nat×Nat:=(62155640,4447879)
private def rt285:Nat×Nat:=(78174092,3511128)
private def rt286:Nat×Nat:=(82990720,3299853)
private def rt287:Nat×Nat:=(272965314,912556)
private def rt288:Nat×Nat:=(74715698,3675506)
private def rt289:Nat×Nat:=(132970963,2008358)
private def rt290:Nat×Nat:=(149528529,1768421)
private def rt291:Nat×Nat:=(156343159,1690601)
private def rt292:Nat×Nat:=(132917560,2009162)
private def rt293:Nat×Nat:=(127171820,2103811)
private def rt294:Nat×Nat:=(42192205,6615745)
private def rt295:Nat×Nat:=(75402597,3642595)
private def rt296:Nat×Nat:=(42175497,6618525)
private def rt297:Nat×Nat:=(133210813,2004746)
private def rt298:Nat×Nat:=(92717050,2938525)
private def rt299:Nat×Nat:=(121972019,2203647)
private def rt300:Nat×Nat:=(59851940,4626578)
private def rt301:Nat×Nat:=(108001094,2505191)
private def rt302:Nat×Nat:=(131889447,2024644)
private def rt303:Nat×Nat:=(86079703,3173871)
private def rt304:Nat×Nat:=(61747526,4476715)
private def rt305:Nat×Nat:=(123644812,2171530)
private def rt306:Nat×Nat:=(123856055,2167474)
private def rt307:Nat×Nat:=(128701494,2074441)
private def rt308:Nat×Nat:=(117284597,2293646)
private def rt309:Nat×Nat:=(78877048,3477783)
private def rt310:Nat×Nat:=(83804456,3266666)
private def rt311:Nat×Nat:=(128314315,2081875)
private def rt312:Nat×Nat:=(46163630,6036390)
private def rt313:Nat×Nat:=(132069125,2021939)
private def rt314:Nat×Nat:=(154721023,1709125)
private def rt315:Nat×Nat:=(120631843,2229379)
private def rt316:Nat×Nat:=(194164482,1333074)
private def rt317:Nat×Nat:=(170409859,1529964)
private def rt318:Nat×Nat:=(200767018,1278389)
private def rt319:Nat×Nat:=(213338415,1201712)
private def rt320:Nat×Nat:=(134034250,1992346)
private def rt321:Nat×Nat:=(145221179,1823884)
private def rt322:Nat×Nat:=(244206889,1027396)
private def rt323:Nat×Nat:=(187507789,1388207)
private def rt324:Nat×Nat:=(88226231,3094066)
private def rt325:Nat×Nat:=(47578034,5852684)
private def rt326:Nat×Nat:=(94526221,2875864)
private def rt327:Nat×Nat:=(177730849,1469183)
private def rt328:Nat×Nat:=(117486571,2289768)
private def rt329:Nat×Nat:=(132634885,2013419)
private def rt330:Nat×Nat:=(69549827,3959871)
private def rt331:Nat×Nat:=(118754111,2265431)
private def rt332:Nat×Nat:=(83641544,3273310)
private def rt333:Nat×Nat:=(70985427,3879135)
private def rt334:Nat×Nat:=(56837733,4878965)
private def rt335:Nat×Nat:=(87749088,3110592)
private def rt336:Nat×Nat:=(181062026,1441593)
private def rt337:Nat×Nat:=(111400088,2424148)
private def rt338:Nat×Nat:=(123676377,2170923)
private def rt339:Nat×Nat:=(111400300,2424143)
private def rt340:Nat×Nat:=(157247057,1680279)
private def rt341:Nat×Nat:=(123978853,2165116)
private def rt342:Nat×Nat:=(199132390,1291928)
private def rt343:Nat×Nat:=(178412536,1463537)
private def rt344:Nat×Nat:=(164522520,1597196)
private def rt345:Nat×Nat:=(145878246,1813989)
private def rt346:Nat×Nat:=(124401307,2157005)
private def rt347:Nat×Nat:=(202781871,1261701)
private def rt348:Nat×Nat:=(174335675,1497303)
private def rt349:Nat×Nat:=(156631110,1687313)
private def rt350:Nat×Nat:=(158101821,1670518)
private def rt351:Nat×Nat:=(233397784,1088436)
private def rt352:Nat×Nat:=(187101237,1391574)
private def rt353:Nat×Nat:=(206781953,1238737)
private def rt354:Nat×Nat:=(205986755,1243228)
private def rt355:Nat×Nat:=(138422257,1926268)
private def rt356:Nat×Nat:=(185961045,1401018)
private def rt357:Nat×Nat:=(129267485,2064128)
private def rt358:Nat×Nat:=(129267623,2064126)
private def rt359:Nat×Nat:=(139198531,1914578)
private def rt360:Nat×Nat:=(141515522,1879687)
private def rt361:Nat×Nat:=(140796966,1890507)
private def rt362:Nat×Nat:=(141515661,1879685)
private def rt363:Nat×Nat:=(138197942,1929646)
private def rt364:Nat×Nat:=(234250528,1083620)
private def rt365:Nat×Nat:=(127721577,2093256)
private def rt366:Nat×Nat:=(114462553,2351129)
private def rt367:Nat×Nat:=(128497851,2078351)
private def rt368:Nat×Nat:=(127497262,2097562)
private def rt369:Nat×Nat:=(171662053,1519447)
private def rt370:Nat×Nat:=(61248885,4516137)
private def rt371:Nat×Nat:=(92196762,2956545)
private def rt372:Nat×Nat:=(78065862,3516262)
private def rt373:Nat×Nat:=(76445605,3593119)
private def rt374:Nat×Nat:=(132853228,2010131)
private def rt375:Nat×Nat:=(137808168,1935515)
private def rt376:Nat×Nat:=(179948088,1450819)
private def rt377:Nat×Nat:=(120119701,2239212)
private def rt378:Nat×Nat:=(120119894,2239208)
private def rt379:Nat×Nat:=(169640166,1538754)
private def rt380:Nat×Nat:=(123791723,2168709)
private def rt381:Nat×Nat:=(113835247,2366086)
private def rt382:Nat×Nat:=(128249983,2083110)
private def rt383:Nat×Nat:=(45826852,6080131)
private def rt384:Nat×Nat:=(181217927,1440302)
private def rt385:Nat×Nat:=(120623159,2229545)
private def rt386:Nat×Nat:=(43097224,6476620)
private def rt387:Nat×Nat:=(85033994,3216520)
private def rt388:Nat×Nat:=(160175614,1646836)
private def rt389:Nat×Nat:=(181245478,1440074)
private def rt390:Nat×Nat:=(76615918,3585040)
private def rt391:Nat×Nat:=(179513002,1454423)
private def rt392:Nat×Nat:=(73567914,3738162)
private def rt393:Nat×Nat:=(89722751,3042233)
private def rt394:Nat×Nat:=(188487385,1380094)
private def rt395:Nat×Nat:=(106914932,2531088)
private def rt396:Nat×Nat:=(84754843,3227905)
private def rt397:Nat×Nat:=(90724198,3007548)
private def rt398:Nat×Nat:=(181082592,1441423)
private def rt399:Nat×Nat:=(68598579,4019080)
private def rt400:Nat×Nat:=(65713830,4198636)
private def rt401:Nat×Nat:=(53815573,5160339)
private def rt402:Nat×Nat:=(53796512,5162204)
private def rt403:Nat×Nat:=(172810906,1509932)
private def rt404:Nat×Nat:=(68835227,4004350)
private def rt405:Nat×Nat:=(182554578,1429231)
private def rt406:Nat×Nat:=(180299578,1447908)
private def rt407:Nat×Nat:=(190608301,1362527)
private def rt408:Nat×Nat:=(95713588,2840474)
private def rt409:Nat×Nat:=(159668909,1652622)
private def rt410:Nat×Nat:=(187884121,1385090)
private def rt411:Nat×Nat:=(159969963,1649184)
private def rt412:Nat×Nat:=(140072920,1901411)
private def rt413:Nat×Nat:=(147462255,1792017)
private def rt414:Nat×Nat:=(152543500,1733992)
private def rt415:Nat×Nat:=(143902196,1843746)
private def rt416:Nat×Nat:=(237059123,1067760)
private def rt417:Nat×Nat:=(272609579,913806)
private def rt418:Nat×Nat:=(90525748,3014421)
private def rt419:Nat×Nat:=(123960834,2165462)
private def rt420:Nat×Nat:=(44034038,6333849)
private def rt421:Nat×Nat:=(165087215,1590747)
private def rt422:Nat×Nat:=(207088185,1237008)
private def rt423:Nat×Nat:=(94784190,2867415)
private def rt424:Nat×Nat:=(120646747,2229092)
private def rt425:Nat×Nat:=(119883353,2243750)
private def rt426:Nat×Nat:=(122545421,2192638)
private def rt427:Nat×Nat:=(63207608,4373821)
private def rt428:Nat×Nat:=(132997305,2007961)
private def rt429:Nat×Nat:=(116493732,2308830)
private def rt430:Nat×Nat:=(138971971,1917990)
private def rt431:Nat×Nat:=(60086210,4608057)
private def rt432:Nat×Nat:=(45821642,6080808)
private def rt433:Nat×Nat:=(127404422,2099345)
private def rt434:Nat×Nat:=(189587768,1370980)
private def rt435:Nat×Nat:=(68708688,4012226)
private def rt436:Nat×Nat:=(172756653,1510381)
private def rt437:Nat×Nat:=(127159123,2104055)
private def rt438:Nat×Nat:=(65587307,4206511)
private def rt439:Nat×Nat:=(161457816,1632193)
private def rt440:Nat×Nat:=(104336375,2592569)
private def rt441:Nat×Nat:=(104299418,2593451)
private def rt442:Nat×Nat:=(143825733,1844898)
private def rt443:Nat×Nat:=(89114795,3063290)
private def rt444:Nat×Nat:=(128195216,2084162)
private def rt445:Nat×Nat:=(170513606,1528959)
private def rt446:Nat×Nat:=(159501993,1654528)
private def rt447:Nat×Nat:=(229445819,1110753)
private def rt448:Nat×Nat:=(64530314,4280702)
private def rt449:Nat×Nat:=(124733241,2150632)
private def rt450:Nat×Nat:=(134501708,1985307)
private def rt451:Nat×Nat:=(106665750,2537030)
private def rt452:Nat×Nat:=(68459702,4027724)
private def rt453:Nat×Nat:=(126270139,2121123)
private def rt454:Nat×Nat:=(142691804,1861973)
private def rt455:Nat×Nat:=(63394865,4360638)
private def rt456:Nat×Nat:=(124289134,2159159)
private def rt457:Nat×Nat:=(132135072,2020946)
private def rt458:Nat×Nat:=(132618882,2013660)
private def rt459:Nat×Nat:=(133395156,2001970)
private def rt460:Nat×Nat:=(132394567,2017038)
private def rt461:Nat×Nat:=(128864072,2071320)
private def rt462:Nat×Nat:=(129640346,2058513)
private def rt463:Nat×Nat:=(128639757,2075626)
private def rt464:Nat×Nat:=(159614460,1653244)
private def rt465:Nat×Nat:=(146415697,1805896)
private def rt466:Nat×Nat:=(59834698,4627941)
private def rt467:Nat×Nat:=(122210937,2199060)
private def rt468:Nat×Nat:=(117148625,2296256)
private def rt469:Nat×Nat:=(124714551,2150991)
private def rt470:Nat×Nat:=(117148817,2296253)
private def rt471:Nat×Nat:=(124401131,2157008)
private def rt472:Nat×Nat:=(179130534,1457590)
private def rt473:Nat×Nat:=(116765907,2303605)
private def rt474:Nat×Nat:=(229445799,1110753)
private def rt475:Nat×Nat:=(65437314,4216849)
private def rt476:Nat×Nat:=(125087995,2143820)
private def rt477:Nat×Nat:=(136392186,1956838)
private def rt478:Nat×Nat:=(125474297,2136403)
private def rt479:Nat×Nat:=(104181244,2596268)
private def rt480:Nat×Nat:=(137176936,1945021)
private def rt481:Nat×Nat:=(108677521,2489063)
private def rt482:Nat×Nat:=(62582065,4417859)
private def rt483:Nat×Nat:=(123971224,2165262)
private def rt484:Nat×Nat:=(190608251,1362528)
private def rt485:Nat×Nat:=(130440937,2046457)
private def rt486:Nat×Nat:=(69119576,3986651)
private def rt487:Nat×Nat:=(126528234,2116168)
private def rt488:Nat×Nat:=(144067190,1841262)
private def rt489:Nat×Nat:=(62974783,4390211)
private def rt490:Nat×Nat:=(124124828,2162313)
private def rt491:Nat×Nat:=(131259487,2034131)
private def rt492:Nat×Nat:=(202249824,1266108)
private def rt493:Nat×Nat:=(115660304,2324832)
private def rt494:Nat×Nat:=(64363548,4292442)
private def rt495:Nat×Nat:=(155262284,1702944)
private def rt496:Nat×Nat:=(185950406,1401106)
private def rt497:Nat×Nat:=(68563381,4021270)
private def rt498:Nat×Nat:=(103147969,2624964)
private def rt499:Nat×Nat:=(164465451,1597847)
private def rt500:Nat×Nat:=(79546373,3446033)
private def rt501:Nat×Nat:=(83531593,3277794)
private def rt502:Nat×Nat:=(115548120,2326986)
private def rt503:Nat×Nat:=(202346794,1265305)
private def rt504:Nat×Nat:=(120118891,2239227)
private def rt505:Nat×Nat:=(74816299,3670406)
private def rt506:Nat×Nat:=(45518182,6123764)
private def rt507:Nat×Nat:=(172709261,1510774)
private def rt508:Nat×Nat:=(145267610,1823185)
private def rt509:Nat×Nat:=(80144864,3417643)
private def rt510:Nat×Nat:=(122456099,2194353)
private def rt511:Nat×Nat:=(119981408,2241867)
private def rt512:Nat×Nat:=(123927490,2166102)
private def rt513:Nat×Nat:=(98073567,2772062)
private def rt514:Nat×Nat:=(59017774,4692526)
private def rt515:Nat×Nat:=(93602362,2907862)
private def rt516:Nat×Nat:=(57006880,4864043)
private def rt517:Nat×Nat:=(45247868,6162028)
private def rt518:Nat×Nat:=(144404925,1836176)
private def rt519:Nat×Nat:=(97098892,2800316)
private def rt520:Nat×Nat:=(44006732,6337714)
private def rt521:Nat×Nat:=(85389729,3202011)
private def rt522:Nat×Nat:=(58339512,4746479)
private def rt523:Nat×Nat:=(58033105,4773510)
private def rt524:Nat×Nat:=(101057510,2685563)
private def rt525:Nat×Nat:=(44400114,6282030)
private def rt526:Nat×Nat:=(48670605,5719596)
private def rt527:Nat×Nat:=(83184534,3291949)
private def rt528:Nat×Nat:=(43839356,6362536)
private def rt529:Nat×Nat:=(148135414,1784330)
private def rt530:Nat×Nat:=(48610025,5726788)
private def rt531:Nat×Nat:=(77505931,3542822)
private def rt532:Nat×Nat:=(133456112,2001052)
private def rt533:Nat×Nat:=(59411482,4661400)
private def rt534:Nat×Nat:=(61777549,4474497)
private def rt535:Nat×Nat:=(86965896,3137729)
private def rt536:Nat×Nat:=(129787826,2056292)
private def rt537:Nat×Nat:=(220880319,1159123)
private def rt538:Nat×Nat:=(90367806,3019892)
private def rt539:Nat×Nat:=(79963715,3426236)
private def rt540:Nat×Nat:=(82098736,3336232)
private def rt541:Nat×Nat:=(85104646,3213638)
private def rt542:Nat×Nat:=(106199550,2548145)
private def rt543:Nat×Nat:=(83670583,3272126)
private def rt544:Nat×Nat:=(172007568,1516585)
private def rt545:Nat×Nat:=(90350537,3020490)
private def rt546:Nat×Nat:=(119416014,2252723)
private def rt547:Nat×Nat:=(122382348,2195769)
private def rt548:Nat×Nat:=(93599980,2907944)
private def rt549:Nat×Nat:=(90528501,3014326)
private def rt550:Nat×Nat:=(92181185,2957085)
private def rt551:Nat×Nat:=(47250297,5895251)
private def rt552:Nat×Nat:=(52117789,5331525)
private def rt553:Nat×Nat:=(49385318,5634750)
private def rt554:Nat×Nat:=(60290695,4591890)
private def rt555:Nat×Nat:=(76130096,3608085)
private def rt556:Nat×Nat:=(53248953,5215801)
private def rt557:Nat×Nat:=(49451204,5626928)
private def rt558:Nat×Nat:=(179177926,1457198)
private def rt559:Nat×Nat:=(61528985,4493993)
private def rt560:Nat×Nat:=(154489790,1711766)
private def rt561:Nat×Nat:=(61265560,4514819)
private def rt562:Nat×Nat:=(122770589,2188315)
private def rt563:Nat×Nat:=(127696923,2093729)
private def rt564:Nat×Nat:=(239509333,1053923)
private def rt565:Nat×Nat:=(69804779,3944002)
private def rt566:Nat×Nat:=(86495609,3156909)
private def rt567:Nat×Nat:=(60916227,4542437)
private def rt568:Nat×Nat:=(211724673,1210825)
private def rt569:Nat×Nat:=(150189087,1760878)
private def rt570:Nat×Nat:=(63882653,4326297)
private def rt571:Nat×Nat:=(127453493,2098403)
private def rt572:Nat×Nat:=(127194503,2103375)
private def rt573:Nat×Nat:=(116099002,2316409)
private def rt574:Nat×Nat:=(128791490,2072713)
private def rt575:Nat×Nat:=(126109486,2124208)
private def rt576:Nat×Nat:=(242822054,1035216)
private def rt577:Nat×Nat:=(127560707,2096344)
private def rt578:Nat×Nat:=(49859103,5578505)
private def rt579:Nat×Nat:=(244740579,1024382)
private def rt580:Nat×Nat:=(143238054,1853748)
private def rt581:Nat×Nat:=(129944594,2053932)
private def rt582:Nat×Nat:=(138295630,1928175)
private def rt583:Nat×Nat:=(63209522,4373686)
private def rt584:Nat×Nat:=(128719935,2074087)
private def rt585:Nat×Nat:=(128720073,2074084)
private def rt586:Nat×Nat:=(139663149,1907581)
private def rt587:Nat×Nat:=(140394932,1896562)
private def rt588:Nat×Nat:=(139663287,1907579)
private def rt589:Nat×Nat:=(138237551,1929049)
private def rt590:Nat×Nat:=(61923256,4464239)
private def rt591:Nat×Nat:=(121245961,2217588)
private def rt592:Nat×Nat:=(79216054,3461702)
private def rt593:Nat×Nat:=(189562747,1371187)
private def rt594:Nat×Nat:=(139682938,1907283)
private def rt595:Nat×Nat:=(132737882,2011868)
private def rt596:Nat×Nat:=(43817006,6365971)
private def rt597:Nat×Nat:=(102431616,2645730)
private def rt598:Nat×Nat:=(195103137,1325300)
private def rt599:Nat×Nat:=(182572898,1429079)
private def rt600:Nat×Nat:=(137197158,1944716)
private def rt601:Nat×Nat:=(133030864,2007456)
private def rt602:Nat×Nat:=(95573626,2844531)
private def rt603:Nat×Nat:=(133210780,2004747)
private def rt604:Nat×Nat:=(263155332,947026)
private def rt605:Nat×Nat:=(83236848,3289815)
private def rt606:Nat×Nat:=(189118390,1374867)
private def rt607:Nat×Nat:=(94205547,2886970)
private def rt608:Nat×Nat:=(61542040,4492960)
private def rt609:Nat×Nat:=(82971976,3300618)
private def rt610:Nat×Nat:=(89431776,3052311)
private def rt611:Nat×Nat:=(148187903,1783731)
private def rt612:Nat×Nat:=(107631182,2514011)
private def rt613:Nat×Nat:=(70784794,3890088)
private def rt614:Nat×Nat:=(96337820,2822378)
private def rt615:Nat×Nat:=(164798855,1594040)
private def rt616:Nat×Nat:=(189197974,1374208)
private def rt617:Nat×Nat:=(138806184,1920486)
private def rt618:Nat×Nat:=(133950831,1993602)
private def rt619:Nat×Nat:=(91335014,2986392)
private def rt620:Nat×Nat:=(112991302,2386209)
private def rt621:Nat×Nat:=(139824599,1905150)
private def rt622:Nat×Nat:=(85077144,3214760)
private def rt623:Nat×Nat:=(234043354,1084790)
private def rt624:Nat×Nat:=(158332258,1667886)
private def rt625:Nat×Nat:=(210134012,1219808)
private def rt626:Nat×Nat:=(124405812,2156918)
private def rt627:Nat×Nat:=(113165668,2382051)
private def rt628:Nat×Nat:=(125182086,2142014)
private def rt629:Nat×Nat:=(116892599,2301172)
private def rt630:Nat×Nat:=(127072701,2105714)
private def rt631:Nat×Nat:=(130431766,2046595)
private def rt632:Nat×Nat:=(123404200,2176149)
private def rt633:Nat×Nat:=(124181497,2161225)
private def rt634:Nat×Nat:=(127122154,2104764)
private def rt635:Nat×Nat:=(128188370,2084293)
private def rt636:Nat×Nat:=(128241002,2083283)
private def rt637:Nat×Nat:=(122450749,2194456)
private def rt638:Nat×Nat:=(250215088,993467)
private def rt639:Nat×Nat:=(127860489,2090588)
private def rt640:Nat×Nat:=(180693606,1444644)
private def rt641:Nat×Nat:=(94571100,2874309)
private def rt642:Nat×Nat:=(165574203,1585186)
private def rt643:Nat×Nat:=(89166336,3061505)
private def rt644:Nat×Nat:=(200744235,1278578)
private def rt645:Nat×Nat:=(186212698,1398933)
private def rt646:Nat×Nat:=(190860626,1360438)
private def rt647:Nat×Nat:=(166227833,1577722)
private def rt648:Nat×Nat:=(185503118,1404810)
private def rt649:Nat×Nat:=(89277058,3057670)
private def rt650:Nat×Nat:=(131035516,2037504)
private def rt651:Nat×Nat:=(94473769,2877680)
private def rt652:Nat×Nat:=(247532228,1008618)
private def rt653:Nat×Nat:=(49519148,5618862)
private def rt654:Nat×Nat:=(274053743,908732)
private def rt655:Nat×Nat:=(130341838,2047950)
private def rt656:Nat×Nat:=(183727030,1419521)
private def rt657:Nat×Nat:=(224991363,1135907)
private def rt658:Nat×Nat:=(53448536,5196265)
private def rt659:Nat×Nat:=(275590641,903331)
private def rt660:Nat×Nat:=(167381269,1564550)
private def rt661:Nat×Nat:=(61539581,4493155)
private def rt662:Nat×Nat:=(278755284,892212)
private def rt663:Nat×Nat:=(201135056,1275341)
private def rt664:Nat×Nat:=(161981423,1626214)
private def rt665:Nat×Nat:=(48383699,5753656)
private def rt666:Nat×Nat:=(273609636,910292)
private def rt667:Nat×Nat:=(127353166,2100329)
private def rt668:Nat×Nat:=(148541124,1779697)
private def rt669:Nat×Nat:=(147126714,1795849)
private def rt670:Nat×Nat:=(46789520,5955098)
private def rt671:Nat×Nat:=(86478158,3157621)
private def rt672:Nat×Nat:=(147870457,1787356)
private def rt673:Nat×Nat:=(232975960,1090818)
private def rt674:Nat×Nat:=(50718908,5482670)
private def rt675:Nat×Nat:=(88015056,3101380)
private def rt676:Nat×Nat:=(45654071,6104528)
private def rt677:Nat×Nat:=(86034051,3175733)
private def rt678:Nat×Nat:=(262595681,948992)
private def rt679:Nat×Nat:=(189815066,1369097)
private def rt680:Nat×Nat:=(188894731,1376720)
private def rt681:Nat×Nat:=(215778519,1187933)
private def rt682:Nat×Nat:=(185158283,1407666)
private def rt683:Nat×Nat:=(165454874,1586549)
private def rt684:Nat×Nat:=(180951217,1442511)
private def rt685:Nat×Nat:=(98759997,2752163)
private def rt686:Nat×Nat:=(109228229,2475932)
private def rt687:Nat×Nat:=(155062124,1705230)
private def rt688:Nat×Nat:=(44922227,6208123)
private def rt689:Nat×Nat:=(143365669,1851826)
private def rt690:Nat×Nat:=(135571088,1969203)
private def rt691:Nat×Nat:=(46410719,6004297)
private def rt692:Nat×Nat:=(122159987,2200038)
private def rt693:Nat×Nat:=(155163640,1704071)
private def rt694:Nat×Nat:=(170725366,1527205)
private def rt695:Nat×Nat:=(246197140,1016157)
private def rt696:Nat×Nat:=(192757759,1344725)
private def rt697:Nat×Nat:=(61421885,4502460)
private def rt698:Nat×Nat:=(123517444,2173975)
private def rt699:Nat×Nat:=(128022754,2087473)
private def rt700:Nat×Nat:=(143987822,1842457)
private def rt701:Nat×Nat:=(209297603,1224531)
private def rt702:Nat×Nat:=(177406912,1471866)
private def rt703:Nat×Nat:=(56528281,4906265)
private def rt704:Nat×Nat:=(114644790,2346784)
private def rt705:Nat×Nat:=(117822926,2283310)
private def rt706:Nat×Nat:=(163926490,1604002)
private def rt707:Nat×Nat:=(147612805,1790298)
private def rt708:Nat×Nat:=(152646497,1732815)
private def rt709:Nat×Nat:=(144655890,1832397)
private def rt710:Nat×Nat:=(204527017,1251471)
private def rt711:Nat×Nat:=(148940934,1775131)
private def rt712:Nat×Nat:=(153555115,1722439)
private def rt713:Nat×Nat:=(148116430,1784547)
private def rt714:Nat×Nat:=(152991044,1728881)
private def rt715:Nat×Nat:=(145608880,1818046)
private def rt716:Nat×Nat:=(149048796,1773900)
private def rt717:Nat×Nat:=(154282568,1714132)
private def rt718:Nat×Nat:=(153426899,1723903)
private def rt719:Nat×Nat:=(156624118,1687392)
private def rt720:Nat×Nat:=(169083404,1545112)
private def rt721:Nat×Nat:=(159470271,1654890)
private def rt722:Nat×Nat:=(148229834,1783252)
private def rt723:Nat×Nat:=(153068627,1727995)
private def rt724:Nat×Nat:=(93047412,2927083)
private def rt725:Nat×Nat:=(309968292,782537)
private def rt726:Nat×Nat:=(98877773,2748749)
private def rt727:Nat×Nat:=(140684578,1892200)
private def rt728:Nat×Nat:=(139328528,1912620)
private def rt729:Nat×Nat:=(46315107,6016716)
private def rt730:Nat×Nat:=(132568528,2014418)
private def rt731:Nat×Nat:=(161530314,1631366)
private def rt732:Nat×Nat:=(56532668,4905878)
private def rt733:Nat×Nat:=(50796821,5474252)
private def rt734:Nat×Nat:=(114149419,2358595)
private def rt735:Nat×Nat:=(128224045,2083608)
private def rt736:Nat×Nat:=(114149557,2358592)
private def rt737:Nat×Nat:=(58907143,4701273)
private def rt738:Nat×Nat:=(54096353,5132855)
private def rt739:Nat×Nat:=(80568298,3398650)
private def rt740:Nat×Nat:=(153582205,1722130)
private def rt741:Nat×Nat:=(162684716,1618183)
private def rt742:Nat×Nat:=(120646885,2229090)
private def rt743:Nat×Nat:=(170389250,1530200)
private def rt744:Nat×Nat:=(168815711,1548169)
private def rt745:Nat×Nat:=(263261060,946654)
private def rt746:Nat×Nat:=(127434362,2098770)
private def rt747:Nat×Nat:=(65729272,4197674)
private def rt748:Nat×Nat:=(143825719,1844898)
private def rt749:Nat×Nat:=(121382672,2214963)
private def rt750:Nat×Nat:=(144834631,1829705)
private def rt751:Nat×Nat:=(62607874,4416042)
private def rt752:Nat×Nat:=(48695011,5716699)
private def rt753:Nat×Nat:=(83479463,3279920)
private def rt754:Nat×Nat:=(61565655,4491094)
private def rt755:Nat×Nat:=(54340444,5108963)
private def rt756:Nat×Nat:=(64556684,4278845)
private def rt757:Nat×Nat:=(127200748,2103255)
private def rt758:Nat×Nat:=(143825694,1844898)
private def rt759:Nat×Nat:=(108114378,2502490)
private def rt760:Nat×Nat:=(180602821,1445396)
private def rt761:Nat×Nat:=(187336659,1389624)
private def rt762:Nat×Nat:=(180163399,1449036)
private def rt763:Nat×Nat:=(109649291,2465893)
private def rt764:Nat×Nat:=(123881067,2166993)
private def rt765:Nat×Nat:=(71070024,3874517)
private def rt766:Nat×Nat:=(109605917,2466927)
private def rt767:Nat×Nat:=(194692246,1328703)
private def rt768:Nat×Nat:=(122108382,2201029)
private def rt769:Nat×Nat:=(132101070,2021458)
private def rt770:Nat×Nat:=(149563651,1768020)
private def rt771:Nat×Nat:=(128614509,2076111)
private def rt772:Nat×Nat:=(139077429,1916402)
private def rt773:Nat×Nat:=(128614647,2076109)
private def rt774:Nat×Nat:=(136631634,1953233)
private def rt775:Nat×Nat:=(143825749,1844898)
private def rt776:Nat×Nat:=(189546370,1371323)
private def rt777:Nat×Nat:=(92874184,2933083)
private def rt778:Nat×Nat:=(119498681,2251135)
private def rt779:Nat×Nat:=(116831974,2302336)
private def rt780:Nat×Nat:=(129459696,2061234)
private def rt781:Nat×Nat:=(138388999,1926769)
private def rt782:Nat×Nat:=(131088809,2036701)
private def rt783:Nat×Nat:=(111311161,2426268)
private def rt784:Nat×Nat:=(195952001,1318269)
private def rt785:Nat×Nat:=(181033288,1441831)
private def rt786:Nat×Nat:=(126908474,2108867)
private def rt787:Nat×Nat:=(132798065,2010962)
private def rt788:Nat×Nat:=(127412099,2099198)
private def rt789:Nat×Nat:=(132233994,2019456)
private def rt790:Nat×Nat:=(127457606,2098324)
private def rt791:Nat×Nat:=(133525518,2000007)
private def rt792:Nat×Nat:=(148262512,1782879)
private def rt793:Nat×Nat:=(81299046,3368847)
private def rt794:Nat×Nat:=(131291979,2033642)
private def rt795:Nat×Nat:=(132816961,2010677)
private def rt796:Nat×Nat:=(135931646,1963774)
private def rt797:Nat×Nat:=(169453082,1540891)
private def rt798:Nat×Nat:=(141732788,1876415)
private def rt799:Nat×Nat:=(127525503,2097020)
private def rt800:Nat×Nat:=(132311577,2018288)
private def rt801:Nat×Nat:=(129043255,2067879)
private def rt802:Nat×Nat:=(121132981,2219757)
private def rt803:Nat×Nat:=(121004206,2222229)
private def rt804:Nat×Nat:=(128479184,2078709)
private def rt805:Nat×Nat:=(122494404,2193617)
private def rt806:Nat×Nat:=(129770708,2056550)
private def rt807:Nat×Nat:=(126409068,2118456)
private def rt808:Nat×Nat:=(132176836,2020317)
private def rt809:Nat×Nat:=(134480298,1985629)
private def rt810:Nat×Nat:=(128556767,2077220)
private def rt811:Nat×Nat:=(242712509,1035835)
private def rt812:Nat×Nat:=(121885262,2205313)
private def rt813:Nat×Nat:=(125085466,2143869)
private def rt814:Nat×Nat:=(131170596,2035469)
private def rt815:Nat×Nat:=(134602246,1983793)
private def rt816:Nat×Nat:=(97071071,2801123)
private def rt817:Nat×Nat:=(115362637,2330547)
private def rt818:Nat×Nat:=(217791452,1176566)
private def rt819:Nat×Nat:=(149357599,1770373)
private def rt820:Nat×Nat:=(60356052,4586723)
private def rt821:Nat×Nat:=(122414854,2195145)
private def rt822:Nat×Nat:=(117912156,2281597)
private def rt823:Nat×Nat:=(125801217,2130127)
private def rt824:Nat×Nat:=(117912349,2281593)
private def rt825:Nat×Nat:=(166502602,1574584)
private def rt826:Nat×Nat:=(119677717,2247698)
private def rt827:Nat×Nat:=(176810524,1476806)
private def rt828:Nat×Nat:=(113516095,2373696)
private def rt829:Nat×Nat:=(96849292,2807552)
private def rt830:Nat×Nat:=(131214050,2034815)

namespace p_0_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![2035719094138,26405671644,21269635459,0],
![0,123619527141,0,0],
vx46,
vx60,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,662028327810,23174865999,0],
![24674403423001,0,120063320745,960482964],
vx0,
![19008926484960,316611691535,4468047359,0],
![25364812578041,283749954904,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![635935335964,51513396308,12004901462,249721214]
    | 3 => vx47
    | 4 => vx47
    | 5 => ![2105468497213,105928359451,18080706583,417307194]
    | 7 => vx5
    | 9 => ![1807852646605,105928359451,18319254947,417307194]
    | 10 => vx5
    | 12 => ![1828509507605,106169460352,20027840374,415036899]
    | 13 => vx5
    | 15 => ![2462647867607,105928359451,18080706583,417307194]
    | 16 => ![3612348971606,146575867664,35627532175,296887434]
    | 17 => ![1866603067606,105928359451,18080706583,417307194]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt473,rt0,rt1,rt0,rt2,rt0,rt5,rt2,rt5,rt2,rt0,rt1,rt266,rt213,rt214,rt1,rt707,rt708] [rt22,rt22,rt22,rt22,rt22,rt22,rt275,rt275,rt1,rt474,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt709,rt709,rt707,rt708],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt5,rt5,rt1,rt652,rt276,rt2,rt277,rt0,rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt0,rt2,rt2,rt133,rt96,rt97,rt710,rt413,rt414] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt203,rt36,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt36,rt14,rt98,rt415,rt415,rt413,rt414],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt0,rt4,rt2,rt276,rt2,rt277,rt0,rt1,rt0,rt4,rt0,rt2,rt1,rt0,rt0,rt1,rt1,rt133,rt96,rt97,rt710,rt413,rt414] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt203,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt415,rt415,rt413,rt414],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt2,rt1,rt1,rt0,rt1,rt1,rt55,rt0,rt1,rt318,rt0,rt2,rt1,rt1,rt1,rt5,rt2,rt5,rt56,rt475,rt476,rt353,rt711,rt712] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt0,rt2,rt1,rt19,rt19,rt19,rt4,rt19,rt19,rt19,rt1,rt19,rt477,rt99,rt99,rt711,rt712],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt1,rt2,rt2,rt0,rt0,rt0,rt1,rt55,rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt5,rt1,rt0,rt56,rt81,rt82,rt353,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt1,rt1,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt32,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt2,rt4,rt1,rt2,rt2,rt2,rt4,rt478,rt1,rt1,rt0,rt0,rt2,rt1,rt1,rt2,rt0,rt0,rt2,rt479,rt81,rt82,rt1,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt416,rt416,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt0,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt2,rt1,rt5,rt55,rt5,rt0,rt318,rt2,rt0,rt0,rt41,rt1,rt1,rt2,rt4,rt56,rt81,rt82,rt0,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt2,rt12,rt12,rt2,rt2,rt0,rt1,rt480,rt0,rt4,rt4,rt4,rt2,rt0,rt48,rt0,rt4,rt12,rt2,rt481,rt482,rt483,(208987088,1226285),rt713,rt714] [rt84,rt84,rt84,rt84,rt84,rt84,rt278,rt278,(237542509,1065030),rt1,rt2,rt69,rt69,rt69,rt0,rt69,rt69,rt69,rt484,rt69,rt485,rt715,rt715,rt713,rt714],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt0,rt2,rt4,rt2,rt0,rt0,rt55,rt2,rt2,rt318,rt1,rt2,rt0,rt0,rt2,rt1,rt2,rt1,rt56,rt81,rt82,rt353,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt0,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt55,rt0,rt41,rt318,rt5,rt1,rt0,rt5,rt0,rt2,rt2,rt0,rt56,rt486,rt487,rt1,rt716,rt717] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt1,rt0,rt2,rt19,rt19,rt19,rt4,rt19,rt19,rt19,(207106943,1236902),rt19,rt488,rt99,rt99,rt716,rt717],
quote90 0 146575084661 0 326858024 723192 0 0 [rt2,rt0,rt2,rt1,rt1,rt2,rt1,(244024141,1028428),rt1,rt0,rt0,rt1,rt4,rt0,rt0,rt0,rt2,rt0,rt0,(149729342,1766128),(80972164,3382179),(131164126,2035567),rt1,rt718,rt719] [rt319,rt319,rt319,rt319,rt319,rt319,rt720,rt720,rt5,rt5,rt1,rt4,rt4,rt4,rt5,rt4,rt4,rt4,rt1,rt4,(168771756,1548671),rt721,rt721,rt718,rt719],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt5,rt0,rt0,rt1,rt1,rt1,rt55,rt1,rt0,rt2,rt1,rt4,rt5,rt2,rt4,rt1,rt1,rt2,rt56,rt489,rt490,rt1,rt722,rt723] [rt9,rt9,rt9,rt9,rt9,rt9,rt279,rt279,rt2,rt0,rt4,rt19,rt19,rt19,rt216,rt19,rt19,rt19,rt2,rt19,rt491,rt99,rt99,rt722,rt723],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt55,rt0,rt1,rt2,rt0,rt0,rt2,rt2,rt4,rt0,rt5,rt0,rt56,rt81,rt82,rt353,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt1,rt1,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt4,rt12,rt158,rt4,rt48,rt2,rt1,rt55,rt0,rt1,rt2,rt0,rt12,rt0,rt0,rt0,rt4,rt1,rt1,rt56,rt81,rt82,rt353,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt0,rt2,rt0,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt4,rt11,rt83,rt99,rt99,rt166,rt167]]
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg mn ≤ 121421951934360564 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 vx1 121421951934360564 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_0_0_0_0_0 121421951934360564 ≤ 124564696723811308 := by decide +kernel
end p_0_0_0_0_0_v

namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx48,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1688064082474,0,19831289415,0],
vx49,
vx61,
vx50,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,1282667484478,24608773309,1176383758],
vx62,
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => vx51
    | 3 => ![585363914965,51513260661,11046669264,249721289]
    | 4 => ![585363818747,51513260661,11046669264,249721289]
    | 5 => ![1582229779038,95737736321,16617081594,456013346]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => ![1338519965038,95737736321,17742282313,456013298]
    | 13 => vx11
    | 15 => ![1963380371327,95737736321,16617081594,456013346]
    | 16 => ![2748211898038,135056312955,33113569356,216925076]
    | 17 => ![1472091192480,95737736321,16617081460,456013346]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt0,rt2,rt1,rt0,rt4,rt2,rt183,rt2,rt1,rt4,rt0,rt1,rt1,rt0,rt2,rt1,rt0,rt1,rt724,rt383,rt417,rt384,rt217,rt218] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt568,rt568,rt320,rt143,rt143,rt143,rt320,rt143,rt143,rt143,rt320,rt143,rt385,rt219,rt219,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt1,rt2,rt280,rt112,rt1,rt77,rt1,rt4,rt0,rt0,rt0,rt4,rt4,rt0,rt1,rt0,rt4,rt418,rt220,rt281,rt248,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt354,rt354,rt168,rt57,rt57,rt57,rt168,rt57,rt57,rt57,rt168,rt57,rt221,rt103,rt103,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt725,rt4,rt1,rt2,rt0,rt77,rt0,rt1,rt2,rt0,rt1,rt2,rt2,rt1,rt2,rt0,rt2,rt418,rt220,rt5,rt248,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt1,rt354,rt168,rt57,rt57,rt57,rt168,rt57,rt57,rt57,rt168,rt57,rt221,rt103,rt103,rt101,rt102],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt0,rt1,rt4,rt0,rt1,rt16,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt5,rt0,rt5,rt104,rt653,rt654,rt79,rt33,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt1,rt2,rt2,rt38,rt38,rt38,rt569,rt38,rt38,rt38,rt4,rt38,rt655,rt34,rt34,rt33,rt355],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt0,rt1,rt2,rt1,rt43,rt4,rt16,rt2,rt0,rt0,rt2,rt2,rt0,rt0,rt0,rt5,rt0,rt0,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt4,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt0,rt0,rt4,rt16,rt2,rt5,rt356,rt41,rt1,rt5,rt4,rt1,rt0,rt0,rt0,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt2,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt0,rt1,rt2,rt0,rt0,rt16,rt0,rt4,rt0,rt2,rt1,rt0,rt0,rt0,rt1,rt2,rt2,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt251,rt251,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt5,rt0,rt5,rt1,rt4,rt2,rt4,rt184,rt0,rt2,rt0,rt2,rt0,rt0,rt2,rt2,rt12,rt0,rt1,rt726,rt113,rt169,rt656,rt357,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt657,rt657,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt358,rt358,rt357,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt4,rt48,rt25,rt16,rt12,rt2,rt0,rt4,rt2,rt12,rt4,rt1,rt4,rt1,rt0,rt104,rt113,rt5,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt1,rt40,rt15,rt15,rt15,rt4,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt4,rt0,rt0,rt2,rt2,rt2,rt16,rt1,rt1,rt356,rt41,rt2,rt2,rt5,rt2,rt2,rt12,rt2,rt104,rt658,rt659,rt79,rt33,rt359] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt0,rt1,rt2,rt38,rt38,rt38,rt660,rt38,rt38,rt38,rt4,rt38,rt727,rt34,rt34,rt33,rt359],
quote90 0 135055527141 0 250671290 990891 0 0 [rt2,rt4,rt12,rt0,rt2,rt1,rt0,rt1,rt4,rt2,rt2,rt4,rt2,rt0,rt4,rt0,rt1,rt0,rt2,rt728,rt661,rt662,rt663,rt360,rt361] [rt138,rt138,rt138,rt138,rt138,rt138,rt419,rt419,rt0,rt0,rt347,rt144,rt144,rt144,rt347,rt144,rt144,rt144,rt347,rt144,rt664,rt362,rt362,rt360,rt361],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt2,rt1,rt0,rt2,rt1,rt16,rt2,rt1,rt2,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt4,rt104,rt665,rt666,rt0,rt33,rt363] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt1,rt251,rt321,rt38,rt38,rt38,rt321,rt38,rt38,rt38,rt321,rt38,rt667,rt34,rt34,rt33,rt363],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt16,rt0,rt4,rt0,rt2,rt1,rt2,rt2,rt1,rt1,rt1,rt2,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt251,rt1,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt4,rt12,rt0,rt4,rt12,rt1,rt16,rt1,rt2,rt356,rt0,rt25,rt0,rt0,rt2,rt1,rt1,rt0,rt104,rt113,rt5,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44]]
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg mn ≤ 102160579115795551 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 vx1 102160579115795551 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_10_0_0_0_0 102160579115795551 ≤ 105303323905246295 := by decide +kernel
end p_10_0_0_0_0_v

namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1688064082474,0,19831289414,0],
vx49,
vx61,
vx50,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,1282667484478,24608773309,1176383758],
vx62,
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => vx51
    | 3 => ![585363914965,51513260661,11046669264,249721289]
    | 4 => ![585363818747,51513260661,11046669264,249721289]
    | 5 => ![1582229779038,95737736321,16617081595,456013346]
    | 7 => vx12
    | 9 => vx12
    | 10 => vx12
    | 12 => ![1338519965038,95737736321,17742282314,456013298]
    | 13 => vx12
    | 15 => ![1963380371327,95737736321,16617081595,456013346]
    | 16 => ![2748211898038,135056312955,33113569357,216925076]
    | 17 => ![1472091192480,95737736321,16617081460,456013346]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt0,rt2,rt1,rt0,rt4,rt2,rt183,rt2,rt1,rt4,rt0,rt1,rt1,rt0,rt2,rt1,rt0,rt1,rt724,rt383,rt417,rt384,rt217,rt218] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt568,rt568,rt320,rt143,rt143,rt143,rt320,rt143,rt143,rt143,rt320,rt143,rt385,rt219,rt219,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt1,rt2,rt280,rt112,rt1,rt77,rt1,rt4,rt0,rt0,rt0,rt4,rt4,rt0,rt1,rt0,rt4,rt418,rt220,rt281,rt248,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt354,rt354,rt168,rt57,rt57,rt57,rt168,rt57,rt57,rt57,rt168,rt57,rt221,rt103,rt103,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt725,rt4,rt1,rt2,rt0,rt77,rt0,rt1,rt2,rt0,rt1,rt2,rt2,rt1,rt2,rt0,rt2,rt418,rt220,rt5,rt248,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt1,rt354,rt168,rt57,rt57,rt57,rt168,rt57,rt57,rt57,rt168,rt57,rt221,rt103,rt103,rt101,rt102],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt0,rt1,rt4,rt0,rt1,rt16,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt5,rt0,rt5,rt104,rt653,rt654,rt79,rt33,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt1,rt2,rt2,rt38,rt38,rt38,rt569,rt38,rt38,rt38,rt4,rt38,rt655,rt34,rt34,rt33,rt355],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt0,rt1,rt2,rt1,rt43,rt4,rt16,rt2,rt0,rt0,rt2,rt2,rt0,rt0,rt0,rt5,rt0,rt0,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt4,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt0,rt0,rt4,rt16,rt2,rt5,rt356,rt41,rt1,rt5,rt4,rt1,rt0,rt0,rt0,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt2,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt0,rt1,rt2,rt0,rt0,rt16,rt0,rt4,rt0,rt2,rt1,rt0,rt0,rt0,rt1,rt2,rt2,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt251,rt251,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt5,rt0,rt5,rt1,rt4,rt2,rt4,rt184,rt0,rt2,rt0,rt2,rt0,rt0,rt2,rt2,rt12,rt0,rt1,rt726,rt113,rt169,rt656,rt357,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt657,rt657,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt358,rt358,rt357,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt4,rt48,rt25,rt16,rt12,rt2,rt0,rt4,rt2,rt12,rt4,rt1,rt4,rt1,rt0,rt104,rt113,rt5,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt1,rt40,rt15,rt15,rt15,rt4,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt4,rt0,rt0,rt2,rt2,rt2,rt16,rt1,rt1,rt356,rt41,rt2,rt2,rt5,rt2,rt2,rt12,rt2,rt104,rt658,rt659,rt79,rt33,rt359] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt0,rt1,rt2,rt38,rt38,rt38,rt660,rt38,rt38,rt38,rt4,rt38,rt727,rt34,rt34,rt33,rt359],
quote90 0 135055527141 0 250671290 990891 0 0 [rt2,rt4,rt12,rt0,rt2,rt1,rt0,rt1,rt4,rt2,rt2,rt4,rt2,rt0,rt4,rt0,rt1,rt0,rt2,rt728,rt661,rt662,rt663,rt360,rt361] [rt138,rt138,rt138,rt138,rt138,rt138,rt419,rt419,rt0,rt0,rt347,rt144,rt144,rt144,rt347,rt144,rt144,rt144,rt347,rt144,rt664,rt362,rt362,rt360,rt361],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt2,rt1,rt0,rt2,rt1,rt16,rt2,rt1,rt2,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt4,rt104,rt665,rt666,rt0,rt33,rt363] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt1,rt251,rt321,rt38,rt38,rt38,rt321,rt38,rt38,rt38,rt321,rt38,rt667,rt34,rt34,rt33,rt363],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt16,rt0,rt4,rt0,rt2,rt1,rt2,rt2,rt1,rt1,rt1,rt2,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt251,rt1,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt4,rt12,rt12,rt4,rt12,rt1,rt16,rt1,rt2,rt356,rt0,rt25,rt0,rt0,rt2,rt1,rt1,rt0,rt104,rt113,rt5,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44]]
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg mn ≤ 99318208212201468 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 vx1 99318208212201468 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_0_0_0_0 99318208212201468 ≤ 102309577308478668 := by decide +kernel
end p_11_0_0_0_0_v

namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,14787561928,573817388],
![0,27030842065,0,0],
![376097152701,0,0,0],
![63946638496,0,0,0],
vx0,
![0,0,0,726949231],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2713581051175,479833020070,53795479937,1142561805],
![16907999857001,270653930373,59705847574,0],
![17026905558652,0,0,0],
![0,361068772691,0,4133],
![24237805783349,204641818975,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834087208878,77543387789,14326504482,532028776]
  | some i => match i.val with
    | 1 => ![635935335963,51513247379,12004901819,249721244]
    | 3 => ![585363812320,51513487353,11046669221,249721278]
    | 4 => ![585363812320,51513487353,11046669221,249721278]
    | 5 => ![888100506876,77543387789,14326504482,532028776]
    | 7 => vx32
    | 9 => vx32
    | 10 => vx32
    | 12 => vx32
    | 13 => ![760936549254,77543387789,14326504482,532028776]
    | 15 => ![1266441862877,78221676128,14968968646,516710246]
    | 16 => ![1545057033876,171161543271,29978679873,463766448]
    | 17 => ![940742580876,77543387789,14326504482,532028776]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt0,rt5,rt1,rt492,rt493,(322286863,739253),(139435896,1911004),rt1,rt0,(142519374,1864570),rt0,rt0,rt1,rt2,rt1,rt0,(170049818,1534076),rt1,(73509962,3741325),rt386,rt387,rt388,rt222,rt223] [rt23,rt23,rt23,rt23,rt23,rt23,rt729,rt729,(167268232,1565841),(167268232,1565841),(66163722,4170633),rt494,rt494,rt494,(66163722,4170633),rt494,rt494,rt494,(66163722,4170633),rt494,(183464881,1421692),rt224,rt224,rt222,rt223],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt1,rt322,rt282,rt323,rt283,rt5,rt730,rt0,rt5,(137630433,1938192),rt2,rt4,rt2,rt0,rt0,(195475116,1322219),(164187158,1601025),rt2,(70988298,3878979),rt225,rt226,rt227,rt105,rt106] [rt23,rt23,rt23,rt23,rt23,rt23,rt420,rt420,rt731,rt731,rt570,rt284,rt284,rt284,rt570,rt284,rt284,rt284,rt570,rt284,rt4,rt107,rt107,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt4,rt322,rt282,rt0,rt283,rt5,rt730,rt5,rt0,(137630433,1938192),rt0,rt4,rt0,rt1,rt41,(195475116,1322219),(164187158,1601025),rt1,(70988298,3878979),rt225,rt226,rt227,rt105,rt106] [rt23,rt23,rt23,rt23,rt23,rt23,rt420,rt420,rt731,rt731,rt570,rt284,rt284,rt284,rt570,rt284,rt284,rt284,rt570,rt284,rt389,rt107,rt107,rt105,rt106],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt5,rt1,rt1,rt1,rt0,rt495,rt1,rt2,rt1,rt2,rt668,rt0,rt0,rt1,rt0,rt2,(210971459,1215079),(196310348,1315301),rt5,rt390,(45432516,6135890),(85947394,3179267),rt182,rt66,rt571] [rt10,rt10,rt10,rt10,rt10,rt10,rt732,rt732,rt348,rt348,(76381283,3596170),rt145,rt145,rt145,(76381283,3596170),rt145,rt145,rt145,(76381283,3596170),rt145,rt4,rt67,rt67,rt66,rt571],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt0,rt1,rt2,rt1,rt129,rt0,rt669,rt2,rt1,rt2,rt0,rt2,rt0,rt1,rt1,rt1,(176615454,1478421),rt1,rt390,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt0,rt0,rt269,rt115,rt115,rt115,rt269,rt115,rt115,rt115,rt269,rt115,rt2,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt0,rt0,rt0,rt0,rt129,rt0,rt4,rt4,rt5,rt668,rt5,rt0,rt41,rt2,rt1,rt1,rt0,rt0,rt390,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt0,rt2,rt269,rt115,rt115,rt115,rt269,rt115,rt115,rt115,rt269,rt115,rt496,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt0,rt5,rt364,rt270,rt129,rt5,rt669,rt5,rt0,rt668,rt4,rt1,rt0,rt0,rt5,rt1,rt2,rt0,rt390,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt348,rt348,rt269,rt115,rt115,rt115,rt269,rt115,rt115,rt115,rt269,rt115,rt496,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt2,rt2,rt5,rt364,rt270,rt129,rt1,rt2,rt41,rt2,rt2,rt0,rt2,rt1,rt1,rt5,rt1,rt2,rt5,rt390,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt348,rt348,rt269,rt115,rt115,rt115,rt269,rt115,rt115,rt115,rt269,rt115,rt496,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt0,rt2,rt0,rt0,rt48,rt4,(152928510,1729595),rt12,rt25,rt4,rt25,rt0,rt4,rt4,rt0,rt4,rt0,rt2,rt390,(44121549,6321462),(85434637,3200180),rt182,rt66,rt572] [rt10,rt10,rt10,rt10,rt10,rt10,rt733,rt733,rt348,rt0,(70645436,3897695),rt145,rt145,rt145,(70645436,3897695),rt145,rt145,rt145,(70645436,3897695),rt145,rt0,rt67,rt67,rt66,rt572],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt0,rt1,rt4,rt2,rt2,rt2,rt2,rt0,rt1,rt5,(151819002,1742265),rt41,rt0,rt2,rt1,rt0,(215626996,1188789),rt0,rt2,(78306613,3504842),(49332943,5640967),(87472965,3120156),(162239857,1623263),rt734,rt735] [rt324,rt324,rt324,rt324,rt324,rt324,(73598139,3736512),(73598139,3736512),(178182766,1465440),rt0,(93446753,2913251),rt497,rt497,rt497,(93446753,2913251),rt497,rt497,rt497,(93446753,2913251),rt497,rt0,rt736,rt736,rt734,rt735],
quote90 0 171160762452 0 202924386 1260521 0 0 [rt0,rt2,rt4,rt0,rt2,rt2,rt1,rt0,rt4,rt0,rt0,rt2,rt2,rt0,rt0,rt1,rt0,rt2,rt1,(117805853,2283638),(52205264,5322074),(88596413,3081245),(179238398,1456697),rt573,rt574] [rt391,rt391,rt391,rt2,rt2,rt0,(86165351,3170378),(86165351,3170378),rt1,rt4,(106013966,2552570),rt498,rt498,rt498,(106013966,2552570),rt498,rt498,rt498,(106013966,2552570),rt498,(222237807,1151457),rt575,rt575,rt573,rt574],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt1,rt1,rt576,rt270,rt499,rt5,rt4,rt5,rt0,rt668,rt2,rt0,rt0,rt0,rt5,rt2,rt2,rt1,rt390,(45975218,6060861),(86159661,3170610),rt182,rt66,rt577] [rt10,rt10,rt10,rt10,rt10,rt10,rt737,rt737,rt348,rt348,(78755758,3483536),rt145,rt145,rt145,(78755758,3483536),rt145,rt145,rt145,(78755758,3483536),rt145,rt0,rt67,rt67,rt66,rt577],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt4,rt5,rt1,rt1,rt129,rt1,rt669,rt5,rt0,rt668,rt2,rt4,rt1,rt0,rt5,rt2,rt0,rt0,rt390,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt348,rt348,rt269,rt115,rt115,rt115,rt269,rt115,rt115,rt115,rt269,rt115,rt0,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 6087537359 111958008 2410846 0 0 [rt12,rt4,rt4,rt2,rt4,rt4,rt2,rt12,rt0,rt2,rt4,rt1,rt158,rt2,rt0,rt1,rt0,rt2,rt0,rt390,(44875680,6214712),(85729599,3188150),rt2,rt66,(127343486,2100515)] [rt10,rt10,rt10,rt10,rt10,rt10,rt738,rt738,rt0,rt0,(73944968,3717579),rt145,rt145,rt145,(73944968,3717579),rt145,rt145,rt145,(73944968,3717579),rt145,(191035767,1358987),rt67,rt67,rt66,(127343486,2100515)]]
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg mn ≤ 80801388944370905 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 vx1 80801388944370905 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_11_10_0_0 80801388944370905 ≤ 83696436192123721 := by decide +kernel
end p_11_11_10_0_0_v

namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1688064082474,0,19831289415,0],
vx49,
vx61,
vx50,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,659948818800,20120023977,1176380431],
![63161971163001,0,104537435658,0],
vx33,
![0,622718665678,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901818,249721230]
    | 3 => ![585363914965,51513260661,11046669263,249721289]
    | 4 => ![585363914965,51513260661,11046669263,249721289]
    | 5 => ![1582229779038,95737736321,16617081594,456014163]
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![1338519965038,95737803338,17742282313,456013298]
    | 13 => vx4
    | 15 => ![1963380371327,95737736321,16617081594,456014163]
    | 16 => ![2748211898038,205829776264,33113569356,216925076]
    | 17 => ![1472091192480,95737736321,16617081594,456014163]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt2,rt1,rt0,rt0,rt0,rt183,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt2,rt724,rt383,rt5,rt384,rt217,rt218] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt1,rt568,rt320,rt143,rt143,rt143,rt320,rt143,rt143,rt143,rt320,rt143,rt385,rt219,rt219,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt5,rt5,rt2,rt1,rt2,rt0,rt77,rt0,rt0,rt0,rt2,rt1,rt0,rt1,rt4,rt0,rt0,rt0,rt418,rt220,rt281,rt248,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt354,rt1,rt168,rt57,rt57,rt57,rt168,rt57,rt57,rt57,rt168,rt57,rt221,rt103,rt103,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt1,rt0,rt112,rt0,rt77,rt2,rt0,(175509162,1487584),rt4,rt0,rt0,rt4,rt0,rt0,rt1,rt0,rt418,rt220,rt281,rt248,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt1,rt1,rt168,rt57,rt57,rt57,rt168,rt57,rt57,rt57,rt168,rt57,rt221,rt103,rt103,rt101,rt102],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt2,rt2,rt1,rt1,rt43,rt1,rt16,rt0,rt1,rt356,rt1,rt2,rt2,rt2,rt4,rt5,rt4,rt5,rt104,rt653,rt654,rt79,rt33,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt0,rt2,rt2,rt38,rt38,rt38,rt569,rt38,rt38,rt38,rt569,rt38,rt655,rt34,rt34,rt33,rt355],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt4,rt1,rt4,rt2,rt43,rt2,rt16,rt0,rt2,rt356,rt0,rt4,rt0,rt2,rt1,rt5,rt2,rt0,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt4,rt2,rt0,rt0,rt1,rt0,rt2,rt16,rt2,rt1,rt4,rt41,rt2,rt5,rt0,rt0,rt2,rt0,rt1,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt1,rt2,rt1,rt1,rt43,rt0,rt16,rt0,rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt251,rt1,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt2,rt4,rt0,rt0,rt0,rt0,rt184,rt1,rt2,rt0,rt1,rt0,rt0,rt1,rt1,rt4,rt0,rt1,rt726,rt113,rt169,rt656,rt357,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt657,rt1,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt358,rt358,rt357,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt2,rt0,rt1,rt2,rt4,rt2,rt16,rt12,rt158,rt0,rt12,rt1,rt12,rt12,rt0,rt4,rt0,rt1,rt104,rt113,rt5,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt5,rt2,rt0,rt0,rt0,rt16,rt0,rt0,rt0,rt1,rt2,rt2,rt5,rt1,rt1,rt0,rt1,rt104,rt658,rt659,rt79,rt33,rt359] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt0,rt0,rt2,rt38,rt38,rt38,rt660,rt38,rt38,rt38,rt660,rt38,rt4,rt34,rt34,rt33,rt359],
quote90 0 205828995445 0 202924386 1260521 0 0 [rt0,rt0,rt12,rt1,rt0,rt2,rt0,(226805215,1125664),rt0,rt0,rt5,rt1,rt2,rt1,rt1,rt2,rt1,rt0,rt0,rt728,rt661,rt662,rt663,rt360,rt361] [rt138,rt138,rt138,rt138,rt138,rt138,rt419,rt419,rt1,rt0,rt347,rt144,rt144,rt144,rt347,rt144,rt144,rt144,rt347,rt144,rt664,rt362,rt362,rt360,rt361],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt0,rt2,rt0,rt16,rt0,rt1,rt0,rt2,rt0,rt5,rt0,rt1,rt0,rt1,rt4,rt104,rt665,rt666,rt79,rt33,rt363] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt0,rt251,rt321,rt38,rt38,rt38,rt321,rt38,rt38,rt38,rt321,rt38,rt667,rt34,rt34,rt33,rt363],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt1,rt0,rt1,rt0,rt4,rt16,rt1,rt1,rt356,rt4,rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt251,rt251,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt12,rt12,rt0,rt2,rt4,rt25,rt0,rt48,rt0,rt2,rt2,rt1,rt12,rt0,rt2,rt2,rt2,rt1,rt4,rt104,rt113,rt5,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt4,rt15,rt114,rt34,rt34,rt33,rt44]]
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg mn ≤ 97509582929040522 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 vx1 97509582929040522 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_0_0_0 97509582929040522 ≤ 100404630176793338 := by decide +kernel
end p_11_1_0_0_0_v

namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx48,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1597428174834,0,19831289415,0],
![150034209739,0,0,0],
vx49,
vx50,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,1024472473743,24608773309,1176380431],
vx62,
vx0,
vx33,
![0,258195010736,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => vx51
    | 3 => ![585363914965,51513401871,11046669264,249721289]
    | 4 => ![585363914965,51513401871,11046669264,249721289]
    | 5 => ![1582229779038,95737736321,16617081594,456014163]
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![1338519965038,95737736321,17742282313,456013298]
    | 13 => vx4
    | 15 => ![1963380371327,95737736321,16617081594,456014163]
    | 16 => ![2748211898038,205829776264,33113569356,216925076]
    | 17 => ![1472091192480,95737736321,16617081594,456014163]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt0,rt1,rt0,(178468262,1463076),rt1,rt183,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt2,rt1,rt0,rt724,rt383,rt417,rt384,rt217,rt218] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt1,rt568,rt320,rt143,rt143,rt143,rt320,rt143,rt143,rt143,rt320,rt143,rt385,rt219,rt219,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt725,rt0,rt280,rt112,rt0,rt77,rt1,rt1,(175509162,1487584),rt0,rt0,rt2,rt1,rt2,rt1,rt0,rt0,rt418,rt220,rt281,rt248,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt354,rt354,rt168,rt57,rt57,rt57,rt168,rt57,rt57,rt57,rt168,rt57,rt221,rt103,rt103,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt1,rt0,rt0,rt112,rt0,rt77,rt1,rt0,rt0,rt2,rt0,rt1,rt5,rt0,rt2,rt0,rt4,rt418,rt220,rt281,rt248,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt1,rt354,rt168,rt57,rt57,rt57,rt168,rt57,rt57,rt57,rt168,rt57,rt221,rt103,rt103,rt101,rt102],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt16,rt2,rt2,rt0,rt0,rt0,rt0,rt0,rt2,rt5,rt4,rt1,rt104,rt653,rt654,rt79,rt33,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt0,rt0,rt569,rt38,rt38,rt38,rt569,rt38,rt38,rt38,rt2,rt38,rt655,rt34,rt34,rt33,rt355],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt2,rt0,rt0,rt0,rt43,rt1,rt16,rt0,rt0,rt4,rt1,rt2,rt0,rt2,rt2,(264118594,943641),rt1,rt0,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt2,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt16,rt2,rt5,rt4,rt5,rt1,rt5,rt2,rt1,rt0,rt0,rt1,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt1,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt2,rt2,rt4,rt0,rt0,rt2,rt16,rt1,rt0,rt0,rt0,rt0,rt2,rt4,rt2,rt0,rt2,rt4,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt251,rt1,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt1,rt0,rt2,rt0,rt1,rt0,rt184,rt0,rt2,rt4,rt4,rt2,rt4,rt1,rt1,rt4,rt2,rt1,rt726,rt113,rt169,rt656,rt357,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt251,rt1,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt358,rt358,rt357,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt2,rt1,rt1,rt25,rt2,rt16,rt2,rt12,rt0,rt48,rt1,rt48,rt25,rt2,rt12,rt2,rt1,rt104,rt113,rt5,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt4,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt4,rt4,rt1,rt0,rt1,rt43,rt1,rt16,rt1,rt1,rt0,rt5,rt1,rt1,rt5,rt0,rt0,rt4,rt4,rt104,rt658,rt659,rt79,rt33,rt359] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt1,rt1,rt2,rt38,rt38,rt38,rt2,rt38,rt38,rt38,rt660,rt38,rt727,rt34,rt34,rt33,rt359],
quote90 0 205828995445 0 202924386 1260521 0 0 [rt2,rt0,rt12,rt0,rt0,rt0,rt4,(226805215,1125664),rt0,rt2,rt0,rt1,rt0,rt4,rt0,rt2,rt0,rt2,rt2,rt728,rt661,rt662,rt663,rt360,rt361] [rt138,rt138,rt138,rt138,rt138,rt138,rt419,rt419,rt2,rt4,rt347,rt144,rt144,rt144,rt347,rt144,rt144,rt144,rt0,rt144,rt664,rt362,rt362,rt360,rt361],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt2,rt1,rt1,rt1,rt2,rt2,rt16,rt0,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt2,rt104,rt665,rt666,rt79,rt33,rt363] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt1,rt251,rt321,rt38,rt38,rt38,rt321,rt38,rt38,rt38,rt321,rt38,rt667,rt34,rt34,rt33,rt363],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt0,rt4,rt2,rt43,rt0,rt16,rt2,rt4,rt356,rt0,rt0,rt1,rt0,rt5,rt0,rt0,rt1,rt104,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt251,rt1,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt48,rt48,rt25,rt4,rt4,rt2,rt1,rt16,rt0,rt1,rt2,rt0,rt48,rt1,rt0,rt0,rt4,rt0,rt1,rt104,rt113,rt5,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt0,rt40,rt15,rt15,rt15,rt40,rt15,rt15,rt15,rt40,rt15,rt114,rt34,rt34,rt33,rt44]]
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg mn ≤ 95440426413925410 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 vx1 95440426413925410 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_1_0_0 95440426413925410 ≤ 98270572787904826 := by decide +kernel
end p_11_1_1_0_0_v

namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,20466858414,544672636],
vx0,
![1826066639286,0,0,0],
vx0,
![0,88036757346,0,417657594],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1513761727764,390650887554,24115679711,1159860573],
![63161971163001,883443669045,101013988416,0],
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![635935335966,51513251478,12004901819,249721277]
    | 3 => ![585363914966,51513296316,11046669236,249721295]
    | 4 => ![585363914966,51513296316,11046669236,249721295]
    | 5 => ![1240277826967,87647904617,15551151904,488400647]
    | 7 => vx13
    | 9 => vx13
    | 10 => vx13
    | 12 => ![1032521234472,87647904617,15947329049,488400507]
    | 13 => vx13
    | 15 => ![1625121837967,87941629678,15785890745,483893942]
    | 16 => ![2271035278584,183754112129,29681063038,271829062]
    | 17 => ![1211761180968,87647904617,15551151904,488400647]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt5,rt2,rt1,rt421,rt2,(150105423,1761833),rt2,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt4,rt0,rt1,(91804758,2970122),rt383,rt417,rt384,rt217,rt218] [rt21,rt21,rt21,rt21,rt21,rt21,rt578,rt578,(208897091,1226793),(208897091,1226793),(132225663,2019581),rt500,rt500,rt500,(132225663,2019581),rt500,rt500,rt500,(132225663,2019581),rt500,rt385,rt219,rt219,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt579,rt0,rt2,rt422,rt314,rt0,rt580,rt4,rt5,rt0,rt0,rt1,rt0,rt5,rt5,rt0,rt1,rt0,(89283094,3057461),rt220,rt281,rt248,rt101,rt102] [rt21,rt21,rt21,rt21,rt21,rt21,rt325,rt325,rt1,(203159173,1259195),rt581,rt285,rt285,rt285,rt581,rt285,rt285,rt285,rt581,rt285,rt221,rt103,rt103,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt5,rt4,rt0,rt314,rt1,rt580,rt2,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt4,rt0,rt0,(89283094,3057461),rt220,rt281,rt248,rt101,rt102] [rt21,rt21,rt21,rt21,rt21,rt21,rt325,rt325,(203159173,1259195),(203159173,1259195),rt581,rt285,rt285,rt285,rt581,rt285,rt285,rt285,rt581,rt285,rt221,rt103,rt103,rt101,rt102],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt1,rt2,rt2,rt0,rt163,rt0,rt0,rt2,rt0,rt4,rt5,rt0,rt0,rt1,rt4,rt5,rt2,rt5,rt423,(48878179,5694954),(273803042,909612),rt170,rt74,rt582] [rt6,rt6,rt6,rt6,rt6,rt6,rt583,rt583,rt2,rt0,(145576082,1818540),rt286,rt286,rt286,(145576082,1818540),rt286,rt286,rt286,(145576082,1818540),rt286,(128654712,2075339),rt75,rt75,rt74,rt582],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt2,rt0,rt0,rt163,rt4,rt228,rt0,rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt1,rt0,rt4,rt423,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt0,rt2,rt205,rt70,rt70,rt70,rt4,rt70,rt70,rt70,rt205,rt70,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt1,rt0,rt2,rt0,rt163,rt1,rt228,rt2,rt5,rt0,rt1,rt0,rt1,rt0,rt2,rt2,rt0,rt2,rt423,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt2,rt1,rt205,rt70,rt70,rt70,rt205,rt70,rt70,rt70,rt205,rt70,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt2,rt5,rt4,rt1,rt163,rt1,rt228,rt1,rt5,(183765326,1419203),rt2,rt2,rt2,rt2,rt0,rt1,rt2,rt2,rt423,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt0,(215676638,1188508),rt205,rt70,rt70,rt70,rt205,rt70,rt70,rt70,rt205,rt70,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt2,rt0,rt4,rt1,rt2,rt12,rt0,rt228,rt0,rt0,rt12,rt0,rt4,rt0,rt25,rt0,rt25,rt12,rt48,(95826762,2837193),rt186,rt5,rt0,rt584,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt4,rt1,rt205,rt70,rt70,rt70,rt205,rt70,rt70,rt70,rt205,rt70,rt187,rt585,rt585,rt584,rt85],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt1,rt0,rt1,rt2,rt0,rt228,rt1,rt1,rt0,rt1,rt0,rt2,rt1,rt0,rt2,rt1,rt0,rt423,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt1,rt1,rt205,rt70,rt70,rt70,rt205,rt70,rt70,rt70,rt205,rt70,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt0,rt2,rt0,rt4,rt2,rt2,rt4,rt2,rt1,rt5,rt0,rt5,rt1,rt4,rt5,rt1,rt1,rt1,rt2,(95401924,2849508),(52845644,5255278),(275354833,904160),(182765972,1427480),(128591298,2076557),(139079426,1916372)] [rt326,rt326,rt326,rt326,rt326,rt326,rt739,rt739,rt2,rt0,(162934858,1615326),rt501,rt501,rt501,rt2,rt501,rt501,rt501,rt2,rt501,(139097675,1916097),(128591437,2076554),(128591437,2076554),(128591298,2076557),(139079426,1916372)],
quote90 0 183753331310 0 250671290 990891 0 0 [rt0,rt0,rt48,rt2,rt1,rt2,rt2,rt2,rt0,rt0,rt0,rt2,rt2,rt1,rt0,rt1,rt0,rt0,rt0,(131968168,2023459),(59504546,4654043),rt5,(198502294,1297146),rt586,rt587] [rt327,rt327,rt327,rt327,rt327,rt0,(109702873,2464615),(109702873,2464615),rt0,rt1,(192069434,1350426),rt502,rt502,rt502,(192069434,1350426),rt502,rt502,rt502,(192069434,1350426),rt502,(156624907,1687383),rt588,rt588,rt586,rt587],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt1,rt5,rt1,rt1,rt4,rt0,(186425666,1397169),rt1,rt2,rt0,rt0,rt2,rt4,rt0,rt0,rt1,rt0,rt1,rt423,(48584195,5729854),rt5,rt170,rt74,rt589] [rt6,rt6,rt6,rt6,rt6,rt6,rt590,rt590,rt1,(215676638,1188508),(144289816,1837909),rt286,rt286,rt286,(144289816,1837909),rt286,rt286,rt286,(144289816,1837909),rt286,(127880900,2090197),rt75,rt75,rt74,rt589],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt0,rt1,rt1,rt2,rt163,rt0,rt228,rt0,rt2,(183765326,1419203),rt0,rt1,rt2,rt0,rt0,rt1,rt0,rt0,rt423,rt186,rt5,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt1,(215676638,1188508),rt205,rt70,rt70,rt70,rt205,rt70,rt70,rt70,rt205,rt70,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt12,rt25,rt2,rt12,rt25,rt48,rt0,rt4,rt2,rt12,(183765326,1419203),rt1,rt4,rt1,rt1,rt0,rt1,rt0,rt0,rt423,rt186,rt1,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt4,rt1,rt205,rt70,rt70,rt70,rt205,rt70,rt70,rt70,rt205,rt70,rt187,rt75,rt75,rt74,rt85]]
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg mn ≤ 90159332812144530 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 vx1 90159332812144530 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_3_1_0_0 90159332812144530 ≤ 92989479186123946 := by decide +kernel
end p_11_3_1_0_0_v

namespace p_11_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![406923705223,45384504481,15533605972,0],
vx0,
vx0,
![0,0,0,726827814],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114738,750235604506,52746691481,1320199139],
![16907999857001,0,57628088746,0],
vx0,
![16945028558206,584682347285,0,4133],
vx52] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx53
  | some i => match i.val with
    | 1 => ![635935335964,51513252455,12004901819,249721334]
    | 3 => ![585363818747,51513487354,11046669221,249721334]
    | 4 => ![585363818747,51513487354,11046669221,249721334]
    | 5 => ![1582229779037,95737736321,16617081508,456014154]
    | 7 => vx53
    | 9 => ![1338519965037,95737736321,16617081478,456014154]
    | 10 => vx53
    | 12 => ![1338519965037,95737738081,17742281998,456014154]
    | 13 => ![1338519965037,95737736321,16617081478,456014154]
    | 15 => ![1963380459038,95737736321,16617081508,456014154]
    | 16 => ![2549998171038,132557432428,36598015942,359743104]
    | 17 => ![1472091219038,95737736321,16617081508,456014154]
    | 18 => vx53
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt2,rt0,rt2,rt0,rt183,rt1,rt0,(158471145,1666300),rt0,rt2,rt0,rt2,rt2,rt0,rt2,rt0,(81737718,3350956),rt386,rt387,rt388,rt222,rt223] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt591,rt591,rt392,rt50,rt50,rt50,rt392,rt50,rt50,rt50,rt392,rt50,(183464881,1421692),rt224,rt224,rt222,rt223],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt0,rt5,rt2,rt280,rt112,rt4,rt77,rt0,rt0,rt2,rt0,rt2,rt1,rt0,rt1,rt4,(183216945,1423745),rt1,rt592,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt328,rt328,rt229,rt50,rt50,rt50,rt229,rt50,rt50,rt50,rt229,rt50,rt389,rt107,rt107,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt5,rt2,rt2,rt112,rt2,rt77,rt0,rt4,rt740,rt0,rt2,rt2,rt1,rt0,rt0,rt2,rt0,rt592,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt328,rt328,rt229,rt50,rt50,rt50,rt229,rt50,rt50,rt50,rt229,rt50,rt389,rt107,rt107,rt105,rt106],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt4,rt1,rt0,rt2,rt43,rt1,rt16,rt4,rt0,rt206,rt1,rt0,rt0,rt4,rt0,rt1,rt1,rt5,rt159,rt670,rt671,rt80,rt29,rt365] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt672,rt672,rt393,rt17,rt17,rt17,rt393,rt17,rt17,rt17,rt393,rt17,rt2,rt35,rt35,rt29,rt365],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt0,rt2,rt2,rt43,rt1,rt16,rt4,rt2,rt206,rt4,rt1,rt2,rt2,rt0,rt673,rt0,rt0,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt4,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt0,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt2,rt0,rt0,rt2,rt0,rt16,rt1,rt41,rt2,rt5,rt0,rt5,rt2,rt1,rt1,rt503,rt1,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt394,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt0,rt2,rt4,rt16,rt0,rt1,rt206,rt1,rt0,rt2,rt2,rt0,rt0,rt503,rt2,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt2,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt25,rt25,rt4,rt0,rt0,rt12,rt0,rt184,rt2,rt12,rt2,rt1,rt12,rt1,rt4,rt1,rt2,rt2,rt4,(87568080,3116861),rt116,rt117,rt741,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt188,rt188,rt188,rt51,rt188,rt188,rt188,rt51,rt188,rt2,rt366,rt366,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt2,rt1,rt0,rt43,rt1,rt16,rt0,rt1,rt2,rt2,rt2,rt0,rt2,rt0,rt673,rt503,rt1,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt394,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt2,rt0,rt1,rt0,rt2,rt2,rt16,rt1,rt5,rt206,rt1,rt1,rt0,(287059674,863032),rt1,rt1,rt0,rt2,rt159,rt674,rt675,rt80,rt29,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,(176204584,1481824),rt2,rt395,rt17,rt17,rt17,rt395,rt17,rt17,rt17,rt395,rt17,rt2,rt35,rt35,rt29,rt367],
quote90 0 132556646510 0 250671290 990891 0 0 [rt0,rt0,rt4,rt4,rt0,rt2,rt1,rt5,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt2,(137188432,1944848),(56766514,4885248),(90380450,3019454),(184038888,1416938),(117172397,2295800),(129692592,2057726)] [rt593,rt593,rt593,rt593,rt593,rt593,(115020210,2337833),(115020210,2337833),rt0,rt2,(133374911,2002275),rt504,rt504,rt504,(133374911,2002275),rt504,rt504,rt504,(133374911,2002275),rt504,(241655046,1041806),(129487042,2060822),(129487042,2060822),(117172397,2295800),(129692592,2057726)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt1,rt0,rt1,rt2,rt1,rt16,rt0,rt0,rt206,rt0,rt4,rt0,rt1,rt0,rt1,rt0,rt1,rt159,rt676,rt677,rt80,rt29,rt368] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt594,rt594,rt396,rt17,rt17,rt17,rt396,rt17,rt17,rt17,rt396,rt17,rt2,rt35,rt35,rt29,rt368],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt2,rt43,rt1,rt16,rt4,rt5,rt206,rt0,rt0,rt4,rt0,rt0,rt2,rt4,rt2,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt2,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt2,rt2,rt4,rt2,rt2,rt4,rt16,rt4,rt0,rt206,rt0,rt48,rt0,rt2,rt0,rt1,rt503,rt2,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt394,rt35,rt35,rt29,rt45]]
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg mn ≤ 93547505399716698 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 vx1 93547505399716698 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_8_8_0_0 93547505399716698 ≤ 96538874495993898 := by decide +kernel
end p_11_8_8_0_0_v

namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨vx1,vx48,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1097403288367,0,17271304687,0],
vx0,
![0,74852169264,586826782,0],
![0,0,0,598276714],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,673502191533,37493429128,149162026],
![60873479347000,0,80533699103,1098665892],
vx0,
![0,387425976313,0,3328],
![0,244522119163,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1338519965039,95737736321,16617081460,456014290]
  | some i => match i.val with
    | 1 => ![635935335966,51513263387,12004901819,249721230]
    | 3 => ![585363818747,51513318877,11046669230,249721289]
    | 4 => ![585363918966,51513318877,11046669230,249721289]
    | 5 => ![1582229779039,95737736321,16617081460,456014290]
    | 7 => vx34
    | 9 => vx34
    | 10 => vx34
    | 12 => ![1338519965039,95737854908,17742281890,456013312]
    | 13 => vx34
    | 15 => ![1963380371483,95737736321,16617081636,456014290]
    | 16 => ![2624527525039,133524096434,35287846816,221325860]
    | 17 => ![1472091192480,95737736321,16617081636,456014290]
    | 18 => vx34
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt2,rt0,rt0,rt0,rt0,rt183,rt0,rt1,(170330969,1530865),rt0,rt2,rt1,rt0,rt0,(241919356,1040314),rt2,rt0,(87854891,3106927),(44338360,6290771),(262799597,948276),(171474451,1521001),rt424,rt595] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,(172575100,1511885),(172575100,1511885),(104712685,2583597),rt505,rt505,rt505,(104712685,2583597),rt505,rt505,rt505,(104712685,2583597),rt505,(141502302,1879886),rt742,rt742,rt424,rt595],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt1,rt1,rt280,rt112,rt0,rt77,rt0,rt1,rt2,rt2,rt2,rt2,rt4,rt2,rt0,rt2,rt1,(85333227,3204316),rt596,rt5,rt743,rt252,rt329] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt744,rt744,rt597,rt288,rt288,rt288,rt597,rt288,rt288,rt288,rt597,rt288,rt4,rt425,rt425,rt252,rt329],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt1,rt0,rt2,rt112,rt2,rt77,rt0,rt2,(165442029,1586695),rt2,rt1,rt0,rt2,rt1,rt0,rt2,rt1,(85333227,3204316),rt596,rt678,rt743,rt252,rt329] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt744,rt744,rt597,rt288,rt288,rt288,rt597,rt288,rt288,rt288,rt597,rt288,rt4,rt425,rt425,rt252,rt329],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt0,rt43,rt0,rt16,rt0,rt4,rt2,rt1,rt2,rt1,rt2,rt0,rt0,rt2,rt5,rt397,(48030656,5795567),(264243761,943201),rt0,rt230,(133467317,2000883)] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt2,rt2,(120867522,2224854),rt52,rt52,rt52,(120867522,2224854),rt52,rt52,rt52,(120867522,2224854),rt52,rt4,rt231,rt231,rt230,(133467317,2000883)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt0,rt5,rt0,rt43,rt1,rt16,rt0,rt1,rt2,rt2,rt0,rt0,rt5,rt1,(249820348,995696),rt2,rt0,rt397,rt506,rt745,rt507,rt230,rt289] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt398,rt398,rt189,rt52,rt52,rt52,rt189,rt52,rt52,rt52,rt189,rt52,rt508,rt231,rt231,rt230,rt289],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt4,rt16,rt0,rt5,rt0,rt1,rt0,rt5,rt2,rt1,rt1,rt2,rt2,rt397,rt506,rt745,rt507,rt230,rt289] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt398,rt0,rt189,rt52,rt52,rt52,rt189,rt52,rt52,rt52,rt189,rt52,rt508,rt231,rt231,rt230,rt289],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt4,rt5,rt0,rt0,rt1,rt4,rt0,rt16,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt397,rt506,rt5,rt507,rt230,rt289] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt398,rt398,rt189,rt52,rt52,rt52,rt189,rt52,rt52,rt52,rt189,rt52,rt508,rt231,rt231,rt230,rt289],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt1,rt2,rt1,rt0,rt0,rt1,rt0,rt184,rt0,rt2,rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt0,(93685252,2904991),rt506,rt745,(173983553,1500220),(122412115,2195197),rt289] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt398,rt398,rt189,rt509,rt509,rt509,rt189,rt509,rt509,rt509,rt189,rt509,rt508,(122412253,2195195),(122412253,2195195),(122412115,2195197),rt289],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt1,rt4,rt4,rt16,rt4,rt25,(175893913,1484397),rt2,rt2,rt25,rt12,rt4,rt4,rt1,rt1,rt397,rt506,rt1,rt507,rt230,rt289] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt2,rt189,rt52,rt52,rt52,rt189,rt52,rt52,rt52,rt189,rt52,rt508,rt231,rt231,rt230,rt289],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt1,rt5,rt0,rt43,rt2,rt16,rt1,rt5,(175893913,1484397),rt1,rt2,rt1,rt5,rt0,rt1,rt4,rt0,rt397,(51960044,5348569),(265780659,937801),rt507,rt230,(134243591,1989194)] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt1,rt1,(138059704,1931727),rt52,rt52,rt52,(138059704,1931727),rt52,rt52,rt52,(138059704,1931727),rt52,(165826293,1582307),rt231,rt231,rt230,(134243591,1989194)],
quote90 0 133523302147 0 250671290 990891 0 0 [rt0,rt0,rt1,rt0,rt1,rt0,rt2,(241697525,1041567),rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt2,(139857790,1904650),(58775993,4711641),(268446575,928434),(193853955,1335646),(136392644,1956831),(135590123,1968916)] [rt598,rt598,rt598,rt598,rt598,rt598,(118381930,2272577),(118381930,2272577),rt0,rt0,(167881402,1558839),rt510,rt510,rt510,(167881402,1558839),rt510,rt510,rt510,(167881402,1558839),rt510,rt0,(136392783,1956829),(136392783,1956829),(136392644,1956831),(135590123,1968916)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt1,rt43,rt2,rt16,rt0,rt0,(175893913,1484397),rt0,rt0,rt0,rt4,rt0,rt2,rt0,rt4,rt397,(46895207,5941371),rt5,rt507,rt230,(133243002,2004261)] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt0,rt0,(115899614,2320237),rt52,rt52,rt52,(115899614,2320237),rt52,rt52,rt52,(115899614,2320237),rt52,(149662274,1766894),rt231,rt231,rt230,(133243002,2004261)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt1,rt2,rt2,rt2,rt0,rt16,rt1,rt2,rt0,rt1,rt0,rt2,rt1,rt0,rt0,rt2,rt2,rt397,rt506,rt745,rt507,rt230,rt289] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt398,rt398,rt189,rt52,rt52,rt52,rt189,rt52,rt52,rt52,rt189,rt52,rt508,rt231,rt231,rt230,rt289],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt12,rt25,rt25,rt2,rt48,rt0,rt16,rt0,rt2,rt2,rt1,rt2,rt2,rt0,rt1,rt1,rt1,rt1,rt397,rt506,rt1,rt2,rt230,rt289] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt0,rt189,rt52,rt52,rt52,rt189,rt52,rt52,rt52,rt189,rt52,rt508,rt231,rt231,rt230,rt289]]
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg mn ≤ 92707260363796712 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 vx1 92707260363796712 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_1_0_0 92707260363796712 ≤ 95537406737776128 := by decide +kernel
end p_11_9_1_0_0_v

namespace p_11_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![406923705223,0,11849165900,0],
![0,0,3684440073,0],
vx0,
![0,45384504481,0,726827814],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114738,479581674134,110374780227,72832333],
![16907999857001,270653930373,0,1247366807],
vx0,
![16945028558206,584682347285,0,4133],
vx52] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx35
  | some i => match i.val with
    | 1 => ![635935335964,51513252455,12004901818,249721334]
    | 3 => vx54
    | 4 => vx54
    | 5 => ![1582229779037,95737736321,16617081477,456014153]
    | 7 => vx35
    | 9 => ![1338519965037,95737736321,16617081477,456014153]
    | 10 => vx35
    | 12 => ![1338519965037,95737738081,17742281997,456014153]
    | 13 => vx35
    | 15 => ![1963380459038,95737736321,16617081507,456014153]
    | 16 => ![2553392427037,217844576692,36538348896,359499633]
    | 17 => ![1472091219038,95737736321,16617081477,456014153]
    | 18 => vx35
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt2,rt2,rt0,(178468262,1463076),rt0,rt183,rt4,rt1,rt2,rt2,rt0,rt0,rt1,rt2,rt0,(189079604,1375189),rt2,(81737718,3350956),rt386,rt387,rt388,rt222,rt223] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt591,rt591,rt392,rt50,rt50,rt50,rt392,rt50,rt50,rt50,rt392,rt50,rt4,rt224,rt224,rt222,rt223],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt0,rt1,rt112,rt0,rt77,rt1,rt0,rt740,rt0,rt4,rt0,rt2,rt0,rt4,rt2,rt2,rt592,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt328,rt328,rt229,rt50,rt50,rt50,rt229,rt50,rt50,rt50,rt229,rt50,rt389,rt107,rt107,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt1,rt0,rt2,rt112,rt2,rt77,rt1,rt0,rt2,rt1,rt0,rt0,rt2,rt2,rt1,rt2,rt2,rt592,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt328,rt328,rt229,rt50,rt50,rt50,rt229,rt50,rt50,rt50,rt229,rt50,rt0,rt107,rt107,rt105,rt106],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt0,rt1,rt0,rt0,rt43,rt0,rt16,rt4,rt0,rt12,rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt5,rt159,rt670,rt671,rt80,rt29,rt365] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt672,rt2,rt393,rt17,rt17,rt17,rt393,rt17,rt17,rt17,rt393,rt17,rt2,rt35,rt35,rt29,rt365],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt1,rt2,rt2,rt43,rt0,rt16,rt1,rt4,rt206,rt2,rt1,rt1,rt0,rt1,rt673,rt0,rt1,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt0,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt0,rt0,rt1,rt0,rt0,rt0,rt16,rt4,rt5,rt2,rt5,rt0,rt5,rt0,rt0,rt4,rt0,rt2,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt12,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt4,rt2,rt2,rt0,rt1,rt43,rt1,rt16,rt4,rt0,rt206,rt0,rt0,rt0,rt2,rt2,rt0,rt503,rt1,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt0,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt48,rt25,rt0,rt0,rt4,rt0,rt184,rt1,rt48,rt25,rt2,rt12,rt2,rt25,rt0,rt4,rt4,rt25,(87568080,3116861),rt116,rt117,rt4,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt188,rt188,rt188,rt51,rt188,rt188,rt188,rt51,rt188,rt0,rt366,rt366,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt2,rt2,rt0,rt16,rt2,rt0,rt206,rt0,rt0,rt2,rt0,rt4,rt2,rt0,rt2,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt0,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt2,rt0,rt0,rt43,rt0,rt16,rt0,rt1,rt206,rt5,rt2,rt0,rt1,rt2,rt1,rt1,rt4,rt159,rt674,rt675,rt80,rt29,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt0,(176204584,1481824),rt395,rt17,rt17,rt17,rt395,rt17,rt17,rt17,rt395,rt17,rt1,rt35,rt35,rt29,rt367],
quote90 0 217843795873 0 202924386 1260521 0 0 [rt0,rt2,rt0,rt0,rt2,rt2,rt2,(250262609,993199),rt0,rt0,rt4,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt2,(137031413,1947212),(56801505,4882161),(90394136,3018980),(183971315,1417497),(117182502,2295606),(129699505,2057622)] [rt679,rt0,rt679,rt679,rt679,rt679,rt12,rt12,rt0,rt0,(133528009,1999970),rt511,rt511,rt511,(133528009,1999970),rt511,rt511,rt511,(133528009,1999970),rt511,(241804006,1040965),(129439499,2061538),(129439499,2061538),(117182502,2295606),(129699505,2057622)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt1,rt2,rt1,rt16,rt2,rt1,rt4,rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt4,rt159,rt676,rt677,rt80,rt29,rt368] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt594,rt594,rt396,rt17,rt17,rt17,rt396,rt17,rt17,rt17,rt396,rt17,rt4,rt35,rt35,rt29,rt368],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt1,rt2,rt0,rt0,rt4,rt2,rt16,rt2,rt0,rt206,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt0,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt48,rt12,rt12,rt12,rt12,rt4,rt1,rt16,rt0,rt2,rt206,rt0,rt2,rt1,rt0,rt2,rt4,rt503,rt0,rt159,rt116,rt117,rt2,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt0,rt35,rt35,rt29,rt45]]
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg mn ≤ 91738876307848880 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 vx1 91738876307848880 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_8_0_0 91738876307848880 ≤ 94633923555601696 := by decide +kernel
end p_11_9_8_0_0_v

namespace p_11_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![406923705222,0,11849165900,0],
![0,45384504481,380235459,0],
![0,0,3304204614,0],
![0,0,0,726827814],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114739,479581674134,49652860783,72832333],
![16907999857001,270653930373,60721919444,1247370939],
vx0,
![16945028558206,361068772691,0,0],
![24319682783795,223613574594,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx55
  | some i => match i.val with
    | 1 => ![635935335964,51513252455,12004901818,249721334]
    | 3 => vx54
    | 4 => vx54
    | 5 => ![1582229779037,95737736321,16617081477,456014154]
    | 7 => vx55
    | 9 => ![1338519965037,95737736321,16617081477,456014154]
    | 10 => vx55
    | 12 => ![1338519965037,95737738081,17742281997,456014154]
    | 13 => vx55
    | 15 => ![1963380459038,95737736321,16617081507,456014154]
    | 16 => ![2455970721632,136760257237,38250948251,366487474]
    | 17 => ![1472091219038,95737736321,16617081507,456014154]
    | 18 => ![1338519965037,95737736321,16617081507,456014154]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt1,rt0,rt2,rt1,rt183,rt1,rt0,(158471145,1666300),rt0,rt0,rt0,rt1,rt1,rt0,(189079604,1375189),rt0,(81737718,3350956),rt386,rt387,rt388,rt222,rt223] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt591,rt591,rt392,rt50,rt50,rt50,rt392,rt50,rt50,rt50,rt392,rt50,rt0,rt224,rt224,rt222,rt223],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt1,rt280,rt112,rt2,rt77,rt0,rt0,rt740,rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt592,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt328,rt328,rt229,rt50,rt50,rt50,rt229,rt50,rt50,rt50,rt229,rt50,rt0,rt107,rt107,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt1,rt5,rt2,rt2,rt112,rt4,rt77,rt2,rt0,rt740,rt1,rt0,rt1,rt5,rt1,rt2,rt0,rt1,rt592,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt328,rt328,rt229,rt50,rt50,rt50,rt229,rt50,rt50,rt50,rt229,rt50,rt2,rt107,rt107,rt105,rt106],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt1,rt0,rt0,rt1,rt43,rt1,rt16,rt0,rt1,rt2,rt2,rt0,rt0,rt1,rt2,rt673,rt0,(318323584,753179),rt159,rt670,rt671,rt80,rt29,rt365] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt672,rt672,rt393,rt17,rt17,rt17,rt393,rt17,rt17,rt17,rt393,rt17,rt2,rt35,rt35,rt29,rt365],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt1,rt43,rt0,rt16,rt0,rt0,rt206,rt4,rt0,rt2,rt1,rt2,rt673,rt0,rt0,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt4,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt394,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt2,rt43,rt0,rt16,rt0,rt41,rt4,rt41,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt4,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt0,rt0,rt0,rt16,rt0,rt0,rt206,rt1,rt1,rt0,rt0,rt4,rt4,rt2,rt2,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt394,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt12,rt2,rt0,rt2,rt25,rt1,rt184,rt0,rt4,rt12,rt1,rt4,rt0,rt25,rt2,rt12,rt4,rt25,(87568080,3116861),rt116,rt117,rt741,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt188,rt188,rt188,rt51,rt188,rt188,rt188,rt51,rt188,rt0,rt366,rt366,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt4,rt1,rt0,rt0,rt0,rt4,rt16,rt2,rt4,rt206,rt2,rt0,rt2,rt1,rt5,rt12,rt503,rt0,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt394,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt0,rt43,rt0,rt16,rt2,rt5,rt206,rt5,rt2,rt0,rt5,rt0,rt2,rt0,rt4,rt159,rt674,rt675,rt80,rt29,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt0,rt4,rt395,rt17,rt17,rt17,rt395,rt17,rt17,rt17,rt395,rt17,rt2,rt35,rt35,rt29,rt367],
quote90 0 136759467596 0 250671290 990891 0 0 [rt0,rt0,rt12,rt5,rt1,rt0,rt2,rt5,rt2,rt0,rt2,rt1,rt0,rt1,rt2,rt4,rt0,rt0,rt0,(141538254,1879345),(55797158,4970764),(90001307,3032586),(185910838,1401433),(116892479,2301174),(129501090,2060610)] [rt599,rt599,rt599,rt599,rt599,rt599,(110779008,2438957),(110779008,2438957),rt0,rt1,rt4,rt512,rt512,rt512,rt4,rt512,rt512,rt512,rt4,rt512,rt1,(130804120,2040988),(130804120,2040988),(116892479,2301174),(129501090,2060610)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt0,rt4,rt0,rt2,rt0,rt16,rt2,rt0,rt206,rt2,rt4,rt2,rt4,rt0,rt2,rt1,rt0,rt159,rt676,rt677,rt80,rt29,rt368] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt594,rt594,rt396,rt17,rt17,rt17,rt396,rt17,rt17,rt17,rt396,rt17,rt0,rt35,rt35,rt29,rt368],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt0,rt1,rt4,rt0,rt43,rt2,rt16,rt1,rt0,rt206,rt4,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt0,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt48,rt12,rt12,rt48,rt25,rt48,rt0,rt25,rt0,rt1,rt206,rt2,rt12,rt4,rt1,rt0,rt2,rt2,rt1,rt159,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt90,rt90,rt51,rt17,rt17,rt17,rt51,rt17,rt17,rt17,rt51,rt17,rt394,rt35,rt35,rt29,rt45]]
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg mn ≤ 89669710528045416 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 vx1 89669710528045416 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_9_0_0 89669710528045416 ≤ 92499856902024832 := by decide +kernel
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
private def lg : Ledger := ⟨vx1,vx63,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![865995400772,0,9450396357,0],
![0,6992537110,0,0],
vx0,
![0,145168709911,0,1388343873],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,1262357886523,34989666367,0],
![63161971163000,0,100048686326,503111091],
vx33,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![635935335967,51513249772,12004901818,249721230]
    | 3 => ![585363824752,51513258750,11046669345,249721316]
    | 4 => ![585363914967,51513258750,11046669345,249721316]
    | 5 => ![1582229779039,95737736321,16617081594,456014163]
    | 7 => vx15
    | 9 => vx15
    | 10 => vx15
    | 12 => ![1338519965039,95737736321,17742282313,456013298]
    | 13 => vx15
    | 15 => ![1963380369347,95737736321,16617081594,456014163]
    | 16 => ![2748211898039,205829776264,33113569356,255415904]
    | 17 => ![1472091192000,95737736321,16617081594,456014163]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt2,rt1,rt0,rt0,rt0,rt183,rt5,rt2,rt746,rt41,rt0,rt5,rt1,rt0,rt4,rt1,rt0,rt747,rt383,rt417,rt384,rt217,rt218] [rt7,rt7,rt7,rt7,rt7,rt7,rt330,rt330,(149563637,1768020),(149563637,1768020),rt331,rt146,rt146,rt146,rt331,rt146,rt146,rt146,rt331,rt146,rt385,rt219,rt219,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt5,rt1,rt2,rt280,rt112,rt1,rt77,rt1,rt1,rt426,rt5,rt1,rt1,rt0,rt1,rt2,rt2,rt4,rt427,rt220,rt5,rt248,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt748,rt748,rt172,rt46,rt46,rt46,rt172,rt46,rt46,rt46,rt172,rt46,rt221,rt103,rt103,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt0,rt5,rt1,rt2,rt112,rt4,rt77,rt41,rt2,rt426,rt1,rt2,rt5,rt1,rt2,rt4,rt1,rt2,rt427,rt220,rt281,rt0,rt101,rt102] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt748,rt748,rt172,rt46,rt46,rt46,rt172,rt46,rt46,rt46,rt172,rt46,rt221,rt103,rt103,rt101,rt102],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt1,rt16,rt0,rt1,rt428,rt0,rt4,rt2,rt0,rt0,rt680,rt2,rt5,rt399,rt653,rt654,rt79,rt33,rt355] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt271,rt271,rt600,rt190,rt190,rt190,rt600,rt190,rt190,rt190,rt600,rt190,rt655,rt34,rt34,rt33,rt355],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt1,rt0,rt0,rt43,rt2,rt16,rt4,rt1,rt428,rt0,rt0,rt0,(232745303,1092120),rt0,rt680,rt1,rt1,rt399,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt271,rt271,rt232,rt71,rt71,rt71,rt232,rt71,rt71,rt71,rt232,rt71,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt16,rt0,rt5,rt428,rt5,rt1,rt5,rt0,rt0,rt680,rt4,rt0,rt399,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt271,rt271,rt232,rt71,rt71,rt71,rt232,rt71,rt71,rt71,rt232,rt71,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt0,rt2,rt4,rt16,rt5,rt2,rt428,rt5,rt1,rt5,rt0,rt2,rt680,rt0,rt2,rt399,rt113,rt5,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt271,rt271,rt232,rt71,rt71,rt71,rt232,rt71,rt71,rt71,rt232,rt71,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt1,rt4,rt1,rt4,rt0,rt0,rt184,rt5,rt4,(138738123,1921511),rt5,rt1,rt1,rt0,rt0,rt2,rt1,rt1,(71559633,3847791),rt113,rt169,rt656,rt357,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,(162830327,1616520),(162830327,1616520),rt232,rt71,rt71,rt71,rt232,rt71,rt71,rt71,rt232,rt71,rt114,rt358,rt358,rt357,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt0,rt4,rt25,rt16,rt12,rt25,rt428,rt48,rt2,rt2,rt4,rt1,rt4,rt2,rt0,rt399,rt113,rt1,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt25,rt2,rt12,rt71,rt71,rt71,rt12,rt71,rt71,rt71,rt12,rt71,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt1,rt4,rt2,rt0,rt0,rt1,rt16,rt2,rt5,rt428,rt1,rt0,rt2,(232745303,1092120),rt1,rt0,rt0,rt0,rt399,rt658,rt659,rt79,rt33,rt359] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt271,rt2,rt600,rt190,rt190,rt190,rt600,rt190,rt190,rt190,rt600,rt190,rt727,rt34,rt34,rt33,rt359],
quote90 0 205828995445 0 202924386 1260521 0 0 [rt0,rt2,rt4,rt1,rt0,rt5,rt2,rt1,rt5,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt2,rt1,rt2,(112010388,2409597),rt661,rt662,rt663,rt360,rt361] [rt138,rt138,rt138,rt0,rt138,rt138,(156148392,1692825),(156148392,1692825),rt1,rt0,rt0,rt513,rt513,rt513,rt0,rt513,rt513,rt513,rt0,rt513,rt664,rt362,rt362,rt360,rt361],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt4,rt1,rt0,rt1,rt4,rt43,rt0,rt16,rt5,rt0,rt428,rt5,rt1,rt1,rt1,rt0,rt680,rt2,rt4,rt399,rt665,rt666,rt79,rt33,rt363] [rt3,rt3,rt3,rt3,rt3,rt3,rt332,rt332,rt271,rt271,(132845828,2010242),rt190,rt190,rt190,(132845828,2010242),rt190,rt190,rt190,(132845828,2010242),rt190,rt667,rt34,rt34,rt33,rt363],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt0,rt1,rt2,rt0,rt2,rt16,rt5,rt4,rt428,rt1,rt0,rt5,rt2,rt1,rt0,rt0,rt4,rt399,rt113,rt169,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt271,rt271,rt232,rt71,rt71,rt71,rt232,rt71,rt71,rt71,rt232,rt71,rt114,rt34,rt34,rt33,rt44],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt25,rt12,rt25,rt4,rt4,rt4,rt2,rt16,rt0,rt1,rt4,rt2,rt4,rt2,rt0,rt0,rt0,rt0,rt0,rt399,rt113,rt1,rt79,rt33,rt44] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt271,rt271,rt232,rt71,rt71,rt71,rt232,rt71,rt71,rt71,rt232,rt71,rt114,rt34,rt34,rt33,rt44]]
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg mn ≤ 97068367746196824 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 vx1 97068367746196824 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_0_0_0_0 97068367746196824 ≤ 100059736842474024 := by decide +kernel
end p_15_0_0_0_0_v

namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![195455276147,63064012932,0,525739630],
vx0,
![392311319203,0,10644768481,0],
vx0,
![0,63438297466,0,0],
![0,0,0,1135446876],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,62455469846,0],
![16907999857001,0,55188651113,782141917],
![0,0,0,4133],
![17026905558652,565710591666,0,0],
![24237805783349,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002790878,77543387789,14326504489,532028777]
  | some i => match i.val with
    | 1 => vx64
    | 3 => ![585363813137,51513487354,11046669222,249721465]
    | 4 => ![585363813137,51513487354,11046669222,249721465]
    | 5 => ![888100506877,77543387789,14326504489,532028777]
    | 7 => vx36
    | 9 => vx36
    | 10 => vx36
    | 12 => vx36
    | 13 => ![760936555853,77543387789,14326504489,532028777]
    | 15 => ![1266441862878,78221676128,14968968655,516710247]
    | 16 => ![1545057033877,118627640135,29978679873,463766449]
    | 17 => ![940742580877,77543387789,14326504489,532028777]
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt5,rt681,rt492,rt493,rt682,(90042697,3031152),rt5,rt2,rt749,rt1,rt0,rt5,rt1,rt0,(172398586,1513347),rt750,rt2,rt751,rt386,rt387,rt388,rt222,rt223] [rt23,rt23,rt23,rt23,rt23,rt23,rt752,rt752,(142461086,1865448),(142461086,1865448),rt333,rt147,rt147,rt147,rt333,rt147,rt147,rt147,rt333,rt147,rt0,rt224,rt224,rt222,rt223],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt322,rt282,rt323,rt283,rt369,rt753,rt1,rt1,rt429,rt5,(195685966,1320472),rt1,rt0,rt1,rt4,rt430,rt0,rt431,rt225,rt226,rt227,rt105,rt106] [rt23,rt23,rt23,rt23,rt23,rt23,rt432,rt432,(136723168,1951854),rt4,rt174,rt58,rt58,rt58,rt174,rt58,rt58,rt58,rt174,rt58,rt0,rt107,rt107,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt1,rt282,rt323,rt283,rt369,rt753,(304720953,800975),rt5,rt429,rt1,rt2,rt5,rt1,rt0,rt683,rt430,rt0,rt431,rt225,rt226,rt227,rt105,rt106] [rt23,rt23,rt23,rt23,rt23,rt23,rt432,rt432,(136723168,1951854),(136723168,1951854),rt174,rt58,rt58,rt58,rt174,rt58,rt58,rt58,rt174,rt58,rt389,rt107,rt107,rt105,rt106],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt0,rt2,rt1,rt0,rt495,rt0,rt139,rt2,rt2,rt433,rt0,rt1,rt1,rt0,rt2,rt684,rt4,(247240271,1010266),rt400,(45432516,6135890),(85947394,3179267),rt182,rt66,rt571] [rt10,rt10,rt10,rt10,rt10,rt10,rt754,rt754,rt2,rt290,(83856071,3264561),rt148,rt148,rt148,(83856071,3264561),rt148,rt148,rt148,(83856071,3264561),rt148,rt4,rt67,rt67,rt66,rt571],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt4,rt1,rt4,rt2,rt129,rt175,rt139,rt2,rt4,rt433,rt0,rt0,rt2,rt0,rt0,rt684,(151400268,1747047),rt1,rt400,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt290,rt290,rt272,rt118,rt118,rt118,rt272,rt118,rt118,rt118,rt272,rt118,rt2,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt1,rt0,rt2,rt0,rt129,rt2,rt139,rt0,rt1,rt433,rt1,rt0,rt5,rt1,rt5,rt0,(151400268,1747047),rt1,rt400,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt290,rt4,rt272,rt118,rt118,rt118,rt272,rt118,rt118,rt118,rt272,rt118,rt496,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt4,rt1,rt364,rt270,rt129,rt175,rt139,rt5,rt0,rt433,rt5,rt2,rt1,rt1,rt2,rt684,rt2,rt2,rt400,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt290,rt2,rt272,rt118,rt118,rt118,rt272,rt118,rt118,rt118,rt272,rt118,rt496,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt25,rt1,rt12,rt0,rt2,rt129,rt0,rt139,rt0,rt2,rt433,rt2,rt25,rt0,rt12,rt12,rt4,rt2,rt2,rt400,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt290,rt4,rt272,rt118,rt118,rt118,rt272,rt118,rt118,rt118,rt272,rt118,rt2,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt1,rt5,rt576,rt1,rt601,rt175,rt139,rt5,rt0,rt433,rt5,rt1,rt1,rt1,rt0,rt0,(156353250,1690486),rt1,rt400,(44121549,6321462),(85434637,3200180),rt182,rt66,rt572] [rt10,rt10,rt10,rt10,rt10,rt10,rt755,rt755,rt290,rt290,(76630859,3584332),rt148,rt148,rt148,(76630859,3584332),rt148,rt148,rt148,(76630859,3584332),rt148,rt0,rt67,rt67,rt66,rt572],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt1,rt0,rt1,rt0,rt2,rt4,rt1,(102527130,2642961),rt0,rt5,(130682301,2042823),rt1,rt2,rt0,rt1,rt2,(185606754,1403952),rt1,rt2,(67404525,4093401),(49332943,5640967),(87472965,3120156),(162239857,1623263),rt734,rt735] [rt324,rt324,rt324,rt324,rt324,rt324,(78783951,3482199),(78783951,3482199),(153375619,1724489),(153375619,1724489),(105352746,2568336),rt514,rt514,rt514,(105352746,2568336),rt514,rt514,rt514,(105352746,2568336),rt514,rt1,rt736,rt736,rt734,rt735],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt0,rt0,rt1,rt1,rt5,rt0,rt5,rt1,rt5,rt1,rt1,rt1,rt0,rt1,rt0,rt0,rt2,rt1,rt1,(106903765,2531355),(52205264,5322074),(88596413,3081245),(179238398,1456697),rt573,rt574] [rt391,rt391,rt391,rt391,rt0,rt391,(98892733,2748316),(98892733,2748316),rt0,rt1,(121183149,2218794),rt515,rt515,rt515,(121183149,2218794),rt515,rt515,rt515,(121183149,2218794),rt515,rt0,rt575,rt575,rt573,rt574],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt1,rt2,rt0,rt1,rt1,rt499,rt0,rt139,rt4,rt0,rt433,rt4,rt2,rt2,rt0,rt0,rt684,rt2,rt0,rt400,(45975218,6060861),(86159661,3170610),rt182,rt66,rt577] [rt10,rt10,rt10,rt10,rt10,rt10,rt756,rt756,rt290,rt290,(86847100,3142574),rt148,rt148,rt148,(86847100,3142574),rt148,rt148,rt148,(86847100,3142574),rt148,rt0,rt67,rt67,rt66,rt577],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt5,rt364,rt1,rt129,rt175,rt139,rt5,rt0,rt433,(278341584,893665),rt1,rt1,rt0,rt0,rt684,(151400268,1747047),rt0,rt400,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt290,rt290,rt272,rt118,rt118,rt118,rt272,rt118,rt118,rt118,rt272,rt118,rt496,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt48,rt12,rt12,rt25,rt2,rt48,rt0,rt139,rt1,rt0,rt25,rt0,rt4,rt2,rt1,rt1,rt2,(156708712,1686426),rt1,rt400,(44153160,6316987),(85447001,3199676),rt2,rt66,rt757] [rt10,rt10,rt10,rt10,rt10,rt10,(54514661,5091910),(54514661,5091910),rt290,rt290,(76805076,3576067),rt148,rt148,rt148,(76805076,3576067),rt148,rt148,rt148,(76805076,3576067),rt148,rt2,rt67,rt67,rt66,rt757]]
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg mn ≤ 77764509921246578 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 vx1 77764509921246578 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_11_0_0 77764509921246578 ≤ 80594656295225994 := by decide +kernel
end p_15_11_11_0_0_v

namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx0,
![580380944065,114755480412,10558167391,0],
![74305789197,0,0,0],
vx0,
![0,0,0,1273472933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,422068447690,44746403515,0],
![60873479347000,864301754444,81688466286,680011513],
vx33,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => vx56
    | 3 => ![585363918965,51513254043,11046669345,249721296]
    | 4 => ![585363918965,51513254043,11046669345,249721296]
    | 5 => ![1240277826966,87647904617,15551151903,488401154]
    | 7 => vx16
    | 9 => vx16
    | 10 => vx16
    | 12 => ![1032521238893,87647904617,15947329048,488400276]
    | 13 => vx16
    | 15 => ![1624141257966,87830933696,15815019418,483334719]
    | 16 => ![2162855533966,127391731159,31582782943,229603549]
    | 17 => ![1211761180966,87647904617,15551151903,488401154]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt5,rt1,rt0,rt421,rt2,rt685,rt5,rt1,(127434329,2098771),rt1,rt1,rt5,rt1,rt0,rt2,rt0,rt0,(65729255,4197675),(44338360,6290771),(262799597,948276),(171474451,1521001),rt424,rt595] [rt21,rt21,rt21,rt21,rt21,rt21,rt370,rt370,(149563612,1768021),(149563612,1768021),(98446995,2761237),rt516,rt516,rt516,(98446995,2761237),rt516,rt516,rt516,(98446995,2761237),rt516,(141502302,1879886),rt742,rt742,rt424,rt595],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt579,rt5,rt4,rt422,rt314,rt434,rt371,rt41,rt1,(122545389,2192638),rt5,rt1,rt5,rt0,rt0,(174049980,1499669),rt0,rt0,(63207591,4373822),rt596,rt678,rt743,rt252,rt329] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt758,rt758,rt602,rt46,rt46,rt46,rt602,rt46,rt46,rt46,rt602,rt46,(139838443,1904942),rt425,rt425,rt252,rt329],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt5,rt1,rt2,rt314,rt2,rt371,rt5,rt2,(122545389,2192638),rt1,rt0,rt5,rt0,rt5,(174049980,1499669),rt0,rt2,(63207591,4373822),rt596,rt678,rt743,rt252,rt329] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt758,rt758,rt602,rt46,rt46,rt46,rt602,rt46,rt46,rt46,rt602,rt46,(139838443,1904942),rt425,rt425,rt252,rt329],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt1,rt2,rt0,rt1,rt163,rt0,rt93,rt2,rt5,rt603,rt1,rt2,rt0,rt2,rt1,(189197927,1374209),rt1,rt1,rt435,(47389687,5877147),(263993060,944082),rt436,rt253,(133340690,2002790)] [rt6,rt6,rt6,rt6,rt6,rt6,rt372,rt372,rt291,rt291,(115263972,2332442),rt87,rt87,rt87,(115263972,2332442),rt87,rt87,rt87,(115263972,2332442),rt87,(151240368,1748873),rt254,rt254,rt253,(133340690,2002790)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt2,rt0,rt1,rt1,rt163,rt2,rt93,rt0,rt2,rt603,rt0,rt4,rt1,rt0,rt0,(189197927,1374209),rt0,rt2,rt435,rt517,rt604,rt436,rt253,rt292] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt291,rt291,rt191,rt72,rt72,rt72,rt191,rt72,rt72,rt72,rt191,rt72,rt518,rt254,rt254,rt253,rt292],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt2,rt0,rt0,rt1,rt163,rt2,rt93,rt2,rt5,rt603,rt1,rt0,rt5,rt0,rt2,rt0,rt0,rt4,rt435,rt517,rt604,rt436,rt253,rt292] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt291,rt291,rt191,rt72,rt72,rt72,rt191,rt72,rt72,rt72,rt191,rt72,rt518,rt254,rt254,rt253,rt292],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt0,rt1,rt2,rt0,rt0,rt0,rt93,rt5,rt4,rt603,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt435,rt517,rt604,rt436,rt253,rt292] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt291,rt291,rt191,rt72,rt72,rt72,rt191,rt72,rt72,rt72,rt191,rt72,rt518,rt254,rt254,rt253,rt292],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt0,rt2,rt2,rt0,rt4,rt0,rt686,rt0,rt2,(135232093,1974308),rt4,rt4,rt0,rt12,rt0,rt25,rt4,rt12,(69751260,3947333),rt517,rt5,(173205325,1506665),(121864565,2205710),rt292] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,(157520173,1677160),(158715479,1663510),rt191,rt72,rt72,rt72,rt191,rt72,rt72,rt72,rt191,rt72,rt518,(121864703,2205708),(121864703,2205708),(121864565,2205710),rt292],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt5,rt0,rt0,rt0,rt4,rt93,rt1,rt2,rt603,rt1,rt4,rt1,rt0,rt4,rt2,rt1,rt0,rt435,rt517,rt604,rt436,rt253,rt292] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt291,rt291,rt191,rt72,rt72,rt72,rt191,rt72,rt72,rt72,rt191,rt72,rt518,rt254,rt254,rt253,rt292],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt2,rt0,rt2,rt2,rt1,(181781760,1435632),rt2,(108321996,2497540),rt1,(299695254,818634),rt4,rt1,rt0,rt2,(235474843,1076707),rt1,rt0,rt0,rt2,(69403076,3969005),(51347044,5414802),(265540897,938643),(173055484,1507906),(121759139,2207734),(134122489,1991017)] [rt233,rt233,rt233,rt233,rt233,rt233,rt605,rt605,(157923204,1672557),(157923204,1672557),(137074402,1946565),rt192,rt192,rt192,(137074402,1946565),rt192,rt192,rt192,(137074402,1946565),rt192,(163869952,1604648),(121759277,2207732),(121759277,2207732),(121759139,2207734),(134122489,1991017)],
quote90 0 127390948846 0 202924386 1260521 0 0 [rt0,rt2,rt48,rt2,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt2,rt4,rt0,rt0,rt1,rt1,rt2,rt0,(110897190,2436139),(56900799,4873401),(267713132,931011),(190912521,1360008),(134323094,1987996),(135219667,1974495)] [rt606,rt606,rt606,rt606,rt606,rt606,(130485056,2045793),(130485056,2045793),rt0,rt0,(167683166,1561102),rt519,rt519,rt519,(167683166,1561102),rt519,rt519,rt519,(167683166,1561102),rt519,(181594313,1437184),(134323232,1987994),(134323232,1987994),(134323094,1987996),(135219667,1974495)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt1,rt1,rt0,rt2,rt0,rt2,rt93,rt5,rt1,rt603,rt1,rt1,rt5,rt2,rt2,rt0,rt2,rt2,rt435,(47095703,5915330),(263878074,944486),rt436,rt253,(133282611,2003665)] [rt6,rt6,rt6,rt6,rt6,rt6,rt373,rt373,rt291,rt291,(113643715,2370653),rt87,rt87,rt87,(113643715,2370653),rt87,rt87,rt87,(113643715,2370653),rt87,(150302139,1759587),rt254,rt254,rt253,(133282611,2003665)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt2,rt1,rt2,rt1,rt163,rt4,rt93,rt5,rt0,rt4,rt1,rt0,rt5,rt0,rt0,rt0,rt4,rt2,rt435,rt517,rt604,rt436,rt253,rt292] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt291,rt291,rt191,rt72,rt72,rt72,rt191,rt72,rt72,rt72,rt191,rt72,rt518,rt254,rt254,rt253,rt292],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt25,rt4,rt4,rt4,rt25,rt48,rt4,rt93,rt0,rt0,rt25,rt1,rt4,rt1,rt0,rt5,(189197927,1374209),rt4,rt4,rt435,rt517,rt604,rt436,rt253,rt292] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt4,rt2,rt191,rt72,rt72,rt72,rt191,rt72,rt72,rt72,rt191,rt72,rt518,rt254,rt254,rt253,rt292]]
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg mn ≤ 85720528984625137 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 vx1 85720528984625137 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_1_0_0 85720528984625137 ≤ 88550675358604553 := by decide +kernel
end p_15_11_1_0_0_v

namespace p_15_11_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx0,
![171363139447,78517088088,9372042733,0],
vx0,
vx0,
![0,0,0,1389572973],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,56380939118,764643623],
![16907999857001,0,61263181840,0],
vx0,
![16982449788805,576334738167,0,0],
![24282261553196,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901819,249721277]
    | 3 => ![585363813384,51513487353,11046669221,249721464]
    | 4 => ![585363813384,51513487353,11046669221,249721464]
    | 5 => ![1240277826965,87647904617,15551151904,488401234]
    | 7 => vx17
    | 9 => vx17
    | 10 => vx17
    | 12 => ![1032521344331,87647904617,15947329086,488401234]
    | 13 => vx17
    | 15 => ![1624163858967,87874613324,15814348403,482124979]
    | 16 => ![1997651909951,122903807368,34486940132,409996364]
    | 17 => ![1211761180967,87647904617,15551151904,488401234]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt4,rt0,rt421,rt0,rt685,rt1,rt2,rt749,rt5,rt0,rt5,rt1,rt2,rt0,rt750,rt0,rt751,rt386,rt387,rt388,rt222,rt223] [rt21,rt21,rt21,rt21,rt21,rt21,rt370,rt370,(112675282,2393743),(112675282,2393743),rt333,rt147,rt147,rt147,rt333,rt147,rt147,rt147,rt333,rt147,rt4,rt224,rt224,rt222,rt223],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt579,rt5,rt4,rt422,rt314,rt434,rt371,rt5,rt0,rt429,(255492803,973950),rt0,rt5,rt1,rt0,rt683,rt430,rt0,rt431,rt225,rt226,rt227,rt105,rt106] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt759,rt759,rt174,rt58,rt58,rt58,rt174,rt58,rt58,rt58,rt174,rt58,rt389,rt107,rt107,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt2,rt1,rt1,rt1,rt314,rt434,rt371,(304720953,800975),rt0,rt429,rt5,rt0,rt1,rt0,rt2,rt683,rt430,rt4,rt431,rt225,rt226,rt227,rt105,rt106] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt759,rt759,rt174,rt58,rt58,rt58,rt174,rt58,rt58,rt58,rt174,rt58,rt389,rt107,rt107,rt105,rt106],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt4,rt1,rt2,rt4,rt163,rt1,rt93,rt0,rt1,rt437,rt2,rt4,rt4,rt0,rt0,rt760,rt2,(246764245,1012955),rt438,(46148551,6038348),(86227456,3167845),rt439,rt234,(127594950,2095687)] [rt6,rt6,rt6,rt6,rt6,rt6,rt372,rt372,(139368896,1912013),(139368896,1912013),(87802404,3108745),rt59,rt59,rt59,(87802404,3108745),rt59,rt59,rt59,(87802404,3108745),rt59,rt2,rt255,rt255,rt234,(127594950,2095687)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt1,rt2,rt2,rt0,rt163,rt1,rt93,rt0,rt0,rt437,rt4,rt1,rt1,rt0,rt0,rt760,rt2,rt1,rt438,rt520,rt521,rt439,rt234,rt293] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt315,rt315,rt193,rt59,rt59,rt59,rt193,rt59,rt59,rt59,rt193,rt59,rt761,rt255,rt255,rt234,rt293],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt4,rt0,rt1,rt2,rt163,rt1,rt93,rt4,rt5,rt437,rt0,rt4,rt1,rt0,rt4,rt760,rt687,rt0,rt438,rt520,rt521,rt439,rt234,rt293] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt315,rt315,rt193,rt59,rt59,rt59,rt193,rt59,rt59,rt59,rt193,rt59,rt12,rt255,rt255,rt234,rt293],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt5,rt0,rt1,rt0,rt4,rt93,rt5,rt2,rt437,rt5,rt1,rt1,rt1,rt1,rt0,rt2,rt2,rt438,rt520,rt521,rt439,rt234,rt293] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt315,rt315,rt193,rt59,rt59,rt59,rt193,rt59,rt59,rt59,rt193,rt59,rt761,rt255,rt255,rt234,rt293],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt0,rt2,rt5,rt0,rt4,rt2,rt0,rt686,rt5,rt1,(129180437,2065439),rt5,rt0,rt41,rt1,rt2,rt4,rt687,rt1,(66629879,4141618),rt520,rt521,(161906488,1627070),rt234,rt293] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt315,rt315,rt193,rt522,rt522,rt522,rt193,rt522,rt522,rt522,rt193,rt522,rt0,(113915003,2364185),(113915003,2364185),rt234,rt293],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt0,rt2,rt2,rt158,rt12,rt93,rt12,rt12,rt437,rt25,rt1,rt12,rt25,rt2,rt2,rt687,rt2,rt438,rt520,rt521,rt439,rt234,rt293] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt315,rt12,rt193,rt59,rt59,rt59,rt193,rt59,rt59,rt59,rt193,rt59,rt2,rt255,rt255,rt234,rt293],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt1,rt0,rt4,rt0,rt1,(181774050,1435696),rt1,(108317402,2497649),rt2,rt5,(128501964,2078272),rt5,rt0,rt0,rt1,rt5,(182510044,1429600),rt2,rt0,(66279930,4163400),(50106141,5549178),(87775384,3109681),(161755887,1628790),(113808904,2366714),(128376795,2080675)] [rt607,rt607,rt607,rt607,rt607,rt607,(83233318,3289959),(83233318,3289959),(150816645,1753712),(150816645,1753712),(109614117,2466731),rt523,rt523,rt523,(109614117,2466731),rt523,rt523,rt523,(109614117,2466731),rt523,rt0,(113809042,2366711),(113809042,2366711),(113808904,2366714),(128376795,2080675)],
quote90 0 122903019346 0 250671290 990891 0 0 [rt0,rt2,rt4,rt1,rt2,rt1,rt0,rt2,rt2,rt5,rt0,rt2,rt1,rt2,rt2,rt1,rt2,rt0,rt0,(115418329,2329478),(53956532,5146541),(89281384,3057520),(182902650,1426348),(116472368,2309241),(129137463,2066086)] [rt0,rt762,rt762,rt762,rt762,rt0,(121098482,2220419),(121098482,2220419),rt1,rt0,(130835024,2040523),rt524,rt524,rt524,(130835024,2040523),rt524,rt524,rt524,(130835024,2040523),rt524,(229692955,1109357),(128687601,2074708),(128687601,2074708),(116472368,2309241),(129137463,2066086)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt5,rt0,rt2,rt0,rt0,rt93,rt5,rt1,rt437,(323274894,735782),rt1,rt41,rt1,rt2,rt760,rt0,rt2,rt438,(45854567,6076532),(86112470,3172535),rt439,rt234,(127536871,2096802)] [rt6,rt6,rt6,rt6,rt6,rt6,rt373,rt373,(136797060,1950741),(136797060,1950741),(86182147,3169693),rt59,rt59,rt59,(86182147,3169693),rt59,rt59,rt59,(86182147,3169693),rt59,rt0,rt255,rt255,rt234,(127536871,2096802)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt5,rt1,rt2,rt163,rt2,rt93,rt1,rt2,rt437,rt1,rt2,rt1,rt0,rt1,rt4,rt687,rt4,rt438,rt520,rt521,rt439,rt234,rt293] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt315,rt315,rt193,rt59,rt59,rt59,rt193,rt59,rt59,rt59,rt193,rt59,rt761,rt255,rt255,rt234,rt293],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt48,rt4,rt12,rt4,rt2,rt0,rt93,rt0,rt2,rt437,rt1,rt158,rt0,rt4,rt4,rt2,rt687,rt2,rt438,rt520,rt521,rt439,rt234,rt293] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt315,rt315,rt193,rt59,rt59,rt59,rt193,rt59,rt59,rt59,rt193,rt59,rt761,rt255,rt255,rt234,rt293]]
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg mn ≤ 85017031077941129 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 vx1 85017031077941129 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_8_0_0 85017031077941129 ≤ 87912078325693945 := by decide +kernel
end p_15_11_8_0_0_v

namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx65,
vx0,
![350385968210,0,6123431161,0],
vx0,
![0,7293023247,0,0],
![0,117714017420,0,1944230933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,63488386589,201708038],
![16907999857001,270653930373,58677071690,0],
![17026905558652,0,0,4133],
![0,565710591666,0,0],
![24237805783349,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002790878,77543387789,14326504535,532028776]
  | some i => match i.val with
    | 1 => vx64
    | 3 => ![585363813149,51513487353,11046669243,249721355]
    | 4 => ![585363813149,51513487353,11046669243,249721355]
    | 5 => ![888100506877,77543387789,14326504535,532028776]
    | 7 => vx57
    | 9 => vx57
    | 10 => vx57
    | 12 => ![718212127114,77543387789,14326504339,532028776]
    | 13 => ![760936551040,77543387789,14326504535,532028776]
    | 15 => ![1265409542879,77840270320,14999634754,523990133]
    | 16 => ![1545057033877,118627640135,29978679873,463766448]
    | 17 => ![940742580877,77543387789,14326504535,532028776]
    | 18 => vx57
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt5,rt681,rt492,rt493,rt682,(89839345,3038195),rt2,rt0,(98314625,2765074),rt2,(165191463,1589557),rt2,rt2,rt2,(139635272,1908001),(117315430,2293054),(189081260,1375175),(50709618,5483674),rt386,rt387,rt388,rt222,rt223] [rt23,rt23,rt23,rt23,rt23,rt23,rt608,rt608,(115387209,2330076),(115387209,2330076),(94136084,2889376),rt525,rt525,rt525,(94136084,2889376),rt525,rt525,rt525,(94136084,2889376),rt525,rt2,rt224,rt224,rt222,rt223],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt322,rt282,rt323,rt283,rt369,rt609,rt2,rt2,(93425685,2913981),rt1,(156936272,1683828),rt1,rt2,rt0,(132691560,2012565),(111452771,2422892),rt4,(48187954,5776893),rt225,rt226,rt227,rt105,rt106] [rt23,rt23,rt23,rt23,rt23,rt23,rt334,rt334,rt763,rt763,rt610,rt294,rt294,rt294,rt610,rt294,rt294,rt294,rt610,rt294,rt2,rt107,rt107,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt322,rt282,rt0,rt283,rt369,rt609,rt0,rt2,(93425685,2913981),rt2,(156936272,1683828),rt0,(163494967,1608930),rt4,(132691560,2012565),(111452771,2422892),(179632213,1453435),(48187954,5776893),rt225,rt226,rt227,rt105,rt106] [rt23,rt23,rt23,rt23,rt23,rt23,rt334,rt334,rt763,rt763,rt610,rt294,rt294,rt294,rt610,rt294,rt294,rt294,rt610,rt294,rt389,rt107,rt107,rt105,rt106],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt0,rt0,rt0,rt4,rt495,rt0,rt139,rt1,rt1,rt440,rt0,(194761231,1328131),rt4,rt4,rt0,rt611,(143575960,1848659),(202474555,1264247),rt401,(45432516,6135890),(85947394,3179267),rt182,rt66,rt571] [rt10,rt10,rt10,rt10,rt10,rt10,rt295,rt295,rt235,rt235,rt612,rt149,rt149,rt149,rt612,rt149,rt149,rt149,rt612,rt149,(193406219,1339354),rt67,rt67,rt66,rt571],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt0,rt4,rt0,rt2,rt129,rt175,rt273,rt0,rt0,rt440,rt2,(174436514,1496468),rt1,(182588675,1428949),rt1,rt611,rt764,rt0,rt401,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt235,rt235,rt274,rt119,rt119,rt119,rt274,rt119,rt119,rt119,rt274,rt119,rt2,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt0,rt5,rt364,rt1,rt129,rt175,rt273,rt1,rt2,rt440,rt2,(174436514,1496468),rt1,rt0,rt0,rt611,rt764,(199663319,1287530),rt401,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt235,rt235,rt274,rt119,rt119,rt119,rt274,rt119,rt119,rt119,rt274,rt119,rt2,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt0,rt0,rt1,rt0,rt129,rt175,rt273,rt2,rt2,rt440,rt2,(174436514,1496468),rt2,rt0,rt1,rt611,rt764,rt0,rt401,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt235,rt235,rt274,rt119,rt119,rt119,rt274,rt119,rt119,rt119,rt274,rt119,rt496,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt0,rt4,rt0,rt0,rt12,rt0,rt273,rt0,rt2,rt25,rt0,rt2,rt2,rt4,rt0,rt4,rt25,rt12,rt401,rt267,rt268,rt2,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt235,rt235,rt274,rt119,rt119,rt119,rt274,rt119,rt119,rt119,rt274,rt119,rt0,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt2,rt5,rt576,rt270,rt601,rt175,rt139,rt0,rt4,rt440,rt4,(181410792,1438704),rt0,(182588675,1428949),rt2,rt611,(128834049,2071896),rt0,rt401,(44121549,6321462),(85434637,3200180),rt182,rt66,rt572] [rt10,rt10,rt10,rt10,rt10,rt10,rt613,rt613,rt235,rt235,(103378838,2618271),rt149,rt149,rt149,(103378838,2618271),rt149,rt149,rt149,(103378838,2618271),rt149,rt0,rt67,rt67,rt66,rt572],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt1,rt0,rt4,rt2,rt0,rt2,rt1,(102737172,2636872),rt0,rt0,(107770713,2510684),rt1,(201171996,1275035),rt2,rt2,rt0,(153065658,1728029),rt0,rt2,(55586969,4989307),(49322302,5642231),(87468802,3120300),(162274587,1622866),(113906128,2364396),(128221943,2083649)] [rt158,rt158,rt158,rt158,rt158,rt158,(78945388,3474541),(78945388,3474541),(126485373,2116991),(126485373,2116991),(111173973,2429539),rt526,rt526,rt526,(111173973,2429539),rt526,rt526,rt526,(111173973,2429539),rt526,rt2,(114173992,2358009),(114173992,2358009),(113906128,2364396),(128221943,2083649)],
quote90 5328 118626852359 70490037 202924386 1260521 0 0 [rt2,rt0,rt25,rt0,rt4,rt0,rt1,rt1,rt2,rt1,rt2,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt2,(95005509,2861000),(52205264,5322074),(88596413,3081245),(179238398,1456697),rt573,rt574] [rt0,rt391,rt0,rt0,rt0,rt0,(143726218,1846396),(143726218,1846396),rt2,rt2,rt0,rt527,rt527,rt527,rt4,rt527,rt527,rt527,rt2,rt527,(222237807,1151457),rt575,rt575,rt573,rt574],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt2,rt5,rt1,rt270,rt499,rt175,rt139,rt2,rt0,rt440,rt4,(194761231,1328131),rt0,rt4,rt0,rt2,(149678686,1766707),rt2,rt401,(45975218,6060861),(86159661,3170610),rt182,rt66,rt577] [rt10,rt10,rt10,rt10,rt10,rt10,rt295,rt295,rt235,rt235,rt612,rt149,rt149,rt149,rt612,rt149,rt149,rt149,rt612,rt149,rt0,rt67,rt67,rt66,rt577],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt0,rt5,rt364,rt270,rt129,rt175,rt273,rt1,rt1,rt440,rt1,rt0,rt2,rt0,rt2,rt611,rt764,rt0,rt401,rt267,rt268,rt182,rt66,rt134] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt235,rt235,rt274,rt119,rt119,rt119,rt274,rt119,rt119,rt119,rt274,rt119,rt0,rt67,rt67,rt66,rt134],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt4,rt12,rt4,rt25,rt0,(133566916,1999384),rt0,rt139,rt0,rt0,rt440,rt1,rt158,rt1,(182588675,1428949),rt1,rt2,rt4,rt0,rt401,(44153160,6316987),(85447001,3199676),rt2,rt66,rt757] [rt10,rt10,rt10,rt10,rt10,rt10,rt765,rt765,rt235,rt235,(103664067,2610003),rt149,rt149,rt149,(103664067,2610003),rt149,rt149,rt149,(103664067,2610003),rt149,rt4,rt67,rt67,rt66,rt757]]
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg mn ≤ 76805706875281805 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 vx1 76805706875281805 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_15_0_0 76805706875281805 ≤ 79635853249261221 := by decide +kernel
end p_15_15_15_0_0_v

namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx65,
vx0,
![306615108845,175398378033,6116187671,0],
![131798157032,0,0,0],
vx0,
![232463195215,0,0,1945437516],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2968367579030,393495259402,44955578466,0],
![60873479347000,628127244401,87193823488,0],
vx0,
![0,0,173315,0],
![0,225550363544,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834087208878,77543387789,14326504459,532028921]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901819,249721244]
    | 3 => ![585363918965,51513318878,11046669347,249721292]
    | 4 => ![585363918965,51513318878,11046669347,249721292]
    | 5 => ![888100506878,77543387789,14326504459,532028921]
    | 7 => ![718212133858,77543387789,14326504459,532028921]
    | 9 => vx66
    | 10 => vx66
    | 12 => ![718212133858,77543387789,14326504459,532028921]
    | 13 => ![760936628878,77543387789,14326504459,532028921]
    | 15 => ![1266050421878,78077086001,14980594029,519470136]
    | 16 => ![1684838841878,111071024488,27521417359,294108531]
    | 17 => ![940742580878,77543387789,14326504459,532028921]
    | 18 => vx66
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,(264419241,942585),rt681,rt492,rt493,rt682,(89839345,3038195),rt0,rt0,(98277668,2766145),rt2,(183451646,1421801),rt1,rt0,rt4,(139582783,1908792),(154469441,1711998),rt2,(50690556,5485734),(44338360,6290771),(262799597,948276),(171474255,1521002),rt424,rt595] [rt23,rt23,rt23,rt23,rt23,rt23,rt608,rt608,(115343835,2330908),(115343835,2330908),(101381148,2676181),rt528,rt528,rt528,(101381148,2676181),rt528,rt528,rt528,(101381148,2676181),rt528,(141502302,1879886),rt424,rt424,rt424,rt595],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,(210691599,1216659),rt322,rt282,rt323,rt283,rt369,rt609,rt1,rt1,(93388728,2915261),rt0,rt0,rt2,(163430293,1609668),rt0,(132639071,2013356),(148606781,1778947),rt0,(48168893,5779156),rt596,rt678,(170389054,1530202),rt252,rt329] [rt23,rt23,rt23,rt23,rt23,rt23,rt334,rt334,rt766,rt766,rt614,rt296,rt296,rt296,rt614,rt296,rt296,rt296,rt614,rt296,rt4,rt252,rt252,rt252,rt329],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt322,rt282,rt323,rt283,rt369,rt609,rt4,rt0,(93388728,2915261),rt1,rt0,rt4,(163430293,1609668),rt0,(132639071,2013356),(148606781,1778947),rt0,(48168893,5779156),rt596,rt678,(170389054,1530202),rt252,rt329] [rt23,rt23,rt23,rt23,rt23,rt23,rt334,rt334,rt766,rt766,rt614,rt296,rt296,rt296,rt614,rt296,rt296,rt296,rt614,rt296,rt4,rt252,rt252,rt252,rt329],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt1,rt2,rt0,rt0,rt495,rt0,rt139,rt1,rt2,rt441,rt1,rt767,rt0,rt0,rt4,rt529,rt2,rt0,rt402,(46673652,5970147),(263712998,945066),rt403,rt108,(133199233,2004921)] [rt10,rt10,rt10,rt10,rt10,rt10,rt295,rt295,rt236,rt236,rt160,rt150,rt150,rt150,rt160,rt150,rt150,rt150,rt160,rt150,(148955198,1774969),rt108,rt108,rt108,(133199233,2004921)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt4,rt4,rt0,rt2,rt129,rt2,rt273,rt0,rt2,rt441,rt1,rt767,rt0,rt4,rt0,rt529,(161035077,1637021),rt0,rt402,rt688,rt5,rt403,rt108,rt374] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt236,rt236,rt160,rt120,rt120,rt120,rt160,rt120,rt120,rt120,rt160,rt120,rt689,rt108,rt108,rt108,rt374],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt2,rt1,rt2,rt1,rt129,rt2,rt273,rt2,rt0,rt441,rt4,rt767,rt1,rt4,rt0,rt529,rt4,(202402837,1264841),rt402,rt688,(263027965,947473),rt403,rt108,rt374] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt236,rt236,rt160,rt120,rt120,rt120,rt160,rt120,rt120,rt120,rt160,rt120,rt689,rt108,rt108,rt108,rt374],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt2,rt5,rt1,rt270,rt129,rt175,rt273,rt1,rt1,rt441,rt0,rt767,rt2,rt0,rt0,rt4,(161035077,1637021),(202402837,1264841),rt402,rt688,(263027965,947473),rt403,rt108,rt374] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt236,rt236,rt160,rt120,rt120,rt120,rt160,rt120,rt120,rt120,rt160,rt120,rt689,rt108,rt108,rt108,rt374],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt12,rt0,rt4,rt2,rt1,rt12,rt2,rt273,rt0,rt2,rt441,rt0,rt12,rt0,rt12,rt0,rt25,rt4,rt25,rt402,rt688,rt5,rt403,rt108,rt374] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt236,rt236,rt160,rt120,rt120,rt120,rt160,rt120,rt120,rt120,rt160,rt120,rt689,rt108,rt108,rt108,rt374],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt0,(304131313,803047),rt1,rt270,rt601,rt175,rt139,rt4,rt0,rt441,rt2,rt0,rt1,rt2,rt0,rt529,rt4,rt0,rt402,(45362685,6145775),(263200241,946868),rt403,rt108,(132940243,2008821)] [rt10,rt10,rt10,rt10,rt10,rt10,rt613,rt613,rt236,rt236,rt160,rt150,rt150,rt150,rt160,rt150,rt150,rt150,rt160,rt150,(144771355,1830658),rt108,rt108,rt108,(132940243,2008821)],
quote90 12055 78076300108 5434260628 137436572 1941111 0 0 [rt4,rt1,rt0,rt0,rt1,rt0,rt1,(102606756,2640653),rt4,rt0,(107636610,2513881),rt4,rt2,rt0,rt0,rt0,(152875193,1730204),(202853585,1261107),rt4,(55517800,4995409),(50570045,5498755),rt5,(173551664,1503797),rt768,(133968988,1993329)] [rt335,rt335,rt335,rt335,rt335,rt335,(78845174,3479295),(78845174,3479295),(126327983,2120013),(126327983,2120013),(111035635,2432838),rt530,rt530,rt530,(111035635,2432838),rt530,rt530,rt530,(111035635,2432838),rt530,rt2,rt768,rt768,rt768,(133968988,1993329)],
quote90 12055 111070239516 537426023 226152863 1129348 0 0 [rt1,rt0,rt12,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt4,rt2,rt0,rt4,rt0,rt2,rt0,rt2,rt0,(88519967,3083892),(54887451,5055420),(266925653,933778),(187754182,1386166),rt769,(134821918,1980485)] [rt615,rt615,rt615,rt615,rt615,rt615,(144849507,1829481),(144849507,1829481),rt0,(201422733,1272958),rt0,rt531,rt531,rt531,rt0,rt531,rt531,rt531,rt0,rt531,(175168877,1490402),rt769,rt769,rt769,(134821918,1980485)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt5,rt0,rt5,rt1,rt270,rt499,rt175,rt139,rt4,rt1,rt441,rt0,rt2,rt0,(182524001,1429484),rt0,rt529,(186832696,1393798),rt0,rt402,(47216354,5899660),(263925264,944320),rt403,rt108,(133306447,2003306)] [rt10,rt10,rt10,rt10,rt10,rt10,rt295,rt295,rt236,rt236,rt160,rt150,rt150,rt150,rt160,rt150,rt150,rt150,rt160,rt150,(150687188,1755190),rt108,rt108,rt108,(133306447,2003306)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt0,rt1,rt1,rt270,rt129,rt0,rt273,rt2,rt1,rt441,rt0,rt0,rt1,rt12,rt1,rt529,(161035077,1637021),rt0,rt402,rt688,(263027965,947473),rt403,rt108,rt374] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt236,rt236,rt160,rt120,rt120,rt120,rt160,rt120,rt120,rt120,rt160,rt120,rt689,rt108,rt108,rt108,rt374],
quote90 12055 77542600340 6087537359 111958008 2410846 0 0 [rt25,rt12,rt2,rt12,rt0,(145819434,1814875),rt0,rt139,rt0,rt0,rt25,rt0,rt4,rt2,rt2,rt1,rt529,(174468307,1496205),rt0,rt402,(46116816,6042470),rt1,rt403,rt108,(133089226,2006577)] [rt10,rt10,rt10,rt10,rt10,rt10,rt295,rt295,rt236,rt236,rt160,rt150,rt150,rt150,rt160,rt150,rt150,rt150,rt160,rt150,rt2,rt108,rt108,rt108,(133089226,2006577)]]
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg mn ≤ 81518692093149015 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 vx1 81518692093149015 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_6_0_0 81518692093149015 ≤ 84413739340901831 := by decide +kernel
end p_15_15_6_0_0_v

namespace p_15_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx0,
![1012091973029,0,10558173849,0],
![0,147115405142,0,0],
vx0,
![0,0,0,1273472933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,1254010277404,33983688363,514827665],
![63161971163001,0,101054664330,0],
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => vx56
    | 3 => ![585363914965,51513256537,11046669345,249721296]
    | 4 => ![585363914965,51513256537,11046669345,249721296]
    | 5 => ![1240277826966,87647904617,15551151903,488400647]
    | 7 => vx18
    | 9 => vx18
    | 10 => vx18
    | 12 => ![1032521229185,87647904617,15947329048,488400276]
    | 13 => vx18
    | 15 => ![1624141257967,87830933696,15815019418,483334212]
    | 16 => ![2271035357966,121684695154,29681063137,271829062]
    | 17 => ![1211761180967,87647904617,15551151903,488400647]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt5,rt1,rt2,rt421,rt0,rt685,rt5,rt4,rt746,rt41,rt1,rt5,rt0,rt2,rt0,rt4,rt2,rt747,rt383,rt417,rt384,rt217,rt218] [rt21,rt21,rt21,rt21,rt21,rt21,rt370,rt370,rt770,rt770,rt331,rt146,rt146,rt146,rt331,rt146,rt146,rt146,rt331,rt146,rt385,rt219,rt219,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt1,rt5,rt0,rt422,rt314,rt434,rt371,rt5,rt2,rt426,rt1,rt0,rt5,rt0,rt0,rt0,rt1,rt0,rt427,rt220,rt281,rt248,rt101,rt102] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt442,rt442,rt172,rt46,rt46,rt46,rt172,rt46,rt46,rt46,rt172,rt46,rt221,rt103,rt103,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt4,rt5,rt0,rt1,rt4,rt434,rt371,rt5,rt2,rt426,rt5,rt0,rt5,rt0,rt1,rt0,rt2,rt1,rt427,rt220,rt281,rt248,rt101,rt102] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt442,rt442,rt172,rt46,rt46,rt46,rt172,rt46,rt46,rt46,rt172,rt46,rt221,rt103,rt103,rt101,rt102],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt4,rt1,rt0,rt0,rt163,rt0,rt93,rt1,rt1,rt297,rt1,rt0,rt1,rt2,rt4,rt616,rt1,(258508117,963355),rt256,(48878179,5694954),(273803042,909612),rt170,rt74,rt582] [rt6,rt6,rt6,rt6,rt6,rt6,rt372,rt372,rt151,rt2,rt690,rt87,rt87,rt87,rt690,rt87,rt87,rt87,rt690,rt87,(128654712,2075339),rt75,rt75,rt74,rt582],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt0,rt0,rt1,rt2,rt163,rt2,rt93,rt1,rt4,rt297,rt1,rt0,rt2,rt0,rt1,rt616,rt2,rt2,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt93,rt2,rt1,rt297,rt5,rt4,rt1,rt1,rt0,rt616,rt1,rt0,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt93,rt1,rt2,rt297,rt5,rt0,rt5,rt0,rt2,rt0,rt1,rt2,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt2,rt25,rt0,rt0,rt12,rt0,rt686,rt0,rt12,rt12,rt1,rt48,rt0,rt12,rt4,rt2,rt0,rt2,(69751277,3947332),rt186,rt5,rt0,rt584,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt2,rt2,rt48,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt585,rt585,rt584,rt85],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt5,rt2,rt1,rt0,rt1,rt93,rt5,rt0,rt297,rt1,rt0,rt41,rt1,rt2,rt2,rt2,rt0,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt4,rt2,rt1,rt1,rt0,rt4,rt0,(108321996,2497540),rt0,rt5,(134557075,1984473),rt5,rt0,rt0,(235474901,1076706),rt2,rt4,rt0,rt0,(69403093,3969004),(52835536,5256267),(275350879,904174),(182798960,1427207),rt771,rt772] [rt233,rt233,rt233,rt233,rt233,rt233,rt605,rt605,(157923243,1672557),(157923243,1672557),rt617,rt192,rt192,rt192,rt617,rt192,rt192,rt192,rt617,rt192,(139071069,1916497),rt773,rt773,rt771,rt772],
quote90 1413 121683910002 4958077 272303261 914882 0 0 [rt0,rt0,rt25,rt1,rt0,rt0,rt5,rt0,rt2,rt0,rt0,rt1,rt1,rt2,rt0,rt2,rt2,rt1,rt1,(105892682,2555462),(59504546,4654043),(277959323,895008),(198502294,1297146),rt586,rt587] [rt327,rt327,rt327,rt327,rt0,rt0,rt774,rt774,rt0,rt2,rt2,rt298,rt298,rt298,rt0,rt298,rt298,rt298,rt0,rt298,(156624907,1687383),rt588,rt588,rt586,rt587],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt0,rt5,rt1,rt4,rt4,rt0,rt93,rt5,rt1,rt297,rt5,rt0,rt41,rt0,rt0,rt2,rt2,rt0,rt256,(48584195,5729854),(273688056,910016),rt170,rt74,rt589] [rt6,rt6,rt6,rt6,rt6,rt6,rt373,rt373,rt151,rt151,rt618,rt87,rt87,rt87,rt618,rt87,rt87,rt87,rt618,rt87,(127880900,2090197),rt75,rt75,rt74,rt589],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt5,rt0,rt1,rt2,rt1,rt93,rt5,rt0,rt297,rt5,rt0,rt5,rt2,rt2,rt0,rt1,rt0,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt4,rt4,rt12,rt12,rt12,rt0,rt93,rt1,rt4,rt4,rt0,rt4,rt0,rt0,rt1,rt0,rt2,rt4,rt256,rt186,rt1,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85]]
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg mn ≤ 90066504116294501 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 vx1 90066504116294501 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_0_0_0 90066504116294501 ≤ 92961551364047317 := by decide +kernel
end p_15_3_0_0_0_v

namespace p_15_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx0,
![1012091973029,0,10558173849,0],
![0,2163916806,0,0],
vx0,
![0,144951488337,0,1273472933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,1004162875787,33983688363,0],
![63161971163001,0,101054664330,514824338],
vx0,
vx33,
![0,249847401617,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => vx56
    | 3 => ![585363914965,51513401870,11046669345,249721296]
    | 4 => ![585363914965,51513401870,11046669345,249721296]
    | 5 => ![1240277826966,87647904617,15551151903,488400646]
    | 7 => vx19
    | 9 => vx19
    | 10 => vx19
    | 12 => ![1032521229185,87647904617,15947329048,488400276]
    | 13 => vx19
    | 15 => ![1624141257967,87830933696,15815019418,483335029]
    | 16 => ![2271035357966,183754112129,29681063137,300253567]
    | 17 => ![1211761180967,87647904617,15551151903,488400646]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt5,rt0,rt1,rt421,rt1,rt685,rt5,rt1,rt746,rt1,rt2,rt1,rt0,rt0,(180993739,1442159),rt0,rt1,rt747,rt383,rt417,rt384,rt217,rt218] [rt21,rt21,rt21,rt21,rt21,rt21,rt370,rt370,rt770,rt770,rt331,rt146,rt146,rt146,rt331,rt146,rt146,rt146,rt331,rt146,rt385,rt219,rt219,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt4,rt422,rt314,rt434,rt371,rt5,rt2,rt426,rt5,rt2,rt1,rt1,rt0,rt4,rt0,rt0,rt427,rt220,rt281,rt248,rt101,rt102] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt442,rt442,rt172,rt46,rt46,rt46,rt172,rt46,rt46,rt46,rt172,rt46,rt221,rt103,rt103,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt4,rt1,rt1,rt1,rt2,rt0,rt371,rt5,rt2,rt426,(324579782,731197),rt0,rt5,rt4,rt0,rt0,rt1,rt2,rt427,rt220,rt281,rt248,rt101,rt102] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt442,rt442,rt172,rt46,rt46,rt46,rt172,rt46,rt46,rt46,rt172,rt46,rt221,rt103,rt103,rt101,rt102],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt4,rt1,rt0,rt2,rt163,rt2,rt93,rt2,rt1,rt297,rt4,rt2,rt0,rt0,rt1,rt616,rt2,rt1,rt256,(48878179,5694954),(273803042,909612),rt170,rt74,rt582] [rt6,rt6,rt6,rt6,rt6,rt6,rt372,rt372,rt151,rt2,rt690,rt87,rt87,rt87,rt690,rt87,rt87,rt87,rt4,rt87,(128654712,2075339),rt75,rt75,rt74,rt582],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt0,rt0,rt4,rt163,rt0,rt93,rt0,rt1,rt297,rt1,rt2,rt2,rt0,rt2,rt616,rt1,rt4,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt2,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt2,rt1,rt2,rt1,rt2,rt0,rt93,rt1,rt5,rt297,rt5,rt1,rt1,rt0,rt2,rt0,rt1,rt2,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt0,rt41,rt4,rt0,rt2,rt2,rt93,rt5,rt0,rt297,rt1,rt0,rt5,(233118941,1090010),rt2,rt0,rt0,rt1,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt0,rt4,rt0,rt0,rt25,rt0,rt686,rt0,rt2,rt4,rt0,rt4,rt2,rt4,rt2,rt158,rt25,rt48,(69751277,3947332),rt186,rt1,(182948801,1425966),rt584,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,(158715518,1663509),(158715518,1663509),rt94,rt30,rt30,rt30,rt12,rt30,rt30,rt30,rt48,rt30,rt187,rt585,rt585,rt584,rt85],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt4,rt5,rt2,rt1,rt4,rt4,rt93,rt5,rt0,rt297,rt5,rt4,rt1,rt1,rt1,rt0,rt0,rt0,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt0,rt2,rt2,rt1,rt1,rt0,rt4,(108321996,2497540),rt0,rt0,(134557075,1984473),rt1,rt2,rt0,(235474901,1076706),rt0,rt2,rt1,rt0,(69403093,3969004),(52835536,5256267),(275350879,904174),(182798960,1427207),rt771,rt772] [rt233,rt233,rt233,rt233,rt233,rt233,rt605,rt605,rt4,(157923243,1672557),rt617,rt192,rt192,rt192,rt617,rt192,rt192,rt192,rt617,rt192,(139071069,1916497),rt773,rt773,rt771,rt772],
quote90 0 183753331310 0 250671290 990891 0 0 [rt0,rt0,rt25,rt0,rt2,rt4,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt0,rt0,rt0,rt0,rt0,rt1,(105892682,2555462),(59504546,4654043),(277959323,895008),(198502294,1297146),rt586,rt587] [rt0,rt327,rt327,rt327,rt0,rt2,rt774,rt774,rt0,rt0,rt4,rt298,rt298,rt298,rt0,rt298,rt298,rt298,(194136860,1333303),rt298,(156624907,1687383),rt588,rt588,rt586,rt587],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt1,rt0,rt0,rt0,rt1,rt93,rt1,rt2,rt297,rt5,rt4,rt1,rt2,rt5,rt0,rt1,rt4,rt256,(48584195,5729854),(273688056,910016),rt170,rt74,rt589] [rt6,rt6,rt6,rt6,rt6,rt6,rt373,rt373,rt151,rt151,rt618,rt87,rt87,rt87,rt618,rt87,rt87,rt87,rt618,rt87,(127880900,2090197),rt75,rt75,rt74,rt589],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt1,rt2,rt2,rt2,rt2,rt93,rt0,rt4,rt297,rt1,rt4,rt5,rt2,rt2,rt4,rt1,rt0,rt256,rt186,rt287,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt151,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt12,rt4,rt158,rt12,rt2,rt4,rt1,rt48,rt0,rt4,rt12,rt0,rt48,rt2,rt4,rt1,rt616,rt1,rt0,rt256,rt186,rt5,rt170,rt74,rt85] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt151,rt2,rt94,rt30,rt30,rt30,rt94,rt30,rt30,rt30,rt94,rt30,rt187,rt75,rt75,rt74,rt85]]
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg mn ≤ 88113150564841216 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 vx1 88113150564841216 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_1_0_0 88113150564841216 ≤ 90943296938820632 := by decide +kernel
end p_15_3_1_0_0_v

namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![195455276147,63064012932,0,525739630],
vx0,
![397648265283,0,11830899597,0],
![835391887503,0,0,0],
vx0,
![0,132036614520,0,1019346837],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,32657780665,0],
![63161971163000,268552913592,102380572028,532553328],
![0,604266608953,0,0],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834087208878,77543387789,14326504379,532029230]
  | some i => match i.val with
    | 1 => ![635935335965,51513397499,12004901818,249721244]
    | 3 => ![585363824750,51513296317,11046669345,249721296]
    | 4 => ![585363914965,51513296317,11046669345,249721296]
    | 5 => ![888100506878,77543387789,14326504396,532029230]
    | 7 => ![718212139531,77543387789,14326504396,532029230]
    | 9 => vx67
    | 10 => vx67
    | 12 => ![718212139531,77543387789,14326504396,532029230]
    | 13 => ![760936624878,77543387789,14326504396,532029230]
    | 15 => ![1266050444714,78077086001,14980594154,519470445]
    | 16 => ![1776371880878,106278521525,25912336553,353967320]
    | 17 => ![940742580878,77543387789,14326504396,532029230]
    | 18 => vx67
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt5,rt1,rt492,rt493,rt682,(90042697,3031152),rt0,rt1,rt746,rt41,rt0,rt1,rt0,rt0,(180993739,1442159),rt1,rt4,rt747,rt383,rt417,rt384,rt217,rt218] [rt23,rt23,rt23,rt23,rt23,rt23,rt752,rt752,(149563667,1768020),rt2,rt331,rt146,rt146,rt146,rt331,rt146,rt146,rt146,rt331,rt146,rt385,rt219,rt219,rt217,rt218],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,(210691599,1216659),rt1,rt282,rt323,rt283,rt369,rt753,rt5,rt4,rt426,rt5,rt0,rt5,rt4,rt0,rt0,rt0,rt0,rt427,rt220,rt5,rt248,rt101,rt102] [rt23,rt23,rt23,rt23,rt23,rt23,rt432,rt432,rt775,rt775,rt172,rt46,rt46,rt46,rt172,rt46,rt46,rt46,rt172,rt46,rt221,rt103,rt103,rt101,rt102],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt322,rt282,rt323,rt283,rt369,rt753,rt5,rt0,rt426,rt5,rt0,rt1,rt0,rt0,rt4,rt1,rt0,rt427,rt220,rt281,rt248,rt101,rt102] [rt23,rt23,rt23,rt23,rt23,rt23,rt432,rt432,rt775,rt775,rt172,rt46,rt46,rt46,rt172,rt46,rt46,rt46,rt172,rt46,rt221,rt103,rt103,rt101,rt102],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt1,rt0,rt0,rt1,rt495,rt0,rt139,rt2,rt0,rt532,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt404,(48162144,5779958),(273522980,910596),rt405,rt237,(138154173,1930305)] [rt10,rt10,rt10,rt10,rt10,rt10,rt754,rt754,rt349,rt349,(131624755,2028630),rt194,rt194,rt194,(131624755,2028630),rt194,rt194,rt194,(131624755,2028630),rt194,(126769999,2111526),rt238,rt238,rt237,(138154173,1930305)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt1,rt0,rt0,rt1,rt129,rt4,rt139,rt4,rt2,rt532,rt0,rt2,rt0,rt2,rt1,rt776,rt2,rt2,rt404,rt691,rt5,rt405,rt237,rt375] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt349,rt2,rt299,rt121,rt121,rt121,rt299,rt121,rt121,rt121,rt299,rt121,rt692,rt238,rt238,rt237,rt375],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt5,rt1,rt1,rt129,rt175,rt139,rt5,rt2,rt532,rt5,rt1,rt5,rt2,rt1,rt776,rt1,rt0,rt404,rt691,(272837947,913004),rt405,rt237,rt375] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt349,rt2,rt299,rt121,rt121,rt121,rt299,rt121,rt121,rt121,rt299,rt121,rt692,rt238,rt238,rt237,rt375],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt4,rt4,rt0,rt2,rt129,rt175,rt139,rt5,rt5,rt4,rt5,rt2,rt1,rt1,rt4,rt4,rt2,rt0,rt404,rt691,(272837947,913004),rt405,rt237,rt375] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt349,rt349,rt299,rt121,rt121,rt121,rt299,rt121,rt121,rt121,rt299,rt121,rt692,rt238,rt238,rt237,rt375],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt12,rt0,rt25,rt0,rt0,rt129,rt175,rt139,rt0,rt48,rt532,rt2,rt12,rt2,rt4,rt0,rt4,rt48,rt25,rt404,rt691,rt5,rt405,rt237,rt375] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt2,rt4,rt299,rt121,rt121,rt121,rt299,rt121,rt121,rt121,rt25,rt121,rt692,rt238,rt238,rt237,rt375],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt2,rt5,rt576,rt1,rt601,rt175,rt139,rt1,rt2,rt532,rt5,rt2,rt5,rt0,rt1,rt776,rt0,rt2,rt404,(46851177,5947090),(273010223,912398),rt405,rt237,(137895183,1934205)] [rt10,rt10,rt10,rt10,rt10,rt10,rt755,rt755,rt2,rt2,(124399543,2157039),rt533,rt533,rt533,(124399543,2157039),rt533,rt533,rt533,(124399543,2157039),rt533,(123319339,2177779),rt238,rt238,rt237,(137895183,1934205)],
quote90 12055 78076300108 5434260628 137436572 1941111 0 0 [rt2,rt4,rt2,rt0,rt0,rt0,rt2,(102606756,2640653),rt0,rt1,(136793304,1950798),rt5,rt2,rt0,rt1,rt1,rt2,rt0,rt1,(70556516,3902549),(52058537,5337927),(275046972,905242),(183295337,1423096),(128963752,2069406),(138923928,1918713)] [rt335,rt335,rt335,rt335,rt335,rt335,(78845138,3479296),(78845138,3479296),(160547814,1642585),(160547814,1642585),(141113030,1885748),rt534,rt534,rt534,(141113030,1885748),rt534,rt534,rt534,(141113030,1885748),rt534,(137025892,1947295),(128963890,2069403),(128963890,2069403),(128963752,2069406),(138923928,1918713)],
quote90 12055 106277732654 904814470 202924386 1260521 0 0 [rt0,rt2,rt12,rt1,rt0,rt2,rt0,rt0,rt4,rt1,rt2,rt1,rt1,rt0,rt5,rt1,rt2,rt1,rt0,(99324259,2735807),(57319582,4836457),(277104720,898011),(195675566,1320558),(137674304,1937531),(139963279,1903062)] [rt693,rt693,rt693,rt2,rt693,rt693,(112035628,2408995),(112035628,2408995),rt1,rt1,(182094728,1433040),rt535,rt535,rt535,rt2,rt535,rt535,rt535,(182094728,1433040),rt535,(150873752,1753059),(137674442,1937529),(137674442,1937529),(137674304,1937531),(139963279,1903062)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt1,rt576,rt270,rt499,rt0,rt139,rt5,rt0,rt532,rt1,rt1,rt1,rt0,rt0,rt2,rt0,rt2,rt404,(48704846,5715531),(273735246,909851),rt405,rt237,(138261387,1928690)] [rt10,rt10,rt10,rt10,rt10,rt10,rt756,rt756,rt349,rt349,(134615784,1983589),rt194,rt194,rt194,(134615784,1983589),rt194,rt194,rt194,(134615784,1983589),rt194,(128198473,2084099),rt238,rt238,rt237,(138261387,1928690)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt0,(287055203,863048),rt364,rt1,rt129,rt175,rt139,rt1,rt2,rt532,rt5,rt0,rt5,rt0,rt2,rt0,rt1,rt2,rt404,rt691,(272837947,913004),rt405,rt237,rt375] [rt10,rt10,rt10,rt10,rt10,rt10,rt207,rt207,rt349,rt349,rt299,rt121,rt121,rt121,rt299,rt121,rt121,rt121,rt299,rt121,rt692,rt238,rt238,rt237,rt375],
quote90 12055 77542600340 6087537359 111958008 2410846 0 0 [rt48,rt4,rt25,rt4,rt12,(145819434,1814875),rt2,rt48,rt5,rt0,rt4,rt2,rt0,rt4,rt0,rt0,rt776,rt0,rt1,rt404,(47605308,5849141),rt1,rt405,rt237,(138044166,1931961)] [rt10,rt10,rt10,rt10,rt10,rt10,(58496729,4733719),(58496729,4733719),rt349,rt2,(128555828,2077238),rt194,rt194,rt194,(128555828,2077238),rt194,rt194,rt194,(128555828,2077238),rt194,(125304323,2139667),rt238,rt238,rt237,(138044166,1931961)]]
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg mn ≤ 84992529273809228 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 vx1 84992529273809228 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_2_0_0 84992529273809228 ≤ 87887576521562044 := by decide +kernel
end p_15_3_2_0_0_v

namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![25266567190,83562929966,8071011014,0],
vx0,
![0,0,193254228,0],
![0,0,0,1504443913],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,475619925920,61564092079,753120547],
![16907999857001,270653930373,56080028879,0],
![16945028558206,0,0,0],
![0,584682347285,0,4133],
vx52] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901818,249721230]
    | 3 => ![585363813137,51513487353,11046669220,249721464]
    | 4 => ![585363813137,51513487353,11046669220,249721464]
    | 5 => ![1582229779037,95737736321,16617081490,456014154]
    | 7 => vx20
    | 9 => vx20
    | 10 => vx20
    | 12 => ![1338519965037,95737736321,17742282008,456014154]
    | 13 => vx20
    | 15 => ![1963380459038,95737736321,16617081490,456014154]
    | 16 => ![2435646487082,224854215036,38608233268,367945784]
    | 17 => ![1472091219038,95737736321,16617081488,456014154]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt183,(317575886,755806),rt4,rt749,rt5,rt0,rt5,rt0,rt1,rt0,rt750,rt4,rt751,rt386,rt387,rt388,rt222,rt223] [rt7,rt7,rt7,rt7,rt7,rt7,rt330,rt330,rt777,rt777,rt333,rt147,rt147,rt147,rt333,rt147,rt147,rt147,rt333,rt147,rt2,rt224,rt224,rt222,rt223],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,(264881988,940959),rt5,rt4,rt280,rt112,rt0,rt77,rt0,rt0,rt429,rt5,rt0,(305809242,797151),rt2,rt2,rt683,rt430,rt4,rt431,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt443,rt443,rt174,rt58,rt58,rt58,rt174,rt58,rt58,rt58,rt174,rt58,rt389,rt107,rt107,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt5,rt1,rt4,rt112,rt0,rt77,rt5,rt0,rt429,rt5,rt0,rt1,rt0,rt2,rt683,rt430,rt0,rt431,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt443,rt443,rt174,rt58,rt58,rt58,rt174,rt58,rt58,rt58,rt174,rt58,rt0,rt107,rt107,rt105,rt106],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt4,rt2,rt2,rt0,rt1,rt43,rt0,rt16,rt0,rt0,rt257,rt1,rt2,rt0,rt2,rt2,rt406,(186354772,1397757),rt1,rt239,rt670,rt671,rt80,rt29,rt365] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt778,rt778,rt619,rt24,rt24,rt24,rt619,rt24,rt24,rt24,rt619,rt24,(199182985,1291509),rt35,rt35,rt29,rt365],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt4,rt43,rt0,rt16,rt0,rt1,rt257,rt2,rt0,rt2,rt2,rt0,rt406,rt350,rt0,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt2,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt2,rt43,rt4,rt16,rt2,rt1,rt257,rt5,rt0,rt41,rt2,rt0,rt406,rt350,rt0,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt0,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt2,rt1,rt0,rt2,rt0,rt16,rt41,rt0,rt257,rt5,rt0,rt1,rt0,rt0,rt0,rt350,rt1,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt2,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt1,rt1,rt1,rt1,rt0,rt2,rt0,rt184,rt5,rt1,(132686434,2012643),rt1,rt2,rt5,rt1,rt2,rt4,rt350,rt1,(68438236,4029060),rt116,rt117,rt741,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt300,rt300,rt300,rt88,rt300,rt300,rt300,rt88,rt300,rt0,rt366,rt366,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt2,rt158,rt12,rt16,rt4,rt12,rt257,rt25,rt0,rt4,rt12,rt1,rt2,rt2,rt0,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt2,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt2,rt1,rt1,rt0,rt4,rt1,rt16,rt1,rt5,rt257,rt5,rt0,rt1,(222154846,1151925),rt0,rt406,rt0,rt0,rt239,rt674,rt675,rt80,rt29,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,(147832807,1787786),(147832807,1787786),rt620,rt24,rt24,rt24,rt620,rt24,rt24,rt24,rt620,rt24,rt0,rt35,rt35,rt29,rt367],
quote90 0 224853434217 0 202924386 1260521 0 0 [rt0,rt4,rt12,rt0,rt0,rt4,rt0,rt5,rt1,rt2,rt0,rt2,rt2,rt2,rt1,rt1,rt4,rt0,rt0,(123348633,2177216),(55587630,4989249),(89919354,3035424),(186315465,1398082),rt779,rt780] [rt336,rt336,rt336,rt336,rt336,rt336,rt781,rt781,(182940302,1426037),rt4,rt621,rt301,rt301,rt301,rt621,rt301,rt301,rt301,rt621,rt301,rt1,rt782,rt782,rt779,rt780],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt4,rt2,rt1,rt4,rt43,rt2,rt16,rt1,rt1,rt257,rt5,rt1,rt5,rt2,rt4,rt4,rt0,rt0,rt239,rt676,rt677,rt80,rt29,rt368] [rt3,rt3,rt3,rt3,rt3,rt3,rt332,rt332,rt783,rt783,rt622,rt24,rt24,rt24,rt622,rt24,rt24,rt24,rt622,rt24,rt2,rt35,rt35,rt29,rt368],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt1,rt1,rt1,rt0,rt43,rt0,rt16,rt5,rt4,rt257,rt1,rt0,rt1,rt0,rt0,rt0,rt350,rt2,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt2,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt25,rt4,rt25,rt25,rt158,rt2,rt16,rt2,rt1,rt12,rt0,rt48,rt0,rt1,rt2,rt406,rt350,rt2,rt239,rt116,rt117,rt4,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt0,rt35,rt35,rt29,rt45]]
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg mn ≤ 92005800615012116 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 vx1 92005800615012116 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_8_8_0_0 92005800615012116 ≤ 94997169711289316 := by decide +kernel
end p_15_8_8_0_0_v

namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![25266567190,83562929966,4948261543,0],
![0,0,3122749472,0],
![0,0,193254228,0],
![0,0,0,1504443913],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,61564092079,0],
![16907999857001,0,56080028879,753124680],
vx0,
![16945028558206,584682347285,0,0],
vx52] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901817,249721230]
    | 3 => ![585363813137,51513487353,11046669219,249721464]
    | 4 => ![585363813137,51513487353,11046669219,249721464]
    | 5 => ![1582229779037,95737736321,16617081490,456014154]
    | 7 => vx21
    | 9 => vx21
    | 10 => vx21
    | 12 => ![1338519965037,95737736321,17742282007,456014154]
    | 13 => vx21
    | 15 => ![1963380459038,95737736321,16617081490,456014154]
    | 16 => ![2435646487082,126762091047,38608233267,367945784]
    | 17 => ![1472091219038,95737736321,16617081487,456014154]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt4,rt0,rt1,(178468262,1463076),rt1,rt183,rt5,rt4,rt749,rt5,rt2,rt1,rt4,rt1,(172398586,1513347),rt750,rt0,rt751,rt386,rt387,rt388,rt222,rt223] [rt7,rt7,rt7,rt7,rt7,rt7,rt330,rt330,rt777,rt777,rt333,rt147,rt147,rt147,rt333,rt147,rt147,rt147,rt333,rt147,rt2,rt224,rt224,rt222,rt223],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt0,rt280,rt112,rt0,rt77,rt1,rt2,rt429,(255492803,973950),rt4,(305809242,797151),rt0,rt4,rt2,rt430,rt0,rt431,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt443,rt443,rt174,rt58,rt58,rt58,rt174,rt58,rt58,rt58,rt174,rt58,rt0,rt107,rt107,rt105,rt106],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt0,rt5,rt0,rt1,rt112,rt4,rt77,rt5,rt0,rt429,rt1,rt0,rt5,rt1,rt0,rt2,rt430,rt0,rt431,rt225,rt226,rt227,rt105,rt106] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt443,rt443,rt174,rt58,rt58,rt58,rt174,rt58,rt58,rt58,rt174,rt58,rt0,rt107,rt107,rt105,rt106],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt0,rt43,rt0,rt16,rt0,rt0,rt257,rt0,rt0,rt1,rt2,rt0,rt406,rt0,(246349913,1015294),rt239,rt670,rt671,rt80,rt29,rt365] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt778,rt778,rt619,rt24,rt24,rt24,rt619,rt24,rt24,rt24,rt619,rt24,(199182985,1291509),rt35,rt35,rt29,rt365],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt0,rt2,rt0,rt1,rt43,rt623,rt16,rt0,rt4,rt257,rt2,(222622643,1149284),rt1,rt1,rt0,rt406,rt2,rt1,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt2,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt0,rt0,rt1,rt4,rt43,rt0,rt16,rt1,rt1,rt257,rt5,rt2,rt5,rt0,rt2,rt0,rt350,rt1,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt2,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt1,rt0,rt1,rt1,rt0,rt0,rt16,rt1,rt0,rt257,(290662044,850374),rt1,rt5,rt0,rt0,rt4,rt350,rt2,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt4,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt4,rt2,rt1,rt0,rt0,rt2,rt0,rt184,rt1,rt0,(132686434,2012643),rt5,rt2,rt1,rt1,rt1,rt2,rt350,rt1,(68438236,4029060),rt116,rt117,rt741,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt300,rt300,rt300,rt88,rt300,rt300,rt300,rt88,rt300,rt2,rt366,rt366,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt1,rt4,rt25,rt16,rt2,rt12,rt257,rt12,rt1,rt4,rt48,rt2,rt12,rt350,rt2,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt394,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt2,rt2,rt2,rt1,rt0,rt2,rt16,rt2,rt5,rt257,rt5,rt2,rt0,(222154846,1151925),rt2,rt0,rt1,rt2,rt239,rt674,rt675,rt80,rt29,rt367] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt4,(147832807,1787786),rt620,rt24,rt24,rt24,rt620,rt24,rt24,rt24,rt620,rt24,rt0,rt35,rt35,rt29,rt367],
quote90 0 126761304877 0 250671290 990891 0 0 [rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt0,rt0,rt4,rt1,rt2,rt1,rt1,(123348633,2177216),(55587630,4989249),(89919354,3035424),(186315465,1398082),rt779,rt780] [rt336,rt336,rt336,rt336,rt336,rt336,rt781,rt781,(182940302,1426037),rt2,rt621,rt301,rt301,rt301,rt621,rt301,rt301,rt301,rt621,rt301,rt1,rt782,rt782,rt779,rt780],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt0,rt5,rt2,rt0,rt0,rt16,rt1,rt0,rt257,rt5,rt4,rt5,rt0,rt0,rt406,rt2,rt1,rt239,rt676,rt677,rt80,rt29,rt368] [rt3,rt3,rt3,rt3,rt3,rt3,rt332,rt332,rt783,rt783,rt622,rt24,rt24,rt24,rt622,rt24,rt24,rt24,rt622,rt24,rt0,rt35,rt35,rt29,rt368],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt4,rt1,rt0,rt2,rt2,rt0,rt16,rt41,rt1,rt257,(290662044,850374),rt0,rt5,rt2,rt2,rt406,rt350,rt0,rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt394,rt35,rt35,rt29,rt45],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt25,rt2,rt2,rt2,rt4,rt4,rt16,rt2,rt1,rt12,rt1,rt25,rt2,(222154846,1151925),rt0,rt0,rt2,(246349913,1015294),rt239,rt116,rt117,rt80,rt29,rt45] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt152,rt152,rt88,rt24,rt24,rt24,rt88,rt24,rt24,rt24,rt88,rt24,rt0,rt35,rt35,rt29,rt45]]
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg mn ≤ 90197171527617606 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 vx1 90197171527617606 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_9_8_0_0 90197171527617606 ≤ 93092218775370422 := by decide +kernel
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
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![2014330670078,32716941949,21269635459,0],
![246714819543,0,0,0],
vx0,
![0,117308256836,0,715150502],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,121534992120,1312539841],
vx68,
vx0,
![12054134681366,736171540529,0,0],
![22127892831635,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![635935335964,51513310537,12004901462,249721214]
    | 3 => vx58
    | 4 => vx58
    | 5 => ![2105468497213,105928281023,18080706486,417306682]
    | 7 => vx6
    | 9 => ![1807852646605,105928281023,18319255117,417306682]
    | 10 => vx6
    | 12 => ![1828509507605,106169397565,20027840215,415825782]
    | 13 => vx6
    | 15 => ![2462647867607,105928281023,18080706486,417306682]
    | 16 => ![3644056639605,144911353945,35070137308,304731927]
    | 17 => ![1866603067606,105928281023,18080706486,417306682]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt4,rt2,rt0,rt2,rt784,rt0,rt473,rt0,rt4,rt0,rt2,rt1,rt0,rt0,rt5,rt1,rt2,rt0,rt266,rt213,rt214,rt785,rt786,rt302] [rt22,rt22,rt22,rt22,rt22,rt22,rt275,rt275,rt1,rt1,rt78,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt78,rt27,rt215,rt136,rt136,rt786,rt302],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,(292538085,843783),rt5,rt1,rt652,rt276,rt0,rt277,rt1,rt0,rt2,rt1,rt1,rt1,rt0,rt2,rt1,rt1,rt2,rt133,rt96,rt97,rt376,rt209,rt153] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt203,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt0,rt2,rt0,rt276,rt1,rt277,rt0,rt1,rt0,rt0,rt0,rt4,rt0,rt0,rt1,rt4,rt0,rt133,rt96,rt97,rt376,rt209,rt153] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt1,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt2,rt2,rt4,rt0,rt1,rt1,rt55,rt0,rt2,rt318,rt1,rt2,rt0,rt0,rt2,rt1,rt4,rt5,rt56,rt475,rt476,rt258,rt444,rt787] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt4,rt0,rt1,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt1,rt19,rt477,rt53,rt53,rt444,rt787],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt1,rt0,rt5,rt4,rt0,rt1,rt55,rt0,rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt5,rt1,rt0,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt2,rt0,rt12,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt1,rt1,rt0,rt2,rt0,rt4,rt478,rt0,rt2,rt2,rt1,rt1,rt0,rt1,rt0,rt2,rt0,rt0,rt479,rt81,rt82,(182473181,1429905),rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt416,rt416,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt2,rt1,rt1,rt4,(207824141,1232852),rt5,rt55,rt5,rt0,rt4,rt0,rt1,rt0,rt5,rt2,rt2,rt2,rt1,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt4,rt12,rt12,rt0,rt0,rt0,rt4,rt480,rt5,rt48,rt25,rt0,rt2,rt2,rt4,rt0,rt25,rt4,rt12,rt481,rt482,rt483,(184408158,1413879),rt788,rt789] [rt84,rt84,rt84,rt84,rt84,rt84,rt278,rt278,rt0,rt0,rt0,rt69,rt69,rt69,rt2,rt69,rt69,rt69,rt0,rt69,rt485,rt790,rt790,rt788,rt789],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt1,rt2,rt1,rt1,rt1,rt0,rt55,rt1,rt4,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt4,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt1,rt0,rt0,rt0,rt4,rt2,rt0,rt55,rt0,rt41,rt4,rt41,rt0,rt4,rt5,rt2,rt2,rt2,rt1,rt56,rt486,rt487,rt258,rt444,rt791] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt4,rt100,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt2,rt19,rt488,rt53,rt53,rt444,rt791],
quote90 0 144910557600 0 250671290 990891 0 0 [rt0,rt0,rt4,rt0,rt0,rt2,rt4,(240206365,1049987),rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt792,rt793,rt794,(201443602,1272785),rt795,rt796] [rt185,rt185,rt185,rt185,rt185,rt185,rt445,rt445,rt0,rt2,rt1,rt154,rt154,rt154,rt1,rt154,rt154,rt154,rt5,rt154,rt797,rt798,rt798,rt795,rt796],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt4,rt4,rt2,rt1,rt2,rt0,rt1,rt55,rt0,rt2,rt0,rt0,rt0,rt4,rt1,rt1,rt1,rt2,rt1,rt56,rt489,rt490,rt258,rt799,rt800] [rt9,rt9,rt9,rt9,rt9,rt9,rt279,rt279,rt1,rt100,rt216,rt19,rt19,rt19,rt216,rt19,rt19,rt19,rt216,rt19,rt491,rt53,rt53,rt799,rt800],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt4,rt1,rt0,rt1,rt2,rt2,rt4,rt55,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt4,rt4,rt1,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt1,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt25,rt4,rt12,rt4,rt12,rt0,rt1,rt55,rt2,rt1,rt0,rt0,rt25,rt1,rt0,rt0,rt2,rt4,rt1,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt0,rt0,rt2,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt4,rt11,rt83,rt53,rt53,rt53,rt176]]
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg mn ≤ 113507996946430088 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 vx1 113507996946430088 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_0_0_0_0 113507996946430088 ≤ 116650741735880832 := by decide +kernel
end p_16_0_0_0_0_v

namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![2035719094138,25693303016,21269635459,0],
![0,1826649252,0,0],
vx46,
![0,122505246517,0,715150502],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,112433097079,0],
![24674403423001,252502669450,0,1466939974],
![9901659229704,0,0,0],
vx59,
![22436756573297,253914343682,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx38
  | some i => match i.val with
    | 1 => ![635935335964,51513250086,12004901819,249721214]
    | 3 => ![585363813066,51513561859,11046669507,249721271]
    | 4 => ![585363813066,51513561859,11046669507,249721271]
    | 5 => ![2105468497213,105928271268,18080706584,417307075]
    | 7 => vx38
    | 9 => ![1807852646605,105928267619,18319255032,417307075]
    | 10 => vx38
    | 12 => ![1828509507605,106169319304,20027840606,415824920]
    | 13 => vx38
    | 15 => ![2462647867607,105928267619,18080706584,417307075]
    | 16 => ![3644056639605,144911353945,35070137309,285589805]
    | 17 => ![1866603067606,105928271268,18080706584,417307075]
    | 18 => vx38
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt2,rt1,rt784,rt0,rt473,rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt1,rt1,rt0,rt266,rt213,rt214,rt694,rt377,rt259] [rt22,rt22,rt22,rt22,rt22,rt22,rt275,rt275,rt474,rt474,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt378,rt378,rt377,rt259],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt41,rt2,rt1,rt276,rt0,rt277,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt1,rt133,rt96,rt97,rt379,rt210,rt130] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt1,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt211,rt211,rt210,rt130],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt2,rt4,rt1,rt2,rt276,rt2,rt277,rt0,rt1,rt407,rt0,rt0,rt2,rt1,rt1,rt2,rt0,rt0,rt133,rt96,rt97,rt379,rt210,rt130] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt1,rt203,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt211,rt211,rt210,rt130],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt55,rt1,rt0,rt0,rt5,rt2,rt0,rt12,rt1,rt5,rt1,rt1,rt56,rt475,rt476,rt260,rt109,rt801] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt0,rt1,rt216,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt477,rt131,rt131,rt109,rt801],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt2,rt0,rt1,rt2,rt1,rt0,rt55,rt1,rt4,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt0,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt0,rt4,rt2,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt0,rt11,rt83,rt131,rt131,rt109,rt177],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt2,rt1,rt0,rt0,rt1,rt1,rt478,rt4,rt5,(201984104,1268309),rt1,rt1,rt5,rt4,rt0,rt1,rt4,rt0,rt479,rt81,rt82,(172165259,1515279),rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt0,rt1,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt802,rt802,rt109,rt177],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt55,rt0,rt0,rt4,rt2,rt5,rt4,rt2,rt0,rt1,rt2,rt0,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt1,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt131,rt131,rt109,rt177],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt48,rt25,rt12,rt2,rt1,rt1,rt2,rt480,rt1,rt4,rt12,rt0,rt2,rt4,rt12,rt0,rt4,rt12,rt12,rt481,rt482,rt483,(174100237,1499253),rt803,rt804] [rt84,rt84,rt84,rt84,rt84,rt84,rt278,rt278,rt4,rt0,rt484,rt69,rt69,rt69,rt0,rt69,rt69,rt69,rt0,rt69,rt485,rt805,rt805,rt803,rt804],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt55,rt4,rt2,rt0,rt4,rt0,rt1,rt4,rt1,rt0,rt4,rt1,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt131,rt131,rt109,rt177],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt55,rt0,rt41,rt2,rt5,rt0,rt2,rt1,rt4,rt0,rt5,rt0,rt56,rt486,rt487,rt260,rt109,rt806] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt2,rt4,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt488,rt131,rt131,rt109,rt806],
quote90 0 144910557600 0 202924386 1260521 0 0 [rt0,rt0,rt158,rt4,rt4,rt2,rt1,rt1,rt0,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt4,rt1,rt1,rt792,rt793,rt794,(191135680,1358159),rt807,rt808] [rt185,rt185,rt185,rt1,rt185,rt185,rt445,rt445,rt0,rt2,rt5,rt154,rt154,rt154,(272500322,914190),rt154,rt154,rt154,rt1,rt154,rt797,rt809,rt809,rt807,rt808],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt2,rt0,rt4,rt1,rt0,rt1,rt55,rt2,rt4,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt56,rt489,rt490,rt260,rt109,rt810] [rt9,rt9,rt9,rt9,rt9,rt9,rt279,rt279,rt100,rt0,rt216,rt19,rt19,rt19,rt216,rt19,rt19,rt19,rt216,rt19,rt491,rt131,rt131,rt109,rt810],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt2,rt1,rt1,rt0,rt0,rt0,rt55,rt2,rt0,rt0,rt2,rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt131,rt131,rt109,rt177],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt4,rt12,rt4,rt1,rt2,rt0,rt0,rt55,rt1,rt2,rt2,rt2,rt4,rt2,rt2,rt5,rt4,rt1,rt2,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt2,rt1,rt32,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt32,rt11,rt83,rt131,rt131,rt109,rt177]]
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg mn ≤ 112214917092908489 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 vx1 112214917092908489 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_16_0_0_0 112214917092908489 ≤ 115357661882359233 := by decide +kernel
end p_16_16_0_0_0_v

namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![2014330670078,32716941949,21269635459,0],
![246714819543,0,0,0],
vx0,
![0,117308256836,0,715150502],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,121534992120,1312539841],
vx68,
vx0,
![12054134681366,736171540529,0,0],
![22127892831635,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![635935335964,51513310537,12004901462,249721214]
    | 3 => vx58
    | 4 => vx58
    | 5 => ![2105468497213,105928281023,18080706486,417306682]
    | 7 => vx6
    | 9 => ![1807852646605,105928281023,18319255117,417306682]
    | 10 => vx6
    | 12 => ![1828509507605,106169397565,20027840215,415825782]
    | 13 => vx6
    | 15 => ![2462647867607,105928281023,18080706486,417306682]
    | 16 => ![3644056639605,144911353945,35070137308,304731927]
    | 17 => ![1866603067606,105928281023,18080706486,417306682]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt4,rt2,rt0,rt2,rt784,rt0,rt473,rt0,rt4,rt0,rt2,rt1,rt0,rt0,rt5,rt1,rt2,rt0,rt266,rt213,rt214,rt785,rt786,rt302] [rt22,rt22,rt22,rt22,rt22,rt22,rt275,rt275,rt1,rt1,rt78,rt27,rt27,rt27,rt0,rt27,rt27,rt27,rt78,rt27,rt215,rt136,rt136,rt786,rt302],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,(292538085,843783),rt5,rt1,rt652,rt276,rt0,rt277,rt1,rt0,rt2,rt1,rt1,rt1,rt0,rt2,rt1,rt1,rt2,rt133,rt96,rt97,rt376,rt209,rt153] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt203,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt0,rt2,rt0,rt276,rt1,rt277,rt0,rt1,rt0,rt0,rt0,rt4,rt0,rt0,rt1,rt4,rt0,rt133,rt96,rt97,rt376,rt209,rt153] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt1,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt2,rt2,rt4,rt0,rt1,rt1,rt55,rt0,rt2,rt318,rt1,rt2,rt0,rt0,rt2,rt1,rt4,rt5,rt56,rt475,rt476,rt258,rt444,rt787] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt4,rt0,rt1,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt1,rt19,rt477,rt53,rt53,rt444,rt787],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt1,rt0,rt5,rt4,rt0,rt1,rt55,rt0,rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt5,rt1,rt0,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt2,rt0,rt12,rt11,rt11,rt11,rt2,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt1,rt1,rt0,rt2,rt0,rt4,rt478,rt0,rt2,rt2,rt1,rt1,rt0,rt1,rt0,rt2,rt0,rt0,rt479,rt81,rt82,(182473181,1429905),rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt416,rt416,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt2,rt1,rt1,rt4,(207824141,1232852),rt5,rt55,rt5,rt0,rt4,rt0,rt1,rt0,rt5,rt2,rt2,rt2,rt1,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt4,rt12,rt12,rt0,rt0,rt0,rt4,rt480,rt5,rt48,rt25,rt0,rt2,rt2,rt4,rt0,rt25,rt4,rt12,rt481,rt482,rt483,(184408158,1413879),rt788,rt789] [rt84,rt84,rt84,rt84,rt84,rt84,rt278,rt278,rt0,rt0,rt0,rt69,rt69,rt69,rt2,rt69,rt69,rt69,rt0,rt69,rt485,rt790,rt790,rt788,rt789],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt1,rt2,rt1,rt1,rt1,rt0,rt55,rt1,rt4,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt4,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt1,rt0,rt0,rt0,rt4,rt2,rt0,rt55,rt0,rt41,rt4,rt41,rt0,rt4,rt5,rt2,rt2,rt2,rt1,rt56,rt486,rt487,rt258,rt444,rt791] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt4,rt100,rt2,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt2,rt19,rt488,rt53,rt53,rt444,rt791],
quote90 0 144910557600 0 250671290 990891 0 0 [rt0,rt0,rt4,rt0,rt0,rt2,rt4,(240206365,1049987),rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt792,rt793,rt794,(201443602,1272785),rt795,rt796] [rt185,rt185,rt185,rt185,rt185,rt185,rt445,rt445,rt0,rt2,rt1,rt154,rt154,rt154,rt1,rt154,rt154,rt154,rt5,rt154,rt797,rt798,rt798,rt795,rt796],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt4,rt4,rt2,rt1,rt2,rt0,rt1,rt55,rt0,rt2,rt0,rt0,rt0,rt4,rt1,rt1,rt1,rt2,rt1,rt56,rt489,rt490,rt258,rt799,rt800] [rt9,rt9,rt9,rt9,rt9,rt9,rt279,rt279,rt1,rt100,rt216,rt19,rt19,rt19,rt216,rt19,rt19,rt19,rt216,rt19,rt491,rt53,rt53,rt799,rt800],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt4,rt1,rt0,rt1,rt2,rt2,rt4,rt55,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt4,rt4,rt1,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt1,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt53,rt53,rt53,rt176],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt25,rt4,rt12,rt158,rt12,rt0,rt1,rt55,rt2,rt1,rt0,rt0,rt25,rt1,rt0,rt0,rt2,rt4,rt1,rt56,rt81,rt82,rt258,rt53,rt176] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt0,rt0,rt2,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt4,rt11,rt83,rt53,rt53,rt53,rt176]]
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg mn ≤ 110454974399453540 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 vx1 110454974399453540 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_0_0_0_0 110454974399453540 ≤ 113446343495730740 := by decide +kernel
end p_17_0_0_0_0_v

namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![2035719094138,25693303016,21269635459,0],
![0,1826649252,0,0],
vx46,
![0,122505246517,0,715150502],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,112433097080,0],
![24674403423001,252502669450,0,1466939974],
![9901659229704,0,0,0],
vx59,
![22436756573297,253914343682,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx39
  | some i => match i.val with
    | 1 => ![635935335964,51513250086,12004901818,249721214]
    | 3 => ![585363813066,51513561859,11046669506,249721271]
    | 4 => ![585363813066,51513561859,11046669506,249721271]
    | 5 => ![2105468497213,105928271268,18080706583,417307075]
    | 7 => vx39
    | 9 => ![1807852646605,105928267619,18319255031,417307075]
    | 10 => vx39
    | 12 => ![1828509507605,106169319304,20027840605,415824920]
    | 13 => vx39
    | 15 => ![2462647867607,105928267619,18080706583,417307075]
    | 16 => ![3644056639605,144911353945,35070137308,285589805]
    | 17 => ![1866603067606,105928271268,18080706583,417307075]
    | 18 => vx39
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt2,rt1,rt784,rt0,rt473,rt1,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt1,rt1,rt0,rt266,rt213,rt214,rt694,rt377,rt259] [rt22,rt22,rt22,rt22,rt22,rt22,rt275,rt275,rt474,rt474,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt378,rt378,rt377,rt259],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt41,rt2,rt1,rt276,rt0,rt277,rt1,rt1,rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt1,rt133,rt96,rt97,rt379,rt210,rt130] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt1,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt211,rt211,rt210,rt130],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt2,rt4,rt1,rt2,rt276,rt2,rt277,rt0,rt1,rt407,rt0,rt0,rt2,rt1,rt1,rt2,rt0,rt0,rt133,rt96,rt97,rt379,rt210,rt130] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt1,rt203,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt211,rt211,rt210,rt130],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt0,rt2,rt2,rt55,rt1,rt0,rt0,rt5,rt2,rt0,rt12,rt1,rt5,rt1,rt1,rt56,rt475,rt476,rt260,rt109,rt801] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt0,rt1,rt216,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt477,rt131,rt131,rt109,rt801],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt2,rt0,rt1,rt2,rt1,rt0,rt55,rt1,rt4,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt0,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt0,rt4,rt2,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt0,rt11,rt83,rt131,rt131,rt109,rt177],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt1,rt2,rt1,rt0,rt0,rt1,rt1,rt478,rt4,rt5,(201984104,1268309),rt1,rt1,rt5,rt4,rt0,rt1,rt4,rt0,rt479,rt81,rt82,(172165259,1515279),rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt0,rt1,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt802,rt802,rt109,rt177],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt55,rt0,rt0,rt4,rt2,rt5,rt4,rt2,rt0,rt1,rt2,rt0,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt1,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt131,rt131,rt109,rt177],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt48,rt25,rt12,rt2,rt1,rt1,rt2,rt480,rt1,rt4,rt12,rt0,rt2,rt4,rt12,rt0,rt4,rt12,rt12,rt481,rt482,rt483,(174100237,1499253),rt803,rt804] [rt84,rt84,rt84,rt84,rt84,rt84,rt278,rt278,rt4,rt0,rt484,rt69,rt69,rt69,rt0,rt69,rt69,rt69,rt0,rt69,rt485,rt805,rt805,rt803,rt804],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt55,rt4,rt2,rt0,rt4,rt0,rt1,rt4,rt1,rt0,rt4,rt1,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt131,rt131,rt109,rt177],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt55,rt0,rt41,rt2,rt5,rt0,rt2,rt1,rt4,rt0,rt5,rt0,rt56,rt486,rt487,rt260,rt109,rt806] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt2,rt4,rt0,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt0,rt19,rt488,rt131,rt131,rt109,rt806],
quote90 0 144910557600 0 202924386 1260521 0 0 [rt0,rt0,rt158,rt4,rt4,rt2,rt1,rt1,rt0,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt4,rt1,rt1,rt792,rt793,rt794,(191135680,1358159),rt807,rt808] [rt185,rt185,rt185,rt1,rt185,rt185,rt445,rt445,rt0,rt2,rt5,rt154,rt154,rt154,(272500322,914190),rt154,rt154,rt154,rt1,rt154,rt797,rt809,rt809,rt807,rt808],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt2,rt0,rt4,rt1,rt0,rt1,rt55,rt2,rt4,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt56,rt489,rt490,rt260,rt109,rt810] [rt9,rt9,rt9,rt9,rt9,rt9,rt279,rt279,rt100,rt0,rt216,rt19,rt19,rt19,rt216,rt19,rt19,rt19,rt216,rt19,rt491,rt131,rt131,rt109,rt810],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt2,rt1,rt1,rt0,rt0,rt0,rt55,rt2,rt0,rt0,rt2,rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt131,rt131,rt109,rt177],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt4,rt12,rt4,rt2,rt2,rt0,rt0,rt55,rt1,rt2,rt2,rt2,rt4,rt2,rt2,rt5,rt4,rt1,rt2,rt56,rt81,rt82,rt260,rt109,rt177] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt2,rt1,rt32,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt32,rt11,rt83,rt131,rt131,rt109,rt177]]
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg mn ≤ 109161894402686563 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 vx1 109161894402686563 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_0_0_0 109161894402686563 ≤ 112153263498963763 := by decide +kernel
end p_17_16_0_0_0_v

namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![2164511867292,31266883077,21269635459,0],
![0,118758315708,0,0],
![96533622329,0,0,0],
vx60,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,475387542175,101489982455,1694237614],
![24674403423001,0,0,0],
vx0,
![6972653944168,557555046115,0,6330],
![23176756198833,229447385958,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx40
  | some i => match i.val with
    | 1 => ![635935335964,51513250086,12004901819,249721214]
    | 3 => ![585363813066,51513400549,11046669230,249721271]
    | 4 => ![585363813066,51513400549,11046669161,249721271]
    | 5 => ![2105468497213,105928267619,18080706584,417307119]
    | 7 => vx40
    | 9 => ![1807852646605,105928267619,18319255292,417307064]
    | 10 => vx40
    | 12 => ![1828509507605,106169333718,20027840339,415467234]
    | 13 => vx40
    | 15 => ![2462647867607,105928267619,18080706584,417307119]
    | 16 => ![3642790350605,144977823693,35092397244,268489164]
    | 17 => ![1866603067606,105928267619,18080706584,417307119]
    | 18 => vx40
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt1,rt2,rt2,rt4,rt473,rt0,rt0,(195497242,1322035),rt1,rt1,rt4,rt1,rt0,rt1,rt5,rt0,rt266,rt213,rt214,rt624,rt337,rt338] [rt22,rt22,rt22,rt22,rt22,rt22,rt275,rt275,rt1,rt474,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt339,rt339,rt337,rt338],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,(292538085,843783),rt5,rt1,rt652,rt276,rt0,rt277,rt0,rt0,rt407,rt4,rt0,rt1,rt0,rt4,rt2,rt4,rt1,rt133,rt96,rt97,rt340,rt178,rt179] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt203,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt180,rt180,rt178,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt2,rt4,rt0,rt1,rt276,rt2,rt277,rt2,rt4,rt2,rt1,rt1,rt4,rt4,rt1,rt2,rt0,rt0,rt133,rt96,rt97,rt340,rt178,rt179] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt1,rt1,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt180,rt180,rt178,rt179],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt55,rt0,rt0,rt318,rt0,rt0,rt0,rt0,rt0,rt5,rt0,rt5,rt56,rt475,rt476,rt446,rt240,(124584995,2153478)] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt4,rt1,rt0,rt19,rt19,rt19,rt2,rt19,rt19,rt19,rt2,rt19,rt477,rt261,rt261,rt240,(124584995,2153478)],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt0,rt1,rt0,rt0,rt1,rt2,rt55,rt0,rt2,rt318,rt0,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt56,rt81,rt82,rt446,rt240,rt341] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt0,rt2,rt0,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt0,rt11,rt83,rt261,rt261,rt240,rt341],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt2,rt1,rt0,rt1,rt1,rt1,rt0,rt478,rt0,rt5,rt2,rt5,rt0,rt5,rt1,rt2,rt0,rt0,rt1,rt479,rt81,rt82,(159772151,1651443),rt240,rt341] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt2,rt2,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,(112413387,2399988),(112413387,2399988),rt240,rt341],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt2,rt2,rt0,rt0,rt0,rt0,rt0,rt55,rt2,rt2,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt2,rt56,rt81,rt82,rt446,rt240,rt341] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt1,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt261,rt261,rt240,rt341],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt2,rt0,rt1,rt0,rt0,rt0,rt1,rt480,rt2,rt0,rt1,rt1,rt1,rt1,rt0,rt4,rt2,rt0,rt4,rt481,rt482,rt483,(161707128,1629346),(112284592,2403059),(124020924,2164308)] [rt84,rt84,rt84,rt84,rt84,rt84,rt278,rt278,(247290172,1009985),(247290172,1009985),rt484,rt69,rt69,rt69,rt484,rt69,rt69,rt69,rt484,rt69,rt485,(113774810,2367527),(113774810,2367527),(112284592,2403059),(124020924,2164308)],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt1,rt4,rt5,rt2,rt4,rt2,rt55,rt25,rt48,rt0,rt12,rt2,rt48,rt12,rt0,rt25,rt0,rt2,rt56,rt81,rt82,rt446,rt240,rt341] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt2,rt2,rt2,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt32,rt11,rt83,rt261,rt261,rt240,rt341],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt55,rt0,rt5,rt0,rt5,rt1,rt1,rt1,rt0,rt0,rt0,rt2,rt56,rt486,rt487,rt446,rt240,(125312448,2139511)] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt4,rt2,rt2,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt4,rt19,rt488,rt261,rt261,rt240,(125312448,2139511)],
quote90 0 144977032167 0 202924386 1260521 0 0 [rt0,rt2,rt0,rt0,rt5,rt1,rt2,(240358832,1049126),rt4,rt2,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt4,rt1,(148321092,1782210),(81285992,3369380),(131286873,2033718),(178767781,1460595),(117685685,2285945),(127715997,2093363)] [rt625,rt625,rt625,rt625,rt625,rt625,rt0,rt0,(320146093,746775),rt1,(272443205,914391),rt536,rt536,rt536,rt5,rt536,rt536,rt536,rt1,rt536,(169425873,1541201),(125778441,2130564),(125778441,2130564),(117685685,2285945),(127715997,2093363)],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt2,rt0,rt2,rt0,rt0,rt1,rt55,rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt56,rt489,rt490,rt446,rt240,(124098507,2162819)] [rt9,rt9,rt9,rt9,rt9,rt9,rt279,rt279,rt4,rt4,rt216,rt19,rt19,rt19,rt0,rt19,rt19,rt19,rt216,rt19,rt491,rt261,rt261,rt240,(124098507,2162819)],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt2,rt1,rt0,rt0,rt2,rt1,rt55,rt0,rt2,rt4,rt1,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt56,rt81,rt82,rt446,rt240,rt341] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt1,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt261,rt261,rt240,rt341],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt4,rt25,rt12,rt4,rt4,rt2,rt0,rt55,rt1,rt1,rt0,rt1,rt48,rt2,rt0,rt2,rt0,rt0,rt1,rt56,rt81,rt82,rt446,rt240,rt341] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt1,rt1,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt0,rt11,rt83,rt261,rt261,rt240,rt341]]
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg mn ≤ 107830753613888909 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 vx1 107830753613888909 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_16_0_0 107830753613888909 ≤ 110822122710166109 := by decide +kernel
end p_17_16_16_0_0_v

namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1862428198960,456892828,22790720796,0],
![970107202351,0,0,0],
![0,127898994457,0,0],
vx41,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,22520487567,1694535138],
![24674403423001,252502669450,78969494889,0],
vx0,
![7022106636575,776559026811,0,6330],
vx69] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901819,249721230]
    | 3 => ![585363818747,51513400550,11046669201,249721289]
    | 4 => ![585363818747,51513400550,11046669201,249721289]
    | 5 => ![1582229779037,95737736321,16617081665,456013465]
    | 7 => vx22
    | 9 => vx22
    | 10 => vx22
    | 12 => vx70
    | 13 => vx22
    | 15 => ![1963380459038,95737736321,16617081665,456013465]
    | 16 => ![2891672368463,127783708259,30591640106,327675855]
    | 17 => ![1472091219038,95737736321,16617081665,456013465]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt183,rt0,rt0,rt0,rt2,rt4,rt2,rt2,rt4,rt0,rt2,rt0,rt266,rt213,rt214,rt624,rt337,rt338] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt447,rt447,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt339,rt339,rt337,rt338],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt1,rt1,rt1,rt112,rt2,rt77,rt1,rt1,rt2,rt4,rt2,rt0,rt1,rt1,rt0,rt1,rt0,rt133,rt96,rt97,rt340,rt178,rt179] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt180,rt180,rt178,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt4,rt5,rt4,rt1,rt112,rt0,rt77,rt1,rt2,rt2,rt5,rt0,rt0,rt2,rt0,rt1,rt2,rt1,rt133,rt96,rt97,rt340,rt178,rt179] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt1,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt180,rt180,rt178,rt179],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt0,rt43,rt0,rt16,rt2,rt2,rt0,rt1,rt4,rt0,rt1,rt1,rt5,rt1,rt5,rt42,rt448,rt449,rt161,rt54,rt626] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt2,rt2,rt2,rt18,rt18,rt18,rt342,rt18,rt18,rt18,rt0,rt18,rt450,rt68,rt68,rt54,rt626],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt2,rt43,rt2,rt16,rt0,rt0,rt0,rt4,rt2,rt1,rt2,rt1,rt5,rt0,rt1,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt2,rt0,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt0,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt0,rt5,rt1,rt43,rt1,rt16,rt4,rt1,rt0,rt2,rt2,rt0,rt0,rt4,rt2,rt2,rt0,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt1,rt0,rt1,rt2,rt623,rt16,rt5,rt0,rt165,rt1,rt0,rt1,rt5,rt1,rt2,rt2,rt1,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt2,rt1,rt0,rt4,rt1,rt1,rt184,rt1,rt1,rt0,rt0,rt1,rt2,rt1,rt2,rt2,rt1,rt0,rt451,rt60,rt61,(160841360,1639233),rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt1,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt627,rt627,rt54,rt89],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt2,rt1,rt2,rt12,rt2,rt16,rt12,rt4,rt165,rt4,rt4,rt4,rt4,rt0,rt12,rt4,rt1,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt1,rt2,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt0,rt4,rt1,rt0,rt0,rt0,rt16,rt0,rt5,rt2,rt1,rt0,rt1,rt41,rt0,rt0,rt4,rt4,rt42,rt452,rt453,rt161,rt54,rt628] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt0,rt0,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt454,rt68,rt68,rt54,rt628],
quote90 0 127782923123 0 202924386 1260521 0 0 [rt2,rt0,rt4,rt2,rt0,rt2,rt1,(209531728,1223209),rt0,rt1,rt1,rt2,rt0,rt2,rt0,rt0,rt2,rt1,rt1,(140479850,1895283),(78029722,3517976),(130013251,2052898),(175393295,1488544),rt629,rt630] [rt262,rt262,rt262,rt262,rt0,rt262,rt631,rt631,rt1,rt1,rt5,rt195,rt195,rt195,rt5,rt195,rt195,rt195,rt5,rt195,(162638770,1618707),rt632,rt632,rt629,rt630],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt2,rt1,rt1,rt4,rt0,rt16,rt0,rt2,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt2,rt1,rt42,rt455,rt456,rt161,rt54,rt633] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt1,rt95,rt316,rt18,rt18,rt18,rt316,rt18,rt18,rt18,rt316,rt18,rt457,rt68,rt68,rt54,rt633],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt2,rt43,rt1,rt16,rt2,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt2,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt0,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt48,rt25,rt12,rt1,rt4,rt12,rt0,rt16,rt1,rt0,rt165,rt1,rt12,rt0,rt0,rt2,rt0,rt1,rt2,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt4,rt0,rt0,rt8,rt8,rt8,rt4,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89]]
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg mn ≤ 102647135606629269 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 vx1 102647135606629269 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_18_16_16_0_0 102647135606629269 ≤ 105789880396080013 := by decide +kernel
end p_18_16_16_0_0_v

namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1835813030826,8935233899,22790720796,0],
![996722370485,0,0,0],
vx0,
![0,119420653387,0,391298727],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,22520487567,1311502759],
![24674403423001,303333560994,99014504553,0],
![12125911704319,0,0,0],
![0,467792225843,0,0],
![22056115808682,257935909425,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx42
  | some i => match i.val with
    | 1 => ![635935335964,51513310537,12004901464,249721230]
    | 3 => ![585363818747,51513315504,11046669529,249721289]
    | 4 => ![585363818747,51513315504,11046669529,249721289]
    | 5 => ![1582229779037,95737761521,16617081491,456013569]
    | 7 => vx42
    | 9 => ![1338519965037,95737761521,16617081500,456013569]
    | 10 => vx42
    | 12 => ![1338519965037,95737761521,17742282210,456013569]
    | 13 => vx42
    | 15 => ![1963380459038,95737761521,16617081759,456013569]
    | 16 => ![2714733170919,136753480325,33702097498,369901744]
    | 17 => ![1472091230619,95737761521,16617081491,456013569]
    | 18 => vx42
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt0,rt1,rt2,rt2,rt1,rt183,rt2,rt2,rt2,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt0,rt266,rt213,rt214,rt0,rt634,rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt1,rt447,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt136,rt136,rt634,rt302],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt5,rt2,rt280,rt2,rt0,rt77,rt2,rt1,rt407,rt0,rt0,rt2,rt2,rt0,rt0,rt1,rt0,rt133,rt96,rt97,rt376,rt209,rt153] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt1,rt0,rt0,rt112,rt0,rt77,rt2,rt1,rt2,rt1,rt2,rt1,rt1,rt1,rt2,rt4,rt2,rt133,rt96,rt97,rt376,rt209,rt153] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt0,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt43,rt1,rt16,rt1,rt2,rt0,rt0,rt4,rt2,rt2,rt4,rt5,rt0,rt1,rt42,rt448,rt449,rt162,rt635,rt458] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt1,rt4,rt342,rt18,rt18,rt18,rt342,rt18,rt18,rt18,rt0,rt18,rt450,rt28,rt28,rt635,rt458],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt4,rt43,rt1,rt16,rt1,rt0,rt4,rt2,rt0,rt2,rt2,rt2,rt1,rt2,rt0,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt0,rt0,rt8,rt8,rt8,rt2,rt8,rt8,rt8,rt4,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt4,rt0,rt4,rt0,rt2,rt0,rt16,rt0,rt5,rt165,rt5,rt0,rt41,rt2,rt1,rt0,rt0,rt0,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt0,rt26,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt2,rt0,rt1,rt2,rt2,rt16,rt5,rt2,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt1,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt12,rt4,rt4,rt4,rt158,rt2,rt184,rt2,rt4,rt12,rt2,rt4,rt0,rt4,rt0,rt25,rt48,rt4,rt451,rt60,rt61,(183542391,1421050),rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt2,rt2,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt2,rt0,rt2,rt2,rt2,rt2,rt16,rt1,rt2,rt0,rt4,rt2,rt1,rt1,rt4,rt2,rt0,rt0,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt1,rt4,rt1,rt0,rt2,rt2,rt16,rt4,rt5,rt165,rt1,rt0,rt4,rt5,rt1,rt1,rt2,rt1,rt42,rt452,rt453,rt162,rt636,rt459] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt2,rt1,rt2,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt4,rt18,rt454,rt28,rt28,rt636,rt459],
quote90 0 136752694017 0 250671290 990891 0 0 [rt1,rt0,rt0,rt1,rt0,rt2,rt2,(230836231,1102901),rt0,rt4,rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt2,(148665265,1778280),(76205607,3604503),(129299787,2063642),(201616927,1271350),(131559819,2029608),(134925406,1978926)] [rt241,rt241,rt241,rt241,rt241,rt241,rt637,rt637,rt1,rt1,rt638,rt196,rt196,rt196,rt638,rt196,rt196,rt196,rt638,rt196,(158836734,1662125),(141854736,1874579),(141854736,1874579),(131559819,2029608),(134925406,1978926)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt4,rt2,rt0,rt2,rt43,rt1,rt16,rt2,rt1,rt0,rt0,rt1,rt4,rt1,rt2,rt4,rt2,rt0,rt42,rt455,rt456,rt162,rt639,rt460] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt4,rt1,rt316,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt316,rt18,rt457,rt28,rt28,rt639,rt460],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt16,rt0,rt1,rt2,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt1,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt158,rt25,rt12,rt25,rt2,rt12,rt0,rt16,rt0,rt0,rt2,rt2,rt2,rt1,rt1,rt2,rt0,rt2,rt0,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt0,rt26,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63]]
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg mn ≤ 102415410613914707 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 vx1 102415410613914707 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_0_0_0_0 102415410613914707 ≤ 105406779710191907 := by decide +kernel
end p_19_0_0_0_0_v

namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1926448938466,3940538159,22790720796,0],
![906086462845,124415349127,0,0],
vx0,
vx41,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,112433097079,1467504296],
![24674403423001,252502669450,0,0],
![9951111922111,0,0,0],
vx59,
![22387303880890,243470938420,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901820,249721230]
    | 3 => ![585363818747,51513561859,11046669508,249721289]
    | 4 => ![585363818747,51513561859,11046669508,249721289]
    | 5 => ![1582229779037,95737736321,16617081770,456013938]
    | 7 => vx23
    | 9 => vx23
    | 10 => vx23
    | 12 => ![1338519965037,95737736321,17742282125,456013938]
    | 13 => vx23
    | 15 => ![1963380459038,95737736321,16617081770,456013938]
    | 16 => ![2714733163038,136753480325,33702097474,357293128]
    | 17 => ![1472091219038,95737736321,16617081770,456013938]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt4,rt0,rt0,rt4,rt2,rt0,rt183,rt1,rt2,rt0,rt1,rt2,rt1,rt1,rt0,rt0,rt2,rt2,rt266,rt213,rt214,rt694,rt377,rt259] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt1,rt1,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt378,rt378,rt377,rt259],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt0,rt280,rt4,rt1,rt77,rt0,rt2,rt2,rt2,rt0,rt5,rt4,rt2,rt1,rt0,rt0,rt133,rt96,rt97,rt379,rt210,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt211,rt211,rt210,rt130],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt0,rt0,rt112,rt0,rt77,rt0,rt0,rt407,rt2,rt1,rt2,rt0,rt0,rt4,rt2,rt2,rt133,rt96,rt97,rt379,rt210,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt211,rt211,rt210,rt130],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt2,rt1,rt2,rt2,rt43,rt0,rt16,rt4,rt0,rt165,rt2,rt1,rt0,rt4,rt2,rt5,rt2,rt1,rt42,rt448,rt449,rt249,rt91,rt461] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt2,rt4,rt342,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt2,rt18,rt450,rt110,rt110,rt91,rt461],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt0,rt1,rt0,rt43,rt0,rt16,rt0,rt2,rt0,rt2,rt0,rt0,rt1,rt1,rt5,rt1,rt2,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt4,rt1,rt0,rt8,rt8,rt8,rt2,rt8,rt8,rt8,rt4,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt4,rt2,rt0,rt0,rt2,rt2,rt16,rt1,rt2,rt2,rt0,rt5,rt2,rt0,rt0,rt2,rt0,rt0,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt0,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt2,rt0,rt623,rt16,rt5,rt5,rt165,rt0,rt1,rt5,rt1,rt1,rt2,rt0,rt0,rt42,rt60,rt61,rt0,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt1,rt0,rt2,rt1,rt1,rt0,rt184,rt2,rt5,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt2,rt451,rt60,rt61,(173234469,1506424),rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt811,rt811,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt812,rt812,rt91,rt64],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt1,rt0,rt0,rt2,rt48,rt16,rt4,rt25,rt2,rt48,rt4,rt4,rt4,rt2,rt12,rt4,rt0,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt0,rt26,rt8,rt8,rt8,rt2,rt8,rt8,rt8,rt0,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt1,rt2,rt4,rt16,rt2,rt5,rt0,rt1,rt4,rt2,rt5,rt0,rt0,rt0,rt1,rt42,rt452,rt453,rt249,rt91,rt462] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt2,rt2,rt1,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt454,rt110,rt110,rt91,rt462],
quote90 0 136752694017 0 202924386 1260521 0 0 [rt5,rt0,rt0,rt4,rt4,rt5,rt1,(230836231,1102901),rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt4,rt2,rt1,rt1,(148665265,1778280),(76205607,3604503),(129299787,2063642),(191309005,1356724),rt813,rt814] [rt241,rt241,rt241,rt241,rt241,rt241,rt637,rt637,rt1,rt1,rt1,rt196,rt196,rt196,rt638,rt196,rt196,rt196,rt638,rt196,(158836734,1662125),rt815,rt815,rt813,rt814],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt1,rt2,rt0,rt43,rt2,rt16,rt4,rt2,rt165,rt1,rt0,rt2,rt0,rt0,rt4,rt2,rt0,rt42,rt455,rt456,rt249,rt91,rt463] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt0,rt0,rt0,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt0,rt18,rt457,rt110,rt110,rt91,rt463],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt2,rt1,rt2,rt0,rt0,rt16,rt2,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt25,rt12,rt4,rt12,rt25,rt12,rt0,rt48,rt4,rt0,rt2,rt0,rt48,rt0,rt0,rt0,rt0,rt0,rt0,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt0,rt4,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt110,rt110,rt91,rt64]]
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg mn ≤ 101128852201441519 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 vx1 101128852201441519 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_0_0_0 101128852201441519 ≤ 104120221297718719 := by decide +kernel
end p_19_16_0_0_0_v

namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx48,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1862428198960,456892828,22790720797,0],
![970107202351,0,0,0],
![0,127898994457,0,0],
vx41,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,22520487567,1694535138],
![24674403423001,252502669450,78969494889,0],
vx0,
![7022106636575,776559026811,0,6330],
vx69] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901819,249721230]
    | 3 => ![585363818747,51513400550,11046669202,249721289]
    | 4 => ![585363818747,51513400550,11046669202,249721289]
    | 5 => ![1582229779037,95737736321,16617081664,456013465]
    | 7 => vx24
    | 9 => vx24
    | 10 => vx24
    | 12 => vx70
    | 13 => vx24
    | 15 => ![1963380459038,95737736321,16617081664,456013465]
    | 16 => ![2891672368463,127783708259,30591640105,327675855]
    | 17 => ![1472091219038,95737736321,16617081664,456013465]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt183,rt0,rt0,rt0,rt2,rt4,rt2,rt2,rt4,rt0,rt2,rt0,rt266,rt213,rt214,rt624,rt337,rt338] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt447,rt447,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt339,rt339,rt337,rt338],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt1,rt1,rt1,rt112,rt2,rt77,rt1,rt1,rt2,rt4,rt2,rt0,rt1,rt1,rt0,rt1,rt0,rt133,rt96,rt97,rt340,rt178,rt179] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt180,rt180,rt178,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt4,rt5,rt4,rt1,rt112,rt0,rt77,rt1,rt2,rt2,rt5,rt0,rt0,rt2,rt0,rt1,rt2,rt1,rt133,rt96,rt97,rt340,rt178,rt179] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt1,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt180,rt180,rt178,rt179],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt0,rt43,rt0,rt16,rt2,rt2,rt0,rt1,rt4,rt0,rt1,rt1,rt5,rt1,rt5,rt42,rt448,rt449,rt161,rt54,rt626] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt2,rt2,rt2,rt18,rt18,rt18,rt342,rt18,rt18,rt18,rt0,rt18,rt450,rt68,rt68,rt54,rt626],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt2,rt43,rt2,rt16,rt0,rt0,rt0,rt4,rt2,rt1,rt2,rt1,rt5,rt0,rt1,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt2,rt0,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt0,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt0,rt5,rt1,rt43,rt1,rt16,rt4,rt1,rt0,rt2,rt2,rt0,rt0,rt4,rt2,rt2,rt0,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt1,rt0,rt1,rt2,rt623,rt16,rt5,rt0,rt165,rt1,rt0,rt1,rt5,rt1,rt2,rt2,rt1,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt2,rt1,rt0,rt4,rt1,rt1,rt184,rt1,rt1,rt0,rt0,rt1,rt2,rt1,rt2,rt2,rt1,rt0,rt451,rt60,rt61,(160841360,1639233),rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt1,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt627,rt627,rt54,rt89],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt2,rt1,rt2,rt12,rt2,rt16,rt12,rt4,rt165,rt4,rt4,rt4,rt4,rt0,rt12,rt4,rt1,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt1,rt2,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt0,rt4,rt1,rt0,rt0,rt0,rt16,rt0,rt5,rt2,rt1,rt0,rt1,rt41,rt0,rt0,rt4,rt4,rt42,rt452,rt453,rt161,rt54,rt628] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt0,rt0,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt0,rt18,rt454,rt68,rt68,rt54,rt628],
quote90 0 127782923123 0 202924386 1260521 0 0 [rt2,rt0,rt4,rt2,rt0,rt2,rt1,(209531728,1223209),rt0,rt1,rt1,rt2,rt0,rt2,rt0,rt0,rt2,rt1,rt1,(140479850,1895283),(78029722,3517976),(130013251,2052898),(175393295,1488544),rt629,rt630] [rt262,rt262,rt262,rt262,rt0,rt262,rt631,rt631,rt1,rt1,rt5,rt195,rt195,rt195,rt5,rt195,rt195,rt195,rt5,rt195,(162638770,1618707),rt632,rt632,rt629,rt630],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt2,rt1,rt1,rt4,rt0,rt16,rt0,rt2,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt2,rt1,rt42,rt455,rt456,rt161,rt54,rt633] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt1,rt95,rt316,rt18,rt18,rt18,rt316,rt18,rt18,rt18,rt316,rt18,rt457,rt68,rt68,rt54,rt633],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt2,rt43,rt1,rt16,rt2,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt1,rt0,rt2,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt0,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt48,rt25,rt12,rt2,rt4,rt12,rt0,rt16,rt1,rt0,rt165,rt1,rt12,rt0,rt0,rt2,rt0,rt1,rt2,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt4,rt0,rt0,rt8,rt8,rt8,rt4,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89]]
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg mn ≤ 99804764601021347 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 vx1 99804764601021347 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_16_0_0 99804764601021347 ≤ 102796133697298547 := by decide +kernel
end p_19_16_16_0_0_v

namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![2832535401310,3940538159,22790720796,0],
vx0,
![0,6854215009,0,0],
![0,117561134119,0,391298727],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,22520487567,0],
![24674403423001,252502669450,89912609513,1467504296],
![9951111922111,0,0,0],
vx59,
![22387303880890,243470938420,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => vx51
    | 3 => ![585363818747,51513561858,11046669507,249721289]
    | 4 => ![585363818747,51513561858,11046669507,249721289]
    | 5 => ![1582229779038,95737736321,16617081769,456013938]
    | 7 => vx25
    | 9 => vx25
    | 10 => vx25
    | 12 => ![1338519965038,95737736321,17742282124,456013938]
    | 13 => vx25
    | 15 => ![1963380459039,95737736321,16617081769,456013938]
    | 16 => ![2714733163039,136753480325,33702097474,357293128]
    | 17 => ![1472091219039,95737736321,16617081769,456013938]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt1,rt1,rt2,rt2,rt0,rt183,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt2,rt266,rt213,rt214,rt694,rt377,rt259] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt447,rt1,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt378,rt378,rt377,rt259],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt1,rt5,rt0,rt280,rt2,(205190268,1247726),rt77,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt4,rt0,rt0,rt2,rt133,rt96,rt97,rt379,rt210,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt211,rt211,rt210,rt130],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt5,rt0,rt0,rt112,rt0,rt77,rt4,rt4,rt407,rt0,rt0,rt0,rt4,rt0,rt0,rt0,rt0,rt133,rt96,rt97,rt379,rt210,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt1,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt211,rt211,rt210,rt130],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt0,rt43,rt0,rt16,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt4,rt5,rt1,rt5,rt42,rt448,rt449,rt249,rt91,rt461] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt0,rt0,rt0,rt18,rt18,rt18,rt342,rt18,rt18,rt18,rt342,rt18,rt450,rt110,rt110,rt91,rt461],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt0,rt0,rt1,rt0,rt43,rt1,rt16,rt1,rt0,rt0,rt0,rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt1,rt0,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt2,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt0,rt0,rt1,rt0,rt0,rt0,rt16,rt1,rt2,rt165,rt2,rt1,rt2,rt2,rt0,rt2,rt2,rt1,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt16,rt0,rt2,rt0,rt2,rt0,rt5,rt1,rt0,rt0,rt0,rt0,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt0,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt2,rt1,rt4,rt2,rt0,rt2,rt184,rt2,rt2,rt0,rt1,rt2,rt0,rt4,rt2,rt1,rt1,rt4,rt451,rt60,rt61,(173234469,1506424),rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt811,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt812,rt812,rt91,rt64],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt0,rt4,rt48,rt16,rt12,rt12,rt0,rt2,rt0,rt12,rt2,rt2,rt12,rt0,rt2,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt0,rt26,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt4,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt2,rt5,rt0,rt0,rt43,rt2,rt16,rt1,rt1,rt0,rt5,rt1,rt2,rt5,rt0,rt2,rt4,rt0,rt42,rt452,rt453,rt249,rt91,rt462] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt2,rt1,rt1,rt18,rt18,rt18,rt0,rt18,rt18,rt18,rt1,rt18,rt454,rt110,rt110,rt91,rt462],
quote90 0 136752694017 0 250671290 990891 0 0 [rt0,rt2,rt1,rt0,rt4,rt2,rt1,rt1,rt1,rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt4,rt1,rt2,(148665265,1778280),(76205607,3604503),(129299787,2063642),(191309005,1356724),rt813,rt814] [rt241,rt241,rt241,rt241,rt241,rt241,rt637,rt637,rt5,rt5,rt1,rt196,rt196,rt196,rt638,rt196,rt196,rt196,rt1,rt196,(158836734,1662125),rt815,rt815,rt813,rt814],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt0,rt43,rt0,rt16,rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt2,rt42,rt455,rt456,rt249,rt91,rt463] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt1,rt2,rt0,rt18,rt18,rt18,rt4,rt18,rt18,rt18,rt2,rt18,rt457,rt110,rt110,rt91,rt463],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt2,rt1,rt0,rt0,rt0,rt16,rt0,rt1,rt165,rt0,rt1,rt0,rt1,rt4,rt4,rt2,rt1,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt1,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt110,rt110,rt91,rt64],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt48,rt4,rt4,rt2,rt2,rt2,rt1,rt16,rt2,rt1,rt0,rt1,rt4,rt2,rt2,rt2,rt0,rt0,rt0,rt42,rt60,rt61,rt249,rt91,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt0,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt110,rt110,rt91,rt64]]
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg mn ≤ 99320223211853556 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 vx1 99320223211853556 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_0_0_0 99320223211853556 ≤ 102215270459606372 := by decide +kernel
end p_19_17_0_0_0_v

namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx63,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![1926448938466,128355887285,22790720796,0],
![906086462845,0,0,0],
vx0,
vx41,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,475387542175,101489982455,1694535138],
![24674403423001,0,0,0],
![7022106636575,0,0,0],
![0,776559026811,0,6330],
vx69] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901820,249721230]
    | 3 => ![585363818748,51513400550,11046669201,249721289]
    | 4 => ![585363818748,51513400550,11046669201,249721289]
    | 5 => ![1582229779037,95737736321,16617081666,456013465]
    | 7 => vx26
    | 9 => vx26
    | 10 => vx26
    | 12 => vx70
    | 13 => vx26
    | 15 => ![1963380459038,95737736321,16617081666,456013465]
    | 16 => ![2891672368463,127783708259,30591640107,327675855]
    | 17 => ![1472091219038,95737736321,16617081666,456013465]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt2,rt0,rt0,rt0,(218686498,1171511),rt183,rt0,rt1,rt0,rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt2,rt266,rt213,rt214,rt624,rt337,rt338] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt1,rt1,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt339,rt339,rt337,rt338],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt1,rt1,rt1,rt112,rt0,rt77,rt2,rt0,rt407,rt0,rt4,rt1,rt0,rt0,rt2,rt0,rt0,rt133,rt96,rt97,rt340,rt178,rt179] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt180,rt180,rt178,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt4,rt725,rt0,rt1,rt112,rt1,rt77,rt1,rt0,rt4,rt2,rt1,rt2,rt0,rt1,rt0,rt1,rt0,rt133,rt96,rt97,rt340,rt178,rt179] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt180,rt180,rt178,rt179],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt1,rt5,rt1,rt43,rt1,rt16,rt1,rt1,rt2,rt0,rt0,rt0,rt2,rt0,rt5,rt1,rt5,rt42,rt448,rt449,rt161,rt54,rt626] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt0,rt1,rt0,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt342,rt18,rt450,rt68,rt68,rt54,rt626],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt0,rt2,rt2,rt43,rt2,rt16,rt1,rt1,rt165,rt1,rt2,rt1,rt2,rt1,rt1,rt2,rt4,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt0,rt0,rt8,rt8,rt8,rt4,rt8,rt8,rt8,rt2,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt4,rt2,rt2,rt0,rt0,rt1,rt16,rt0,rt2,rt0,rt2,rt4,rt0,rt2,rt0,rt0,rt4,rt0,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt2,rt2,rt2,rt0,rt43,rt1,rt16,rt41,rt2,rt2,rt1,rt1,rt1,rt5,rt0,rt0,rt0,rt2,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt0,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt184,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt1,rt4,rt0,rt1,rt451,rt60,rt61,(160841360,1639233),rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt811,rt1,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt627,rt627,rt54,rt89],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt0,rt4,rt2,rt16,rt48,rt158,rt165,rt4,rt4,rt12,rt4,rt0,rt12,rt4,rt4,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt0,rt4,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt0,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt1,rt2,rt2,rt0,rt0,rt1,rt16,rt1,rt5,rt0,rt5,rt4,rt0,rt5,rt2,rt1,rt0,rt4,rt42,rt452,rt453,rt161,rt54,rt628] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt2,rt1,rt1,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt0,rt18,rt454,rt68,rt68,rt54,rt628],
quote90 0 127782923123 0 250671290 990891 0 0 [rt2,rt4,rt4,rt1,rt1,rt2,rt2,(209531728,1223209),rt2,rt2,rt0,rt1,rt1,rt2,rt0,rt1,rt2,rt0,rt1,(140479850,1895283),(78029722,3517976),(130013251,2052898),(175393295,1488544),rt629,rt630] [rt262,rt262,rt262,rt262,rt262,rt262,rt631,rt631,rt4,rt2,rt5,rt195,rt195,rt195,rt5,rt195,rt195,rt195,rt5,rt195,(162638770,1618707),rt632,rt632,rt629,rt630],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt2,rt0,rt0,rt4,rt2,rt16,rt1,rt0,rt2,rt0,rt1,rt1,rt1,rt0,rt4,rt4,rt2,rt42,rt455,rt456,rt161,rt54,rt633] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt95,rt95,rt316,rt18,rt18,rt18,rt316,rt18,rt18,rt18,rt316,rt18,rt457,rt68,rt68,rt54,rt633],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt2,rt1,rt2,rt0,rt2,rt16,rt0,rt1,rt165,rt4,rt0,rt4,rt4,rt0,rt1,rt1,rt1,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt68,rt68,rt54,rt89],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt12,rt12,rt4,rt4,rt12,rt0,rt16,rt1,rt2,rt2,rt0,rt12,rt0,rt1,rt0,rt2,rt1,rt2,rt42,rt60,rt61,rt161,rt54,rt89] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt0,rt2,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt4,rt8,rt62,rt68,rt68,rt54,rt89]]
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg mn ≤ 97996135861115248 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 vx1 97996135861115248 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_16_0_0 97996135861115248 ≤ 100891183108868064 := by decide +kernel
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
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,13833582986,544672636],
vx0,
![1407366686949,0,9592706811,0],
![13253552627,0,0,0],
![1479980680382,0,0,0],
![0,118920807930,0,313523857],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1895310549094,222496418873,101962190947,1668713087],
![24674403423001,252502669450,0,0],
vx0,
![7059527867174,557555046115,0,6330],
![23089882275827,210656371578,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![635935335963,51513251478,12004901819,249721277]
    | 3 => ![585363810037,51513400548,11046669168,249721295]
    | 4 => ![585363810037,51513400548,11046669168,249721295]
    | 5 => ![1240277826964,87647904617,15551151904,488400545]
    | 7 => vx27
    | 9 => vx27
    | 10 => vx27
    | 12 => ![1032521267965,87647904617,15947329049,488400490]
    | 13 => vx27
    | 15 => ![1624869515965,87951001085,15793385131,482625035]
    | 16 => ![2396512339965,115271564201,27475272492,373826520]
    | 17 => ![1211761180966,87647904617,15551151904,488400545]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt1,rt0,rt1,rt421,rt0,(150105423,1761833),rt0,rt0,(193088015,1341989),rt1,rt2,rt0,rt1,rt2,rt1,rt2,rt0,(99592735,2728024),rt213,rt214,rt624,rt337,rt338] [rt21,rt21,rt21,rt21,rt21,rt21,rt578,rt578,(226618237,1126720),rt1,rt640,rt303,rt303,rt303,rt640,rt303,rt303,rt303,rt640,rt303,rt215,rt339,rt339,rt337,rt338],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt579,rt5,rt0,rt422,rt314,rt0,rt580,rt4,rt2,(188199074,1382481),rt0,rt1,rt1,rt1,rt5,rt4,rt2,rt0,rt816,rt96,rt97,rt340,rt178,rt179] [rt21,rt21,rt21,rt21,rt21,rt21,rt325,rt325,rt1,rt537,rt343,rt155,rt155,rt155,rt343,rt155,rt155,rt155,rt343,rt155,rt98,rt180,rt180,rt178,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt0,rt0,rt314,rt4,rt580,rt0,rt0,rt0,rt0,rt4,rt0,rt2,rt2,rt1,rt5,rt1,rt816,rt96,rt97,rt340,rt178,rt179] [rt21,rt21,rt21,rt21,rt21,rt21,rt325,rt325,rt537,rt537,rt343,rt155,rt155,rt155,rt343,rt155,rt155,rt155,rt343,rt155,rt98,rt180,rt180,rt178,rt179],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt1,rt0,rt4,rt163,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt5,rt0,rt5,rt263,(63889345,4325826),(124482539,2155445),rt464,rt242,(124279185,2159350)] [rt6,rt6,rt6,rt6,rt6,rt6,rt583,rt583,rt1,rt4,rt4,rt156,rt156,rt156,rt0,rt156,rt156,rt156,rt2,rt156,(133165726,2005425),rt264,rt264,rt242,(124279185,2159350)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt0,rt1,rt0,rt163,rt2,rt228,rt1,rt0,(198864465,1294147),rt0,rt1,rt1,rt0,rt1,(282445191,879246),rt1,rt1,rt263,rt304,rt305,rt464,rt242,rt306] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt2,rt2,rt0,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt0,rt31,rt307,rt264,rt264,rt242,rt306],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt1,rt5,rt1,rt1,rt0,rt1,rt228,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt2,rt0,rt1,rt263,rt304,rt305,rt464,rt242,rt306] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt351,rt1,rt140,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt140,rt31,rt307,rt264,rt264,rt242,rt306],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt1,rt1,rt2,rt163,rt5,rt228,rt5,rt2,rt2,rt1,rt1,rt5,rt5,rt4,rt0,rt1,rt5,rt263,rt304,rt305,rt464,rt242,rt306] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt351,rt351,rt140,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt140,rt31,rt307,rt264,rt264,rt242,rt306],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt0,rt5,rt2,rt0,rt0,rt0,rt228,rt1,rt4,(200885779,1277406),rt4,rt2,rt0,rt2,rt2,rt0,rt2,rt1,(103614740,2611433),rt304,rt305,(160063132,1648120),rt242,rt306] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt1,(235770104,1075039),rt140,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt140,rt31,rt307,(112618118,2395106),(112618118,2395106),rt242,rt306],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt1,rt0,rt0,rt0,rt12,rt48,rt228,rt4,rt25,rt0,rt4,rt0,rt48,rt48,rt2,rt4,rt1,rt1,rt263,rt304,rt305,rt464,rt242,rt306] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt12,rt12,rt140,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt4,rt31,rt307,rt264,rt264,rt242,rt306],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt0,rt0,rt1,rt0,rt1,(181533093,1437692),rt2,rt1,rt0,rt5,(200100350,1283911),rt1,rt0,rt0,rt1,rt0,rt4,rt0,rt2,(103209624,2623177),(67854209,4065411),(126033313,2125670),(159888790,1650111),(112495242,2398036),(125062467,2144311)] [rt641,rt641,rt641,rt641,rt641,rt641,(80556919,3399115),(80556919,3399115),rt2,rt2,rt2,rt538,rt538,rt538,rt2,rt538,rt538,rt538,rt0,rt538,(141429764,1880978),(112495453,2398031),(112495453,2398031),(112495242,2398036),(125062467,2144311)],
quote90 9626 115270774254 230065220 250671290 990891 0 0 [rt2,rt1,rt12,rt2,rt1,rt4,rt1,rt2,rt1,rt2,rt0,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt1,(133951432,1993593),(75809289,3623303),(129144776,2065976),(173118561,1507384),(116362812,2311344),(126634041,2114136)] [rt344,rt344,rt344,rt344,rt344,rt344,rt817,rt817,rt2,rt4,rt695,rt308,rt308,rt308,rt695,rt308,rt308,rt308,rt695,rt308,(158010682,1671558),(121803730,2206878),(121803730,2206878),(116362812,2311344),(126634041,2114136)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt1,rt5,rt2,rt1,rt0,rt0,(186425666,1397169),rt2,rt2,rt0,rt1,rt2,rt0,rt1,rt0,rt2,rt4,rt0,rt263,(63595361,4346523),(124367553,2157653),rt464,rt242,(124221106,2160465)] [rt6,rt6,rt6,rt6,rt6,rt6,rt590,rt590,rt351,rt351,rt696,rt156,rt156,rt156,rt696,rt156,rt156,rt156,rt696,rt156,(132552968,2014653),rt264,rt264,rt242,(124221106,2160465)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt5,rt1,rt2,rt163,rt0,rt228,rt0,rt1,(198864465,1294147),rt2,rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt263,rt304,rt305,rt464,rt242,rt306] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt351,rt351,rt140,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt140,rt31,rt307,rt264,rt264,rt242,rt306],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt4,rt2,rt4,rt2,rt12,rt2,rt25,rt2,rt4,rt2,rt0,rt25,rt1,rt0,rt2,rt4,rt2,rt2,rt263,rt304,rt305,rt464,rt242,rt306] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt1,rt2,rt0,rt31,rt31,rt31,rt0,rt31,rt31,rt31,rt2,rt31,rt307,rt264,rt264,rt242,rt306]]
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg mn ≤ 92626900029473289 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 vx1 92626900029473289 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_16_0_0 92626900029473289 ≤ 95521947277226105 := by decide +kernel
end p_19_19_16_0_0_v

namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,5609655798,573817388],
![0,0,9126525437,0],
![739908921003,0,7308495519,0],
![0,113298199910,0,358331160],
![1954636540730,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2179936398639,219840243621,104616529739,0],
![24674403423001,252502669450,0,1549986788],
![7103983637021,0,0,0],
![0,557555046115,0,6330],
![23045426505980,200032225078,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834087208878,77543387789,14326504607,532028974]
  | some i => match i.val with
    | 1 => ![635935335963,51513247379,12004901818,249721244]
    | 3 => ![585363811893,51513400549,11046669174,249721244]
    | 4 => ![585363811893,51513400549,11046669174,249721244]
    | 5 => ![888100506876,77543387789,14326504607,532028974]
    | 7 => vx43
    | 9 => vx43
    | 10 => vx43
    | 12 => vx43
    | 13 => ![760936556477,77543387789,14326504607,532028974]
    | 15 => ![1269073426878,78506557701,14890787090,518574119]
    | 16 => ![1882540326877,100809829043,24045974918,432000399]
    | 17 => ![940742580876,77543387789,14326504607,532028974]
    | 18 => vx43
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt5,rt1,(264419241,942585),rt681,rt492,rt493,rt5,(139435896,1911004),rt5,rt1,rt2,rt0,rt1,rt1,rt0,rt5,rt4,rt0,rt1,(92607633,2942315),rt213,rt214,rt624,rt337,rt338] [rt23,rt23,rt23,rt23,rt23,rt23,rt729,rt729,(210724009,1216476),(210724009,1216476),(167855272,1559137),rt539,rt539,rt539,(167855272,1559137),rt539,rt539,rt539,(167855272,1559137),rt539,rt215,rt339,rt339,rt337,rt338],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,(210691599,1216659),rt322,rt282,rt323,rt283,rt5,rt730,rt5,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt2,rt2,(90085969,3029653),rt96,rt97,rt340,rt178,rt179] [rt23,rt23,rt23,rt23,rt23,rt23,rt420,rt420,rt0,(204986091,1248879),rt642,rt309,rt309,rt309,rt642,rt309,rt309,rt309,rt642,rt309,rt98,rt180,rt180,rt178,rt179],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt322,rt282,rt323,rt283,rt5,rt730,rt5,rt0,rt0,rt0,rt4,rt0,rt2,rt5,rt4,rt2,rt2,(90085969,3029653),rt96,rt97,rt340,rt178,rt179] [rt23,rt23,rt23,rt23,rt23,rt23,rt420,rt420,(204986091,1248879),(204986091,1248879),rt642,rt309,rt309,rt309,rt642,rt309,rt309,rt309,rt642,rt309,rt98,rt180,rt180,rt178,rt179],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt4,rt0,rt1,rt1,rt495,rt2,(170196805,1532397),rt0,rt1,(185567220,1404279),rt2,rt0,rt2,rt0,rt2,rt1,rt1,rt5,rt408,(63173310,4376235),(124202477,2160822),rt409,rt243,(124137728,2162066)] [rt10,rt10,rt10,rt10,rt10,rt10,rt732,rt732,rt1,rt0,rt2,rt310,rt310,rt310,rt2,rt310,rt310,rt310,rt2,rt310,(131673280,2027900),rt244,rt244,rt243,(124137728,2162066)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt1,rt4,rt0,rt1,rt129,rt2,rt2,rt1,rt1,rt2,rt0,rt1,rt1,rt1,rt1,rt5,rt4,rt0,rt408,rt697,rt698,rt409,rt243,rt380] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt4,rt0,rt4,rt122,rt122,rt122,rt317,rt122,rt122,rt122,rt317,rt122,rt699,rt244,rt244,rt243,rt380],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt2,rt0,rt2,rt2,rt129,rt1,rt2,rt4,rt1,(185567220,1404279),rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt0,rt408,rt697,rt698,rt409,rt243,rt380] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt4,rt0,rt317,rt122,rt122,rt122,rt317,rt122,rt122,rt122,rt317,rt122,rt699,rt244,rt244,rt243,rt380],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt1,(287055203,863048),rt1,rt1,rt129,rt1,rt2,rt5,rt2,rt0,rt0,rt0,rt2,rt1,rt5,rt2,rt4,rt0,rt408,rt697,rt698,rt409,rt243,rt380] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt1,rt818,rt317,rt122,rt122,rt122,rt317,rt122,rt122,rt122,rt317,rt122,rt699,rt244,rt244,rt243,rt380],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt1,rt12,rt1,rt0,rt12,rt0,rt669,rt2,rt25,rt25,rt2,rt12,rt2,rt4,rt1,rt2,rt12,rt4,rt408,rt697,rt698,rt409,rt243,rt380] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt4,rt0,rt317,rt122,rt122,rt122,rt2,rt122,rt122,rt122,rt317,rt122,rt699,rt244,rt244,rt243,rt380],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt2,rt5,rt576,rt270,rt601,rt5,rt2,rt1,rt2,(185567220,1404279),rt1,rt0,rt1,rt1,rt41,rt1,rt1,rt0,rt408,(61862343,4468527),(123689720,2170667),rt409,rt243,(123878738,2167038)] [rt10,rt10,rt10,rt10,rt10,rt10,rt733,rt733,rt818,rt818,(172336987,1513857),rt540,rt540,rt540,(172336987,1513857),rt540,rt540,rt540,(172336987,1513857),rt540,(128940809,2069846),rt244,rt244,rt243,(123878738,2167038)],
quote90 12055 78505773101 5413620461 136612652 1953518 0 0 [rt0,rt2,rt1,rt4,rt2,rt0,rt2,rt1,rt2,rt5,(188446211,1380435),rt1,rt0,rt1,rt41,rt4,rt12,rt0,rt4,(97198542,2797427),(67100868,4112302),(125738659,2131328),(160307961,1645324),(112790164,2391004),(124913640,2147168)] [rt643,rt643,rt643,rt643,rt643,rt643,(73716842,3730032),(73716842,3730032),rt2,rt0,(194397058,1331148),rt541,rt541,rt541,rt0,rt541,rt541,rt541,rt2,rt541,(139859560,1904624),(112790376,2390999),(112790376,2390999),(112790164,2391004),(124913640,2147168)],
quote90 12055 100809043203 1324038350 220605205 1160676 0 0 [rt2,rt0,rt5,rt1,rt5,rt0,rt5,rt0,rt5,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt2,rt1,rt1,(121291142,2216720),(73425268,3745949),(128212316,2083833),(170676237,1527612),(115806727,2322021),(126163063,2123179)] [rt700,rt700,rt700,rt700,rt4,rt700,(101387876,2675986),(101387876,2675986),rt0,rt5,(222928041,1147559),rt542,rt542,rt542,(222928041,1147559),rt542,rt542,rt542,(222928041,1147559),rt542,(153041623,1728303),(120085346,2239871),(120085346,2239871),(115806727,2322021),(126163063,2123179)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt1,rt4,rt0,rt499,rt1,(177345381,1472376),rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt2,rt408,(63716012,4338029),(124414744,2156747),rt409,rt243,(124244942,2160007)] [rt10,rt10,rt10,rt10,rt10,rt10,rt737,rt737,rt0,rt2,rt0,rt310,rt310,rt310,(180447309,1446684),rt310,rt310,rt310,rt0,rt310,(132804444,2010866),rt244,rt244,rt243,(124244942,2160007)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt1,rt1,rt1,rt129,rt5,rt669,rt5,rt5,rt0,rt0,rt1,rt1,rt0,rt5,rt2,rt0,rt2,rt408,rt697,rt698,rt409,rt243,rt380] [rt10,rt10,rt10,rt10,rt10,rt10,rt204,rt204,rt1,rt818,rt317,rt122,rt122,rt122,rt317,rt122,rt122,rt122,rt317,rt122,rt699,rt244,rt244,rt243,rt380],
quote90 12055 77542600340 6087537359 111958008 2410846 0 0 [rt158,rt25,rt2,rt25,rt4,rt4,rt4,rt25,rt1,rt2,rt4,rt0,rt12,rt1,rt0,rt0,rt0,rt0,rt0,rt408,(62616474,4415436),(123984682,2165004),rt409,rt243,(124027721,2164178)] [rt10,rt10,rt10,rt10,rt10,rt10,rt738,rt738,rt0,rt2,rt0,rt543,rt543,rt543,rt2,rt543,rt543,rt543,(175636518,1486529),rt543,(130512656,2045377),rt244,rt244,rt243,(124027721,2164178)]]
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg mn ≤ 86944643603666499 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 vx1 86944643603666499 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_18_0_0 86944643603666499 ≤ 89839690851419315 := by decide +kernel
end p_19_19_18_0_0_v

namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,946899874,544672636],
![0,0,22479389923,0],
![1394315956725,0,0,0],
vx0,
![1506284963232,118920807930,0,0],
![0,0,0,313523857],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1895310549094,222496418873,22170737080,1441876549],
![24674403423000,252502669450,90734568492,0],
vx0,
![9988533152710,533088088392,0,4634],
![22349882650291,235123329301,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => vx56
    | 3 => ![585363810037,51513561858,11046669506,249721295]
    | 4 => ![585363810037,51513561858,11046669506,249721295]
    | 5 => ![1240277826966,87647904617,15551151903,488401239]
    | 7 => vx28
    | 9 => vx28
    | 10 => vx28
    | 12 => ![1032521267967,87647904617,15947329307,488401239]
    | 13 => vx28
    | 15 => ![1625121753035,87941629678,15785890417,483894148]
    | 16 => ![2396512339967,115271564201,27475272273,390556419]
    | 17 => ![1211761180967,87647904617,15551151903,488401239]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt0,rt2,rt421,rt0,(150105423,1761833),rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt2,rt0,(99592735,2728024),rt213,rt214,rt694,rt377,rt259] [rt21,rt21,rt21,rt21,rt21,rt21,rt578,rt578,rt1,(225441223,1133367),rt640,rt303,rt303,rt303,rt640,rt303,rt303,rt303,rt640,rt303,rt215,rt378,rt378,rt377,rt259],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [(305925739,796742),rt579,(286398559,865355),rt1,rt422,rt2,rt1,rt580,rt2,rt0,rt4,rt2,rt1,rt2,rt0,rt1,rt2,rt0,rt1,rt816,rt96,rt97,rt379,rt210,rt130] [rt21,rt21,rt21,rt21,rt21,rt21,rt325,rt325,rt537,rt537,rt343,rt155,rt155,rt155,rt343,rt155,rt155,rt155,rt343,rt155,rt98,rt211,rt211,rt210,rt130],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt1,rt4,rt2,rt314,rt2,rt580,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt2,rt2,rt816,rt96,rt97,rt379,rt210,rt130] [rt21,rt21,rt21,rt21,rt21,rt21,rt325,rt325,rt537,rt537,rt343,rt155,rt155,rt155,rt343,rt155,rt155,rt155,rt343,rt155,rt98,rt211,rt211,rt210,rt130],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt2,rt4,rt2,rt0,rt163,rt1,(190298088,1365097),rt2,rt2,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt0,rt1,rt263,(63889345,4325826),(124482539,2155445),rt544,rt245,(128737445,2073751)] [rt6,rt6,rt6,rt6,rt6,rt6,rt583,rt583,rt0,rt1,rt0,rt156,rt156,rt156,rt0,rt156,rt156,rt156,rt2,rt156,(133165726,2005425),rt265,rt265,rt245,(128737445,2073751)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt0,rt0,rt0,rt163,rt0,rt228,rt2,rt2,(198864465,1294147),rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt1,rt263,rt304,rt305,rt544,rt245,rt311] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt0,rt1,rt0,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt2,rt31,rt307,rt265,rt265,rt245,rt311],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt1,rt1,rt1,rt0,rt0,rt2,rt228,rt2,rt41,rt0,rt1,rt0,rt5,rt2,rt0,rt0,rt0,rt2,rt263,rt304,rt305,rt544,rt245,rt311] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt0,rt4,rt140,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt140,rt31,rt307,rt265,rt265,rt245,rt311],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt1,rt1,rt0,rt1,rt2,rt2,rt228,rt2,rt0,rt2,rt0,rt4,rt4,rt0,rt0,rt2,rt2,rt0,rt263,rt304,rt305,rt0,rt245,rt311] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt351,rt1,rt140,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt140,rt31,rt307,rt265,rt265,rt245,rt311],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt2,rt0,rt12,rt0,rt0,rt2,rt0,rt228,rt0,rt4,rt12,rt1,rt12,rt1,rt12,rt0,rt4,rt2,rt12,(103614740,2611433),rt304,rt305,(172456241,1512869),rt245,rt311] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt2,rt1,rt4,rt31,rt31,rt31,rt0,rt31,rt31,rt31,rt140,rt31,rt307,(121337712,2215826),(121337712,2215826),rt245,rt311],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt1,rt1,rt0,rt4,rt0,rt228,rt1,rt1,rt2,rt0,rt1,rt2,rt0,rt0,rt0,rt2,rt1,rt263,rt304,rt305,rt544,rt245,rt311] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt1,rt351,rt140,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt140,rt31,rt307,rt265,rt265,rt245,rt311],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt1,rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt2,rt5,rt2,rt1,rt2,rt2,rt5,rt0,rt1,rt2,rt0,(103189901,2623748),(67856810,4065250),(126034330,2125651),(172273411,1514384),(121208883,2218299),(129521241,2060307)] [rt326,rt326,rt326,rt326,rt326,rt326,rt739,rt739,rt2,rt0,rt1,rt545,rt545,rt545,rt2,rt545,rt545,rt545,rt1,rt545,(141435185,1880897),(121209075,2218296),(121209075,2218296),(121208883,2218299),(129521241,2060307)],
quote90 9626 115270774254 230065220 250671290 990891 0 0 [rt1,rt0,rt41,rt0,rt2,rt0,rt0,rt5,rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt5,rt0,(133951432,1993593),(75809289,3623303),(129144776,2065976),(185511669,1404740),(125082425,2143927),(131092301,2036648)] [rt344,rt344,rt344,rt344,rt344,rt344,rt817,rt817,rt5,rt5,rt695,rt308,rt308,rt308,rt695,rt308,rt308,rt308,rt1,rt308,(158010682,1671558),(130523324,2045217),(130523324,2045217),(125082425,2143927),(131092301,2036648)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt0,rt2,rt4,rt0,rt2,rt4,rt1,rt1,rt4,rt2,rt1,rt0,rt0,rt1,rt2,rt0,rt0,rt263,(63595361,4346523),(124367553,2157653),rt544,rt245,(128679366,2074866)] [rt6,rt6,rt6,rt6,rt6,rt6,rt590,rt590,rt12,rt0,rt696,rt156,rt156,rt156,rt4,rt156,rt156,rt156,rt696,rt156,(132552968,2014653),rt265,rt265,rt245,(128679366,2074866)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt2,rt41,rt0,rt0,rt4,rt1,rt228,rt2,rt2,rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt4,rt1,rt263,rt304,rt305,rt544,rt245,rt311] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt351,rt351,rt140,rt31,rt31,rt31,rt140,rt31,rt31,rt31,rt140,rt31,rt307,rt265,rt265,rt245,rt311],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt12,rt4,rt25,rt2,rt2,rt25,rt2,rt4,rt2,rt2,rt12,rt2,rt12,rt0,rt0,rt1,rt2,rt1,rt2,rt263,rt304,rt305,rt544,rt245,rt311] [rt6,rt6,rt6,rt6,rt6,rt6,rt86,rt86,rt0,rt0,rt0,rt31,rt31,rt31,rt0,rt31,rt31,rt31,rt0,rt31,rt307,rt265,rt265,rt245,rt311]]
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg mn ≤ 91991977094100870 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 vx1 91991977094100870 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_1_0_0 91991977094100870 ≤ 94822123468080286 := by decide +kernel
end p_19_19_1_0_0_v

namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![2832535401310,128355887285,22790720796,0],
vx0,
vx0,
vx41,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,121534992120,1311502759],
vx68,
vx0,
![12125911704319,725728135267,0,0],
![22056115808682,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx71
  | some i => match i.val with
    | 1 => ![635935335965,51513310538,12004901540,249721230]
    | 3 => ![585363818747,51513310538,11046669529,249721289]
    | 4 => ![585363818747,51513310538,11046669529,249721289]
    | 5 => ![1582229779038,95737761522,16617081491,456013569]
    | 7 => vx72
    | 9 => vx72
    | 10 => vx72
    | 12 => ![1338519965038,95737761522,17742282210,456013569]
    | 13 => vx71
    | 15 => ![1963380459039,95737761522,16617081759,456013569]
    | 16 => ![2724847172038,136240763204,33524301033,369333229]
    | 17 => ![1472091230620,95737761522,16617081491,456013569]
    | 18 => vx71
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt2,rt0,rt1,rt4,rt4,rt183,rt0,rt0,(195497242,1322035),rt0,rt1,rt2,rt2,rt1,rt0,rt0,rt1,rt266,rt213,rt214,rt785,rt634,rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt447,rt1,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt136,rt136,rt634,rt302],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt1,rt5,rt0,rt280,rt112,rt0,rt77,rt2,rt0,rt407,rt0,rt0,rt2,rt2,rt4,rt2,rt0,rt0,rt133,rt96,rt97,rt376,rt209,rt153] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt1,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt5,rt1,rt1,rt112,rt0,rt77,rt2,rt1,rt2,rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt4,rt133,rt96,rt97,rt376,rt209,rt153] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt0,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt4,rt43,rt1,rt16,rt0,rt0,rt4,rt0,rt0,rt0,rt0,rt0,rt5,rt0,rt5,rt42,rt448,rt449,rt162,rt635,rt458] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt1,rt0,rt342,rt18,rt18,rt18,rt342,rt18,rt18,rt18,rt342,rt18,rt450,rt28,rt28,rt635,rt458],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt1,rt43,rt0,rt16,rt2,rt0,rt0,rt4,rt0,rt1,rt0,rt0,rt5,rt0,rt1,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt0,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt1,rt1,rt1,rt1,rt0,rt0,rt16,rt0,rt1,rt2,rt5,rt2,rt5,rt0,rt0,rt0,rt4,rt2,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt0,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt1,rt2,rt1,rt16,rt1,rt2,rt2,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt1,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt1,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt12,rt158,rt4,rt1,rt0,rt12,rt1,rt184,rt1,rt4,rt2,rt2,rt12,rt0,rt4,rt0,rt2,rt4,rt12,rt451,rt60,rt61,(183542391,1421050),rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt2,rt26,rt8,rt8,rt8,rt4,rt8,rt8,rt8,rt0,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt16,rt2,rt1,rt165,rt2,rt0,rt4,rt0,rt1,rt2,rt2,rt2,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt16,rt0,rt1,rt165,rt1,rt0,rt0,rt1,rt2,rt0,rt4,rt1,rt42,rt452,rt453,rt162,rt636,rt459] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt2,rt0,rt0,rt18,rt18,rt18,rt4,rt18,rt18,rt18,rt4,rt18,rt454,rt28,rt28,rt636,rt459],
quote90 0 136239974136 0 250671290 990891 0 0 [rt4,rt0,rt0,rt0,rt1,rt2,rt1,(229618448,1109778),rt1,rt2,rt2,rt0,rt0,rt1,rt2,rt1,rt0,rt0,rt0,(148197379,1783623),(76309875,3599557),(129340569,2063028),(201415572,1273018),(131589928,2029155),(134946005,1978616)] [rt644,rt644,rt644,rt644,rt644,rt644,(122906951,2185696),(122906951,2185696),rt41,rt1,rt5,rt546,rt546,rt546,rt5,rt546,rt546,rt546,rt5,rt546,(159054061,1659643),(141713066,1876712),(141713066,1876712),(131589928,2029155),(134946005,1978616)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt4,rt2,rt2,rt43,rt2,rt16,rt0,rt2,rt0,rt2,rt1,rt0,rt0,rt1,rt1,rt2,rt0,rt42,rt455,rt456,rt162,rt639,rt460] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt0,rt0,rt4,rt18,rt18,rt18,rt316,rt18,rt18,rt18,rt0,rt18,rt457,rt28,rt28,rt639,rt460],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt1,rt43,rt2,rt16,rt2,rt1,rt165,rt4,rt0,rt1,rt0,rt2,rt0,rt2,rt0,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt2,rt4,rt25,rt2,rt25,rt2,rt16,rt2,rt2,rt165,rt2,rt4,rt2,rt2,rt0,rt1,rt1,rt4,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt0,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt0,rt8,rt62,rt28,rt28,rt28,rt63]]
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg mn ≤ 100606781304160020 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 vx1 100606781304160020 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_0_0_0 100606781304160020 ≤ 103501828551912836 := by decide +kernel
end p_19_1_0_0_0_v

namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx2,
vx0,
![2832535401310,13850436877,22790720796,0],
vx0,
vx0,
![0,114505450409,0,391298727],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,222884872725,121534992120,0],
![24674403423001,303333560994,0,1311502759],
![12125911704319,0,0,0],
![0,725728135267,0,0],
![22056115808682,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx73
  | some i => match i.val with
    | 1 => ![635935335965,51513310537,12004901464,249721230]
    | 3 => ![585363818747,51513310537,11046669529,249721289]
    | 4 => ![585363818747,51513310537,11046669529,249721289]
    | 5 => ![1582229779038,95737761521,16617081500,456013569]
    | 7 => vx74
    | 9 => vx73
    | 10 => vx74
    | 12 => ![1338519965038,95737761521,17742282210,456013569]
    | 13 => vx74
    | 15 => ![1963380459039,95737761521,16617081759,456013569]
    | 16 => ![2862894356452,129242586887,31097534473,361566034]
    | 17 => ![1472091230620,95737761521,16617081500,456013569]
    | 18 => vx73
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt2,rt2,rt0,rt0,rt1,rt183,rt0,rt0,rt2,rt2,rt1,rt1,rt2,rt2,rt1,rt2,rt1,rt266,rt213,rt214,rt785,rt634,rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt125,rt125,rt1,rt447,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt136,rt136,rt634,rt302],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt5,rt2,rt1,rt2,rt0,rt77,rt0,rt2,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt4,rt2,rt133,rt96,rt97,rt376,rt209,rt153] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt164,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt5,rt2,rt2,rt2,rt0,rt77,rt4,rt2,rt407,rt0,rt0,rt0,rt0,rt2,rt2,rt1,rt2,rt133,rt96,rt97,rt376,rt209,rt153] [rt7,rt7,rt7,rt7,rt7,rt7,rt49,rt49,rt1,rt164,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt136,rt136,rt209,rt153],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt4,rt0,rt0,rt0,rt0,rt43,rt4,rt16,rt4,rt1,rt165,rt0,rt2,rt1,rt2,rt2,(285563749,868288),rt0,rt5,rt42,rt448,rt449,rt162,rt635,rt458] [rt3,rt3,rt3,rt3,rt3,rt3,rt126,rt126,rt0,rt0,rt4,rt18,rt18,rt18,rt342,rt18,rt18,rt18,rt0,rt18,rt450,rt28,rt28,rt635,rt458],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt0,rt1,rt2,rt4,rt43,rt1,rt16,rt0,rt0,rt165,rt0,rt2,rt2,rt2,rt0,(285563749,868288),rt4,rt0,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt4,rt2,rt0,rt8,rt8,rt8,rt2,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt4,rt2,rt0,rt4,rt1,rt0,rt1,rt16,rt0,rt1,rt2,rt5,rt2,rt0,rt1,rt1,rt1,rt1,rt2,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt1,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt0,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt2,rt2,rt2,rt0,rt2,rt2,rt16,rt5,rt1,rt165,rt1,rt0,rt4,rt1,rt0,rt2,rt2,rt0,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt12,rt12,rt1,rt0,rt158,rt0,rt184,rt2,rt25,rt12,rt1,rt25,rt0,rt0,rt2,rt12,rt4,rt4,rt451,rt60,rt61,(183542391,1421050),rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt0,rt2,rt0,rt8,rt8,rt8,rt2,rt8,rt8,rt8,rt2,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt2,rt0,rt2,rt0,rt2,rt16,rt0,rt4,rt165,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt2,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt95,rt1,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt0,rt43,rt2,rt16,rt1,rt1,rt2,rt41,rt0,rt0,rt5,rt1,rt0,rt4,rt1,rt42,rt452,rt453,rt162,rt636,rt459] [rt3,rt3,rt3,rt3,rt3,rt3,rt127,rt127,rt1,rt2,rt0,rt18,rt18,rt18,rt1,rt18,rt18,rt18,rt0,rt18,rt454,rt28,rt28,rt636,rt459],
quote90 0 129241794260 0 250671290 990891 0 0 [rt2,rt4,rt2,rt2,rt0,rt0,rt4,rt1,rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt0,(141811151,1875235),(77733042,3532049),(129897211,2054645),(198667252,1295780),(132000893,2022966),(135227160,1974382)] [rt645,rt645,rt645,rt645,rt645,rt645,rt4,rt4,(322684080,737858),rt5,rt5,rt547,rt547,rt547,rt5,rt547,rt547,rt547,rt5,rt547,(162020395,1625769),(139779387,1905831),(139779387,1905831),(132000893,2022966),(135227160,1974382)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt0,rt43,rt2,rt16,rt0,rt1,rt165,rt2,rt2,rt0,rt2,rt2,rt0,rt1,rt1,rt42,rt455,rt456,rt162,rt639,rt460] [rt3,rt3,rt3,rt3,rt3,rt3,rt128,rt128,rt0,rt0,rt316,rt18,rt18,rt18,rt4,rt18,rt18,rt18,rt0,rt18,rt457,rt28,rt28,rt639,rt460],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt2,rt0,rt4,rt2,rt43,rt1,rt16,rt2,rt0,rt0,rt4,rt2,rt0,rt1,rt0,rt2,rt0,rt1,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt1,rt95,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt4,rt4,rt25,rt2,rt12,rt2,rt16,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt4,rt2,rt1,rt0,rt42,rt60,rt61,rt162,rt28,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt13,rt13,rt2,rt2,rt26,rt8,rt8,rt8,rt0,rt8,rt8,rt8,rt26,rt8,rt62,rt28,rt28,rt28,rt63]]
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg mn ≤ 98537615563835230 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 vx1 98537615563835230 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_1_0_0 98537615563835230 ≤ 101367761937814646 := by decide +kernel
end p_19_1_1_0_0_v

namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx8,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![2035719094138,26405671644,21269635459,0],
![0,123619527141,0,0],
vx46,
vx60,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,662028327810,23174865999,0],
![24674403423001,0,120063320745,960482964],
vx0,
![19008926484960,316611691535,4468047359,0],
![25364812578041,283749954904,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![635935335964,51513396308,12004901462,249721214]
    | 3 => vx47
    | 4 => vx47
    | 5 => ![2105468497213,105928359451,18080706583,417307194]
    | 7 => vx5
    | 9 => ![1807852646605,105928359451,18319254947,417307194]
    | 10 => vx5
    | 12 => ![1828509507605,106169460352,20027840374,415036899]
    | 13 => vx5
    | 15 => ![2462647867607,105928359451,18080706583,417307194]
    | 16 => ![3612348971606,146575867664,35627532175,296887434]
    | 17 => ![1866603067606,105928359451,18080706583,417307194]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt473,rt0,rt1,rt0,rt2,rt0,rt5,rt2,rt5,rt2,rt0,rt1,rt266,rt213,rt214,rt1,rt707,rt708] [rt22,rt22,rt22,rt22,rt22,rt22,rt275,rt275,rt1,rt474,rt78,rt27,rt27,rt27,rt78,rt27,rt27,rt27,rt78,rt27,rt215,rt709,rt709,rt707,rt708],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt5,rt5,rt1,rt652,rt276,rt2,rt277,rt0,rt2,rt0,rt0,rt0,rt2,rt2,rt0,rt0,rt2,rt2,rt133,rt96,rt97,rt710,rt413,rt414] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt203,rt36,rt14,rt14,rt14,rt0,rt14,rt14,rt14,rt36,rt14,rt98,rt415,rt415,rt413,rt414],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt0,rt4,rt2,rt276,rt2,rt277,rt0,rt1,rt0,rt4,rt0,rt2,rt1,rt0,rt0,rt1,rt1,rt133,rt96,rt97,rt710,rt413,rt414] [rt22,rt22,rt22,rt22,rt22,rt22,rt141,rt141,rt203,rt203,rt36,rt14,rt14,rt14,rt36,rt14,rt14,rt14,rt36,rt14,rt98,rt415,rt415,rt413,rt414],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt2,rt1,rt1,rt0,rt1,rt1,rt55,rt0,rt1,rt318,rt0,rt2,rt1,rt1,rt1,rt5,rt2,rt5,rt56,rt475,rt476,rt353,rt711,rt712] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt0,rt2,rt1,rt19,rt19,rt19,rt4,rt19,rt19,rt19,rt1,rt19,rt477,rt99,rt99,rt711,rt712],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt1,rt2,rt2,rt0,rt0,rt0,rt1,rt55,rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt5,rt1,rt0,rt56,rt81,rt82,rt353,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt1,rt1,rt0,rt11,rt11,rt11,rt0,rt11,rt11,rt11,rt32,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt2,rt4,rt1,rt2,rt2,rt2,rt4,rt478,rt1,rt1,rt0,rt0,rt2,rt1,rt1,rt2,rt0,rt0,rt2,rt479,rt81,rt82,rt1,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt416,rt416,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt0,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt2,rt1,rt5,rt55,rt5,rt0,rt318,rt2,rt0,rt0,rt41,rt1,rt1,rt2,rt4,rt56,rt81,rt82,rt0,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt2,rt12,rt12,rt2,rt2,rt0,rt1,rt480,rt0,rt4,rt4,rt4,rt2,rt0,rt48,rt0,rt4,rt12,rt2,rt481,rt482,rt483,(208987088,1226285),rt713,rt714] [rt84,rt84,rt84,rt84,rt84,rt84,rt278,rt278,(237542509,1065030),rt1,rt2,rt69,rt69,rt69,rt0,rt69,rt69,rt69,rt484,rt69,rt485,rt715,rt715,rt713,rt714],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt0,rt2,rt4,rt2,rt0,rt0,rt55,rt2,rt2,rt318,rt1,rt2,rt0,rt0,rt2,rt1,rt2,rt1,rt56,rt81,rt82,rt353,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt100,rt100,rt0,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt55,rt0,rt41,rt318,rt5,rt1,rt0,rt5,rt0,rt2,rt2,rt0,rt56,rt486,rt487,rt1,rt716,rt717] [rt9,rt9,rt9,rt9,rt9,rt9,rt142,rt142,rt1,rt0,rt2,rt19,rt19,rt19,rt4,rt19,rt19,rt19,(207106943,1236902),rt19,rt488,rt99,rt99,rt716,rt717],
quote90 0 146575084661 0 326858024 723192 0 0 [rt2,rt0,rt2,rt1,rt1,rt2,rt1,(244024141,1028428),rt1,rt0,rt0,rt1,rt4,rt0,rt0,rt0,rt2,rt0,rt0,(149729342,1766128),(80972164,3382179),(131164126,2035567),rt1,rt718,rt719] [rt319,rt319,rt319,rt319,rt319,rt319,rt720,rt720,rt5,rt5,rt1,rt4,rt4,rt4,rt5,rt4,rt4,rt4,rt1,rt4,(168771756,1548671),rt721,rt721,rt718,rt719],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt5,rt0,rt0,rt1,rt1,rt1,rt55,rt1,rt0,rt2,rt1,rt4,rt5,rt2,rt4,rt1,rt1,rt2,rt56,rt489,rt490,rt1,rt722,rt723] [rt9,rt9,rt9,rt9,rt9,rt9,rt279,rt279,rt2,rt0,rt4,rt19,rt19,rt19,rt216,rt19,rt19,rt19,rt2,rt19,rt491,rt99,rt99,rt722,rt723],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt55,rt0,rt1,rt2,rt0,rt0,rt2,rt2,rt4,rt0,rt5,rt0,rt56,rt81,rt82,rt353,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt1,rt1,rt32,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt32,rt11,rt83,rt99,rt99,rt166,rt167],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt4,rt12,rt158,rt48,rt48,rt2,rt1,rt55,rt0,rt1,rt2,rt0,rt12,rt0,rt0,rt0,rt4,rt1,rt1,rt56,rt81,rt82,rt353,rt166,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt37,rt37,rt0,rt2,rt0,rt11,rt11,rt11,rt32,rt11,rt11,rt11,rt4,rt11,rt83,rt99,rt99,rt166,rt167]]
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg mn ≤ 118368927907403906 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 vx1 118368927907403906 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_0_0_0_0 118368927907403906 ≤ 121360297003681106 := by decide +kernel
end p_1_0_0_0_0_v

namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![1343380179938,204496016339,17271304687,0],
![0,0,6975136454,0],
vx0,
vx75,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,108206907761,0],
![3287079956022,184193828750,0,680636427],
![24504346821001,251909195716,0,0],
vx0,
![9426382785161,773920092739,0,4634],
![23128840321840,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901888,249721230]
    | 3 => ![585363826943,51513375787,11046669506,249721434]
    | 4 => ![585363826943,51513375787,11046669506,249721434]
    | 5 => ![1582229779038,95737736321,16617081768,456014051]
    | 7 => vx29
    | 9 => vx29
    | 10 => vx29
    | 12 => ![1338519965038,95737736321,17742282086,456014051]
    | 13 => vx29
    | 15 => ![1963380459039,95737736321,16617081768,456014051]
    | 16 => ![3012575753816,121654617834,28466247380,335928121]
    | 17 => ![1472091219039,95737736321,16617081768,456014051]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt2,rt2,rt0,rt2,rt183,rt1,rt0,rt1,rt5,rt0,rt5,rt1,rt1,rt2,rt0,rt0,rt819,rt820,rt821,(167587803,1562191),rt822,rt259] [rt7,rt7,rt7,rt7,rt7,rt7,rt330,rt330,rt646,rt646,rt345,rt157,rt157,rt157,rt345,rt157,rt157,rt157,rt345,rt157,rt823,rt824,rt824,rt822,rt259],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,rt5,rt1,rt2,rt280,rt12,rt2,rt77,rt41,rt1,rt4,rt5,rt0,rt1,rt1,rt4,rt2,rt2,rt1,rt465,rt466,rt467,rt825,rt468,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt352,rt352,rt181,rt65,rt65,rt65,rt181,rt65,rt65,rt65,rt181,rt65,rt469,rt470,rt470,rt468,rt130],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt1,rt0,rt0,rt112,rt1,rt77,rt1,rt2,rt0,rt5,rt0,rt41,rt5,rt0,rt0,rt0,rt0,rt465,rt466,rt467,rt825,rt468,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt352,rt352,rt181,rt65,rt65,rt65,rt181,rt65,rt65,rt65,rt181,rt65,rt469,rt470,rt470,rt468,rt130],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt2,rt0,rt4,rt43,rt2,rt16,rt0,rt2,rt0,rt4,rt1,rt0,rt0,rt2,rt1,rt4,rt5,(170192546,1532446),(64048348,4314632),(123859018,2167417),rt246,rt92,rt461] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt1,rt1,rt647,rt197,rt197,rt197,rt647,rt197,rt197,rt197,rt647,rt197,(133497138,2000434),rt111,rt111,rt92,rt461],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt1,rt0,rt0,rt43,rt2,rt16,rt2,rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt5,rt1,rt2,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt2,rt20,rt20,rt20,rt76,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt2,rt1,rt1,rt0,rt2,rt4,rt16,rt5,rt5,rt2,rt5,rt2,rt5,rt0,rt0,rt5,rt2,rt1,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt2,rt2,rt0,rt0,rt623,rt16,rt1,rt1,rt2,rt5,rt1,rt5,rt5,rt0,rt1,rt0,rt1,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt1,rt0,rt0,rt1,rt4,rt1,rt184,rt5,rt1,rt1,rt1,rt0,rt1,rt2,rt1,rt2,rt2,rt0,rt212,rt198,rt199,(170096905,1533538),rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt826,rt826,rt92,rt64],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt4,rt0,rt1,rt1,rt2,rt12,rt16,rt0,rt12,rt1,rt2,rt4,rt25,rt4,rt4,rt2,rt0,rt0,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt12,rt2,rt12,rt20,rt20,rt20,rt12,rt20,rt20,rt20,rt4,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt4,rt0,rt2,rt0,rt0,rt0,rt16,rt0,rt0,rt0,rt41,rt0,rt1,rt1,rt2,rt2,rt1,rt1,rt0,(67977736,4057723),(125395916,2137908),rt246,rt92,rt462] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt0,rt0,rt410,rt201,rt201,rt201,rt410,rt201,rt201,rt201,rt410,rt201,(141687233,1877101),rt111,rt111,rt92,rt462],
quote90 1452 121653830302 5234166 250671290 990891 0 0 [rt0,rt0,rt2,rt1,rt1,rt4,rt1,(194974245,1326367),rt0,rt0,rt12,rt0,rt2,rt1,rt0,rt4,rt2,rt2,rt2,rt2,(78794183,3481713),(129626542,2058721),(182241826,1431822),(123764595,2169230),(131777200,2026335)] [rt0,rt0,rt0,rt0,rt0,rt0,(149822261,1765067),(149822261,1765067),rt0,rt1,rt0,rt548,rt548,rt548,rt0,rt548,rt548,rt548,rt2,rt548,(164232151,1600512),(128222709,2083634),(128222709,2083634),(123764595,2169230),(131777200,2026335)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt1,rt2,rt1,rt0,rt1,rt16,rt5,rt1,rt0,rt5,rt1,rt0,rt1,rt1,rt4,rt1,rt0,(163785419,1605613),(62912899,4394568),(123414911,2175944),rt246,rt92,rt463] [rt3,rt3,rt3,rt3,rt3,rt3,rt332,rt332,rt1,rt701,rt411,rt202,rt202,rt202,rt411,rt202,rt202,rt202,rt411,rt202,(131130501,2036073),rt111,rt111,rt92,rt463],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt0,rt2,rt2,rt2,rt0,rt16,rt5,rt1,rt2,rt5,rt2,rt5,rt0,rt0,rt0,rt1,rt2,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt25,rt4,rt1,rt12,rt25,rt0,rt16,rt1,rt2,rt2,rt2,rt4,rt1,rt0,rt1,rt2,rt0,rt2,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt0,rt137,rt12,rt20,rt20,rt20,rt12,rt20,rt20,rt20,rt4,rt20,rt200,rt111,rt111,rt92,rt64]]
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg mn ≤ 100948541388242535 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 vx1 100948541388242535 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_22_16_0_0_0 100948541388242535 ≤ 104091286177693279 := by decide +kernel
end p_22_16_0_0_0_v

namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨vx1,vx63,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![1343380179938,20880516835,18335631833,0],
![0,183615499504,0,0],
![0,0,745287555,0],
vx75,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,37400853432,0],
![0,0,0,680636427],
![3287079956023,184193828750,0,0],
![24504346821001,251909195716,75971576083,0],
![9426382785161,0,0,0],
![0,534852056486,0,4634],
![23128840321840,239068036253,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901887,249721230]
    | 3 => ![585363826943,51513375787,11046669505,249721434]
    | 4 => ![585363826943,51513375787,11046669505,249721434]
    | 5 => ![1582229779037,95737736321,16617081767,456014051]
    | 7 => vx30
    | 9 => vx30
    | 10 => vx30
    | 12 => ![1338519965037,95737736321,17742282085,456014051]
    | 13 => vx30
    | 15 => ![1963380459038,95737736321,16617081767,456014051]
    | 16 => ![2869635251039,128900853687,30979034325,346181471]
    | 17 => ![1472091219038,95737736321,16617081767,456014051]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt2,rt0,rt2,rt1,rt183,rt1,rt2,rt0,rt5,rt0,rt41,rt0,rt0,rt1,rt1,rt2,rt819,rt820,rt821,(167587803,1562191),rt822,rt259] [rt7,rt7,rt7,rt7,rt7,rt7,rt330,rt330,rt646,rt646,rt345,rt157,rt157,rt157,rt345,rt157,rt157,rt157,rt345,rt157,rt823,rt824,rt824,rt822,rt259],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt1,(264881988,940959),rt5,rt0,rt1,rt112,rt1,rt77,rt1,rt0,rt0,rt5,rt1,rt1,rt4,rt0,rt0,rt0,rt0,rt465,rt466,rt467,rt825,rt468,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt352,rt352,rt181,rt65,rt65,rt65,rt181,rt65,rt65,rt65,rt181,rt65,rt469,rt470,rt470,rt468,rt130],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt5,rt0,rt2,rt112,rt0,rt77,rt5,rt0,rt0,rt5,rt1,rt1,rt0,rt2,rt1,rt2,rt4,rt465,rt466,rt467,rt825,rt468,rt130] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt352,rt352,rt181,rt65,rt65,rt65,rt181,rt65,rt65,rt65,rt181,rt65,rt469,rt470,rt470,rt468,rt130],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt4,rt0,rt1,rt2,rt43,rt2,rt16,rt1,rt1,(182132626,1432726),rt1,rt2,rt0,rt0,rt1,rt1,rt1,rt1,(170192546,1532446),(64048348,4314632),(123859018,2167417),rt246,rt92,rt461] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt0,rt4,rt647,rt197,rt197,rt197,rt2,rt197,rt197,rt197,rt2,rt197,(133497138,2000434),rt111,rt111,rt92,rt461],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt1,rt0,rt0,rt1,rt43,rt1,rt16,rt1,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt5,rt1,rt2,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt2,rt1,rt4,rt0,rt0,rt1,rt16,rt1,rt4,rt0,rt41,rt0,rt5,rt1,rt1,rt2,rt0,rt2,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt16,rt41,rt5,rt2,rt5,rt1,rt5,rt5,rt0,rt0,rt2,rt0,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt0,rt0,rt2,rt1,rt0,rt2,rt184,rt41,rt1,rt0,rt41,rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt212,rt198,rt199,(170096905,1533538),rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt826,rt826,rt92,rt64],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt0,rt0,rt2,rt25,rt2,rt16,rt2,rt12,rt0,rt4,rt2,rt12,rt12,rt1,rt25,rt0,rt2,rt2,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt4,rt2,rt48,rt20,rt20,rt20,rt2,rt20,rt20,rt20,rt12,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt2,rt4,rt1,rt1,rt2,rt623,rt16,rt0,rt1,rt0,rt1,rt0,rt1,rt5,rt0,rt4,rt0,rt1,(192365360,1347975),(67977736,4057723),(125395916,2137908),rt246,rt92,rt462] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt0,rt1,rt410,rt201,rt201,rt201,rt410,rt201,rt201,rt201,rt410,rt201,(141687233,1877101),rt111,rt111,rt92,rt462],
quote90 0 128900070859 0 250671290 990891 0 0 [rt0,rt0,rt2,rt4,rt0,rt5,rt0,(212185115,1208225),rt1,rt0,rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt2,rt1,rt4,(77320570,3551615),(129050169,2067747),(185087564,1408252),(123339063,2177400),(131486079,2030719)] [rt648,rt648,rt648,rt648,rt648,rt648,(163047455,1614040),(163047455,1614040),rt12,rt0,rt2,rt549,rt549,rt549,rt2,rt549,rt549,rt549,rt0,rt549,(161160671,1635587),(130224930,2049710),(130224930,2049710),(123339063,2177400),(131486079,2030719)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt4,rt0,rt2,rt4,rt2,rt16,rt41,rt0,rt0,rt5,rt4,rt5,rt0,rt1,rt0,rt1,rt0,(163785419,1605613),(62912899,4394568),(123414911,2175944),rt246,rt92,rt463] [rt3,rt3,rt3,rt3,rt3,rt3,rt332,rt332,rt701,rt701,rt411,rt202,rt202,rt202,rt411,rt202,rt202,rt202,rt411,rt202,(131130501,2036073),rt111,rt111,rt92,rt463],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt4,rt2,rt0,rt1,rt0,rt0,rt16,rt41,rt0,rt2,rt5,rt2,rt1,rt5,rt1,rt2,rt2,rt2,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt111,rt111,rt92,rt64],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt4,rt25,rt12,rt12,rt12,rt0,rt16,rt1,rt0,rt4,rt2,rt12,rt0,rt2,rt0,rt1,rt0,rt1,rt212,rt198,rt199,rt246,rt92,rt64] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt2,rt76,rt20,rt20,rt20,rt2,rt20,rt20,rt20,rt76,rt20,rt200,rt111,rt111,rt92,rt64]]
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg mn ≤ 94228375098667134 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 vx1 94228375098667134 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_17_1_0_0 94228375098667134 ≤ 97058521472646550 := by decide +kernel
end p_23_17_1_0_0_v

namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx14,
vx0,
![1343380179938,20880516835,23156104302,0],
vx0,
![0,183615499504,0,0],
vx75,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,118399139639,0],
vx0,
![3287079956022,184193828750,0,524634890],
![24504346821001,295127750318,0,0],
![11601182567369,0,0,0],
![0,477168530879,0,0],
![22797652249632,253533007258,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1338519965038,95737771835,16617081454,456013682]
  | some i => match i.val with
    | 1 => ![635935335965,51513320851,12004901450,249721230]
    | 3 => ![585363826943,51513345712,11046669497,249721434]
    | 4 => ![585363826943,51513345712,11046669497,249721434]
    | 5 => ![1582229779038,95737771835,16617081490,456013682]
    | 7 => vx44
    | 9 => vx44
    | 10 => vx44
    | 12 => ![1338519965038,95737771835,17742282173,456013682]
    | 13 => vx44
    | 15 => ![1963380459039,95737771835,16617081759,456013682]
    | 16 => ![2946548021020,125001840841,29626967923,345386687]
    | 17 => ![1472091230620,95737771835,16617081460,456013682]
    | 18 => vx44
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt1,rt1,rt0,rt0,rt183,rt1,rt0,rt0,rt1,rt4,rt5,rt4,rt0,rt1,rt1,rt1,rt819,rt820,rt821,rt0,(124914609,2147149),rt302] [rt7,rt7,rt7,rt7,rt7,rt7,rt330,rt330,rt646,rt646,rt345,rt157,rt157,rt157,rt345,rt157,rt157,rt157,rt345,rt157,rt823,rt346,rt346,(124914609,2147149),rt302],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt1,rt1,rt112,rt0,rt77,rt1,rt2,rt0,rt1,rt2,rt1,rt0,rt1,rt0,rt0,rt1,rt465,rt466,rt467,rt827,rt471,rt153] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt352,rt352,rt181,rt65,rt65,rt65,rt181,rt65,rt65,rt65,rt181,rt65,rt469,rt346,rt346,rt471,rt153],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt0,rt2,rt112,rt2,rt77,rt5,rt0,rt0,rt5,rt1,rt1,rt4,rt0,rt0,rt0,rt1,rt465,rt466,rt467,rt827,rt471,rt153] [rt7,rt7,rt7,rt7,rt7,rt7,rt171,rt171,rt352,rt0,rt181,rt65,rt65,rt65,rt181,rt65,rt65,rt65,rt181,rt65,rt469,rt346,rt346,rt471,rt153],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt2,rt43,rt2,rt16,rt0,rt0,rt1,rt1,rt1,rt2,rt2,rt0,rt5,rt0,rt41,(170192546,1532446),(64048348,4314632),(123859018,2167417),rt472,(125980825,2126678),rt458] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt0,rt0,rt2,rt197,rt197,rt197,rt647,rt197,rt197,rt197,rt647,rt197,(133497138,2000434),rt124,rt124,(125980825,2126678),rt458],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt2,rt0,rt2,rt1,rt43,rt0,rt16,rt0,rt4,rt4,rt2,rt0,rt0,rt2,rt0,rt1,rt1,rt0,rt212,rt198,rt199,rt0,rt124,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt0,rt137,rt2,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt2,rt20,rt200,rt124,rt124,rt124,rt63],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt1,rt0,rt0,rt2,rt2,rt0,rt16,rt1,rt5,rt0,rt41,rt2,rt41,rt1,rt1,rt0,rt2,rt0,rt212,rt198,rt199,rt472,rt124,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt124,rt124,rt124,rt63],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt0,rt1,rt0,rt2,rt0,rt2,rt16,rt5,rt0,rt2,rt0,rt0,rt5,rt5,rt2,rt1,rt2,rt0,rt212,rt198,rt199,rt472,rt124,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt0,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt124,rt124,rt124,rt63],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt25,rt4,rt4,rt2,rt2,rt0,rt184,rt2,rt12,rt4,rt0,rt48,rt2,rt48,rt2,rt4,rt2,rt2,rt212,rt198,rt199,(180404827,1447036),rt124,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt2,rt0,rt2,rt20,rt20,rt20,rt2,rt20,rt20,rt20,rt2,rt20,rt200,rt124,rt124,rt124,rt63],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt16,rt41,rt2,rt1,rt1,rt4,rt1,rt0,rt2,rt2,rt1,rt2,rt212,rt198,rt199,rt472,rt124,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt124,rt124,rt124,rt63],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt1,rt2,rt4,rt16,rt1,rt5,rt1,rt5,rt0,rt5,rt5,rt1,rt1,rt4,rt2,(192365360,1347975),(67977736,4057723),(125395916,2137908),rt472,(126033457,2125667),rt459] [rt3,rt3,rt3,rt3,rt3,rt3,rt173,rt173,rt0,rt0,rt410,rt201,rt201,rt201,rt410,rt201,rt201,rt201,rt410,rt201,(141687233,1877101),rt124,rt124,(126033457,2125667),rt459],
quote90 0 125001054097 0 250671290 990891 0 0 [rt1,rt2,rt4,rt1,rt1,rt1,rt0,rt1,rt1,rt2,rt0,rt4,rt2,rt2,rt1,rt0,rt0,rt1,rt2,rt0,(78113484,3514003),(129360301,2062730),(193864267,1335560),(130042384,2052459),(135397534,1971817)] [rt702,rt702,rt702,rt702,rt702,rt0,(155931316,1695304),(155931316,1695304),rt1,rt0,rt2,rt550,rt550,rt550,rt0,rt550,rt550,rt550,rt0,rt550,(162813356,1616714),(136400076,1956720),(136400076,1956720),(130042384,2052459),(135397534,1971817)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt0,rt5,rt2,rt0,rt2,rt16,rt5,rt1,rt4,rt5,rt5,rt5,rt0,rt1,rt0,rt1,rt0,(163785419,1605613),(62912899,4394568),(123414911,2175944),rt472,(125652944,2132973),rt460] [rt3,rt3,rt3,rt3,rt3,rt3,rt332,rt332,rt701,rt701,rt411,rt202,rt202,rt202,rt411,rt202,rt202,rt202,rt411,rt202,(131130501,2036073),rt124,rt124,(125652944,2132973),rt460],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt0,rt1,rt2,rt0,rt1,rt16,rt5,rt0,rt1,rt1,rt0,rt5,rt0,rt4,rt1,rt1,rt0,rt212,rt198,rt199,rt472,rt124,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt137,rt137,rt76,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt124,rt124,rt124,rt63],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt12,rt2,rt25,rt2,rt12,rt25,rt0,rt25,rt4,rt2,rt4,rt1,rt4,rt0,rt2,rt1,rt0,rt2,rt0,rt2,rt198,rt199,rt472,rt124,rt63] [rt3,rt3,rt3,rt3,rt3,rt3,rt39,rt39,rt2,rt2,rt2,rt20,rt20,rt20,rt76,rt20,rt20,rt20,rt76,rt20,rt200,rt124,rt124,rt124,rt63]]
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg mn ≤ 95475950846522103 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 vx1 95475950846522103 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_1_1_0_0 95475950846522103 ≤ 98306097220501519 := by decide +kernel
end p_23_1_1_0_0_v

namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx65,
vx0,
![980670848017,261302143613,19561876687,0],
vx0,
![556686572582,0,8023299983,0],
![0,0,0,1692790837],
![0,0,0,939282600],
vx0,
vx0,
vx0,
vx0,
![0,0,81772771597,0],
vx0,
vx0,
![3227673857523,431571233835,0,0],
![22948664819000,0,0,0],
![9806490071360,0,0,0],
![0,519431311559,20917079074,0],
![24732343923641,210266556374,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902488,77543387789,14326504396,532028600]
  | some i => match i.val with
    | 1 => vx64
    | 3 => ![585363811047,51513481147,11046669174,249721381]
    | 4 => ![585363811047,51513481147,11046669174,249721381]
    | 5 => ![888100506877,77543387789,14326504396,532028600]
    | 7 => vx45
    | 9 => vx45
    | 10 => vx45
    | 12 => vx45
    | 13 => ![760936716008,77543387789,14326504396,532028600]
    | 15 => ![1268451201877,78540109227,14909277266,515135045]
    | 16 => ![2005585082877,94762045069,21882939821,340263928]
    | 17 => ![940742580877,77543387789,14326504396,532028600]
    | 18 => vx45
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt681,rt492,rt493,rt682,(89839345,3038195),rt1,rt2,rt0,rt1,rt1,rt0,rt1,rt0,rt1,rt0,rt0,(127919392,2089458),(55944414,4957773),(114416423,2352229),(138736269,1921539),(113666645,2370106),rt259] [rt23,rt23,rt23,rt23,rt23,rt23,rt608,rt608,rt4,rt0,rt0,rt551,rt551,rt551,rt1,rt551,rt551,rt551,rt0,rt551,(116605960,2306676),(97612824,2785418),(97612824,2785418),(113666645,2370106),rt259],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt322,rt282,rt323,rt283,rt369,rt609,rt1,rt2,rt1,rt0,rt1,rt0,rt2,rt0,rt4,rt0,rt1,(124977489,2145942),(55423060,5003767),(114212506,2357091),(137651068,1937881),rt828,rt130] [rt23,rt23,rt23,rt23,rt23,rt23,rt334,rt334,rt2,rt0,(199847725,1286003),rt312,rt312,rt312,(199847725,1286003),rt312,rt312,rt312,rt0,rt312,(115519293,2327540),rt829,rt829,rt828,rt130],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt322,rt282,rt323,rt283,rt369,rt609,rt2,rt0,rt2,rt2,rt0,rt0,rt1,rt2,rt2,rt0,rt2,(124977489,2145942),(55423060,5003767),(114212506,2357091),(137651068,1937881),rt828,rt130] [rt23,rt23,rt23,rt23,rt23,rt23,rt334,rt334,(190119025,1366580),rt0,rt2,rt312,rt312,rt312,rt2,rt312,rt312,rt312,(199847725,1286003),rt312,(115519293,2327540),rt829,rt829,rt828,rt130],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt1,rt0,rt0,rt0,rt495,rt175,rt139,rt1,rt0,rt1,rt2,rt5,rt1,rt1,rt1,rt1,rt1,rt2,(141097014,1885989),(58279706,4751755),(115329823,2331177),rt412,(114341002,2354027),(128595988,2076467)] [rt10,rt10,rt10,rt10,rt10,rt10,rt295,rt295,rt1,rt2,rt0,rt552,rt552,rt552,rt1,rt552,rt552,rt552,rt2,rt552,(121473452,2213220),rt247,rt247,(114341002,2354027),(128595988,2076467)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt0,rt2,rt364,rt4,rt129,rt0,rt273,rt0,rt1,rt1,rt2,rt1,rt0,rt0,rt0,rt5,rt4,rt0,rt830,rt703,rt704,rt412,rt381,rt382] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt1,rt0,rt4,rt123,rt123,rt123,rt0,rt123,rt123,rt123,rt0,rt123,rt705,rt247,rt247,rt381,rt382],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt1,rt364,rt1,rt129,rt175,rt273,rt2,rt2,rt4,rt2,rt2,rt0,rt2,rt1,rt0,rt4,rt2,rt830,rt703,rt704,rt412,rt381,rt382] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt2,rt2,rt4,rt123,rt123,rt123,rt1,rt123,rt123,rt123,rt0,rt123,rt705,rt247,rt247,rt381,rt382],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,(247659351,1007900),rt1,rt2,rt4,rt129,rt175,rt273,rt1,rt1,rt2,rt4,rt2,rt2,rt1,rt0,rt2,rt2,rt4,rt830,rt703,rt704,rt412,rt381,rt382] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt0,rt4,rt2,rt123,rt123,rt123,rt0,rt123,rt123,rt123,rt1,rt123,rt705,rt247,rt247,rt381,rt382],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt12,rt0,rt12,rt1,rt0,rt129,rt175,rt273,rt2,rt2,rt25,rt2,rt2,rt0,rt25,rt0,rt12,rt4,rt12,rt25,rt703,rt704,rt412,rt381,rt382] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt0,rt0,rt0,rt123,rt123,rt123,rt2,rt123,rt123,rt123,rt4,rt123,rt705,rt247,rt247,rt381,rt382],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt0,rt1,rt1,rt270,rt601,rt175,rt139,rt2,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt4,rt2,rt0,(133699474,1997387),(56968739,4867408),(114817066,2342677),rt412,(113962438,2363054),(128336998,2081439)] [rt10,rt10,rt10,rt10,rt10,rt10,rt613,rt613,rt2,rt1,rt0,rt553,rt553,rt553,rt2,rt553,rt553,rt553,rt2,rt553,(118740981,2265683),rt247,rt247,(113962438,2363054),(128336998,2081439)],
quote90 12055 78539325477 5412007957 136782290 1950964 0 0 [rt2,rt0,rt0,rt1,rt0,rt0,rt2,(102118286,2654813),rt0,rt0,rt1,rt4,rt0,rt4,rt1,rt0,rt0,rt0,rt0,(163223293,1612032),(62200847,4444697),(116863495,2301731),(140732912,1891472),(115473302,2328423),(129370633,2062575)] [rt649,rt649,rt649,rt649,rt649,rt649,(78469822,3497100),(78469822,3497100),rt4,rt2,rt1,rt554,rt554,rt554,rt4,rt554,rt554,rt554,rt0,rt554,(129646358,2058423),(99017633,2744695),(99017633,2744695),(115473302,2328423),(129370633,2062575)],
quote90 12055 94761256487 1787655207 200760845 1278440 0 0 [rt1,rt1,rt1,rt5,rt5,rt2,rt5,rt4,rt0,rt4,rt1,rt2,rt0,rt0,rt2,rt5,rt1,rt2,rt0,(206104853,1242561),(69800167,3944289),(119835810,2244662),(148630605,1778675),(117667741,2286289),(130871924,2039967)] [rt650,rt650,rt650,rt650,rt650,rt650,rt12,rt12,rt4,rt2,rt0,rt555,rt555,rt555,rt1,rt555,rt555,rt555,rt2,rt555,(145485759,1819900),(104574336,2586896),(104574336,2586896),(117667741,2286289),(130871924,2039967)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt1,rt1,rt2,rt2,rt1,rt499,rt0,rt139,rt2,rt0,rt0,rt1,rt4,rt0,rt0,rt0,rt4,rt2,rt4,(144159383,1839873),(58822408,4707972),(115542090,2327102),rt412,(114497717,2350291),(128703202,2074408)] [rt10,rt10,rt10,rt10,rt10,rt10,rt295,rt295,rt4,rt0,rt1,rt556,rt556,rt556,rt2,rt556,rt556,rt556,rt1,rt556,(122604616,2191501),rt247,rt247,(114497717,2350291),(128703202,2074408)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt1,(287055203,863048),rt364,rt270,rt129,rt175,rt273,rt0,rt0,rt1,rt1,rt1,rt0,rt0,rt0,rt2,rt1,rt1,rt830,rt703,rt704,rt412,rt381,rt382] [rt10,rt10,rt10,rt10,rt10,rt10,rt135,rt135,rt0,rt2,rt0,rt123,rt123,rt123,rt1,rt123,rt123,rt123,rt1,rt123,rt705,rt247,rt247,rt381,rt382],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt48,rt12,rt2,rt2,rt12,rt4,rt4,rt139,rt2,rt0,rt12,rt0,rt2,rt0,rt0,rt1,rt4,rt1,rt1,(133877846,1994701),(57000350,4864619),(114829430,2342382),rt412,(113971566,2362836),(128343243,2081320)] [rt10,rt10,rt10,rt10,rt10,rt10,rt765,rt765,rt0,rt0,rt2,rt557,rt557,rt557,rt1,rt557,rt557,rt557,rt0,rt557,(118806867,2264418),rt247,rt247,(113971566,2362836),(128343243,2081320)]]
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg mn ≤ 80012611145727301 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 vx1 80012611145727301 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_23_7_0_0 80012611145727301 ≤ 82842757519706717 := by decide +kernel
end p_23_23_7_0_0_v

namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx37,
vx0,
![1489476752196,28705960381,24446918464,0],
![0,170744214080,1864046772,0],
![0,0,1485686,0],
![0,0,0,1327026225],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,116350570512,0],
![0,0,0,534394491],
![3287079956022,184193828750,0,0],
![24504346821001,295127750318,0,0],
vx0,
![11665838555744,477168530879,0,0],
![22732996261257,245185398140,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx31
  | some i => match i.val with
    | 1 => ![635935335964,51513320851,12004901450,249721277]
    | 3 => ![585363826942,51513345712,11046669496,249721434]
    | 4 => ![585363826942,51513345712,11046669496,249721434]
    | 5 => ![1240277826965,87647938858,15551151520,488400594]
    | 7 => vx31
    | 9 => vx31
    | 10 => vx31
    | 12 => ![1032521388792,87647938858,15947328944,488400594]
    | 13 => vx31
    | 15 => ![1625416753965,87930678188,15777131306,485376044]
    | 16 => ![2402174427966,114993583339,27375735548,391779399]
    | 17 => ![1211761285242,87647938858,15551151520,488400594]
    | 18 => vx31
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt5,rt2,rt2,rt421,rt0,rt685,rt5,rt4,rt1,rt5,rt1,rt41,rt1,rt2,rt0,rt2,rt2,rt819,rt820,rt821,(177895724,1467818),(125107089,2143454),rt302] [rt21,rt21,rt21,rt21,rt21,rt21,rt370,rt370,rt1,(231552772,1098855),rt345,rt157,rt157,rt157,rt345,rt157,rt157,rt157,rt345,rt157,rt823,rt346,rt346,(125107089,2143454),rt302],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt579,rt5,rt2,rt422,rt314,rt434,rt371,rt5,rt2,rt1,rt1,rt4,rt1,rt0,rt0,rt0,rt1,rt0,rt465,rt466,rt467,rt827,rt471,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt0,(226991868,1124610),rt181,rt65,rt65,rt65,rt181,rt65,rt65,rt65,rt181,rt65,rt469,rt346,rt346,rt471,rt153],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt1,rt0,rt314,rt434,rt371,rt5,rt4,rt2,rt1,rt1,rt5,rt0,rt1,rt2,rt0,rt0,rt465,rt466,rt467,rt827,rt471,rt153] [rt21,rt21,rt21,rt21,rt21,rt21,rt208,rt208,rt1,(226991868,1124610),rt181,rt65,rt65,rt65,rt181,rt65,rt65,rt65,rt181,rt65,rt469,rt346,rt346,rt471,rt153],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt2,rt0,rt0,rt163,rt1,rt93,rt4,rt1,rt2,rt0,rt0,rt12,rt0,rt2,rt5,rt0,rt0,(166575679,1573749),(63407379,4359757),(123608316,2172230),rt558,(125988214,2126536),(132492255,2015567)] [rt6,rt6,rt6,rt6,rt6,rt6,rt372,rt372,rt0,rt5,(162695223,1618063),rt559,rt559,rt559,(162695223,1618063),rt559,rt559,rt559,(162695223,1618063),rt559,(132161155,2020553),rt132,rt132,(125988214,2126536),(132492255,2015567)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt0,rt4,rt0,rt163,rt4,rt93,rt2,rt4,rt2,rt2,rt5,rt0,rt0,rt1,rt0,rt0,rt0,rt560,rt561,rt562,rt558,rt132,rt313] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt1,rt1,rt250,rt73,rt73,rt73,rt250,rt73,rt73,rt73,rt4,rt73,rt563,rt132,rt132,rt132,rt313],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt4,rt2,rt1,rt4,rt0,rt0,rt0,rt93,rt2,rt5,rt0,rt5,rt2,rt41,rt1,rt0,rt0,rt0,rt2,rt560,rt561,rt562,rt558,rt132,rt313] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt564,rt564,rt250,rt73,rt73,rt73,rt250,rt73,rt73,rt73,rt250,rt73,rt563,rt132,rt132,rt132,rt313],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt2,rt1,rt0,rt2,rt4,rt1,rt93,rt5,rt2,rt2,rt1,rt0,rt5,rt2,rt0,rt0,rt0,rt1,rt560,rt561,rt562,rt558,rt132,rt313] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt564,rt564,rt250,rt73,rt73,rt73,rt250,rt73,rt73,rt73,rt250,rt73,rt563,rt132,rt132,rt132,rt313],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt12,rt1,rt12,rt4,rt0,rt12,rt0,rt686,rt0,rt2,rt25,rt2,rt158,rt1,rt2,rt1,rt12,rt12,rt12,rt560,rt561,rt562,(179626598,1453482),rt132,rt313] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt1,rt2,rt2,rt73,rt73,rt73,rt12,rt73,rt73,rt73,rt12,rt73,rt563,rt132,rt132,rt132,rt313],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt5,rt1,rt1,rt0,rt4,rt93,rt41,rt0,rt0,rt5,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt560,rt561,rt562,rt558,rt132,rt313] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt1,rt564,rt250,rt73,rt73,rt73,rt250,rt73,rt73,rt73,rt250,rt73,rt563,rt132,rt132,rt132,rt313],
quote90 12055 87929879130 4960704619 144744250 1831066 0 0 [rt0,rt0,rt2,rt2,rt0,(181346264,1439239),rt4,(108062488,2503727),rt0,rt1,rt0,rt1,rt1,rt0,rt5,rt1,rt1,rt0,rt0,(188980502,1376009),(67377884,4095059),(125161296,2142413),(179433849,1455078),(126246865,2121570),(133276652,2003755)] [rt651,rt651,rt651,rt651,rt651,rt651,(83037437,3297948),(83037437,3297948),rt2,rt1,(184578116,1412472),rt565,rt565,rt565,(184578116,1412472),rt565,rt565,rt565,(184578116,1412472),rt565,(140436950,1895929),(125495236,2136001),(125495236,2136001),(126246865,2121570),(133276652,2003755)],
quote90 9982 114992798114 247395612 250671290 990891 0 0 [rt0,rt2,rt12,rt0,rt0,rt4,rt1,rt0,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt4,rt1,rt0,rt0,rt1,(75385696,3643396),(128293384,2082277),(192569301,1346286),(129447166,2061422),(134858643,1979932)] [rt706,rt706,rt706,rt706,rt706,rt2,(144082723,1841028),(144082723,1841028),rt1,rt2,rt2,rt566,rt566,rt566,rt0,rt566,rt566,rt566,rt1,rt566,(157127779,1681641),(135488957,1970440),(135488957,1970440),(129447166,2061422),(134858643,1979932)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt1,rt5,rt0,rt4,rt163,rt2,rt93,rt0,rt2,rt0,rt0,rt1,rt5,rt2,rt4,rt0,rt0,rt2,(164916777,1592693),(63113395,4380453),(123493330,2174438),rt0,(125903321,2128166),(132434176,2016441)] [rt6,rt6,rt6,rt6,rt6,rt6,rt373,rt373,rt564,rt5,(161074966,1636565),rt567,rt567,rt567,(161074966,1636565),rt567,rt567,rt567,(161074966,1636565),rt567,(131548398,2029780),rt132,rt132,(125903321,2128166),(132434176,2016441)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt4,rt1,rt1,rt1,rt0,rt0,rt93,rt5,rt4,rt0,rt5,rt1,rt5,rt0,rt1,rt2,rt0,rt0,rt560,rt561,rt562,rt558,rt132,rt313] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt1,rt564,rt250,rt73,rt73,rt73,rt250,rt73,rt73,rt73,rt250,rt73,rt563,rt132,rt132,rt132,rt313],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt12,rt25,rt12,rt0,rt12,rt2,rt1,rt93,rt0,rt1,rt12,rt1,rt12,rt1,rt2,rt2,rt1,rt1,rt4,rt560,rt561,rt562,rt558,rt132,rt313] [rt6,rt6,rt6,rt6,rt6,rt6,rt47,rt47,rt0,rt0,rt250,rt73,rt73,rt73,rt250,rt73,rt73,rt73,rt250,rt73,rt563,rt132,rt132,rt132,rt313]]
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg mn ≤ 90406989755886424 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 vx1 90406989755886424 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_3_1_0_0 90406989755886424 ≤ 93237136129865840 := by decide +kernel
end p_23_3_1_0_0_v
end
end Band78A1.Early80

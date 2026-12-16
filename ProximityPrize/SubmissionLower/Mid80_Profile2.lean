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

section Prof_p_27_25_25_0_0
def p_27_25_25_0_0 : Profile := ⟨HS88, ML170, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_25_25_0_0_seedTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 0) i k = p_27_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_seedLimit_eq : p_27_25_25_0_0.seedLimit = 1355856334 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 0) p_27_25_25_0_0.history p_27_25_25_0_0_seedTab p_27_25_25_0_0_seedRun]; decide +kernel
private def p_27_25_25_0_0_pointTab (i : ℕ) : Mass := ML135.getD i (fun _ => 0)
private theorem p_27_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_25_0_0.cutWeight 2) i k = p_27_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_25_0_0.cutWeight 2) p_27_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_25_0_0_pointLimit_eq : p_27_25_25_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_25_0_0.cutWeight 2) (fun _ => p_27_25_25_0_0.initialMass) p_27_25_25_0_0_pointTab p_27_25_25_0_0_pointRun]; decide +kernel
theorem p_27_25_25_0_0_valid : p_27_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_25_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_25_0_0

section Prof_p_27_25_8_0_0
def p_27_25_8_0_0 : Profile := ⟨HS89, ML171, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_25_8_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 0) i k = p_27_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_seedLimit_eq : p_27_25_8_0_0.seedLimit = 1364225794 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 0) p_27_25_8_0_0.history p_27_25_8_0_0_seedTab p_27_25_8_0_0_seedRun]; decide +kernel
private def p_27_25_8_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_8_0_0.cutWeight 2) i k = p_27_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_8_0_0.cutWeight 2) p_27_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_8_0_0_pointLimit_eq : p_27_25_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_8_0_0.cutWeight 2) (fun _ => p_27_25_8_0_0.initialMass) p_27_25_8_0_0_pointTab p_27_25_8_0_0_pointRun]; decide +kernel
theorem p_27_25_8_0_0_valid : p_27_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_8_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_8_0_0

section Prof_p_27_25_9_0_0
def p_27_25_9_0_0 : Profile := ⟨HS90, ML172, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_25_9_0_0_seedTab (i : ℕ) : Mass := ML161.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 0) i k = p_27_25_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_seedLimit_eq : p_27_25_9_0_0.seedLimit = 1355701244 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 0) p_27_25_9_0_0.history p_27_25_9_0_0_seedTab p_27_25_9_0_0_seedRun]; decide +kernel
private def p_27_25_9_0_0_pointTab (i : ℕ) : Mass := ML162.getD i (fun _ => 0)
private theorem p_27_25_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_25_9_0_0.cutWeight 2) i k = p_27_25_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_25_9_0_0.cutWeight 2) p_27_25_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_25_9_0_0_pointLimit_eq : p_27_25_9_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_25_9_0_0.cutWeight 2) (fun _ => p_27_25_9_0_0.initialMass) p_27_25_9_0_0_pointTab p_27_25_9_0_0_pointRun]; decide +kernel
theorem p_27_25_9_0_0_valid : p_27_25_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_25_9_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_25_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_25_9_0_0

section Prof_p_27_26_24_0_0
def p_27_26_24_0_0 : Profile := ⟨HS91, ML173, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_26_24_0_0_seedTab (i : ℕ) : Mass := ML174.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 0) i k = p_27_26_24_0_0_seedTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_seedLimit_eq : p_27_26_24_0_0.seedLimit = 1279133289 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 0) p_27_26_24_0_0.history p_27_26_24_0_0_seedTab p_27_26_24_0_0_seedRun]; decide +kernel
private def p_27_26_24_0_0_pointTab (i : ℕ) : Mass := ML175.getD i (fun _ => 0)
private theorem p_27_26_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_26_24_0_0.cutWeight 2) i k = p_27_26_24_0_0_pointTab i k := running_eq_table_fast 25 (p_27_26_24_0_0.cutWeight 2) p_27_26_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_26_24_0_0_pointLimit_eq : p_27_26_24_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_26_24_0_0.cutWeight 2) (fun _ => p_27_26_24_0_0.initialMass) p_27_26_24_0_0_pointTab p_27_26_24_0_0_pointRun]; decide +kernel
theorem p_27_26_24_0_0_valid : p_27_26_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_26_24_0_0 W32 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_26_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_26_24_0_0

section Prof_p_27_27_0_0_0
def p_27_27_0_0_0 : Profile := ⟨HS92, ML176, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_27_0_0_0_seedTab (i : ℕ) : Mass := ML177.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 0) i k = p_27_27_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_seedLimit_eq : p_27_27_0_0_0.seedLimit = (80785606927 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 0) p_27_27_0_0_0.history p_27_27_0_0_0_seedTab p_27_27_0_0_0_seedRun]; decide +kernel
private def p_27_27_0_0_0_pointTab (i : ℕ) : Mass := ML178.getD i (fun _ => 0)
private theorem p_27_27_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_0_0_0.cutWeight 2) i k = p_27_27_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_0_0_0.cutWeight 2) p_27_27_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_0_0_0_pointLimit_eq : p_27_27_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_0_0_0.cutWeight 2) (fun _ => p_27_27_0_0_0.initialMass) p_27_27_0_0_0_pointTab p_27_27_0_0_0_pointRun]; decide +kernel
theorem p_27_27_0_0_0_valid : p_27_27_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_0_0_0 W33 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_0_0_0

section Prof_p_27_27_11_0_0
def p_27_27_11_0_0 : Profile := ⟨HS93, ML179, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_27_11_0_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 0) i k = p_27_27_11_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_seedLimit_eq : p_27_27_11_0_0.seedLimit = 1142176651 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 0) p_27_27_11_0_0.history p_27_27_11_0_0_seedTab p_27_27_11_0_0_seedRun]; decide +kernel
private def p_27_27_11_0_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem p_27_27_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_11_0_0.cutWeight 2) i k = p_27_27_11_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_11_0_0.cutWeight 2) p_27_27_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_11_0_0_pointLimit_eq : p_27_27_11_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_11_0_0.cutWeight 2) (fun _ => p_27_27_11_0_0.initialMass) p_27_27_11_0_0_pointTab p_27_27_11_0_0_pointRun]; decide +kernel
theorem p_27_27_11_0_0_valid : p_27_27_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_11_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_11_0_0

section Prof_p_27_27_19_0_0
def p_27_27_19_0_0 : Profile := ⟨HS94, ML182, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_27_27_19_0_0_seedTab (i : ℕ) : Mass := ML183.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 0) i k = p_27_27_19_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_seedLimit_eq : p_27_27_19_0_0.seedLimit = 1156703499 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 0) p_27_27_19_0_0.history p_27_27_19_0_0_seedTab p_27_27_19_0_0_seedRun]; decide +kernel
private def p_27_27_19_0_0_pointTab (i : ℕ) : Mass := ML184.getD i (fun _ => 0)
private theorem p_27_27_19_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_19_0_0.cutWeight 2) i k = p_27_27_19_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_19_0_0.cutWeight 2) p_27_27_19_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_19_0_0_pointLimit_eq : p_27_27_19_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_19_0_0.cutWeight 2) (fun _ => p_27_27_19_0_0.initialMass) p_27_27_19_0_0_pointTab p_27_27_19_0_0_pointRun]; decide +kernel
theorem p_27_27_19_0_0_valid : p_27_27_19_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_19_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_19_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_19_0_0

section Prof_p_27_27_3_0_0
def p_27_27_3_0_0 : Profile := ⟨HS95, ML185, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_27_27_3_0_0_seedTab (i : ℕ) : Mass := ML180.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 0) i k = p_27_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_seedLimit_eq : p_27_27_3_0_0.seedLimit = 1156548409 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 0) p_27_27_3_0_0.history p_27_27_3_0_0_seedTab p_27_27_3_0_0_seedRun]; decide +kernel
private def p_27_27_3_0_0_pointTab (i : ℕ) : Mass := ML181.getD i (fun _ => 0)
private theorem p_27_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_27_3_0_0.cutWeight 2) i k = p_27_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_27_27_3_0_0.cutWeight 2) p_27_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_27_3_0_0_pointLimit_eq : p_27_27_3_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_27_3_0_0.cutWeight 2) (fun _ => p_27_27_3_0_0.initialMass) p_27_27_3_0_0_pointTab p_27_27_3_0_0_pointRun]; decide +kernel
theorem p_27_27_3_0_0_valid : p_27_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_27_3_0_0 W34 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_27_3_0_0

section Prof_p_27_2_0_0_0
def p_27_2_0_0_0 : Profile := ⟨HS96, ML186, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_2_0_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 0) i k = p_27_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_seedLimit_eq : p_27_2_0_0_0.seedLimit = 1312437169 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 0) p_27_2_0_0_0.history p_27_2_0_0_0_seedTab p_27_2_0_0_0_seedRun]; decide +kernel
private def p_27_2_0_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_27_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_2_0_0_0.cutWeight 2) i k = p_27_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_2_0_0_0.cutWeight 2) p_27_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_2_0_0_0_pointLimit_eq : p_27_2_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_2_0_0_0.cutWeight 2) (fun _ => p_27_2_0_0_0.initialMass) p_27_2_0_0_0_pointTab p_27_2_0_0_0_pointRun]; decide +kernel
theorem p_27_2_0_0_0_valid : p_27_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_2_0_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_2_0_0_0

section Prof_p_27_3_0_0_0
def p_27_3_0_0_0 : Profile := ⟨HS97, ML187, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_3_0_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 0) i k = p_27_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_seedLimit_eq : p_27_3_0_0_0.seedLimit = 1299785561 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 0) p_27_3_0_0_0.history p_27_3_0_0_0_seedTab p_27_3_0_0_0_seedRun]; decide +kernel
private def p_27_3_0_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_27_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_0_0_0.cutWeight 2) i k = p_27_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_0_0_0.cutWeight 2) p_27_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_0_0_0_pointLimit_eq : p_27_3_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_0_0_0.cutWeight 2) (fun _ => p_27_3_0_0_0.initialMass) p_27_3_0_0_0_pointTab p_27_3_0_0_0_pointRun]; decide +kernel
theorem p_27_3_0_0_0_valid : p_27_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_0_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_0_0_0

section Prof_p_27_3_1_0_0
def p_27_3_1_0_0 : Profile := ⟨HS98, ML188, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_3_1_0_0_seedTab (i : ℕ) : Mass := ML137.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 0) i k = p_27_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_seedLimit_eq : p_27_3_1_0_0.seedLimit = 1291261011 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 0) p_27_3_1_0_0.history p_27_3_1_0_0_seedTab p_27_3_1_0_0_seedRun]; decide +kernel
private def p_27_3_1_0_0_pointTab (i : ℕ) : Mass := ML138.getD i (fun _ => 0)
private theorem p_27_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_3_1_0_0.cutWeight 2) i k = p_27_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_3_1_0_0.cutWeight 2) p_27_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_3_1_0_0_pointLimit_eq : p_27_3_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_3_1_0_0.cutWeight 2) (fun _ => p_27_3_1_0_0.initialMass) p_27_3_1_0_0_pointTab p_27_3_1_0_0_pointRun]; decide +kernel
theorem p_27_3_1_0_0_valid : p_27_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_3_1_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_3_1_0_0

section Prof_p_27_8_0_0_0
def p_27_8_0_0_0 : Profile := ⟨HS99, ML189, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_8_0_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 0) i k = p_27_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_seedLimit_eq : p_27_8_0_0_0.seedLimit = (87730489606 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 0) p_27_8_0_0_0.history p_27_8_0_0_0_seedTab p_27_8_0_0_0_seedRun]; decide +kernel
private def p_27_8_0_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_0_0_0.cutWeight 2) i k = p_27_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_0_0_0.cutWeight 2) p_27_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_0_0_0_pointLimit_eq : p_27_8_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_0_0_0.cutWeight 2) (fun _ => p_27_8_0_0_0.initialMass) p_27_8_0_0_0_pointTab p_27_8_0_0_0_pointRun]; decide +kernel
theorem p_27_8_0_0_0_valid : p_27_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_0_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_0_0_0

section Prof_p_27_8_8_0_0
def p_27_8_8_0_0 : Profile := ⟨HS100, ML192, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_8_8_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 0) i k = p_27_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_seedLimit_eq : p_27_8_8_0_0.seedLimit = 1376562824 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 0) p_27_8_8_0_0.history p_27_8_8_0_0_seedTab p_27_8_8_0_0_seedRun]; decide +kernel
private def p_27_8_8_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_8_8_0_0.cutWeight 2) i k = p_27_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_8_8_0_0.cutWeight 2) p_27_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_8_8_0_0_pointLimit_eq : p_27_8_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_8_8_0_0.cutWeight 2) (fun _ => p_27_8_8_0_0.initialMass) p_27_8_8_0_0_pointTab p_27_8_8_0_0_pointRun]; decide +kernel
theorem p_27_8_8_0_0_valid : p_27_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_8_8_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_8_8_0_0

section Prof_p_27_9_0_0_0
def p_27_9_0_0_0 : Profile := ⟨HS101, ML193, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_9_0_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 0) i k = p_27_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_seedLimit_eq : p_27_9_0_0_0.seedLimit = (86933438302 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 0) p_27_9_0_0_0.history p_27_9_0_0_0_seedTab p_27_9_0_0_0_seedRun]; decide +kernel
private def p_27_9_0_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_0_0_0.cutWeight 2) i k = p_27_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_0_0_0.cutWeight 2) p_27_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_0_0_0_pointLimit_eq : p_27_9_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_0_0_0.cutWeight 2) (fun _ => p_27_9_0_0_0.initialMass) p_27_9_0_0_0_pointTab p_27_9_0_0_0_pointRun]; decide +kernel
theorem p_27_9_0_0_0_valid : p_27_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_0_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_0_0_0

section Prof_p_27_9_1_0_0
def p_27_9_1_0_0 : Profile := ⟨HS102, ML194, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_9_1_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 0) i k = p_27_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_seedLimit_eq : p_27_9_1_0_0.seedLimit = (86396391652 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 0) p_27_9_1_0_0.history p_27_9_1_0_0_seedTab p_27_9_1_0_0_seedRun]; decide +kernel
private def p_27_9_1_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_1_0_0.cutWeight 2) i k = p_27_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_1_0_0.cutWeight 2) p_27_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_1_0_0_pointLimit_eq : p_27_9_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_1_0_0.cutWeight 2) (fun _ => p_27_9_1_0_0.initialMass) p_27_9_1_0_0_pointTab p_27_9_1_0_0_pointRun]; decide +kernel
theorem p_27_9_1_0_0_valid : p_27_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_1_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_1_0_0

section Prof_p_27_9_8_0_0
def p_27_9_8_0_0 : Profile := ⟨HS103, ML195, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_9_8_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 0) i k = p_27_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_seedLimit_eq : p_27_9_8_0_0.seedLimit = 1363911216 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 0) p_27_9_8_0_0.history p_27_9_8_0_0_seedTab p_27_9_8_0_0_seedRun]; decide +kernel
private def p_27_9_8_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_8_0_0.cutWeight 2) i k = p_27_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_8_0_0.cutWeight 2) p_27_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_8_0_0_pointLimit_eq : p_27_9_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_8_0_0.cutWeight 2) (fun _ => p_27_9_8_0_0.initialMass) p_27_9_8_0_0_pointTab p_27_9_8_0_0_pointRun]; decide +kernel
theorem p_27_9_8_0_0_valid : p_27_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_8_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_8_0_0

section Prof_p_27_9_9_0_0
def p_27_9_9_0_0 : Profile := ⟨HS104, ML196, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_27_9_9_0_0_seedTab (i : ℕ) : Mass := ML190.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 0) i k = p_27_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_seedLimit_eq : p_27_9_9_0_0.seedLimit = 1355386666 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 0) p_27_9_9_0_0.history p_27_9_9_0_0_seedTab p_27_9_9_0_0_seedRun]; decide +kernel
private def p_27_9_9_0_0_pointTab (i : ℕ) : Mass := ML191.getD i (fun _ => 0)
private theorem p_27_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_9_9_0_0.cutWeight 2) i k = p_27_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_27_9_9_0_0.cutWeight 2) p_27_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_9_9_0_0_pointLimit_eq : p_27_9_9_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_9_9_0_0.cutWeight 2) (fun _ => p_27_9_9_0_0.initialMass) p_27_9_9_0_0_pointTab p_27_9_9_0_0_pointRun]; decide +kernel
theorem p_27_9_9_0_0_valid : p_27_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_9_9_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_9_9_0_0

section Prof_p_30_16_16_0_0
def p_30_16_16_0_0 : Profile := ⟨HS105, ML197, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_30_16_16_0_0_seedTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 0) i k = p_30_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_seedLimit_eq : p_30_16_16_0_0.seedLimit = 1392324398 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 0) p_30_16_16_0_0.history p_30_16_16_0_0_seedTab p_30_16_16_0_0_seedRun]; decide +kernel
private def p_30_16_16_0_0_pointTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_30_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_16_16_0_0.cutWeight 2) i k = p_30_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_30_16_16_0_0.cutWeight 2) p_30_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_16_16_0_0_pointLimit_eq : p_30_16_16_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_16_16_0_0.cutWeight 2) (fun _ => p_30_16_16_0_0.initialMass) p_30_16_16_0_0_pointTab p_30_16_16_0_0_pointRun]; decide +kernel
theorem p_30_16_16_0_0_valid : p_30_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_16_16_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_16_16_0_0

section Prof_p_30_24_24_0_0
def p_30_24_24_0_0 : Profile := ⟨HS106, ML200, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_30_24_24_0_0_seedTab (i : ℕ) : Mass := ML201.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 0) i k = p_30_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_seedLimit_eq : p_30_24_24_0_0.seedLimit = 1359702132 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 0) p_30_24_24_0_0.history p_30_24_24_0_0_seedTab p_30_24_24_0_0_seedRun]; decide +kernel
private def p_30_24_24_0_0_pointTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem p_30_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_24_0_0.cutWeight 2) i k = p_30_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_24_0_0.cutWeight 2) p_30_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_24_0_0_pointLimit_eq : p_30_24_24_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_24_0_0.cutWeight 2) (fun _ => p_30_24_24_0_0.initialMass) p_30_24_24_0_0_pointTab p_30_24_24_0_0_pointRun]; decide +kernel
theorem p_30_24_24_0_0_valid : p_30_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_24_24_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_24_0_0

section Prof_p_30_24_8_0_0
def p_30_24_8_0_0 : Profile := ⟨HS107, ML203, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_30_24_8_0_0_seedTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 0) i k = p_30_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_seedLimit_eq : p_30_24_8_0_0.seedLimit = 1359547042 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 0) p_30_24_8_0_0.history p_30_24_8_0_0_seedTab p_30_24_8_0_0_seedRun]; decide +kernel
private def p_30_24_8_0_0_pointTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_30_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_24_8_0_0.cutWeight 2) i k = p_30_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_24_8_0_0.cutWeight 2) p_30_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_24_8_0_0_pointLimit_eq : p_30_24_8_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_24_8_0_0.cutWeight 2) (fun _ => p_30_24_8_0_0.initialMass) p_30_24_8_0_0_pointTab p_30_24_8_0_0_pointRun]; decide +kernel
theorem p_30_24_8_0_0_valid : p_30_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_24_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_24_8_0_0

section Prof_p_30_8_8_0_0
def p_30_8_8_0_0 : Profile := ⟨HS108, ML206, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_30_8_8_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 0) i k = p_30_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_seedLimit_eq : p_30_8_8_0_0.seedLimit = 1359232464 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 0) p_30_8_8_0_0.history p_30_8_8_0_0_seedTab p_30_8_8_0_0_seedRun]; decide +kernel
private def p_30_8_8_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_30_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_30_8_8_0_0.cutWeight 2) i k = p_30_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_30_8_8_0_0.cutWeight 2) p_30_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_30_8_8_0_0_pointLimit_eq : p_30_8_8_0_0.pointLimit = 834218656480 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_30_8_8_0_0.cutWeight 2) (fun _ => p_30_8_8_0_0.initialMass) p_30_8_8_0_0_pointTab p_30_8_8_0_0_pointRun]; decide +kernel
theorem p_30_8_8_0_0_valid : p_30_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_30_8_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_30_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_30_8_8_0_0

section Prof_p_31_0_0_0_0
def p_31_0_0_0_0 : Profile := ⟨HS109, ML209, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_0_0_0_0_seedTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 0) i k = p_31_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_seedLimit_eq : p_31_0_0_0_0.seedLimit = 1371971952 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 0) p_31_0_0_0_0.history p_31_0_0_0_0_seedTab p_31_0_0_0_0_seedRun]; decide +kernel
private def p_31_0_0_0_0_pointTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_31_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_0_0_0_0.cutWeight 2) i k = p_31_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_0_0_0_0.cutWeight 2) p_31_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_0_0_0_0_pointLimit_eq : p_31_0_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_0_0_0_0.cutWeight 2) (fun _ => p_31_0_0_0_0.initialMass) p_31_0_0_0_0_pointTab p_31_0_0_0_0_pointRun]; decide +kernel
theorem p_31_0_0_0_0_valid : p_31_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_0_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_0_0_0_0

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

section Prof_p_31_11_0_0_0
def p_31_11_0_0_0 : Profile := ⟨HS110, ML212, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_11_0_0_0_seedTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 0) i k = p_31_11_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_seedLimit_eq : p_31_11_0_0_0.seedLimit = 1244102407 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 0) p_31_11_0_0_0.history p_31_11_0_0_0_seedTab p_31_11_0_0_0_seedRun]; decide +kernel
private def p_31_11_0_0_0_pointTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_31_11_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_0_0_0.cutWeight 2) i k = p_31_11_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_0_0_0.cutWeight 2) p_31_11_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_0_0_0_pointLimit_eq : p_31_11_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_0_0_0.cutWeight 2) (fun _ => p_31_11_0_0_0.initialMass) p_31_11_0_0_0_pointTab p_31_11_0_0_0_pointRun]; decide +kernel
theorem p_31_11_0_0_0_valid : p_31_11_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_0_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_0_0_0

section Prof_p_31_11_1_0_0
def p_31_11_1_0_0 : Profile := ⟨HS111, ML215, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_11_1_0_0_seedTab (i : ℕ) : Mass := ML213.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 0) i k = p_31_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_seedLimit_eq : p_31_11_1_0_0.seedLimit = 1235577857 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 0) p_31_11_1_0_0.history p_31_11_1_0_0_seedTab p_31_11_1_0_0_seedRun]; decide +kernel
private def p_31_11_1_0_0_pointTab (i : ℕ) : Mass := ML214.getD i (fun _ => 0)
private theorem p_31_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_1_0_0.cutWeight 2) i k = p_31_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_1_0_0.cutWeight 2) p_31_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_1_0_0_pointLimit_eq : p_31_11_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_1_0_0.cutWeight 2) (fun _ => p_31_11_1_0_0.initialMass) p_31_11_1_0_0_pointTab p_31_11_1_0_0_pointRun]; decide +kernel
theorem p_31_11_1_0_0_valid : p_31_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_1_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_1_0_0

section Prof_p_31_11_8_0_0
def p_31_11_8_0_0 : Profile := ⟨HS112, ML216, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_11_8_0_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 0) i k = p_31_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_seedLimit_eq : p_31_11_8_0_0.seedLimit = 1228192907 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 0) p_31_11_8_0_0.history p_31_11_8_0_0_seedTab p_31_11_8_0_0_seedRun]; decide +kernel
private def p_31_11_8_0_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem p_31_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_8_0_0.cutWeight 2) i k = p_31_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_8_0_0.cutWeight 2) p_31_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_8_0_0_pointLimit_eq : p_31_11_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_8_0_0.cutWeight 2) (fun _ => p_31_11_8_0_0.initialMass) p_31_11_8_0_0_pointTab p_31_11_8_0_0_pointRun]; decide +kernel
theorem p_31_11_8_0_0_valid : p_31_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_8_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_8_0_0

section Prof_p_31_11_9_0_0
def p_31_11_9_0_0 : Profile := ⟨HS113, ML219, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_11_9_0_0_seedTab (i : ℕ) : Mass := ML217.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 0) i k = p_31_11_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_seedLimit_eq : p_31_11_9_0_0.seedLimit = 1219668357 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 0) p_31_11_9_0_0.history p_31_11_9_0_0_seedTab p_31_11_9_0_0_seedRun]; decide +kernel
private def p_31_11_9_0_0_pointTab (i : ℕ) : Mass := ML218.getD i (fun _ => 0)
private theorem p_31_11_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_11_9_0_0.cutWeight 2) i k = p_31_11_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_11_9_0_0.cutWeight 2) p_31_11_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_11_9_0_0_pointLimit_eq : p_31_11_9_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_11_9_0_0.cutWeight 2) (fun _ => p_31_11_9_0_0.initialMass) p_31_11_9_0_0_pointTab p_31_11_9_0_0_pointRun]; decide +kernel
theorem p_31_11_9_0_0_valid : p_31_11_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_11_9_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_11_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_11_9_0_0

section Prof_p_31_13_9_0_0
def p_31_13_9_0_0 : Profile := ⟨HS114, ML220, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_13_9_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 0) i k = p_31_13_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_seedLimit_eq : p_31_13_9_0_0.seedLimit = 1314559308 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 0) p_31_13_9_0_0.history p_31_13_9_0_0_seedTab p_31_13_9_0_0_seedRun]; decide +kernel
private def p_31_13_9_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_13_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_13_9_0_0.cutWeight 2) i k = p_31_13_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_13_9_0_0.cutWeight 2) p_31_13_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_13_9_0_0_pointLimit_eq : p_31_13_9_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_13_9_0_0.cutWeight 2) (fun _ => p_31_13_9_0_0.initialMass) p_31_13_9_0_0_pointTab p_31_13_9_0_0_pointRun]; decide +kernel
theorem p_31_13_9_0_0_valid : p_31_13_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_13_9_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_13_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_13_9_0_0

section Prof_p_31_15_11_0_0
def p_31_15_11_0_0 : Profile := ⟨HS115, ML221, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_15_11_0_0_seedTab (i : ℕ) : Mass := ML222.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 0) i k = p_31_15_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_seedLimit_eq : p_31_15_11_0_0.seedLimit = 1090492335 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 0) p_31_15_11_0_0.history p_31_15_11_0_0_seedTab p_31_15_11_0_0_seedRun]; decide +kernel
private def p_31_15_11_0_0_pointTab (i : ℕ) : Mass := ML223.getD i (fun _ => 0)
private theorem p_31_15_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_11_0_0.cutWeight 2) i k = p_31_15_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_11_0_0.cutWeight 2) p_31_15_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_11_0_0_pointLimit_eq : p_31_15_11_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_11_0_0.cutWeight 2) (fun _ => p_31_15_11_0_0.initialMass) p_31_15_11_0_0_pointTab p_31_15_11_0_0_pointRun]; decide +kernel
theorem p_31_15_11_0_0_valid : p_31_15_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_11_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_11_0_0

section Prof_p_31_15_15_0_0
def p_31_15_15_0_0 : Profile := ⟨HS116, ML224, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_15_15_0_0_seedTab (i : ℕ) : Mass := ML225.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 0) i k = p_31_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_seedLimit_eq : p_31_15_15_0_0.seedLimit = 1075126047 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 0) p_31_15_15_0_0.history p_31_15_15_0_0_seedTab p_31_15_15_0_0_seedRun]; decide +kernel
private def p_31_15_15_0_0_pointTab (i : ℕ) : Mass := ML226.getD i (fun _ => 0)
private theorem p_31_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_15_0_0.cutWeight 2) i k = p_31_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_15_0_0.cutWeight 2) p_31_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_15_0_0_pointLimit_eq : p_31_15_15_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_15_0_0.cutWeight 2) (fun _ => p_31_15_15_0_0.initialMass) p_31_15_15_0_0_pointTab p_31_15_15_0_0_pointRun]; decide +kernel
theorem p_31_15_15_0_0_valid : p_31_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_15_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_15_0_0

section Prof_p_31_15_7_0_0
def p_31_15_7_0_0 : Profile := ⟨HS117, ML227, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_15_7_0_0_seedTab (i : ℕ) : Mass := ML228.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 0) i k = p_31_15_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_seedLimit_eq : p_31_15_7_0_0.seedLimit = 1094446019 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 0) p_31_15_7_0_0.history p_31_15_7_0_0_seedTab p_31_15_7_0_0_seedRun]; decide +kernel
private def p_31_15_7_0_0_pointTab (i : ℕ) : Mass := ML229.getD i (fun _ => 0)
private theorem p_31_15_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_15_7_0_0.cutWeight 2) i k = p_31_15_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_15_7_0_0.cutWeight 2) p_31_15_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_15_7_0_0_pointLimit_eq : p_31_15_7_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_15_7_0_0.cutWeight 2) (fun _ => p_31_15_7_0_0.initialMass) p_31_15_7_0_0_pointTab p_31_15_7_0_0_pointRun]; decide +kernel
theorem p_31_15_7_0_0_valid : p_31_15_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_15_7_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_15_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_15_7_0_0

section Prof_p_31_16_0_0_0
def p_31_16_0_0_0 : Profile := ⟨HS118, ML230, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_16_0_0_0_seedTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 0) i k = p_31_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_seedLimit_eq : p_31_16_0_0_0.seedLimit = 1372286530 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 0) p_31_16_0_0_0.history p_31_16_0_0_0_seedTab p_31_16_0_0_0_seedRun]; decide +kernel
private def p_31_16_0_0_0_pointTab (i : ℕ) : Mass := ML232.getD i (fun _ => 0)
private theorem p_31_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_16_0_0_0.cutWeight 2) i k = p_31_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_16_0_0_0.cutWeight 2) p_31_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_16_0_0_0_pointLimit_eq : p_31_16_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_16_0_0_0.cutWeight 2) (fun _ => p_31_16_0_0_0.initialMass) p_31_16_0_0_0_pointTab p_31_16_0_0_0_pointRun]; decide +kernel
theorem p_31_16_0_0_0_valid : p_31_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_16_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_16_0_0_0

section Prof_p_31_17_0_0_0
def p_31_17_0_0_0 : Profile := ⟨HS119, ML233, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_17_0_0_0_seedTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 0) i k = p_31_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_seedLimit_eq : p_31_17_0_0_0.seedLimit = 1359634922 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 0) p_31_17_0_0_0.history p_31_17_0_0_0_seedTab p_31_17_0_0_0_seedRun]; decide +kernel
private def p_31_17_0_0_0_pointTab (i : ℕ) : Mass := ML232.getD i (fun _ => 0)
private theorem p_31_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_0_0_0.cutWeight 2) i k = p_31_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_0_0_0.cutWeight 2) p_31_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_0_0_0_pointLimit_eq : p_31_17_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_0_0_0.cutWeight 2) (fun _ => p_31_17_0_0_0.initialMass) p_31_17_0_0_0_pointTab p_31_17_0_0_0_pointRun]; decide +kernel
theorem p_31_17_0_0_0_valid : p_31_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_0_0_0

section Prof_p_31_17_17_0_0
def p_31_17_17_0_0 : Profile := ⟨HS120, ML234, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_17_17_0_0_seedTab (i : ℕ) : Mass := ML198.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 0) i k = p_31_17_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_seedLimit_eq : p_31_17_17_0_0.seedLimit = 1351265462 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 0) p_31_17_17_0_0.history p_31_17_17_0_0_seedTab p_31_17_17_0_0_seedRun]; decide +kernel
private def p_31_17_17_0_0_pointTab (i : ℕ) : Mass := ML199.getD i (fun _ => 0)
private theorem p_31_17_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_17_17_0_0.cutWeight 2) i k = p_31_17_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_17_17_0_0.cutWeight 2) p_31_17_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_17_17_0_0_pointLimit_eq : p_31_17_17_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_17_17_0_0.cutWeight 2) (fun _ => p_31_17_17_0_0.initialMass) p_31_17_17_0_0_pointTab p_31_17_17_0_0_pointRun]; decide +kernel
theorem p_31_17_17_0_0_valid : p_31_17_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_17_17_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_17_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_17_17_0_0

section Prof_p_31_19_0_0_0
def p_31_19_0_0_0 : Profile := ⟨HS121, ML235, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_19_0_0_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 0) i k = p_31_19_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_seedLimit_eq : p_31_19_0_0_0.seedLimit = 1261595447 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 0) p_31_19_0_0_0.history p_31_19_0_0_0_seedTab p_31_19_0_0_0_seedRun]; decide +kernel
private def p_31_19_0_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem p_31_19_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_0_0_0.cutWeight 2) i k = p_31_19_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_0_0_0.cutWeight 2) p_31_19_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_0_0_0_pointLimit_eq : p_31_19_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_0_0_0.cutWeight 2) (fun _ => p_31_19_0_0_0.initialMass) p_31_19_0_0_0_pointTab p_31_19_0_0_0_pointRun]; decide +kernel
theorem p_31_19_0_0_0_valid : p_31_19_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_0_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_0_0_0

section Prof_p_31_19_16_0_0
def p_31_19_16_0_0 : Profile := ⟨HS122, ML238, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_19_16_0_0_seedTab (i : ℕ) : Mass := ML239.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 0) i k = p_31_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_seedLimit_eq : p_31_19_16_0_0.seedLimit = 1261750537 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 0) p_31_19_16_0_0.history p_31_19_16_0_0_seedTab p_31_19_16_0_0_seedRun]; decide +kernel
private def p_31_19_16_0_0_pointTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem p_31_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_16_0_0.cutWeight 2) i k = p_31_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_16_0_0.cutWeight 2) p_31_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_16_0_0_pointLimit_eq : p_31_19_16_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_16_0_0.cutWeight 2) (fun _ => p_31_19_16_0_0.initialMass) p_31_19_16_0_0_pointTab p_31_19_16_0_0_pointRun]; decide +kernel
theorem p_31_19_16_0_0_valid : p_31_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_16_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_16_0_0

section Prof_p_31_19_17_0_0
def p_31_19_17_0_0 : Profile := ⟨HS123, ML241, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_19_17_0_0_seedTab (i : ℕ) : Mass := ML239.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 0) i k = p_31_19_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_seedLimit_eq : p_31_19_17_0_0.seedLimit = 1253225987 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 0) p_31_19_17_0_0.history p_31_19_17_0_0_seedTab p_31_19_17_0_0_seedRun]; decide +kernel
private def p_31_19_17_0_0_pointTab (i : ℕ) : Mass := ML240.getD i (fun _ => 0)
private theorem p_31_19_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_17_0_0.cutWeight 2) i k = p_31_19_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_17_0_0.cutWeight 2) p_31_19_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_17_0_0_pointLimit_eq : p_31_19_17_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_17_0_0.cutWeight 2) (fun _ => p_31_19_17_0_0.initialMass) p_31_19_17_0_0_pointTab p_31_19_17_0_0_pointRun]; decide +kernel
theorem p_31_19_17_0_0_valid : p_31_19_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_17_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_17_0_0

section Prof_p_31_19_1_0_0
def p_31_19_1_0_0 : Profile := ⟨HS124, ML242, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_19_1_0_0_seedTab (i : ℕ) : Mass := ML236.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 0) i k = p_31_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_seedLimit_eq : p_31_19_1_0_0.seedLimit = 1253070897 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 0) p_31_19_1_0_0.history p_31_19_1_0_0_seedTab p_31_19_1_0_0_seedRun]; decide +kernel
private def p_31_19_1_0_0_pointTab (i : ℕ) : Mass := ML237.getD i (fun _ => 0)
private theorem p_31_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_1_0_0.cutWeight 2) i k = p_31_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_1_0_0.cutWeight 2) p_31_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_1_0_0_pointLimit_eq : p_31_19_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_1_0_0.cutWeight 2) (fun _ => p_31_19_1_0_0.initialMass) p_31_19_1_0_0_pointTab p_31_19_1_0_0_pointRun]; decide +kernel
theorem p_31_19_1_0_0_valid : p_31_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_1_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_1_0_0

section Prof_p_31_19_3_0_0
def p_31_19_3_0_0 : Profile := ⟨HS125, ML243, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_19_3_0_0_seedTab (i : ℕ) : Mass := ML244.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 0) i k = p_31_19_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_seedLimit_eq : p_31_19_3_0_0.seedLimit = 1140949107 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 0) p_31_19_3_0_0.history p_31_19_3_0_0_seedTab p_31_19_3_0_0_seedRun]; decide +kernel
private def p_31_19_3_0_0_pointTab (i : ℕ) : Mass := ML245.getD i (fun _ => 0)
private theorem p_31_19_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_19_3_0_0.cutWeight 2) i k = p_31_19_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_19_3_0_0.cutWeight 2) p_31_19_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_19_3_0_0_pointLimit_eq : p_31_19_3_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_19_3_0_0.cutWeight 2) (fun _ => p_31_19_3_0_0.initialMass) p_31_19_3_0_0_pointTab p_31_19_3_0_0_pointRun]; decide +kernel
theorem p_31_19_3_0_0_valid : p_31_19_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_19_3_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_19_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_19_3_0_0

section Prof_p_31_1_0_0_0
def p_31_1_0_0_0 : Profile := ⟨HS126, ML246, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_1_0_0_0_seedTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 0) i k = p_31_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_seedLimit_eq : p_31_1_0_0_0.seedLimit = 1359320344 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 0) p_31_1_0_0_0.history p_31_1_0_0_0_seedTab p_31_1_0_0_0_seedRun]; decide +kernel
private def p_31_1_0_0_0_pointTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_31_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_0_0_0.cutWeight 2) i k = p_31_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_0_0_0.cutWeight 2) p_31_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_0_0_0_pointLimit_eq : p_31_1_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_0_0_0.cutWeight 2) (fun _ => p_31_1_0_0_0.initialMass) p_31_1_0_0_0_pointTab p_31_1_0_0_0_pointRun]; decide +kernel
theorem p_31_1_0_0_0_valid : p_31_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_0_0_0

section Prof_p_31_1_1_0_0
def p_31_1_1_0_0 : Profile := ⟨HS127, ML247, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_1_1_0_0_seedTab (i : ℕ) : Mass := ML210.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 0) i k = p_31_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_seedLimit_eq : p_31_1_1_0_0.seedLimit = 1350795794 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 0) p_31_1_1_0_0.history p_31_1_1_0_0_seedTab p_31_1_1_0_0_seedRun]; decide +kernel
private def p_31_1_1_0_0_pointTab (i : ℕ) : Mass := ML211.getD i (fun _ => 0)
private theorem p_31_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_1_1_0_0.cutWeight 2) i k = p_31_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_1_1_0_0.cutWeight 2) p_31_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_1_1_0_0_pointLimit_eq : p_31_1_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_1_1_0_0.cutWeight 2) (fun _ => p_31_1_1_0_0.initialMass) p_31_1_1_0_0_pointTab p_31_1_1_0_0_pointRun]; decide +kernel
theorem p_31_1_1_0_0_valid : p_31_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_1_1_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_1_1_0_0

section Prof_p_31_20_0_0_0
def p_31_20_0_0_0 : Profile := ⟨HS128, ML248, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_20_0_0_0_seedTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 0) i k = p_31_20_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_seedLimit_eq : p_31_20_0_0_0.seedLimit = 1369149814 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 0) p_31_20_0_0_0.history p_31_20_0_0_0_seedTab p_31_20_0_0_0_seedRun]; decide +kernel
private def p_31_20_0_0_0_pointTab (i : ℕ) : Mass := ML232.getD i (fun _ => 0)
private theorem p_31_20_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_20_0_0_0.cutWeight 2) i k = p_31_20_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_20_0_0_0.cutWeight 2) p_31_20_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_20_0_0_0_pointLimit_eq : p_31_20_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_20_0_0_0.cutWeight 2) (fun _ => p_31_20_0_0_0.initialMass) p_31_20_0_0_0_pointTab p_31_20_0_0_0_pointRun]; decide +kernel
theorem p_31_20_0_0_0_valid : p_31_20_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_20_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_20_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_20_0_0_0

section Prof_p_31_21_0_0_0
def p_31_21_0_0_0 : Profile := ⟨HS129, ML249, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_21_0_0_0_seedTab (i : ℕ) : Mass := ML231.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 0) i k = p_31_21_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_seedLimit_eq : p_31_21_0_0_0.seedLimit = 1356498206 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 0) p_31_21_0_0_0.history p_31_21_0_0_0_seedTab p_31_21_0_0_0_seedRun]; decide +kernel
private def p_31_21_0_0_0_pointTab (i : ℕ) : Mass := ML232.getD i (fun _ => 0)
private theorem p_31_21_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_21_0_0_0.cutWeight 2) i k = p_31_21_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_21_0_0_0.cutWeight 2) p_31_21_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_21_0_0_0_pointLimit_eq : p_31_21_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_21_0_0_0.cutWeight 2) (fun _ => p_31_21_0_0_0.initialMass) p_31_21_0_0_0_pointTab p_31_21_0_0_0_pointRun]; decide +kernel
theorem p_31_21_0_0_0_valid : p_31_21_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_21_0_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_21_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_21_0_0_0

section Prof_p_31_24_0_0_0
def p_31_24_0_0_0 : Profile := ⟨HS130, ML250, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_24_0_0_0_seedTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 0) i k = p_31_24_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_seedLimit_eq : p_31_24_0_0_0.seedLimit = 1355108068 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 0) p_31_24_0_0_0.history p_31_24_0_0_0_seedTab p_31_24_0_0_0_seedRun]; decide +kernel
private def p_31_24_0_0_0_pointTab (i : ℕ) : Mass := ML252.getD i (fun _ => 0)
private theorem p_31_24_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_0_0_0.cutWeight 2) i k = p_31_24_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_0_0_0.cutWeight 2) p_31_24_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_0_0_0_pointLimit_eq : p_31_24_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_0_0_0.cutWeight 2) (fun _ => p_31_24_0_0_0.initialMass) p_31_24_0_0_0_pointTab p_31_24_0_0_0_pointRun]; decide +kernel
theorem p_31_24_0_0_0_valid : p_31_24_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_0_0_0

section Prof_p_31_24_8_0_0
def p_31_24_8_0_0 : Profile := ⟨HS131, ML253, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_24_8_0_0_seedTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 0) i k = p_31_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_seedLimit_eq : p_31_24_8_0_0.seedLimit = 1339664264 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 0) p_31_24_8_0_0.history p_31_24_8_0_0_seedTab p_31_24_8_0_0_seedRun]; decide +kernel
private def p_31_24_8_0_0_pointTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_31_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_24_8_0_0.cutWeight 2) i k = p_31_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_24_8_0_0.cutWeight 2) p_31_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_24_8_0_0_pointLimit_eq : p_31_24_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_24_8_0_0.cutWeight 2) (fun _ => p_31_24_8_0_0.initialMass) p_31_24_8_0_0_pointTab p_31_24_8_0_0_pointRun]; decide +kernel
theorem p_31_24_8_0_0_valid : p_31_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_24_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_24_8_0_0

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
private def vx2:Vec:=![588141858073,42300503528,3521843132,272713145]
private def vx3:Vec:=![1338519965039,95737736321,16617081509,456013973]
private def vx4:Vec:=![308363763001,33952894410,2414065640,317616893]
private def vx5:Vec:=![0,23967624814,0,263923013]
private def vx6:Vec:=![1338519965036,95737736321,16617081792,456013298]
private def vx7:Vec:=![1338519965037,95737736321,16617081489,456014154]
private def vx8:Vec:=![1032521267966,87647904617,15551151650,488400654]
private def vx9:Vec:=![1032521301950,87647904617,15551151714,488400276]
private def vx10:Vec:=![1338519965037,95737736321,16617081618,456013811]
private def vx11:Vec:=![1338519965038,95737736321,16617081675,456013698]
private def vx12:Vec:=![0,58184302085,0,474460520]
private def vx13:Vec:=![133681522815,37361075810,0,333890205]
private def vx14:Vec:=![25641829913,23328747909,1141339892,379893564]
private def vx15:Vec:=![0,0,0,1388343873]
private def vx16:Vec:=![0,0,0,726827814]
private def vx17:Vec:=![1338519965038,95737736321,16617081510,456013509]
private def vx18:Vec:=![585363818747,51513487353,11046669220,249721334]
private def vx19:Vec:=![24319682783795,0,0,0]
private def vx20:Vec:=![1338519965037,95737736321,16617081508,456014153]
private def vx21:Vec:=![1032521267967,87647904617,15551151505,488400352]
private def vx22:Vec:=![1338519965039,95737736321,16617081675,456013698]
private def vx23:Vec:=![1338519965036,95737736321,16617081510,456013510]
private def vx24:Vec:=![1338519965037,95737736321,16617081488,456014154]
private def vx25:Vec:=![1032521344331,87647904617,15551151903,488400999]
private def vx26:Vec:=![1032521344330,87647904617,15551151903,488400999]
private def vx27:Vec:=![1032521344331,87647904617,15551151904,488401234]
private def vx28:Vec:=![1032521344331,87647904617,15551151903,488401234]
private def vx29:Vec:=![1338519965038,95737736321,16617081554,456014154]
private def vx30:Vec:=![1338519965039,95737736321,16617081617,456013812]
private def vx31:Vec:=![1338519965038,95737736321,16617081617,456013812]
private def vx32:Vec:=![1338519965037,95737736321,16617081510,456013817]
private def vx33:Vec:=![16945028558206,0,0,0]
private def vx34:Vec:=![588141858072,42300503528,3521843132,272713145]
private def vx35:Vec:=![1032521267966,87647904617,15551151455,488400660]
private def vx36:Vec:=![718212128287,77543387789,14326504857,532029142]
private def vx37:Vec:=![718212133859,77543387789,14326504432,532028453]
private def vx38:Vec:=![1338519965037,95737736321,16617081506,456014153]
private def vx39:Vec:=![0,0,0,1273472933]
private def vx40:Vec:=![718212132174,77543387789,14326504868,532028408]
private def vx41:Vec:=![718212127114,77543387789,14326504868,532028663]
private def vx42:Vec:=![718212135939,77543387789,14326504419,532028328]
private def vx43:Vec:=![718212139531,77543387789,14326504534,532028552]
private def vx44:Vec:=![0,45384504481,0,0]
private def vx45:Vec:=![24615451164691,0,0,0]
private def vx46:Vec:=![17700784218660,0,0,0]
private def vx47:Vec:=![585363810037,51513496084,11046669505,249721295]
private def vx48:Vec:=![1032521267968,87647904617,15551151455,488401360]
private def vx49:Vec:=![1338519965037,95737736321,16617081507,456014154]
private def vx50:Vec:=![1338519965038,95737736321,16617081554,456014153]
private def vx51:Vec:=![585363813137,51513487353,11046669221,249721464]
private def vx52:Vec:=![15955587327360,0,0,0]
private def vx53:Vec:=![585363812680,51513481146,11046669257,249721541]
private def vx54:Vec:=![2549430114738,479581674134,110374780227,72832333]
private def vx55:Vec:=![0,361068772691,0,0]
private def vx56:Vec:=![24319682783795,223613574594,0,0]
private def vx57:Vec:=![1338519965038,95737736321,16617081507,456014154]
private def vx58:Vec:=![1338519965038,95737736321,16617081477,456014154]
private def vx59:Vec:=![24615451164691,198966336033,0,0]
private def vx60:Vec:=![24237805783349,0,0,0]
private def vx61:Vec:=![718212133859,77543387789,14326504506,532028818]
private def vx62:Vec:=![1032521267967,87647904617,15551151492,488401361]
private def vx63:Vec:=![1032521267966,87647904617,15551151518,488401361]
private def vx64:Vec:=![0,0,2576182426,0]
private def vx65:Vec:=![0,0,0,598276714]
private def vx66:Vec:=![0,358313050300,221218,0]
private def vx67:Vec:=![12573960804294,0,0,0]
private def vx68:Vec:=![25266567190,0,8264265241,0]
private def vx69:Vec:=![1582229779037,95737736321,16617081490,456014154]
private def vx70:Vec:=![1963380459038,95737736321,16617081490,456014154]
private def vx71:Vec:=![2355132335189,370566608360,34989666367,0]
private def vx72:Vec:=![24830758742340,0,0,0]
private def vx73:Vec:=![1582229779039,95737736321,16617081509,456013973]
private def vx74:Vec:=![1338519965039,95737736321,17742281890,456013973]
private def vx75:Vec:=![1963380459039,95737736321,16617081509,456013973]
private def vx76:Vec:=![1472091219039,95737736321,16617081509,456013973]
private def vx77:Vec:=![0,9786133364,0,158179907]
private def vx78:Vec:=![24732343923641,0,0,0]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(146945252,1797921)
private def rt2:Nat×Nat:=(202924386,1260521)
private def rt3:Nat×Nat:=(99503400,2730614)
private def rt4:Nat×Nat:=(129133709,2066143)
private def rt5:Nat×Nat:=(250671290,990891)
private def rt6:Nat×Nat:=(93120600,2924548)
private def rt7:Nat×Nat:=(87236519,3128345)
private def rt8:Nat×Nat:=(74079871,3710215)
private def rt9:Nat×Nat:=(85787400,3185793)
private def rt10:Nat×Nat:=(59820773,4629042)
private def rt11:Nat×Nat:=(115173309,2334183)
private def rt12:Nat×Nat:=(57330238,4835516)
private def rt13:Nat×Nat:=(80603135,3397230)
private def rt14:Nat×Nat:=(113815575,2366555)
private def rt15:Nat×Nat:=(55343022,5010828)
private def rt16:Nat×Nat:=(60063227,4609874)
private def rt17:Nat×Nat:=(59109266,4685293)
private def rt18:Nat×Nat:=(79435903,3451273)
private def rt19:Nat×Nat:=(113565841,2372510)
private def rt20:Nat×Nat:=(103936890,2602094)
private def rt21:Nat×Nat:=(76052258,3611778)
private def rt22:Nat×Nat:=(81940337,3342693)
private def rt23:Nat×Nat:=(94698056,2869912)
private def rt24:Nat×Nat:=(125256542,2140584)
private def rt25:Nat×Nat:=(69359666,3971707)
private def rt26:Nat×Nat:=(60375270,4585204)
private def rt27:Nat×Nat:=(78729970,3484759)
private def rt28:Nat×Nat:=(127225223,2102786)
private def rt29:Nat×Nat:=(72982039,3770144)
private def rt30:Nat×Nat:=(120343851,2234908)
private def rt31:Nat×Nat:=(66261519,4164546)
private def rt32:Nat×Nat:=(57426661,4827010)
private def rt33:Nat×Nat:=(59909504,4622027)
private def rt34:Nat×Nat:=(50299393,5527998)
private def rt35:Nat×Nat:=(107838685,2509063)
private def rt36:Nat×Nat:=(119202770,2256817)
private def rt37:Nat×Nat:=(156092600,1693462)
private def rt38:Nat×Nat:=(191000869,1359276)
private def rt39:Nat×Nat:=(119124712,2258316)
private def rt40:Nat×Nat:=(113566017,2372505)
private def rt41:Nat×Nat:=(52610033,5278340)
private def rt42:Nat×Nat:=(114007340,2361983)
private def rt43:Nat×Nat:=(132122528,2021134)
private def rt44:Nat×Nat:=(56715303,4889766)
private def rt45:Nat×Nat:=(77487858,3543679)
private def rt46:Nat×Nat:=(60159650,4602251)
private def rt47:Nat×Nat:=(129753452,2056810)
private def rt48:Nat×Nat:=(161410423,1632735)
private def rt49:Nat×Nat:=(123766744,2169188)
private def rt50:Nat×Nat:=(44277046,6299450)
private def rt51:Nat×Nat:=(85495456,3197699)
private def rt52:Nat×Nat:=(113566033,2372505)
private def rt53:Nat×Nat:=(118711525,2266249)
private def rt54:Nat×Nat:=(115880741,2320600)
private def rt55:Nat×Nat:=(95337492,2851376)
private def rt56:Nat×Nat:=(327800896,719879)
private def rt57:Nat×Nat:=(53838460,5158098)
private def rt58:Nat×Nat:=(71038897,3876217)
private def rt59:Nat×Nat:=(132069125,2021939)
private def rt60:Nat×Nat:=(128367718,2080850)
private def rt61:Nat×Nat:=(120377196,2234268)
private def rt62:Nat×Nat:=(109874741,2460517)
private def rt63:Nat×Nat:=(68598579,4019080)
private def rt64:Nat×Nat:=(47006674,5926893)
private def rt65:Nat×Nat:=(123728629,2169920)
private def rt66:Nat×Nat:=(106514685,2540632)
private def rt67:Nat×Nat:=(56221375,4933340)
private def rt68:Nat×Nat:=(136205021,1959657)
private def rt69:Nat×Nat:=(107760627,2510924)
private def rt70:Nat×Nat:=(113929282,2363844)
private def rt71:Nat×Nat:=(123909458,2166448)
private def rt72:Nat×Nat:=(111933515,2411429)
private def rt73:Nat×Nat:=(126889145,2109238)
private def rt74:Nat×Nat:=(73088256,3764346)
private def rt75:Nat×Nat:=(72439080,3799783)
private def rt76:Nat×Nat:=(132997305,2007961)
private def rt77:Nat×Nat:=(101381676,2676166)
private def rt78:Nat×Nat:=(84607026,3233934)
private def rt79:Nat×Nat:=(113637495,2370801)
private def rt80:Nat×Nat:=(198284762,1298948)
private def rt81:Nat×Nat:=(87458246,3120665)
private def rt82:Nat×Nat:=(156343198,1690600)
private def rt83:Nat×Nat:=(86967603,3137659)
private def rt84:Nat×Nat:=(78194142,3510177)
private def rt85:Nat×Nat:=(46736360,5962002)
private def rt86:Nat×Nat:=(123017123,2183581)
private def rt87:Nat×Nat:=(98073567,2772062)
private def rt88:Nat×Nat:=(90083138,3029751)
private def rt89:Nat×Nat:=(115448338,2328902)
private def rt90:Nat×Nat:=(99784279,2722471)
private def rt91:Nat×Nat:=(131786450,2026195)
private def rt92:Nat×Nat:=(66676457,4138719)
private def rt93:Nat×Nat:=(87458230,3120666)
private def rt94:Nat×Nat:=(75643782,3631154)
private def rt95:Nat×Nat:=(123856055,2167474)
private def rt96:Nat×Nat:=(128314315,2081875)
private def rt97:Nat×Nat:=(78174092,3511128)
private def rt98:Nat×Nat:=(82990720,3299853)
private def rt99:Nat×Nat:=(74715698,3675506)
private def rt100:Nat×Nat:=(54817941,5062224)
private def rt101:Nat×Nat:=(103459629,2615929)
private def rt102:Nat×Nat:=(75998061,3614348)
private def rt103:Nat×Nat:=(50541847,5501801)
private def rt104:Nat×Nat:=(181062026,1441593)
private def rt105:Nat×Nat:=(178748801,1460752)
private def rt106:Nat×Nat:=(113516095,2373696)
private def rt107:Nat×Nat:=(128031640,2087302)
private def rt108:Nat×Nat:=(137197158,1944716)
private def rt109:Nat×Nat:=(164034089,1602773)
private def rt110:Nat×Nat:=(113835247,2366086)
private def rt111:Nat×Nat:=(52932145,5246811)
private def rt112:Nat×Nat:=(71286845,3862682)
private def rt113:Nat×Nat:=(177730849,1469183)
private def rt114:Nat×Nat:=(111933691,2411425)
private def rt115:Nat×Nat:=(118754111,2265431)
private def rt116:Nat×Nat:=(82036337,3338777)
private def rt117:Nat×Nat:=(68112058,4049362)
private def rt118:Nat×Nat:=(65477182,4214042)
private def rt119:Nat×Nat:=(113599186,2371715)
private def rt120:Nat×Nat:=(113637672,2370797)
private def rt121:Nat×Nat:=(120415505,2233532)
private def rt122:Nat×Nat:=(135502361,1970238)
private def rt123:Nat×Nat:=(66860568,4127259)
private def rt124:Nat×Nat:=(89977411,3033413)
private def rt125:Nat×Nat:=(54839195,5060144)
private def rt126:Nat×Nat:=(46897133,5941121)
private def rt127:Nat×Nat:=(45311779,6152981)
private def rt128:Nat×Nat:=(58252131,4754187)
private def rt129:Nat×Nat:=(42575870,6556766)
private def rt130:Nat×Nat:=(84830077,3224837)
private def rt131:Nat×Nat:=(125561559,2134728)
private def rt132:Nat×Nat:=(45305498,6153870)
private def rt133:Nat×Nat:=(119250878,2255893)
private def rt134:Nat×Nat:=(126945615,2108154)
private def rt135:Nat×Nat:=(107347440,2520776)
private def rt136:Nat×Nat:=(123573380,2172901)
private def rt137:Nat×Nat:=(58375516,4743302)
private def rt138:Nat×Nat:=(113599362,2371710)
private def rt139:Nat×Nat:=(68708705,4012225)
private def rt140:Nat×Nat:=(82069681,3337417)
private def rt141:Nat×Nat:=(45821642,6080808)
private def rt142:Nat×Nat:=(127107488,2105046)
private def rt143:Nat×Nat:=(48869693,5695962)
private def rt144:Nat×Nat:=(97390900,2791851)
private def rt145:Nat×Nat:=(112697047,2393224)
private def rt146:Nat×Nat:=(126992142,2107261)
private def rt147:Nat×Nat:=(159090413,1659228)
private def rt148:Nat×Nat:=(162085644,1625024)
private def rt149:Nat×Nat:=(67083048,4113411)
private def rt150:Nat×Nat:=(67511672,4086732)
private def rt151:Nat×Nat:=(45518182,6123764)
private def rt152:Nat×Nat:=(87384708,3123212)
private def rt153:Nat×Nat:=(143825719,1844898)
private def rt154:Nat×Nat:=(188894731,1376720)
private def rt155:Nat×Nat:=(59851940,4626578)
private def rt156:Nat×Nat:=(108001094,2505191)
private def rt157:Nat×Nat:=(127171820,2103811)
private def rt158:Nat×Nat:=(120631843,2229379)
private def rt159:Nat×Nat:=(55061675,5038367)
private def rt160:Nat×Nat:=(47119614,5912224)
private def rt161:Nat×Nat:=(46711962,5965171)
private def rt162:Nat×Nat:=(92717050,2938525)
private def rt163:Nat×Nat:=(167454098,1563718)
private def rt164:Nat×Nat:=(90724198,3007548)
private def rt165:Nat×Nat:=(181082592,1441423)
private def rt166:Nat×Nat:=(169421889,1541247)
private def rt167:Nat×Nat:=(92349920,2951241)
private def rt168:Nat×Nat:=(89417759,3052797)
private def rt169:Nat×Nat:=(161512265,1631572)
private def rt170:Nat×Nat:=(98126691,2770522)
private def rt171:Nat×Nat:=(106700060,2536212)
private def rt172:Nat×Nat:=(134593536,1983924)
private def rt173:Nat×Nat:=(106347514,2544617)
private def rt174:Nat×Nat:=(117486571,2289768)
private def rt175:Nat×Nat:=(188487385,1380094)
private def rt176:Nat×Nat:=(121522427,2212279)
private def rt177:Nat×Nat:=(131889447,2024644)
private def rt178:Nat×Nat:=(94784190,2867415)
private def rt179:Nat×Nat:=(169310946,1542514)
private def rt180:Nat×Nat:=(94526221,2875864)
private def rt181:Nat×Nat:=(119475057,2251589)
private def rt182:Nat×Nat:=(145267610,1823185)
private def rt183:Nat×Nat:=(69549827,3959871)
private def rt184:Nat×Nat:=(122545421,2192638)
private def rt185:Nat×Nat:=(63207608,4373821)
private def rt186:Nat×Nat:=(83641544,3273310)
private def rt187:Nat×Nat:=(156343159,1690601)
private def rt188:Nat×Nat:=(171043698,1524569)
private def rt189:Nat×Nat:=(133210813,2004746)
private def rt190:Nat×Nat:=(195103137,1325300)
private def rt191:Nat×Nat:=(68271628,4039430)
private def rt192:Nat×Nat:=(44006732,6337714)
private def rt193:Nat×Nat:=(85389729,3202011)
private def rt194:Nat×Nat:=(76429002,3593907)
private def rt195:Nat×Nat:=(45247868,6162028)
private def rt196:Nat×Nat:=(87278981,3126874)
private def rt197:Nat×Nat:=(107200395,2524282)
private def rt198:Nat×Nat:=(188254989,1382018)
private def rt199:Nat×Nat:=(79546373,3446033)
private def rt200:Nat×Nat:=(83531593,3277794)
private def rt201:Nat×Nat:=(115548120,2326986)
private def rt202:Nat×Nat:=(74816299,3670406)
private def rt203:Nat×Nat:=(80144864,3417643)
private def rt204:Nat×Nat:=(122456099,2194353)
private def rt205:Nat×Nat:=(132845828,2010242)
private def rt206:Nat×Nat:=(57006880,4864043)
private def rt207:Nat×Nat:=(201781705,1269985)
private def rt208:Nat×Nat:=(104949426,2577952)
private def rt209:Nat×Nat:=(111933707,2411425)
private def rt210:Nat×Nat:=(47578034,5852684)
private def rt211:Nat×Nat:=(113666645,2370106)
private def rt212:Nat×Nat:=(128134637,2085325)
private def rt213:Nat×Nat:=(43817006,6365971)
private def rt214:Nat×Nat:=(86719329,3147785)
private def rt215:Nat×Nat:=(220407716,1161792)
private def rt216:Nat×Nat:=(128249983,2083110)
private def rt217:Nat×Nat:=(66810429,4130380)
private def rt218:Nat×Nat:=(55213214,5023534)
private def rt219:Nat×Nat:=(73567914,3738162)
private def rt220:Nat×Nat:=(153270167,1725693)
private def rt221:Nat×Nat:=(71368050,3858249)
private def rt222:Nat×Nat:=(89722751,3042233)
private def rt223:Nat×Nat:=(87458206,3120667)
private def rt224:Nat×Nat:=(106914932,2531088)
private def rt225:Nat×Nat:=(66400143,4155917)
private def rt226:Nat×Nat:=(84754843,3227905)
private def rt227:Nat×Nat:=(127721577,2093256)
private def rt228:Nat×Nat:=(128497851,2078351)
private def rt229:Nat×Nat:=(127497262,2097562)
private def rt230:Nat×Nat:=(139838443,1904942)
private def rt231:Nat×Nat:=(144404925,1836176)
private def rt232:Nat×Nat:=(113637688,2370797)
private def rt233:Nat×Nat:=(82733090,3310361)
private def rt234:Nat×Nat:=(129944594,2053932)
private def rt235:Nat×Nat:=(102431616,2645730)
private def rt236:Nat×Nat:=(112697223,2393220)
private def rt237:Nat×Nat:=(116597520,2306838)
private def rt238:Nat×Nat:=(70985427,3879135)
private def rt239:Nat×Nat:=(95573626,2844531)
private def rt240:Nat×Nat:=(143094502,1855909)
private def rt241:Nat×Nat:=(122454652,2194381)
private def rt242:Nat×Nat:=(121395292,2214720)
private def rt243:Nat×Nat:=(111914250,2411889)
private def rt244:Nat×Nat:=(57724162,4800765)
private def rt245:Nat×Nat:=(43097224,6476620)
private def rt246:Nat×Nat:=(85033994,3216520)
private def rt247:Nat×Nat:=(45826852,6080131)
private def rt248:Nat×Nat:=(120623159,2229545)
private def rt249:Nat×Nat:=(107497990,2517186)
private def rt250:Nat×Nat:=(123676377,2170923)
private def rt251:Nat×Nat:=(224130916,1140766)
private def rt252:Nat×Nat:=(154721023,1709125)
private def rt253:Nat×Nat:=(164798855,1594040)
private def rt254:Nat×Nat:=(80404011,3405351)
private def rt255:Nat×Nat:=(89114795,3063290)
private def rt256:Nat×Nat:=(61248885,4516137)
private def rt257:Nat×Nat:=(92196762,2956545)
private def rt258:Nat×Nat:=(68708688,4012226)
private def rt259:Nat×Nat:=(171091090,1524176)
private def rt260:Nat×Nat:=(78065862,3516262)
private def rt261:Nat×Nat:=(76445605,3593119)
private def rt262:Nat×Nat:=(65587307,4206511)
private def rt263:Nat×Nat:=(161457816,1632193)
private def rt264:Nat×Nat:=(93705166,2904301)
private def rt265:Nat×Nat:=(143825733,1844898)
private def rt266:Nat×Nat:=(116644913,2305928)
private def rt267:Nat×Nat:=(131058381,2037159)
private def rt268:Nat×Nat:=(43681091,6386865)
private def rt269:Nat×Nat:=(85262361,3207206)
private def rt270:Nat×Nat:=(68718308,4011627)
private def rt271:Nat×Nat:=(44922227,6208123)
private def rt272:Nat×Nat:=(87151613,3131286)
private def rt273:Nat×Nat:=(86212632,3168450)
private def rt274:Nat×Nat:=(99404472,2733481)
private def rt275:Nat×Nat:=(160175614,1646836)
private def rt276:Nat×Nat:=(124750727,2150296)
private def rt277:Nat×Nat:=(73627660,3734900)
private def rt278:Nat×Nat:=(78444288,3498311)
private def rt279:Nat×Nat:=(199284291,1290670)
private def rt280:Nat×Nat:=(187507789,1388207)
private def rt281:Nat×Nat:=(106819167,2533372)
private def rt282:Nat×Nat:=(62155640,4447879)
private def rt283:Nat×Nat:=(69175530,3983168)
private def rt284:Nat×Nat:=(102842106,2633830)
private def rt285:Nat×Nat:=(119981408,2241867)
private def rt286:Nat×Nat:=(149563637,1768020)
private def rt287:Nat×Nat:=(95363435,2850624)
private def rt288:Nat×Nat:=(156148392,1692825)
private def rt289:Nat×Nat:=(97098892,2800316)
private def rt290:Nat×Nat:=(127159123,2104055)
private def rt291:Nat×Nat:=(58339512,4746479)
private def rt292:Nat×Nat:=(58033105,4773510)
private def rt293:Nat×Nat:=(101057510,2685563)
private def rt294:Nat×Nat:=(51501169,5398149)
private def rt295:Nat×Nat:=(50134267,5545839)
private def rt296:Nat×Nat:=(42192205,6615745)
private def rt297:Nat×Nat:=(41784553,6683578)
private def rt298:Nat×Nat:=(60764390,4554441)
private def rt299:Nat×Nat:=(95257708,2853689)
private def rt300:Nat×Nat:=(60762532,4554588)
private def rt301:Nat×Nat:=(60270430,4593493)
private def rt302:Nat×Nat:=(47193923,5902573)
private def rt303:Nat×Nat:=(88552187,3082776)
private def rt304:Nat×Nat:=(189118390,1374867)
private def rt305:Nat×Nat:=(89621676,3045734)
private def rt306:Nat×Nat:=(180299578,1447908)
private def rt307:Nat×Nat:=(133210780,2004747)
private def rt308:Nat×Nat:=(121972019,2203647)
private def rt309:Nat×Nat:=(158950682,1660824)
private def rt310:Nat×Nat:=(131348415,2032792)
private def rt311:Nat×Nat:=(137311173,1942999)
private def rt312:Nat×Nat:=(121245961,2217588)
private def rt313:Nat×Nat:=(79216054,3461702)
private def rt314:Nat×Nat:=(139682938,1907283)
private def rt315:Nat×Nat:=(116831974,2302336)
private def rt316:Nat×Nat:=(129459696,2061234)
private def rt317:Nat×Nat:=(152816647,1730872)
private def rt318:Nat×Nat:=(94571100,2874309)
private def rt319:Nat×Nat:=(44034038,6333849)
private def rt320:Nat×Nat:=(88226231,3094066)
private def rt321:Nat×Nat:=(179513002,1454423)
private def rt322:Nat×Nat:=(92555244,2944129)
private def rt323:Nat×Nat:=(143365669,1851826)
private def rt324:Nat×Nat:=(118862075,2263358)
private def rt325:Nat×Nat:=(117459041,2290296)
private def rt326:Nat×Nat:=(168723687,1549220)
private def rt327:Nat×Nat:=(168815711,1548169)
private def rt328:Nat×Nat:=(132618882,2013660)
private def rt329:Nat×Nat:=(133395156,2001970)
private def rt330:Nat×Nat:=(132394567,2017038)
private def rt331:Nat×Nat:=(189815066,1369097)
private def rt332:Nat×Nat:=(127434362,2098770)
private def rt333:Nat×Nat:=(65729272,4197674)
private def rt334:Nat×Nat:=(116493732,2308830)
private def rt335:Nat×Nat:=(60086210,4608057)
private def rt336:Nat×Nat:=(91335014,2986392)
private def rt337:Nat×Nat:=(112991302,2386209)
private def rt338:Nat×Nat:=(139824599,1905150)
private def rt339:Nat×Nat:=(85077144,3214760)
private def rt340:Nat×Nat:=(117570444,2288158)
private def rt341:Nat×Nat:=(94205547,2886970)
private def rt342:Nat×Nat:=(180163399,1449036)
private def rt343:Nat×Nat:=(76676303,3582176)
private def rt344:Nat×Nat:=(189197974,1374208)
private def rt345:Nat×Nat:=(135571088,1969203)
private def rt346:Nat×Nat:=(94435962,2878990)
private def rt347:Nat×Nat:=(133950831,1993602)
private def rt348:Nat×Nat:=(94687371,2870282)
private def rt349:Nat×Nat:=(156631110,1687313)
private def rt350:Nat×Nat:=(104666396,2584701)
private def rt351:Nat×Nat:=(46789520,5955098)
private def rt352:Nat×Nat:=(86478158,3157621)
private def rt353:Nat×Nat:=(50718908,5482670)
private def rt354:Nat×Nat:=(88015056,3101380)
private def rt355:Nat×Nat:=(45654071,6104528)
private def rt356:Nat×Nat:=(86034051,3175733)
private def rt357:Nat×Nat:=(165087215,1590747)
private def rt358:Nat×Nat:=(147126714,1795849)
private def rt359:Nat×Nat:=(138971971,1917990)
private def rt360:Nat×Nat:=(202346794,1265305)
private def rt361:Nat×Nat:=(112697239,2393220)
private def rt362:Nat×Nat:=(49859103,5578505)
private def rt363:Nat×Nat:=(143238054,1853748)
private def rt364:Nat×Nat:=(63209522,4373686)
private def rt365:Nat×Nat:=(61923256,4464239)
private def rt366:Nat×Nat:=(44338360,6290771)
private def rt367:Nat×Nat:=(86923246,3139468)
private def rt368:Nat×Nat:=(141502302,1879886)
private def rt369:Nat×Nat:=(160400948,1644262)
private def rt370:Nat×Nat:=(107666592,2513166)
private def rt371:Nat×Nat:=(123791723,2168709)
private def rt372:Nat×Nat:=(132492255,2015567)
private def rt373:Nat×Nat:=(120564238,2230677)
private def rt374:Nat×Nat:=(132434176,2016441)
private def rt375:Nat×Nat:=(114462591,2351128)
private def rt376:Nat×Nat:=(189587768,1370980)
private def rt377:Nat×Nat:=(60006644,4614347)
private def rt378:Nat×Nat:=(97530162,2787814)
private def rt379:Nat×Nat:=(132004793,2022907)
private def rt380:Nat×Nat:=(114732861,2344684)
private def rt381:Nat×Nat:=(128864072,2071320)
private def rt382:Nat×Nat:=(115148421,2334776)
private def rt383:Nat×Nat:=(129640346,2058513)
private def rt384:Nat×Nat:=(114404980,2352502)
private def rt385:Nat×Nat:=(128639757,2075626)
private def rt386:Nat×Nat:=(51912919,5353661)
private def rt387:Nat×Nat:=(195849956,1319114)
private def rt388:Nat×Nat:=(162684716,1618183)
private def rt389:Nat×Nat:=(181245478,1440074)
private def rt390:Nat×Nat:=(244740579,1024382)
private def rt391:Nat×Nat:=(207088185,1237008)
private def rt392:Nat×Nat:=(76615918,3585040)
private def rt393:Nat×Nat:=(234250528,1083620)
private def rt394:Nat×Nat:=(123606285,2172269)
private def rt395:Nat×Nat:=(132225663,2019581)
private def rt396:Nat×Nat:=(203159173,1259195)
private def rt397:Nat×Nat:=(145576082,1818540)
private def rt398:Nat×Nat:=(192069434,1350426)
private def rt399:Nat×Nat:=(104712685,2583597)
private def rt400:Nat×Nat:=(120867522,2224854)
private def rt401:Nat×Nat:=(167881402,1558839)
private def rt402:Nat×Nat:=(115899614,2320237)
private def rt403:Nat×Nat:=(174050027,1499669)
private def rt404:Nat×Nat:=(49519148,5618862)
private def rt405:Nat×Nat:=(162830327,1616520)
private def rt406:Nat×Nat:=(53448536,5196265)
private def rt407:Nat×Nat:=(61539581,4493155)
private def rt408:Nat×Nat:=(48383699,5753656)
private def rt409:Nat×Nat:=(127353166,2100329)
private def rt410:Nat×Nat:=(165454874,1586549)
private def rt411:Nat×Nat:=(158101821,1670518)
private def rt412:Nat×Nat:=(98446995,2761237)
private def rt413:Nat×Nat:=(64210743,4303200)
private def rt414:Nat×Nat:=(62886244,4396445)
private def rt415:Nat×Nat:=(53815573,5160339)
private def rt416:Nat×Nat:=(103433756,2616679)
private def rt417:Nat×Nat:=(53350012,5205909)
private def rt418:Nat×Nat:=(68835227,4004350)
private def rt419:Nat×Nat:=(68598562,4019081)
private def rt420:Nat×Nat:=(162037648,1625572)
private def rt421:Nat×Nat:=(106206359,2547983)
private def rt422:Nat×Nat:=(108564206,2491764)
private def rt423:Nat×Nat:=(124405812,2156918)
private def rt424:Nat×Nat:=(125182086,2142014)
private def rt425:Nat×Nat:=(108236325,2499582)
private def rt426:Nat×Nat:=(124181497,2161225)
private def rt427:Nat×Nat:=(234043354,1084790)
private def rt428:Nat×Nat:=(114462607,2351128)
private def rt429:Nat×Nat:=(131088863,2036700)
private def rt430:Nat×Nat:=(83474497,3280123)
private def rt431:Nat×Nat:=(153159224,1726960)
private def rt432:Nat×Nat:=(89591669,3046773)
private def rt433:Nat×Nat:=(161926705,1626839)
private def rt434:Nat×Nat:=(161793055,1628365)
private def rt435:Nat×Nat:=(133276051,2003764)
private def rt436:Nat×Nat:=(138059704,1931727)
private def rt437:Nat×Nat:=(81167542,3374211)
private def rt438:Nat×Nat:=(114277510,2355541)
private def rt439:Nat×Nat:=(130341838,2047950)
private def rt440:Nat×Nat:=(140684578,1892200)
private def rt441:Nat×Nat:=(161981423,1626214)
private def rt442:Nat×Nat:=(92874184,2933083)
private def rt443:Nat×Nat:=(119498681,2251135)
private def rt444:Nat×Nat:=(138388999,1926769)
private def rt445:Nat×Nat:=(111311161,2426268)
private def rt446:Nat×Nat:=(98759997,2752163)
private def rt447:Nat×Nat:=(143825694,1844898)
private def rt448:Nat×Nat:=(109228229,2475932)
private def rt449:Nat×Nat:=(108114378,2502490)
private def rt450:Nat×Nat:=(155062124,1705230)
private def rt451:Nat×Nat:=(124490274,2155297)
private def rt452:Nat×Nat:=(171662053,1519447)
private def rt453:Nat×Nat:=(56837733,4878965)
private def rt454:Nat×Nat:=(104336375,2592569)
private def rt455:Nat×Nat:=(75402597,3642595)
private def rt456:Nat×Nat:=(146905923,1798514)
private def rt457:Nat×Nat:=(171145539,1523725)
private def rt458:Nat×Nat:=(94468698,2877856)
private def rt459:Nat×Nat:=(133182350,2005175)
private def rt460:Nat×Nat:=(96234066,2825386)
private def rt461:Nat×Nat:=(118203976,2275994)
private def rt462:Nat×Nat:=(131238781,2034443)
private def rt463:Nat×Nat:=(108482104,2493722)
private def rt464:Nat×Nat:=(149563651,1768020)
private def rt465:Nat×Nat:=(93032385,2927603)
private def rt466:Nat×Nat:=(136631634,1953233)
private def rt467:Nat×Nat:=(119262719,2255666)
private def rt468:Nat×Nat:=(55587630,4989249)
private def rt469:Nat×Nat:=(89919354,3035424)
private def rt470:Nat×Nat:=(74001107,3714515)
private def rt471:Nat×Nat:=(73646398,3733878)
private def rt472:Nat×Nat:=(75291518,3647864)
private def rt473:Nat×Nat:=(79002430,3471835)
private def rt474:Nat×Nat:=(115383530,2330146)
private def rt475:Nat×Nat:=(202249824,1266108)
private def rt476:Nat×Nat:=(115660304,2324832)
private def rt477:Nat×Nat:=(64363548,4292442)
private def rt478:Nat×Nat:=(244206889,1027396)
private def rt479:Nat×Nat:=(155262284,1702944)
private def rt480:Nat×Nat:=(174335675,1497303)
private def rt481:Nat×Nat:=(68563381,4021270)
private def rt482:Nat×Nat:=(103147969,2624964)
private def rt483:Nat×Nat:=(164465451,1597847)
private def rt484:Nat×Nat:=(175449628,1488077)
private def rt485:Nat×Nat:=(73860684,3722180)
private def rt486:Nat×Nat:=(73739270,3728808)
private def rt487:Nat×Nat:=(48878179,5694954)
private def rt488:Nat×Nat:=(128654712,2075339)
private def rt489:Nat×Nat:=(215676638,1188508)
private def rt490:Nat×Nat:=(59504546,4654043)
private def rt491:Nat×Nat:=(156624907,1687383)
private def rt492:Nat×Nat:=(48584195,5729854)
private def rt493:Nat×Nat:=(127880900,2090197)
private def rt494:Nat×Nat:=(175893913,1484397)
private def rt495:Nat×Nat:=(120118891,2239227)
private def rt496:Nat×Nat:=(71559633,3847791)
private def rt497:Nat×Nat:=(112010388,2409597)
private def rt498:Nat×Nat:=(195685966,1320472)
private def rt499:Nat×Nat:=(91065840,2995715)
private def rt500:Nat×Nat:=(92602738,2942484)
private def rt501:Nat×Nat:=(226805215,1125664)
private def rt502:Nat×Nat:=(95767380,2838914)
private def rt503:Nat×Nat:=(90621733,3011097)
private def rt504:Nat×Nat:=(60767639,4554184)
private def rt505:Nat×Nat:=(60700522,4559490)
private def rt506:Nat×Nat:=(180602821,1445396)
private def rt507:Nat×Nat:=(53709078,5170763)
private def rt508:Nat×Nat:=(58743076,4714243)
private def rt509:Nat×Nat:=(106892231,2531630)
private def rt510:Nat×Nat:=(52342175,5307281)
private def rt511:Nat×Nat:=(121922369,2204600)
private def rt512:Nat×Nat:=(56542007,4905054)
private def rt513:Nat×Nat:=(91126596,2993611)
private def rt514:Nat×Nat:=(44400114,6282030)
private def rt515:Nat×Nat:=(48670605,5719596)
private def rt516:Nat×Nat:=(83184534,3291949)
private def rt517:Nat×Nat:=(43448411,6422634)
private def rt518:Nat×Nat:=(48219081,5773198)
private def rt519:Nat×Nat:=(77114987,3561367)
private def rt520:Nat×Nat:=(59411482,4661400)
private def rt521:Nat×Nat:=(61821422,4471408)
private def rt522:Nat×Nat:=(86965896,3137729)
private def rt523:Nat×Nat:=(59494686,4654822)
private def rt524:Nat×Nat:=(132997272,2007962)
private def rt525:Nat×Nat:=(60772188,4553824)
private def rt526:Nat×Nat:=(103083422,2626835)
private def rt527:Nat×Nat:=(81737718,3350956)
private def rt528:Nat×Nat:=(87568080,3116861)
private def rt529:Nat×Nat:=(191134063,1358173)
private def rt530:Nat×Nat:=(128216963,2083744)
private def rt531:Nat×Nat:=(70168575,3923726)
private def rt532:Nat×Nat:=(108379115,2496178)
private def rt533:Nat×Nat:=(124279185,2159350)
private def rt534:Nat×Nat:=(108294222,2498202)
private def rt535:Nat×Nat:=(124221106,2160465)
private def rt536:Nat×Nat:=(100939969,2688970)
private def rt537:Nat×Nat:=(114547770,2349097)
private def rt538:Nat×Nat:=(128737445,2073751)
private def rt539:Nat×Nat:=(114462877,2351122)
private def rt540:Nat×Nat:=(128679366,2074866)
private def rt541:Nat×Nat:=(215778519,1187933)
private def rt542:Nat×Nat:=(46315107,6016716)
private def rt543:Nat×Nat:=(63882653,4326297)
private def rt544:Nat×Nat:=(127453493,2098403)
private def rt545:Nat×Nat:=(56532668,4905878)
private def rt546:Nat×Nat:=(127194503,2103375)
private def rt547:Nat×Nat:=(50796821,5474252)
private def rt548:Nat×Nat:=(116099002,2316409)
private def rt549:Nat×Nat:=(128791490,2072713)
private def rt550:Nat×Nat:=(127560707,2096344)
private def rt551:Nat×Nat:=(58907143,4701273)
private def rt552:Nat×Nat:=(127200748,2103255)
private def rt553:Nat×Nat:=(50935126,5459309)
private def rt554:Nat×Nat:=(94836314,2865904)
private def rt555:Nat×Nat:=(105053875,2575462)
private def rt556:Nat×Nat:=(99318028,2735987)
private def rt557:Nat×Nat:=(89272338,3057834)
private def rt558:Nat×Nat:=(140991564,1887577)
private def rt559:Nat×Nat:=(107428350,2518847)
private def rt560:Nat×Nat:=(99456333,2731978)
private def rt561:Nat×Nat:=(89166336,3061505)
private def rt562:Nat×Nat:=(118222573,2275637)
private def rt563:Nat×Nat:=(89283094,3057461)
private def rt564:Nat×Nat:=(166943544,1569548)
private def rt565:Nat×Nat:=(119743200,2246441)
private def rt566:Nat×Nat:=(119440391,2252255)
private def rt567:Nat×Nat:=(80568298,3398650)
private def rt568:Nat×Nat:=(162934858,1615326)
private def rt569:Nat×Nat:=(119311755,2254724)
private def rt570:Nat×Nat:=(122811753,2187524)
private def rt571:Nat×Nat:=(134591557,1983954)
private def rt572:Nat×Nat:=(109702873,2464615)
private def rt573:Nat×Nat:=(130383606,2047321)
private def rt574:Nat×Nat:=(119658307,2248071)
private def rt575:Nat×Nat:=(144289816,1837909)
private def rt576:Nat×Nat:=(183765326,1419203)
private def rt577:Nat×Nat:=(169808888,1536827)
private def rt578:Nat×Nat:=(85333227,3204316)
private def rt579:Nat×Nat:=(121240425,2217694)
private def rt580:Nat×Nat:=(124172280,2161402)
private def rt581:Nat×Nat:=(134741688,1981693)
private def rt582:Nat×Nat:=(118381930,2272577)
private def rt583:Nat×Nat:=(135220954,1974476)
private def rt584:Nat×Nat:=(191012077,1359183)
private def rt585:Nat×Nat:=(189562747,1371187)
private def rt586:Nat×Nat:=(133528009,1999970)
private def rt587:Nat×Nat:=(178468262,1463076)
private def rt588:Nat×Nat:=(232745303,1092120)
private def rt589:Nat×Nat:=(121382672,2214963)
private def rt590:Nat×Nat:=(144834631,1829705)
private def rt591:Nat×Nat:=(62607874,4416042)
private def rt592:Nat×Nat:=(118333976,2273498)
private def rt593:Nat×Nat:=(167101879,1567740)
private def rt594:Nat×Nat:=(119928291,2242887)
private def rt595:Nat×Nat:=(120099344,2239603)
private def rt596:Nat×Nat:=(123399406,2176241)
private def rt597:Nat×Nat:=(134993591,1977900)
private def rt598:Nat×Nat:=(205352676,1246808)
private def rt599:Nat×Nat:=(132347381,2017748)
private def rt600:Nat×Nat:=(119600410,2249182)
private def rt601:Nat×Nat:=(122545389,2192638)
private def rt602:Nat×Nat:=(63207591,4373822)
private def rt603:Nat×Nat:=(189197927,1374209)
private def rt604:Nat×Nat:=(115263972,2332442)
private def rt605:Nat×Nat:=(93996495,2894211)
private def rt606:Nat×Nat:=(113643715,2370653)
private def rt607:Nat×Nat:=(87802404,3108745)
private def rt608:Nat×Nat:=(109614117,2466731)
private def rt609:Nat×Nat:=(130835024,2040523)
private def rt610:Nat×Nat:=(86182147,3169693)
private def rt611:Nat×Nat:=(81012517,3380533)
private def rt612:Nat×Nat:=(80964927,3382474)
private def rt613:Nat×Nat:=(78816021,3480678)
private def rt614:Nat×Nat:=(89431776,3052311)
private def rt615:Nat×Nat:=(107631182,2514011)
private def rt616:Nat×Nat:=(95444821,2848265)
private def rt617:Nat×Nat:=(87749088,3110592)
private def rt618:Nat×Nat:=(158715518,1663509)
private def rt619:Nat×Nat:=(138798763,1920598)
private def rt620:Nat×Nat:=(138794517,1920662)
private def rt621:Nat×Nat:=(133456112,2001052)
private def rt622:Nat×Nat:=(109709724,2464452)
private def rt623:Nat×Nat:=(121370446,2215197)
private def rt624:Nat×Nat:=(188894684,1376720)
private def rt625:Nat×Nat:=(153582205,1722130)
private def rt626:Nat×Nat:=(232975960,1090818)
private def rt627:Nat×Nat:=(186315465,1398082)
private def rt628:Nat×Nat:=(147870457,1787356)
private def rt629:Nat×Nat:=(150105423,1761833)
private def rt630:Nat×Nat:=(203861321,1255230)
private def rt631:Nat×Nat:=(132568528,2014418)
private def rt632:Nat×Nat:=(148541124,1779697)
private def rt633:Nat×Nat:=(133030864,2007456)
private def rt634:Nat×Nat:=(208897091,1226793)
private def rt635:Nat×Nat:=(90815138,3004398)
private def rt636:Nat×Nat:=(94971419,2861988)
private def rt637:Nat×Nat:=(90700152,3008381)
private def rt638:Nat×Nat:=(172575100,1511885)
private def rt639:Nat×Nat:=(249820348,995696)
private def rt640:Nat×Nat:=(167683166,1561102)
private def rt641:Nat×Nat:=(176812282,1476791)
private def rt642:Nat×Nat:=(144860410,1829317)
private def rt643:Nat×Nat:=(148187903,1783731)
private def rt644:Nat×Nat:=(46410719,6004297)
private def rt645:Nat×Nat:=(89850043,3037825)
private def rt646:Nat×Nat:=(122159987,2200038)
private def rt647:Nat×Nat:=(248713174,1001949)
private def rt648:Nat×Nat:=(106969891,2529778)
private def rt649:Nat×Nat:=(150950157,1752187)
private def rt650:Nat×Nat:=(108735259,2487686)
private def rt651:Nat×Nat:=(199182985,1291509)
private def rt652:Nat×Nat:=(109862263,2460815)
private def rt653:Nat×Nat:=(236636540,1070146)
private def rt654:Nat×Nat:=(183216945,1423745)
private def rt655:Nat×Nat:=(140299182,1898004)
private def rt656:Nat×Nat:=(106094956,2550639)
private def rt657:Nat×Nat:=(161838369,1627848)
private def rt658:Nat×Nat:=(107953642,2506322)
private def rt659:Nat×Nat:=(80556919,3399115)
private def rt660:Nat×Nat:=(183605220,1420529)
private def rt661:Nat×Nat:=(186425666,1397169)
private def rt662:Nat×Nat:=(191343856,1356435)
private def rt663:Nat×Nat:=(112263611,2403559)
private def rt664:Nat×Nat:=(161530314,1631366)
private def rt665:Nat×Nat:=(185950406,1401106)
private def rt666:Nat×Nat:=(114149419,2358595)
private def rt667:Nat×Nat:=(128224045,2083608)
private def rt668:Nat×Nat:=(181187546,1440553)
private def rt669:Nat×Nat:=(77105471,3561818)
private def rt670:Nat×Nat:=(85263623,3207155)
private def rt671:Nat×Nat:=(274485910,907213)
private def rt672:Nat×Nat:=(92470357,2947069)
private def rt673:Nat×Nat:=(210691599,1216659)
private def rt674:Nat×Nat:=(112131267,2406714)
private def rt675:Nat×Nat:=(114341002,2354027)
private def rt676:Nat×Nat:=(128595988,2076467)
private def rt677:Nat×Nat:=(242822054,1035216)
private def rt678:Nat×Nat:=(113962438,2363054)
private def rt679:Nat×Nat:=(128336998,2081439)
private def rt680:Nat×Nat:=(114497717,2350291)
private def rt681:Nat×Nat:=(128703202,2074408)
private def rt682:Nat×Nat:=(113971566,2362836)
private def rt683:Nat×Nat:=(128343243,2081320)
private def rt684:Nat×Nat:=(48030656,5795567)
private def rt685:Nat×Nat:=(88367410,3089176)
private def rt686:Nat×Nat:=(51960044,5348569)
private def rt687:Nat×Nat:=(89904308,3035945)
private def rt688:Nat×Nat:=(165826293,1582307)
private def rt689:Nat×Nat:=(241697525,1041567)
private def rt690:Nat×Nat:=(58775993,4711641)
private def rt691:Nat×Nat:=(92570223,2943610)
private def rt692:Nat×Nat:=(46895207,5941371)
private def rt693:Nat×Nat:=(87923303,3104558)
private def rt694:Nat×Nat:=(165442029,1586695)
private def rt695:Nat×Nat:=(117182502,2295606)
private def rt696:Nat×Nat:=(129699505,2057622)
private def rt697:Nat×Nat:=(129439537,2061537)
private def rt698:Nat×Nat:=(194349380,1331542)
private def rt699:Nat×Nat:=(94901972,2864001)
private def rt700:Nat×Nat:=(115362711,2330546)
private def rt701:Nat×Nat:=(82932911,3302211)
private def rt702:Nat×Nat:=(108979766,2481856)
private def rt703:Nat×Nat:=(112035321,2409002)
private def rt704:Nat×Nat:=(126780521,2111324)
private def rt705:Nat×Nat:=(95180948,2855914)
private def rt706:Nat×Nat:=(68438236,4029060)
private def rt707:Nat×Nat:=(222154846,1151925)
private def rt708:Nat×Nat:=(123348633,2177216)
private def rt709:Nat×Nat:=(182940302,1426037)
private def rt710:Nat×Nat:=(131088847,2036700)
private def rt711:Nat×Nat:=(149563612,1768021)
private def rt712:Nat×Nat:=(158715479,1663510)
private def rt713:Nat×Nat:=(120692875,2228207)
private def rt714:Nat×Nat:=(120587449,2230231)
private def rt715:Nat×Nat:=(123742187,2169660)
private def rt716:Nat×Nat:=(134371232,1987272)
private def rt717:Nat×Nat:=(130485056,2045793)
private def rt718:Nat×Nat:=(133151404,2005641)
private def rt719:Nat×Nat:=(112675282,2393743)
private def rt720:Nat×Nat:=(127594950,2095687)
private def rt721:Nat×Nat:=(187336659,1389624)
private def rt722:Nat×Nat:=(113915041,2364184)
private def rt723:Nat×Nat:=(113808904,2366714)
private def rt724:Nat×Nat:=(128376795,2080675)
private def rt725:Nat×Nat:=(83233318,3289959)
private def rt726:Nat×Nat:=(113809080,2366710)
private def rt727:Nat×Nat:=(116472368,2309241)
private def rt728:Nat×Nat:=(129137463,2066086)
private def rt729:Nat×Nat:=(121098482,2220419)
private def rt730:Nat×Nat:=(128687639,2074707)
private def rt731:Nat×Nat:=(127536871,2096802)
private def rt732:Nat×Nat:=(136797060,1950741)
private def rt733:Nat×Nat:=(168045148,1556969)
private def rt734:Nat×Nat:=(185158283,1407666)
private def rt735:Nat×Nat:=(83479463,3279920)
private def rt736:Nat×Nat:=(130289141,2048743)
private def rt737:Nat×Nat:=(173165112,1506998)
private def rt738:Nat×Nat:=(126109525,2124207)
private def rt739:Nat×Nat:=(61542040,4492960)
private def rt740:Nat×Nat:=(82971976,3300618)
private def rt741:Nat×Nat:=(109649291,2465893)
private def rt742:Nat×Nat:=(174436514,1496468)
private def rt743:Nat×Nat:=(123881067,2166993)
private def rt744:Nat×Nat:=(70784794,3890088)
private def rt745:Nat×Nat:=(71070024,3874517)
private def rt746:Nat×Nat:=(108589931,2491151)
private def rt747:Nat×Nat:=(159657572,1652752)
private def rt748:Nat×Nat:=(120936692,2223525)
private def rt749:Nat×Nat:=(180993739,1442159)
private def rt750:Nat×Nat:=(134267551,1988833)
private def rt751:Nat×Nat:=(136776653,1951049)
private def rt752:Nat×Nat:=(154184679,1715250)
private def rt753:Nat×Nat:=(93795917,2901158)
private def rt754:Nat×Nat:=(132226133,2019574)
private def rt755:Nat×Nat:=(69751277,3947332)
private def rt756:Nat×Nat:=(95013735,2860761)
private def rt757:Nat×Nat:=(115390895,2330005)
private def rt758:Nat×Nat:=(129519341,2060335)
private def rt759:Nat×Nat:=(83229427,3290118)
private def rt760:Nat×Nat:=(94907185,2863850)
private def rt761:Nat×Nat:=(105892682,2555462)
private def rt762:Nat×Nat:=(117616323,2287277)
private def rt763:Nat×Nat:=(130836747,2040497)
private def rt764:Nat×Nat:=(105956950,2553930)
private def rt765:Nat×Nat:=(82385361,3324543)
private def rt766:Nat×Nat:=(109221597,2476090)
private def rt767:Nat×Nat:=(125061136,2144336)
private def rt768:Nat×Nat:=(83225181,3290291)
private def rt769:Nat×Nat:=(157909969,1672708)
private def rt770:Nat×Nat:=(82278168,3328914)
private def rt771:Nat×Nat:=(111447668,2423014)
private def rt772:Nat×Nat:=(126378487,2119043)
private def rt773:Nat×Nat:=(93328575,2917345)
private def rt774:Nat×Nat:=(143825749,1844898)
private def rt775:Nat×Nat:=(92994076,2928930)
private def rt776:Nat×Nat:=(155163640,1704071)
private def rt777:Nat×Nat:=(101462367,2673826)
private def rt778:Nat×Nat:=(177559161,1470605)
private def rt779:Nat×Nat:=(52333190,5308252)
private def rt780:Nat×Nat:=(118791500,2264713)
private def rt781:Nat×Nat:=(174281864,1497749)
private def rt782:Nat×Nat:=(119081534,2259145)
private def rt783:Nat×Nat:=(249263580,998841)
private def rt784:Nat×Nat:=(125044292,2144659)
private def rt785:Nat×Nat:=(112375014,2400903)

namespace p_27_25_25_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![406923705223,0,11849165900,0],
![0,45384504481,3684440073,0],
vx0,
vx16,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114738,479581674134,103186933895,72832333],
![16907999857001,270653930373,0,1418745599],
vx0,
![15021219562310,584682347285,1432322207,0],
![24615451164690,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901908,249721334]
    | 3 => ![585363818747,51513487353,11046669504,249721334]
    | 4 => ![585363818747,51513487353,11046669504,249721334]
    | 5 => ![1582229779038,95737736321,16617081510,456013509]
    | 7 => vx17
    | 9 => vx17
    | 10 => vx17
    | 12 => ![1338519965038,95737738081,17742282185,456013509]
    | 13 => vx17
    | 15 => ![1963380459038,95737736321,16617081510,456013509]
    | 16 => ![2571135473608,131612650430,36226437685,346211049]
    | 17 => ![1472091219038,95737736321,16617081510,456013509]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt2,rt0,rt0,rt0,rt173,rt2,rt0,rt1,rt4,rt1,rt1,rt0,rt0,rt4,(189079604,1375189),rt1,rt527,rt245,rt246,(152035357,1739794),rt249,rt250] [rt7,rt7,rt7,rt7,rt7,rt7,rt218,rt218,rt312,rt312,rt219,rt25,rt25,rt25,rt219,rt25,rt25,rt25,rt219,rt25,rt1,rt648,rt648,rt249,rt250],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt5,rt0,rt251,rt4,rt2,rt90,rt4,rt0,rt625,rt0,rt0,rt1,rt2,rt2,rt1,rt0,rt1,rt313,rt129,rt130,rt649,rt135,rt136] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt0,rt421,rt421,rt135,rt136],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,(309968292,782537),rt0,rt2,rt163,rt1,rt90,rt0,rt0,rt625,rt1,rt0,rt4,rt2,rt2,rt1,rt0,rt1,rt313,rt129,rt130,rt649,rt135,rt136] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt0,rt421,rt421,rt135,rt136],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt1,rt1,rt2,rt2,rt38,rt2,rt14,rt2,rt2,rt109,rt0,rt2,rt0,rt0,rt0,rt626,rt2,rt5,rt78,rt351,rt352,rt220,rt422,rt423] [rt3,rt3,rt3,rt3,rt3,rt3,rt221,rt221,rt1,rt1,rt222,rt8,rt8,rt8,rt222,rt8,rt8,rt8,rt222,rt8,rt0,rt35,rt35,rt422,rt423],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt2,rt1,rt1,rt38,rt0,rt14,rt0,rt5,rt109,rt2,rt0,rt2,rt1,rt2,rt2,rt0,rt0,rt78,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt14,rt1,rt2,rt109,rt56,rt4,rt5,rt0,rt0,rt2,rt1,rt1,rt78,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt4,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt1,rt14,rt2,rt0,rt109,rt0,rt2,rt0,rt2,rt2,rt4,rt0,rt0,rt78,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt0,rt1,rt0,rt0,rt1,rt4,rt176,rt4,rt0,rt4,rt2,rt0,rt1,rt2,rt0,rt0,rt360,rt1,rt528,rt50,rt51,(154544460,1711141),rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt94,rt94,rt94,rt27,rt94,rt94,rt94,rt27,rt94,rt0,rt650,rt650,rt35,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt2,rt0,rt2,rt83,rt11,rt14,rt20,rt11,rt109,rt4,rt2,rt11,rt23,rt2,rt11,rt0,rt2,rt78,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt4,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt4,rt0,rt0,rt0,rt4,rt0,rt1,rt14,rt2,rt56,rt1,rt5,rt1,rt2,rt5,rt0,rt0,rt1,rt0,rt78,rt353,rt354,rt220,rt35,rt424] [rt3,rt3,rt3,rt3,rt3,rt3,rt223,rt223,rt0,rt1,rt224,rt8,rt8,rt8,rt224,rt8,rt8,rt8,rt224,rt8,rt1,rt35,rt35,rt35,rt424],
quote90 0 131611853388 0 250671290 990891 0 0 [rt1,rt2,rt0,rt2,rt0,rt0,rt4,(248126230,1005263),rt2,rt1,rt2,rt5,rt1,rt0,rt0,rt2,rt4,rt0,rt0,(136210594,1959573),(56984424,4866024),(90465681,3016502),(175477818,1487844),(111508167,2421571),(126419876,2118248)] [rt529,rt529,rt529,rt529,rt529,rt529,(115973632,2318816),(115973632,2318816),(221384116,1156278),rt2,(134328332,1987918),rt467,rt467,rt467,(134328332,1987918),rt467,rt467,rt467,(134328332,1987918),rt467,rt2,(123463670,2175007),(123463670,2175007),(111508167,2421571),(126419876,2118248)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt2,rt1,rt1,rt38,rt2,rt14,rt2,rt0,rt1,rt0,rt2,rt1,rt2,rt0,rt0,rt2,rt2,rt78,rt355,rt356,rt220,rt425,rt426] [rt3,rt3,rt3,rt3,rt3,rt3,rt225,rt225,rt314,rt314,rt226,rt8,rt8,rt8,rt226,rt8,rt8,rt8,rt226,rt8,rt1,rt35,rt35,rt425,rt426],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt14,rt1,rt0,rt109,rt1,rt2,rt0,rt0,rt2,rt2,rt1,rt0,rt78,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt11,rt11,rt11,rt1,rt23,rt2,rt14,rt1,rt2,rt109,rt2,rt20,rt0,rt0,rt1,rt1,rt0,rt2,rt78,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt1,rt35,rt35,rt35,rt71]]
private theorem success : checkAll p_27_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_25_0_0 lg mn ≤ 86484036030849012 := by decide +kernel
theorem cert : Cert p_27_25_25_0_0 vx1 86484036030849012 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_25_0_0 86484036030849012 ≤ 89314182404828428 := by decide +kernel
end p_27_25_25_0_0_v

namespace p_27_25_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![406923705222,0,11849165900,0],
vx44,
![0,0,3684440073,0],
vx16,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx54,
![16907999857001,270653930373,0,1247370939],
vx33,
vx55,
vx56] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx57
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901818,249721334]
    | 3 => vx18
    | 4 => vx18
    | 5 => ![1582229779038,95737736321,16617081507,456014154]
    | 7 => vx57
    | 9 => vx58
    | 10 => vx58
    | 12 => ![1338519965038,95737738081,17742281997,456014154]
    | 13 => vx57
    | 15 => ![1963380459039,95737736321,16617081500,456014154]
    | 16 => ![2435646487083,137668709938,38608233268,367945784]
    | 17 => ![1472091219039,95737736321,16617081507,456014154]
    | 18 => vx58
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt2,rt0,rt2,rt0,rt0,rt173,rt0,rt0,rt4,rt0,rt11,rt0,rt1,rt0,rt0,rt0,rt1,rt527,rt245,rt246,rt275,rt145,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt218,rt218,rt312,rt312,rt219,rt25,rt25,rt25,rt219,rt25,rt25,rt25,rt219,rt25,rt1,rt361,rt361,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt5,rt2,rt0,rt2,rt1,rt2,rt90,rt1,rt4,rt1,rt2,rt4,rt2,rt1,rt1,rt0,rt0,rt0,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt0,rt209,rt209,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt1,rt5,rt0,rt2,rt163,rt0,rt90,rt0,rt4,rt625,rt1,rt0,rt0,rt2,rt0,rt0,rt4,rt0,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt1,rt209,rt209,rt72,rt73],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt4,rt1,rt1,rt0,rt38,rt2,rt14,rt1,rt4,rt109,rt0,rt0,rt0,rt0,rt1,rt2,rt0,(318323584,753179),rt78,rt351,rt352,rt48,rt19,rt227] [rt3,rt3,rt3,rt3,rt3,rt3,rt221,rt221,rt1,rt1,rt222,rt8,rt8,rt8,rt222,rt8,rt8,rt8,rt222,rt8,rt651,rt52,rt52,rt19,rt227],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt2,rt38,rt0,rt14,rt1,rt4,rt109,rt1,rt0,rt1,rt1,rt1,rt2,rt1,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt1,rt2,rt4,rt2,rt0,rt0,rt14,rt4,rt2,rt1,rt4,rt2,rt1,rt0,rt1,rt2,rt360,rt11,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt2,rt0,rt0,rt0,rt38,rt427,rt14,rt5,rt2,rt1,rt0,rt0,rt5,rt2,rt0,rt2,rt0,rt1,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt1,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt20,rt4,rt20,rt5,rt0,rt23,rt1,rt176,rt0,rt4,rt11,rt4,rt1,rt0,rt1,rt0,rt1,rt11,rt4,rt528,rt50,rt51,rt388,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt94,rt94,rt94,rt27,rt94,rt94,rt94,rt27,rt94,rt0,rt428,rt428,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt4,rt0,rt1,rt0,rt0,rt14,rt0,rt5,rt109,rt0,rt2,rt2,rt0,rt0,rt1,rt0,rt1,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt2,rt1,rt1,rt14,rt0,rt2,rt1,rt2,rt0,rt2,rt2,rt2,rt2,rt0,rt2,rt78,rt353,rt354,rt48,rt19,rt228] [rt3,rt3,rt3,rt3,rt3,rt3,rt223,rt223,rt1,rt0,rt224,rt8,rt8,rt8,rt224,rt8,rt8,rt8,rt224,rt8,rt2,rt52,rt52,rt19,rt228],
quote90 0 137667916807 0 202924386 1260521 0 0 [rt1,rt0,rt11,rt0,rt0,rt2,rt2,rt5,rt0,rt1,rt0,rt0,rt2,rt2,rt0,rt1,rt4,rt2,rt0,(142478477,1865186),rt468,rt469,rt627,rt315,rt316] [rt104,rt104,rt104,rt104,rt104,rt104,rt652,rt652,rt1,rt1,rt530,rt276,rt276,rt276,rt530,rt276,rt276,rt276,rt530,rt276,rt653,rt429,rt429,rt315,rt316],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt4,rt38,rt2,rt14,rt0,rt0,rt109,rt1,rt2,rt5,rt1,rt4,rt0,rt0,rt1,rt78,rt355,rt356,rt48,rt19,rt229] [rt3,rt3,rt3,rt3,rt3,rt3,rt225,rt225,rt314,rt314,rt226,rt8,rt8,rt8,rt226,rt8,rt8,rt8,rt226,rt8,rt0,rt52,rt52,rt19,rt229],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt1,rt0,rt0,rt14,rt4,rt0,rt4,rt0,rt2,rt2,rt2,rt0,rt0,rt1,rt4,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt4,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt1,rt20,rt1,rt11,rt1,rt14,rt1,rt2,rt109,rt1,rt20,rt0,rt0,rt0,rt2,rt0,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt52,rt52,rt19,rt28]]
private theorem success : checkAll p_27_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_8_0_0 lg mn ≤ 89279938657781061 := by decide +kernel
theorem cert : Cert p_27_25_8_0_0 vx1 89279938657781061 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_8_0_0 89279938657781061 ≤ 92174985905533877 := by decide +kernel
end p_27_25_8_0_0_v

namespace p_27_25_9_0_0_v
private def lg : Ledger := ⟨vx1,vx34,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![406923705223,0,15533605972,0],
vx0,
vx44,
vx16,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114738,750235604506,110374780227,72832333],
![16907999857001,0,0,1247365186],
vx33,
![0,584682347285,0,5754],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901819,249721334]
    | 3 => ![585363818748,51513487354,11046669221,249721334]
    | 4 => ![585363818748,51513487354,11046669221,249721334]
    | 5 => ![1582229779037,95737736321,16617081508,456014153]
    | 7 => vx20
    | 9 => vx20
    | 10 => vx20
    | 12 => ![1338519965037,95737738081,17742281998,456014153]
    | 13 => vx20
    | 15 => ![1963380459038,95737736321,16617081508,456014153]
    | 16 => ![2435646487082,224854215036,38608233269,367945783]
    | 17 => ![1472091219038,95737736321,16617081508,456014153]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt1,rt2,rt0,rt0,rt2,rt173,rt2,rt0,(158471145,1666300),rt2,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt527,rt245,rt246,rt275,rt145,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt218,rt218,rt312,rt312,rt219,rt25,rt25,rt25,rt219,rt25,rt25,rt25,rt219,rt25,rt1,rt361,rt361,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,(264881988,940959),rt5,rt2,rt2,rt1,rt4,rt90,rt0,rt2,rt4,rt0,rt1,rt2,rt2,rt0,rt2,rt654,rt0,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt0,rt209,rt209,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt0,rt2,rt0,rt0,rt1,rt2,rt90,rt0,rt0,rt625,rt4,rt2,rt0,rt4,rt0,rt2,rt0,rt0,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt389,rt209,rt209,rt72,rt73],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt2,rt0,rt1,rt38,rt0,rt14,rt2,rt0,rt109,rt2,rt2,rt2,rt0,rt0,rt0,rt4,rt2,rt78,rt351,rt352,rt48,rt19,rt227] [rt3,rt3,rt3,rt3,rt3,rt3,rt221,rt221,rt628,rt628,rt222,rt8,rt8,rt8,rt222,rt8,rt8,rt8,rt222,rt8,rt651,rt52,rt52,rt19,rt227],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt0,rt38,rt0,rt14,rt1,rt1,rt109,rt2,rt0,rt2,rt2,rt2,rt626,rt360,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt1,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt1,rt2,rt4,rt1,rt0,rt1,rt14,rt1,rt0,rt109,rt1,rt0,rt2,rt5,rt4,rt11,rt0,rt4,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt4,rt0,rt2,rt14,rt0,rt0,rt109,rt0,rt1,rt56,rt5,rt4,rt1,rt1,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt11,rt11,rt11,rt0,rt5,rt1,rt0,rt176,rt0,rt20,rt4,rt1,rt1,rt0,rt4,rt1,rt23,rt4,rt4,rt528,rt50,rt51,rt388,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt94,rt94,rt94,rt27,rt94,rt94,rt94,rt27,rt94,rt1,rt428,rt428,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt0,rt2,rt1,rt38,rt11,rt14,rt0,rt0,rt109,rt4,rt0,rt2,rt0,rt2,rt0,rt360,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt0,rt0,rt1,rt2,rt38,rt2,rt14,rt5,rt5,rt109,rt5,rt4,rt0,rt5,rt1,rt4,rt1,rt0,rt78,rt353,rt354,rt48,rt19,rt228] [rt3,rt3,rt3,rt3,rt3,rt3,rt223,rt223,(176204584,1481824),rt0,rt224,rt8,rt8,rt8,rt224,rt8,rt8,rt8,rt224,rt8,rt4,rt52,rt52,rt19,rt228],
quote90 0 224853434217 0 250671290 990891 0 0 [rt4,rt1,rt11,rt4,rt1,rt1,rt0,rt2,rt0,rt2,rt2,rt1,rt0,rt4,rt2,rt0,rt1,rt1,rt2,(142478477,1865186),rt468,rt469,rt627,rt315,rt316] [rt104,rt104,rt104,rt104,rt0,rt104,rt652,rt652,rt0,rt0,rt530,rt276,rt276,rt276,rt530,rt276,rt276,rt276,rt530,rt276,rt653,rt429,rt429,rt315,rt316],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt14,rt1,rt0,rt109,rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt1,rt78,rt355,rt356,rt48,rt19,rt229] [rt3,rt3,rt3,rt3,rt3,rt3,rt225,rt225,rt314,rt314,rt226,rt8,rt8,rt8,rt226,rt8,rt8,rt8,rt226,rt8,rt0,rt52,rt52,rt19,rt229],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt1,rt1,rt1,rt38,rt1,rt14,rt1,rt0,rt109,rt0,rt1,rt1,rt2,rt0,rt1,rt360,rt1,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt11,rt20,rt4,rt11,rt1,rt4,rt0,rt14,rt0,rt0,rt109,rt1,rt20,rt0,rt1,rt1,rt0,rt360,rt1,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt52,rt52,rt19,rt28]]
private theorem success : checkAll p_27_25_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_25_9_0_0 lg mn ≤ 87210772854279235 := by decide +kernel
theorem cert : Cert p_27_25_9_0_0 vx1 87210772854279235 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_25_9_0_0 87210772854279235 ≤ 90040919228258651 := by decide +kernel
end p_27_25_9_0_0_v

namespace p_27_26_24_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,13098327588,1185776353],
vx0,
![500832302444,35427440206,0,0],
![0,0,3070847385,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2574222148606,750369135573,53540898710,62358278],
![16907999857001,0,49978433477,1414680347],
![15021219562310,0,0,0],
![0,377368402134,1572132407,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![635935335965,51513253241,12004901499,249721349]
    | 3 => ![585363811677,51513487353,11046669337,249721349]
    | 4 => ![585363811677,51513487353,11046669337,249721349]
    | 5 => ![1240277826966,87647904617,15551151505,488400352]
    | 7 => vx21
    | 9 => vx21
    | 10 => vx21
    | 12 => ![1032521267967,87647904617,15947328817,488400352]
    | 13 => vx21
    | 15 => ![1624869515967,87951001085,15793385253,482624842]
    | 16 => ![2035814853767,124628721605,33816065008,399026782]
    | 17 => ![1211761180968,87647904617,15551151505,488400352]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt4,rt2,rt0,rt0,rt357,rt2,rt629,rt1,rt0,(156061918,1693813),rt1,rt1,rt1,rt0,rt2,rt1,rt1,rt0,(80495064,3401637),rt245,rt246,(151877022,1741602),rt249,rt250] [rt13,rt13,rt13,rt13,rt13,rt13,rt362,rt362,(144860086,1829322),(144860086,1829322),(72449645,3799206),rt191,rt191,rt191,(72449645,3799206),rt191,rt191,rt191,(72449645,3799206),rt191,rt0,(106858488,2532434),(106858488,2532434),rt249,rt250],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt390,rt5,rt0,rt391,rt1,rt1,rt363,rt0,rt4,(151172978,1749642),rt1,rt1,rt2,rt11,rt2,rt0,(180342839,1447550),rt2,(77973401,3520648),rt129,rt130,(150791821,1753995),rt135,rt136] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt655,rt655,rt531,rt191,rt191,rt191,rt531,rt191,rt191,rt191,rt531,rt191,rt0,rt656,rt656,rt135,rt136],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt2,rt0,rt2,rt252,rt0,rt363,rt1,rt0,rt1,rt1,rt0,rt0,rt2,rt56,rt2,rt1,rt1,(77973401,3520648),rt129,rt130,(150791821,1753995),rt135,rt136] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt655,rt655,rt531,rt191,rt191,rt191,rt531,rt191,rt191,rt191,rt531,rt191,rt0,rt656,rt656,rt135,rt136],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt0,rt0,rt2,rt105,rt0,rt1,rt2,rt1,rt657,rt1,rt0,rt4,rt4,rt1,(229857402,1108429),rt0,rt2,rt430,(46148551,6038348),(86227456,3167845),rt431,rt532,rt533] [rt6,rt6,rt6,rt6,rt6,rt6,rt364,rt364,(171553699,1520345),rt4,(85800063,3185276),rt74,rt74,rt74,(85800063,3185276),rt74,rt74,rt74,(85800063,3185276),rt74,(196454382,1314108),rt69,rt69,rt532,rt533],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt2,rt0,rt0,rt2,rt105,rt4,rt148,rt2,rt2,rt657,rt1,rt0,rt1,rt0,rt0,(229857402,1108429),rt0,rt1,rt430,rt192,rt193,rt431,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt1,rt1,rt194,rt74,rt74,rt74,rt194,rt74,rt74,rt74,rt194,rt74,rt0,rt69,rt69,rt69,rt95],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt2,rt5,rt2,rt1,rt0,rt2,rt148,rt1,rt0,rt1,rt2,rt2,rt0,rt1,rt0,rt0,rt0,rt5,rt430,rt192,rt193,rt431,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt317,rt317,rt194,rt74,rt74,rt74,rt194,rt74,rt74,rt74,rt194,rt74,rt0,rt69,rt69,rt69,rt95],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt5,rt1,rt2,rt1,rt2,rt1,rt5,rt4,rt2,rt2,rt657,rt1,rt1,rt5,rt5,rt0,rt4,rt1,rt4,rt430,rt192,rt193,rt431,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt317,rt317,rt194,rt74,rt74,rt74,rt194,rt74,rt74,rt74,rt194,rt74,rt1,rt69,rt69,rt69,rt95],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt23,rt1,rt4,rt0,rt2,rt4,rt0,rt148,rt2,rt11,rt11,rt0,rt0,rt1,rt4,rt1,rt23,rt11,rt11,(84517069,3237602),rt192,rt193,rt1,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt317,rt317,rt194,rt470,rt470,rt470,rt194,rt470,rt470,rt470,rt194,rt470,rt0,(108076306,2503398),(108076306,2503398),rt69,rt95],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt2,rt1,rt0,rt0,rt0,rt148,rt2,rt1,rt4,rt0,rt2,rt2,rt2,rt5,rt0,(196432991,1314285),rt0,rt430,rt192,rt193,rt431,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt317,rt317,rt194,rt74,rt74,rt74,rt194,rt74,rt74,rt74,rt194,rt74,rt0,rt69,rt69,rt69,rt95],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt2,rt0,rt0,rt0,rt1,rt0,rt1,rt1,rt1,rt5,rt4,rt5,rt1,rt0,rt5,rt0,rt0,rt0,rt4,(84111953,3254125),(50113415,5548315),(87778230,3109583),(153433554,1723827),rt658,(125062467,2144311)] [rt318,rt318,rt318,rt318,rt318,rt318,rt659,rt659,rt1,(191392507,1356032),(103147460,2624979),rt471,rt471,rt471,(103147460,2624979),rt471,rt471,rt471,(103147460,2624979),rt471,rt0,rt658,rt658,rt658,(125062467,2144311)],
quote90 0 124627940119 0 273263716 911507 0 0 [rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt2,rt2,rt4,rt2,rt1,rt0,rt0,(131540057,2029906),(54349964,5108031),(89435267,3052191),(173844290,1501373),(110747420,2439710),(125899423,2128241)] [rt660,rt660,rt660,rt660,rt0,rt0,(99093015,2742510),(99093015,2742510),rt0,rt1,(121683556,2209186),rt11,rt11,rt11,(121683556,2209186),rt11,rt11,rt11,(121683556,2209186),rt11,(231367795,1099899),(122314343,2197075),(122314343,2197075),(110747420,2439710),(125899423,2128241)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt5,rt2,rt1,rt0,rt0,rt661,rt2,rt2,rt1,rt0,rt0,rt4,rt2,rt5,rt0,rt1,rt4,rt430,(45854567,6076532),(86112470,3172535),rt431,rt534,rt535] [rt6,rt6,rt6,rt6,rt6,rt6,rt365,rt365,(168981863,1546272),(168981863,1546272),(84513797,3237736),rt74,rt74,rt74,(84513797,3237736),rt74,rt74,rt74,(84513797,3237736),rt74,(195202889,1324473),rt69,rt69,rt534,rt535],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt4,rt2,rt4,rt1,rt0,rt2,rt148,rt1,rt2,rt657,rt0,rt1,rt1,rt1,rt5,rt0,(196432991,1314285),rt2,rt430,rt192,rt193,rt431,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt317,rt317,rt194,rt74,rt74,rt74,rt194,rt74,rt74,rt74,rt194,rt74,rt1,rt69,rt69,rt69,rt95],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt20,rt20,rt20,rt1,rt1,rt11,rt2,rt2,rt1,rt0,rt1,rt0,rt1,rt0,rt0,(196432991,1314285),rt1,rt430,rt192,rt193,rt431,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt317,rt317,rt194,rt74,rt74,rt74,rt194,rt74,rt74,rt74,rt194,rt74,rt0,rt69,rt69,rt69,rt95]]
private theorem success : checkAll p_27_26_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_26_24_0_0 lg mn ≤ 84874615390226094 := by decide +kernel
theorem cert : Cert p_27_26_24_0_0 vx1 84874615390226094 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_26_24_0_0 84874615390226094 ≤ 87865984486503294 := by decide +kernel
end p_27_26_24_0_0_v

namespace p_27_27_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,946899874,1053610540],
![0,0,17546800595,0],
![1079866384740,0,0,0],
vx0,
![103167707745,65157194792,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2012410550566,704823469922,36842902804,146385957],
![17256144161001,0,72093590066,1278232773],
vx0,
![16624797967360,371259946359,1572108253,0],
![24732343923641,220890702874,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx35
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901521,249721277]
    | 3 => ![585363815432,51513481145,11046669443,249721277]
    | 4 => ![585363815432,51513481145,11046669443,249721277]
    | 5 => ![1240277826965,87647904617,15551151494,488400660]
    | 7 => ![1032521267966,87647904617,15551151467,488400660]
    | 9 => vx35
    | 10 => vx35
    | 12 => ![1032521267966,87647904617,15947329061,488400660]
    | 13 => vx35
    | 15 => ![1624869515966,87951001085,15793385322,482625150]
    | 16 => ![2162855533965,190425717753,31582782493,400068740]
    | 17 => ![1211761180967,87647904617,15551151464,488400660]
    | 18 => vx35
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt5,rt1,rt4,rt357,rt0,rt629,rt0,rt2,rt1,rt0,rt4,rt0,rt0,rt0,rt4,rt0,rt1,(86612237,3152152),rt366,rt367,(160644503,1641481),rt211,rt212] [rt13,rt13,rt13,rt13,rt13,rt13,rt362,rt362,(197081774,1308912),(197081774,1308912),(103221038,2622846),rt472,rt472,rt472,(103221038,2622846),rt472,rt472,rt472,(103221038,2622846),rt472,rt368,(113027143,2385354),(113027143,2385354),rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt390,rt5,rt2,rt2,rt252,rt0,rt363,rt0,rt0,(163032802,1614208),rt0,rt4,rt0,rt1,rt5,rt0,rt2,rt0,(84090573,3254997),rt213,rt214,(159559303,1653874),rt106,rt107] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt662,rt662,rt536,rt277,rt277,rt277,rt536,rt277,rt277,rt277,rt536,rt277,rt4,rt663,rt663,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [(305925739,796742),rt2,rt5,rt2,rt2,rt252,rt2,rt363,rt0,rt0,(163032802,1614208),rt1,rt1,rt1,rt1,rt0,rt1,rt2,rt2,(84090573,3254997),rt213,rt214,(159559303,1653874),rt106,rt107] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt662,rt662,rt536,rt277,rt277,rt277,rt536,rt277,rt277,rt277,rt536,rt277,rt230,rt663,rt663,rt106,rt107],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt1,rt2,rt0,rt0,rt105,rt0,rt0,rt0,rt0,rt1,rt4,rt2,rt1,rt0,rt1,rt2,rt1,rt2,rt432,(47389687,5877147),(88116708,3097859),rt433,rt537,rt538] [rt6,rt6,rt6,rt6,rt6,rt6,rt364,rt364,rt0,rt0,(116571457,2307338),rt278,rt278,rt278,(116571457,2307338),rt278,rt278,rt278,(116571457,2307338),rt278,(151240368,1748873),rt70,rt70,rt537,rt538],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt2,rt0,rt1,rt2,rt0,rt2,rt148,rt0,rt0,rt4,rt2,rt1,rt4,rt2,rt1,(246701790,1013307),rt1,rt2,rt432,rt195,rt196,rt433,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt0,rt197,rt84,rt84,rt84,rt197,rt84,rt84,rt84,rt197,rt84,rt231,rt70,rt70,rt70,rt96],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt1,rt0,rt0,rt1,rt0,rt2,rt148,rt1,rt2,rt1,rt5,rt0,rt5,rt4,rt2,rt0,rt2,rt2,rt432,rt195,rt196,rt433,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt2,rt197,rt84,rt84,rt84,rt197,rt84,rt84,rt84,rt197,rt84,rt231,rt70,rt70,rt70,rt96],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt5,rt0,rt0,rt0,rt0,rt148,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt2,rt0,rt2,rt1,rt432,rt195,rt196,rt433,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt630,rt630,rt197,rt84,rt84,rt84,rt197,rt84,rt84,rt84,rt197,rt84,rt231,rt70,rt70,rt70,rt96],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt4,rt4,rt0,rt1,rt11,rt0,rt148,rt1,rt1,rt23,rt1,rt4,rt4,rt4,rt0,rt11,rt1,rt11,(90634242,3010664),rt195,rt196,rt1,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt2,rt197,rt84,rt84,rt84,rt197,rt84,rt84,rt84,rt197,rt84,rt231,(114244961,2356317),(114244961,2356317),rt70,rt96],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt0,rt1,rt2,rt1,rt0,rt148,rt4,rt1,(173698193,1502583),rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt432,rt195,rt196,rt433,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt630,rt197,rt84,rt84,rt84,rt197,rt84,rt84,rt84,rt197,rt84,rt231,rt70,rt70,rt70,rt96],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt2,rt0,rt1,rt0,rt0,rt4,rt0,rt0,rt2,rt5,(174934078,1492347),rt2,rt1,rt1,(306134656,796008),rt1,rt0,rt1,rt0,(90229126,3024695),(51354551,5413991),(89667482,3044148),(162201036,1623706),(115374780,2330314),(129520727,2060315)] [rt318,rt318,rt318,rt318,rt318,rt318,rt659,rt659,rt2,rt0,(133918854,1994084),rt473,rt473,rt473,(133918854,1994084),rt473,rt473,rt473,rt4,rt473,(163893911,1604374),(114122297,2359242),(114122297,2359242),(115374780,2330314),(129520727,2060315)],
quote90 0 190424936934 0 202924386 1260521 0 0 [rt0,rt0,rt4,rt0,rt1,rt0,rt4,rt2,rt2,rt2,rt0,rt0,rt0,rt1,rt2,rt5,rt1,rt4,rt0,(131780172,2026290),(56900799,4873401),(91836780,2969013),(180082573,1449705),(117294273,2293460),(130616422,2043815)] [rt304,rt304,rt304,rt304,rt0,rt304,(104823317,2580959),(104823317,2580959),rt4,rt0,(158185251,1669565),rt474,rt474,rt474,(158185251,1669565),rt474,rt474,rt474,(158185251,1669565),rt474,rt1,(126703490,2112803),(126703490,2112803),(117294273,2293460),(130616422,2043815)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt5,rt0,rt0,rt0,rt1,rt661,rt0,rt1,rt4,rt0,rt4,rt0,rt2,rt2,rt2,rt0,rt0,rt432,(47095703,5915330),(88001722,3101842),rt433,rt539,rt540] [rt6,rt6,rt6,rt6,rt6,rt6,rt365,rt365,rt630,rt2,(115285191,2332034),rt278,rt278,rt278,(115285191,2332034),rt278,rt278,rt278,(115285191,2332034),rt278,(150302139,1759587),rt70,rt70,rt539,rt540],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt56,rt2,rt2,rt1,rt2,rt148,rt1,rt0,rt1,rt2,rt2,rt1,rt1,rt0,rt0,rt0,rt2,rt432,rt195,rt196,rt433,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt630,rt2,rt197,rt84,rt84,rt84,rt197,rt84,rt84,rt84,rt197,rt84,rt231,rt70,rt70,rt70,rt96],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt23,rt20,rt4,rt11,rt23,rt4,rt1,rt20,rt2,rt11,rt1,rt0,rt1,rt2,rt4,rt2,rt0,rt1,rt2,rt432,rt195,rt196,rt433,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt0,rt197,rt84,rt84,rt84,rt197,rt84,rt84,rt84,rt197,rt84,rt231,rt70,rt70,rt70,rt96]]
private theorem success : checkAll p_27_27_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_0_0_0 lg mn ≤ 85755044387042385 := by decide +kernel
theorem cert : Cert p_27_27_0_0_0 vx1 85755044387042385 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_0_0_0 85755044387042385 ≤ 88650091634795201 := by decide +kernel
end p_27_27_0_0_0_v

namespace p_27_27_11_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,9567380126,573817388],
![0,27030842065,5220181803,0],
![376097152701,0,0,0],
vx0,
![63946638496,0,0,726949231],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2713581051175,750486950442,58312676398,0],
![16907999857001,0,55188651113,1142560184],
![0,0,0,5754],
![17026905558652,565710591666,0,0],
vx60] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002790877,77543387789,14326504857,532029142]
  | some i => match i.val with
    | 1 => ![635935335963,51513247379,12004901818,249721244]
    | 3 => ![585363812320,51513487354,11046669220,249721278]
    | 4 => ![585363812320,51513487354,11046669220,249721278]
    | 5 => ![888100506876,77543387789,14326504857,532029142]
    | 7 => vx36
    | 9 => vx36
    | 10 => vx36
    | 12 => vx36
    | 13 => ![760936549254,77543387789,14326504857,532029142]
    | 15 => ![1266441862877,78221676128,14968968645,516710612]
    | 16 => ![1545057033876,118627640135,29978680372,463766448]
    | 17 => ![940742580876,77543387789,14326504857,532029142]
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt11,rt5,rt541,rt475,rt476,rt5,rt4,rt5,rt1,(142519374,1864570),rt0,rt1,rt0,rt2,rt5,(202418829,1264708),rt4,rt0,(73509962,3741325),rt245,rt246,rt275,rt145,rt146] [rt29,rt29,rt29,rt29,rt29,rt29,rt542,rt542,(167268232,1565841),(167268232,1565841),(66163722,4170633),rt477,rt477,rt477,(66163722,4170633),rt477,rt477,rt477,(66163722,4170633),rt477,rt4,rt361,rt361,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt478,rt279,rt280,rt281,(306413886,795027),rt631,rt5,rt1,(137630433,1938192),rt1,rt0,rt1,rt0,rt5,(195475116,1322219),rt1,rt2,(70988298,3878979),rt129,rt130,rt147,rt72,rt73] [rt29,rt29,rt29,rt29,rt29,rt29,rt319,rt319,rt664,rt664,rt543,rt282,rt282,rt282,rt543,rt282,rt282,rt282,rt543,rt282,rt0,rt209,rt209,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt478,rt279,rt280,rt281,rt5,rt631,rt5,rt2,(137630433,1938192),rt0,rt0,rt4,rt0,rt5,rt1,(164187158,1601025),rt2,(70988298,3878979),rt129,rt130,rt147,rt72,rt73] [rt29,rt29,rt29,rt29,rt29,rt29,rt319,rt319,rt664,rt664,rt543,rt282,rt282,rt282,rt543,rt282,rt282,rt282,rt543,rt282,rt0,rt209,rt209,rt72,rt73],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt1,rt0,rt2,rt0,rt479,rt0,(170196805,1532397),rt2,rt2,rt1,rt2,rt0,rt1,rt4,rt2,rt2,rt0,rt2,rt392,(45432516,6135890),(85947394,3179267),rt169,rt79,rt544] [rt9,rt9,rt9,rt9,rt9,rt9,rt545,rt545,rt1,rt1,(76381283,3596170),rt149,rt149,rt149,(76381283,3596170),rt149,rt149,rt149,(76381283,3596170),rt149,rt4,rt232,rt232,rt79,rt544],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt2,rt2,rt0,rt0,rt131,rt2,rt358,rt1,rt0,rt632,rt4,rt0,rt0,rt4,rt1,(210971459,1215079),rt4,rt2,rt392,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt1,rt0,rt270,rt123,rt123,rt123,rt270,rt123,rt123,rt123,rt270,rt123,rt665,rt232,rt232,rt79,rt142],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt2,rt5,rt2,rt215,rt131,rt2,rt358,rt5,rt2,rt632,rt2,rt2,rt1,rt0,rt0,rt0,(176615454,1478421),rt0,rt392,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt480,rt480,rt270,rt123,rt123,rt123,rt270,rt123,rt123,rt123,rt270,rt123,rt0,rt232,rt232,rt79,rt142],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt2,rt0,rt0,rt131,rt2,rt358,rt5,rt5,rt632,rt2,rt0,rt2,rt5,rt0,rt1,rt0,rt0,rt392,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt480,rt480,rt270,rt123,rt123,rt123,rt270,rt123,rt123,rt123,rt270,rt123,rt4,rt232,rt232,rt79,rt142],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt1,rt1,rt5,rt393,rt2,rt131,rt5,rt1,rt5,rt2,rt4,rt1,rt1,rt2,rt2,rt5,rt2,(176615454,1478421),rt0,rt392,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt0,rt480,rt270,rt123,rt123,rt123,rt270,rt123,rt123,rt123,rt270,rt123,rt665,rt232,rt232,rt79,rt142],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt1,rt0,rt0,rt1,rt11,rt20,(152928510,1729595),rt20,rt1,rt1,rt20,rt4,rt20,rt4,rt1,rt4,rt0,rt1,rt392,(44121549,6321462),(85434637,3200180),rt169,rt79,rt546] [rt9,rt9,rt9,rt9,rt9,rt9,rt547,rt547,rt0,rt1,(70645436,3897695),rt149,rt149,rt149,(70645436,3897695),rt149,rt149,rt149,(70645436,3897695),rt149,rt0,rt232,rt232,rt79,rt546],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt1,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt5,(151819002,1742265),rt5,rt2,rt0,rt2,rt0,rt0,rt2,rt1,(78306613,3504842),(49332943,5640967),(87472965,3120156),(162239857,1623263),rt666,rt667] [rt320,rt320,rt320,rt320,rt320,rt320,(73598139,3736512),(73598139,3736512),rt4,(178182766,1465440),(93446753,2913251),rt481,rt481,rt481,(93446753,2913251),rt481,rt481,rt481,(93446753,2913251),rt481,rt2,(114149611,2358591),(114149611,2358591),rt666,rt667],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt1,rt2,rt0,rt5,rt56,rt0,rt2,rt0,rt5,rt2,rt1,rt1,rt2,rt0,rt1,rt2,rt1,rt2,rt0,(117805853,2283638),(52205264,5322074),(88596413,3081245),(179238398,1456697),rt548,rt549] [rt321,rt321,rt321,rt321,rt321,rt0,(86165351,3170378),(86165351,3170378),rt2,rt2,(106013966,2552570),rt482,rt482,rt482,(106013966,2552570),rt482,rt482,rt482,(106013966,2552570),rt482,rt1,(126109541,2124207),(126109541,2124207),rt548,rt549],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt1,rt1,rt4,rt0,rt0,rt483,rt1,(177345381,1472376),rt0,rt2,rt632,rt0,rt2,rt2,rt2,rt0,rt2,rt1,rt0,rt392,(45975218,6060861),(86159661,3170610),rt169,rt79,rt550] [rt9,rt9,rt9,rt9,rt9,rt9,rt551,rt551,rt1,rt0,(78755758,3483536),rt149,rt149,rt149,(78755758,3483536),rt149,rt149,rt149,(78755758,3483536),rt149,rt0,rt232,rt232,rt79,rt550],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt1,rt2,rt393,rt215,rt131,rt5,rt358,rt2,rt0,rt632,rt1,rt0,rt2,rt1,rt5,rt0,rt0,rt0,rt392,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt480,rt480,rt270,rt123,rt123,rt123,rt270,rt123,rt123,rt123,rt270,rt123,rt0,rt232,rt232,rt79,rt142],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt11,rt11,rt11,rt1,rt4,rt11,rt0,rt11,rt0,rt1,rt83,rt1,rt23,rt0,rt0,rt1,rt2,rt1,rt0,rt392,(44153160,6316987),(85447001,3199676),rt1,rt79,rt552] [rt9,rt9,rt9,rt9,rt9,rt9,rt553,rt553,rt0,rt0,(70783741,3890145),rt149,rt149,rt149,(70783741,3890145),rt149,rt149,rt149,(70783741,3890145),rt149,rt0,rt232,rt232,rt79,rt552]]
private theorem success : checkAll p_27_27_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_11_0_0 lg mn ≤ 76147556425431423 := by decide +kernel
theorem cert : Cert p_27_27_11_0_0 vx1 76147556425431423 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_11_0_0 76147556425431423 ≤ 78977702799410839 := by decide +kernel
end p_27_27_11_0_0_v

namespace p_27_27_19_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,153405618283,17112087425,1150251706],
vx0,
![492629652417,0,0,0],
vx0,
![583085492116,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2198299889838,703554637342,38005658328,18747054],
![17256144161001,0,39700163269,2236740177],
vx0,
![14552685066310,581526502732,27715456293,0],
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902488,77543387789,14326504506,532028818]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901781,249721244]
    | 3 => ![585363811893,51513468656,11046669654,249721244]
    | 4 => ![585363811047,51513468656,11046669654,249721244]
    | 5 => ![888100506877,77543387789,14326504506,532028818]
    | 7 => ![718212124887,77543387789,14326504506,532028818]
    | 9 => vx61
    | 10 => vx61
    | 12 => ![718212124887,77543387789,14326504506,532028818]
    | 13 => ![760936716008,77543387789,14326504506,532028818]
    | 15 => ![1267299806877,78538683275,14943480559,510659933]
    | 16 => ![1684838942878,111071024488,27521417571,300253567]
    | 17 => ![940742580877,77543387789,14326504506,532028818]
    | 18 => vx61
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt5,rt541,rt475,rt476,rt2,(139435896,1911004),rt5,rt0,rt1,rt0,rt0,rt2,rt2,rt56,rt4,rt2,rt1,(79627135,3442202),rt366,rt367,(122269634,2197933),rt249,rt250] [rt29,rt29,rt29,rt29,rt29,rt29,rt542,rt542,rt668,rt668,rt554,rt283,rt283,rt283,rt554,rt283,rt283,rt283,rt554,rt283,rt368,(86027154,3176014),(86027154,3176014),rt249,rt250],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt2,rt279,rt280,rt281,rt5,rt631,rt5,rt0,(149490257,1768858),rt4,rt0,rt0,rt4,rt5,rt1,rt4,rt1,rt669,rt213,rt214,(121184433,2218769),rt135,rt136] [rt29,rt29,rt29,rt29,rt29,rt29,rt319,rt319,rt484,rt484,rt322,rt150,rt150,rt150,rt322,rt150,rt150,rt150,rt322,rt150,rt230,rt670,rt670,rt135,rt136],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt671,rt4,rt478,rt279,rt280,rt281,rt2,rt4,rt2,rt2,rt4,rt0,rt0,rt0,rt2,rt2,rt0,rt0,rt0,rt669,rt213,rt214,(121184433,2218769),rt135,rt136] [rt29,rt29,rt29,rt29,rt29,rt29,rt319,rt319,rt484,rt484,rt322,rt150,rt150,rt150,rt322,rt150,rt150,rt150,rt322,rt150,rt230,rt670,rt670,rt135,rt136],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt0,rt0,rt0,rt0,rt479,rt0,(170196805,1532397),rt1,rt1,rt369,rt1,rt4,rt2,rt2,rt2,rt2,rt1,rt2,rt233,(46673652,5970147),(87836646,3107559),rt394,(108172347,2501108),(124137728,2162066)] [rt9,rt9,rt9,rt9,rt9,rt9,rt545,rt545,rt1,rt1,rt555,rt75,rt75,rt75,rt555,rt75,rt75,rt75,rt555,rt75,(148955198,1774969),rt83,rt83,(108172347,2501108),(124137728,2162066)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt1,rt0,rt1,rt1,rt131,rt2,rt358,rt2,rt0,rt4,rt0,rt0,rt0,rt4,rt0,(227815847,1119957),rt1,rt1,rt233,rt271,rt272,rt394,rt370,rt371] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt0,rt198,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt4,rt83,rt83,rt370,rt371],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt1,rt2,rt0,rt131,rt0,rt358,rt2,rt5,rt4,rt5,rt0,rt56,rt0,rt1,rt0,rt0,rt1,rt233,rt271,rt272,rt394,rt370,rt371] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt0,rt1,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt323,rt83,rt83,rt370,rt371],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt0,rt5,rt393,rt215,rt131,rt56,rt1,rt2,rt2,rt369,rt0,rt0,rt0,rt1,rt5,rt2,rt0,rt2,rt233,rt271,rt272,rt394,rt370,rt371] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt198,rt198,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt323,rt83,rt83,rt370,rt371],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt11,rt0,rt20,rt2,rt0,rt20,rt0,rt1,rt1,rt11,rt11,rt1,rt4,rt0,rt1,rt1,rt20,rt1,rt4,rt233,rt271,rt272,rt394,rt370,rt371] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt1,rt0,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt4,rt83,rt83,rt370,rt371],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt4,rt2,rt5,rt0,rt2,rt633,rt2,(152928510,1729595),rt5,rt0,rt369,rt4,rt5,rt1,rt1,rt0,rt1,rt0,rt4,rt233,(45362685,6145775),(87323889,3125319),rt394,(107793783,2510134),(123878738,2167038)] [rt9,rt9,rt9,rt9,rt9,rt9,rt547,rt547,rt198,rt198,rt556,rt75,rt75,rt75,rt556,rt75,rt75,rt75,rt556,rt75,(144771355,1830658),rt83,rt83,(107793783,2510134),(123878738,2167038)],
quote90 12055 78537895303 5412076690 137096081 1946239 0 0 [rt1,rt4,rt0,rt0,rt4,(171764075,1518602),rt0,rt0,rt0,rt5,(163548784,1608315),rt0,rt2,rt2,rt5,rt1,rt0,rt2,rt0,(84356711,3244142),(50582924,5497363),(89365676,3054601),(124305012,2158854),(109301219,2474192),(124910028,2147237)] [rt557,rt557,rt557,rt557,rt557,rt557,(73636837,3734400),(73636837,3734400),rt1,(191949456,1351419),(122158044,2200076),rt485,rt485,rt485,(122158044,2200076),rt485,rt485,rt485,(122158044,2200076),rt485,(161431326,1632496),(87459217,3120632),(87459217,3120632),(109301219,2474192),(124910028,2147237)],
quote90 12055 111070239516 537426023 226152863 1129348 0 0 [rt0,rt4,rt11,rt0,rt5,rt2,rt2,rt2,rt0,rt2,rt2,rt1,rt2,rt1,rt0,rt0,rt0,rt2,rt0,(117456545,2290344),(54887451,5055420),(91049302,2996288),(138549561,1924351),(110544228,2444554),(125760413,2130910)] [rt253,rt253,rt253,rt253,rt1,rt1,rt672,rt672,rt0,rt5,rt558,rt284,rt284,rt284,rt558,rt284,rt284,rt284,rt558,rt284,rt1,(97481478,2789226),(97481478,2789226),(110544228,2444554),(125760413,2130910)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt1,rt0,rt2,rt215,rt483,rt5,(177345381,1472376),rt0,rt1,rt369,rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt0,rt233,(47216354,5899660),(88048913,3100207),rt394,(108329062,2497371),(124244942,2160007)] [rt9,rt9,rt9,rt9,rt9,rt9,rt551,rt551,rt198,rt198,rt559,rt75,rt75,rt75,rt559,rt75,rt75,rt75,rt559,rt75,(150687188,1755190),rt83,rt83,(108329062,2497371),(124244942,2160007)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt0,(287055203,863048),rt0,rt215,rt131,rt5,rt358,rt5,rt0,rt369,rt4,rt4,rt0,rt0,rt5,rt0,rt2,rt1,rt233,rt271,rt272,rt394,rt370,rt371] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt198,rt198,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt323,rt83,rt83,rt370,rt371],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt1,rt20,rt20,rt4,rt11,rt4,rt4,rt20,rt1,rt0,rt20,rt2,rt83,rt1,rt2,rt1,rt1,rt0,rt2,rt233,(45394296,6141300),(87336253,3124891),rt394,(107802911,2509916),(123884983,2166918)] [rt9,rt9,rt9,rt9,rt9,rt9,rt553,rt553,rt0,rt1,rt560,rt75,rt75,rt75,rt560,rt75,rt75,rt75,rt560,rt75,(144872237,1829139),rt83,rt83,(107802911,2509916),(123884983,2166918)]]
private theorem success : checkAll p_27_27_19_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_19_0_0 lg mn ≤ 76947506680575367 := by decide +kernel
theorem cert : Cert p_27_27_19_0_0 vx1 76947506680575367 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_19_0_0 76947506680575367 ≤ 79777653054554783 := by decide +kernel
end p_27_27_19_0_0_v

namespace p_27_27_3_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,10522236658,573817388],
vx0,
![492629652417,0,6589850767,0],
![583085492116,0,0,576434318],
![0,58147244100,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2198299889838,703554637342,32335678590,1287163481],
![17256144161000,0,79089060991,0],
vx0,
![16624797967360,371259946359,1738200335,0],
![24732343923641,210266556374,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902489,77543387789,14326504345,532028453]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901707,249721244]
    | 3 => ![585363811893,51513481146,11046669233,249721244]
    | 4 => ![585363811893,51513481146,11046669233,249721244]
    | 5 => ![888100506878,77543387789,14326504432,532028453]
    | 7 => vx37
    | 9 => vx37
    | 10 => vx37
    | 12 => vx37
    | 13 => ![760936716009,77543387789,14326504432,532028453]
    | 15 => ![1269073483479,78506557701,14890786976,518574853]
    | 16 => ![1684838942879,162540982563,27521417407,454892388]
    | 17 => ![940742580878,77543387789,14326504432,532028453]
    | 18 => vx37
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,(264419241,942585),rt2,rt475,rt476,rt5,(139435896,1911004),rt5,rt2,(154379198,1713029),rt1,rt0,rt4,rt1,rt2,rt2,rt0,rt0,(79627135,3442202),rt366,rt367,(160456404,1643629),rt211,rt212] [rt29,rt29,rt29,rt29,rt29,rt29,rt542,rt542,rt668,rt668,rt554,rt283,rt283,rt283,rt554,rt283,rt283,rt283,rt554,rt283,rt368,(112894799,2388509),(112894799,2388509),rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt671,rt673,rt2,rt279,rt280,rt281,rt2,rt631,rt5,rt2,(149490257,1768858),rt2,rt4,rt2,rt1,rt5,rt0,rt11,rt0,rt669,rt213,rt214,(159371203,1656022),rt106,rt107] [rt29,rt29,rt29,rt29,rt29,rt29,rt319,rt319,rt484,rt484,rt322,rt150,rt150,rt150,rt322,rt150,rt150,rt150,rt322,rt150,rt230,rt674,rt674,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt0,rt279,rt280,rt281,rt2,rt631,rt5,rt1,(149490257,1768858),rt0,rt2,rt2,rt2,rt56,rt0,rt0,rt2,rt669,rt213,rt214,(159371203,1656022),rt106,rt107] [rt29,rt29,rt29,rt29,rt29,rt29,rt319,rt319,rt484,rt0,rt322,rt150,rt150,rt150,rt322,rt150,rt150,rt150,rt322,rt150,rt230,rt674,rt674,rt106,rt107],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt2,rt1,rt4,rt1,rt479,rt4,(170196805,1532397),rt0,rt0,rt369,rt1,rt0,rt0,rt0,rt1,(227815847,1119957),rt2,rt5,rt233,(46673652,5970147),(87836646,3107559),rt434,rt675,rt676] [rt9,rt9,rt9,rt9,rt9,rt9,rt545,rt545,rt198,rt198,rt555,rt75,rt75,rt75,rt555,rt75,rt75,rt75,rt555,rt75,rt1,rt110,rt110,rt675,rt676],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt0,rt1,rt0,rt2,rt131,rt1,rt358,rt2,rt0,rt1,rt0,rt2,rt2,rt1,rt1,(227815847,1119957),rt0,rt2,rt233,rt271,rt272,rt434,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt4,rt198,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt323,rt110,rt110,rt110,rt216],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,(287055203,863048),rt393,rt215,rt131,rt56,rt1,rt2,rt1,rt1,rt0,rt2,rt1,rt2,rt56,rt2,rt4,rt0,rt233,rt271,rt272,rt434,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt198,rt198,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt323,rt110,rt110,rt110,rt216],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt0,rt0,rt0,rt2,rt131,rt2,rt358,rt5,rt2,rt369,rt1,rt0,rt5,rt2,rt2,rt1,rt2,rt2,rt233,rt271,rt272,rt434,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt198,rt198,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt323,rt110,rt110,rt110,rt216],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt11,rt1,rt0,rt1,rt1,rt131,rt2,rt358,rt0,rt4,rt20,rt0,rt4,rt0,rt4,rt0,rt11,rt11,rt20,rt233,rt271,rt272,rt434,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt1,rt0,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt323,rt110,rt110,rt110,rt216],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt0,rt2,rt677,rt215,rt633,rt5,rt1,rt5,rt1,rt369,rt0,rt2,rt1,rt1,rt5,rt0,rt2,rt0,rt233,(45362685,6145775),(87323889,3125319),rt434,rt678,rt679] [rt9,rt9,rt9,rt9,rt9,rt9,rt547,rt547,rt0,rt198,rt556,rt75,rt75,rt75,rt556,rt75,rt75,rt75,rt556,rt75,(144771355,1830658),rt110,rt110,rt678,rt679],
quote90 12055 78505773101 5413620461 136612652 1953518 0 0 [rt1,rt0,rt4,rt2,rt2,rt0,rt0,rt4,rt5,rt2,rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt4,(84218043,3249798),(50601210,5495387),(89372828,3054353),(162432106,1621067),(115475155,2328387),(129371900,2062556)] [rt561,rt561,rt561,rt561,rt561,rt561,(73716842,3730032),(73716842,3730032),rt1,rt4,(122238048,2198539),rt486,rt486,rt486,(122238048,2198539),rt486,rt486,rt486,(122238048,2198539),rt486,rt4,(114284875,2355366),(114284875,2355366),(115475155,2328387),(129371900,2062556)],
quote90 0 162540201744 0 226152863 1129348 0 0 [rt1,rt4,rt4,rt4,rt4,rt1,rt2,rt2,rt0,rt0,rt2,rt0,rt4,rt0,rt2,rt2,rt2,rt0,rt2,(117456545,2290344),(54887451,5055420),(91049302,2996288),rt0,(116712883,2304623),(130218673,2049804)] [rt253,rt253,rt253,rt253,rt253,rt253,rt672,rt672,rt2,rt2,rt558,rt284,rt284,rt284,rt558,rt284,rt284,rt284,rt558,rt284,(175168877,1490402),(124349122,2158007),(124349122,2158007),(116712883,2304623),(130218673,2049804)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt5,rt2,rt5,rt677,rt215,rt483,rt5,rt1,rt5,rt1,rt369,rt0,rt0,rt2,rt0,rt2,rt2,rt2,rt0,rt233,(47216354,5899660),(88048913,3100207),rt434,rt680,rt681] [rt9,rt9,rt9,rt9,rt9,rt9,rt551,rt551,rt198,rt198,rt559,rt75,rt75,rt75,rt559,rt75,rt75,rt75,rt559,rt75,rt4,rt110,rt110,rt680,rt681],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt2,rt393,rt2,rt131,rt5,rt358,rt5,rt1,rt369,rt0,rt2,rt0,rt1,rt2,rt2,rt0,rt0,rt233,rt271,rt272,rt434,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt143,rt143,rt198,rt198,rt144,rt58,rt58,rt58,rt144,rt58,rt58,rt58,rt144,rt58,rt323,rt110,rt110,rt110,rt216],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt20,rt4,rt23,rt11,rt23,rt11,rt0,rt11,rt1,rt0,rt11,rt0,rt20,rt0,rt0,rt0,rt2,rt1,rt0,rt233,(45394296,6141300),(87336253,3124891),rt1,rt682,rt683] [rt9,rt9,rt9,rt9,rt9,rt9,rt553,rt553,rt4,rt0,rt560,rt75,rt75,rt75,rt560,rt75,rt75,rt75,rt560,rt75,(144872237,1829139),rt110,rt110,rt682,rt683]]
private theorem success : checkAll p_27_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_27_3_0_0 lg mn ≤ 77957444460455107 := by decide +kernel
theorem cert : Cert p_27_27_3_0_0 vx1 77957444460455107 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_27_3_0_0 77957444460455107 ≤ 80787590834434523 := by decide +kernel
end p_27_27_3_0_0_v

namespace p_27_2_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,946899874,544672636],
![0,0,7166460168,0],
![1210874620101,88036757346,12353498373,417657594],
![615192019186,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1513761727764,390650887554,24115679711,1383460699],
![17780971077000,272439444732,89367939954,0],
vx46,
![0,377166625382,1572088163,0],
![24830758742341,233837598933,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1032521267967,87647904617,15551151517,488401361]
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901555,249721277]
    | 3 => vx47
    | 4 => vx47
    | 5 => ![1240277826966,87647904617,15551151494,488401361]
    | 7 => ![1032521267967,87647904617,15551151494,488401361]
    | 9 => vx62
    | 10 => vx62
    | 12 => ![1032521267967,87647904617,15947328715,488401361]
    | 13 => vx62
    | 15 => ![1625121733967,87941629678,15785890480,483893401]
    | 16 => ![2271035278583,121684695154,29681063397,399557401]
    | 17 => ![1211761180967,87647904617,15551151494,488401361]
    | 18 => ![1032521267967,87647904617,15551151494,488401361]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt2,rt0,rt4,rt357,rt1,rt629,rt2,rt0,rt0,rt1,rt1,rt1,rt2,rt4,rt4,rt1,rt2,(91804758,2970122),rt247,rt305,(168028744,1557156),rt324,rt177] [rt13,rt13,rt13,rt13,rt13,rt13,rt362,rt362,rt634,rt634,rt395,rt199,rt199,rt199,rt395,rt199,rt199,rt199,rt395,rt199,rt248,rt562,rt562,rt324,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [(305925739,796742),rt2,rt5,rt0,rt2,rt252,rt0,rt363,rt1,rt0,rt0,rt2,rt1,rt4,rt0,rt5,rt2,rt0,rt5,rt563,rt132,rt168,rt564,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt396,rt0,rt234,rt97,rt97,rt97,rt234,rt97,rt97,rt97,rt234,rt97,rt133,rt325,rt325,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt0,rt0,rt4,rt2,rt363,rt0,rt1,(173099935,1507538),rt0,rt1,rt0,rt2,rt1,rt0,rt4,rt0,rt563,rt132,rt168,rt564,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt2,rt396,rt234,rt97,rt97,rt97,rt234,rt97,rt97,rt97,rt234,rt97,rt133,rt325,rt325,rt53,rt91],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt0,rt0,rt4,rt105,rt1,rt1,rt2,rt4,rt0,rt2,rt1,rt1,rt0,rt0,rt2,rt0,rt5,rt178,rt487,rt635,rt179,rt565,rt372] [rt6,rt6,rt6,rt6,rt6,rt6,rt364,rt364,rt0,rt1,rt397,rt98,rt98,rt98,rt397,rt98,rt98,rt98,rt397,rt98,rt488,rt39,rt39,rt565,rt372],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt4,rt2,rt2,rt105,rt0,rt148,rt5,rt2,rt1,rt1,rt1,rt1,rt0,rt2,rt2,rt1,rt1,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt0,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt4,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt148,rt5,rt2,rt0,rt5,rt0,rt2,rt0,rt1,rt0,rt4,rt2,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt1,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt2,rt0,rt0,rt1,rt1,rt148,rt1,rt0,rt4,rt4,rt2,rt1,rt0,rt0,rt4,rt2,rt0,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt489,rt2,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt11,rt0,rt23,rt1,rt1,rt23,rt1,rt148,rt0,rt4,rt11,rt2,rt23,rt0,rt1,rt2,rt1,rt20,rt4,(95826762,2837193),rt85,rt124,rt1,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt2,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt566,rt566,rt39,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt2,rt2,rt0,rt4,rt1,rt148,rt2,rt0,rt1,rt1,rt2,rt4,rt0,rt2,rt0,rt4,rt1,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt489,rt2,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt2,rt2,rt2,rt4,rt0,rt1,rt2,rt1,rt0,rt5,rt1,rt2,rt0,rt0,(323685221,734340),rt0,rt2,rt1,rt0,(95401924,2849508),(52845644,5255278),(92366929,2950651),(169576789,1539478),rt373,rt435] [rt180,rt180,rt180,rt180,rt180,rt180,rt567,rt567,rt2,rt1,rt568,rt200,rt200,rt200,rt1,rt200,rt200,rt200,rt4,rt200,(139097675,1916097),rt569,rt569,rt373,rt435],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt1,rt0,rt5,rt0,rt0,rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt2,rt2,rt4,rt1,rt5,rt1,rt1,(131968168,2023459),rt490,rt636,(185313111,1406384),rt570,rt571] [rt113,rt113,rt113,rt113,rt113,rt113,rt572,rt572,(300286888,816555),rt5,rt398,rt201,rt201,rt201,rt398,rt201,rt201,rt201,rt398,rt201,rt491,rt573,rt573,rt570,rt571],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt0,rt4,rt0,rt105,rt2,rt4,rt2,rt2,rt1,rt2,rt4,rt1,rt1,rt0,rt2,rt2,rt2,rt178,rt492,rt637,rt179,rt574,rt374] [rt6,rt6,rt6,rt6,rt6,rt6,rt365,rt365,rt2,rt2,rt575,rt98,rt98,rt98,rt575,rt98,rt98,rt98,rt575,rt98,rt493,rt39,rt39,rt574,rt374],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt2,rt0,rt2,rt105,rt2,rt148,rt2,rt2,rt4,rt0,rt2,rt4,rt1,rt0,rt0,rt0,rt0,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt2,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt20,rt20,rt11,rt20,rt11,rt20,rt1,rt1,rt0,rt2,rt576,rt0,rt11,rt2,rt4,rt2,rt0,rt0,rt0,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt4,rt4,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59]]
private theorem success : checkAll p_27_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_2_0_0_0 lg mn ≤ 89712846269783084 := by decide +kernel
theorem cert : Cert p_27_2_0_0_0 vx1 89712846269783084 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_2_0_0_0 89712846269783084 ≤ 92704215366060284 := by decide +kernel
end p_27_2_0_0_0_v

namespace p_27_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,4336930050,544672636],
![0,0,16129928365,0],
![1826066639286,88036757346,0,417657594],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1513761727764,390650887554,24115679711,182859333],
![17780971077000,272439444732,89367939954,1200601367],
vx46,
![0,377166625382,1572088163,0],
![24830758742341,233837598933,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1032521267968,87647904617,15551151517,488401360]
  | some i => match i.val with
    | 1 => ![635935335966,51513251478,12004901555,249721277]
    | 3 => vx47
    | 4 => vx47
    | 5 => ![1240277826967,87647904617,15551151494,488401360]
    | 7 => vx48
    | 9 => vx48
    | 10 => vx48
    | 12 => ![1032521267968,87647904617,15947328715,488401360]
    | 13 => ![1032521267968,87647904617,15551151494,488401360]
    | 15 => ![1625121733968,87941629678,15785890480,483893400]
    | 16 => ![2271035278584,121684695154,29681063397,399557400]
    | 17 => ![1211761180968,87647904617,15551151494,488401360]
    | 18 => vx48
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt5,rt2,rt0,rt357,rt2,rt629,rt0,rt4,(177988875,1467046),rt0,rt0,rt4,rt0,rt2,rt2,rt1,rt0,(91804758,2970122),rt247,rt305,(168028744,1557156),rt324,rt177] [rt13,rt13,rt13,rt13,rt13,rt13,rt362,rt362,rt634,rt634,rt395,rt199,rt199,rt199,rt395,rt199,rt199,rt199,rt395,rt199,rt248,rt562,rt562,rt324,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt390,rt2,rt0,rt391,rt252,rt1,rt363,rt4,rt2,rt1,rt2,rt0,rt0,rt2,rt5,rt2,rt4,rt4,rt563,rt132,rt168,rt564,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt396,rt0,rt234,rt97,rt97,rt97,rt234,rt97,rt97,rt97,rt234,rt97,rt133,rt325,rt325,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [(305925739,796742),rt0,rt5,rt2,rt0,rt252,rt5,rt363,rt2,rt1,(173099935,1507538),rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt563,rt132,rt168,rt564,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt396,rt396,rt234,rt97,rt97,rt97,rt234,rt97,rt97,rt97,rt234,rt97,rt133,rt325,rt325,rt53,rt91],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt0,rt0,rt1,rt105,rt2,rt0,rt2,rt2,rt0,rt0,rt2,rt2,rt0,rt2,rt5,rt1,rt56,rt178,rt487,rt635,rt179,rt565,rt372] [rt6,rt6,rt6,rt6,rt6,rt6,rt364,rt364,rt2,rt0,rt397,rt98,rt98,rt98,rt397,rt98,rt98,rt98,rt397,rt98,rt488,rt39,rt39,rt565,rt372],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt2,rt2,rt0,rt2,rt0,rt4,rt148,rt4,rt0,rt0,rt0,rt1,rt4,rt1,rt2,rt5,rt2,rt2,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt1,rt2,rt68,rt22,rt22,rt22,rt4,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt4,rt2,rt0,rt2,rt1,rt0,rt148,rt2,rt5,rt0,rt5,rt1,rt2,rt0,rt2,rt0,rt4,rt4,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt0,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt5,rt1,rt0,rt0,rt2,rt148,rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt2,rt0,rt0,rt2,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt489,rt489,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt0,rt4,rt0,rt2,rt1,rt0,rt1,rt2,rt11,rt23,rt2,rt11,rt1,rt20,rt0,rt20,rt1,rt11,(95826762,2837193),rt85,rt124,rt1,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt4,rt1,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt566,rt566,rt39,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt2,rt0,rt2,rt105,rt1,rt148,rt0,rt0,rt0,rt4,rt0,rt0,rt1,rt4,rt2,rt0,rt4,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt489,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt0,rt1,rt2,rt0,rt0,rt1,rt2,rt1,rt1,rt56,rt0,rt2,rt1,rt1,rt5,rt0,rt0,rt0,rt2,(95401924,2849508),(52845644,5255278),(92366929,2950651),(169576789,1539478),rt373,rt435] [rt180,rt180,rt180,rt180,rt180,rt180,rt567,rt567,rt2,rt0,rt568,rt200,rt200,rt200,rt1,rt200,rt200,rt200,rt568,rt200,(139097675,1916097),rt569,rt569,rt373,rt435],
quote90 1413 121683910002 4958077 272303261 914882 0 0 [rt0,rt2,rt56,rt0,rt2,rt0,rt1,rt5,rt1,rt0,rt1,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt2,(131968168,2023459),rt490,rt636,(185313111,1406384),rt570,rt571] [rt113,rt113,rt113,rt113,rt113,rt113,rt572,rt572,(300286888,816555),rt2,rt398,rt201,rt201,rt201,rt398,rt201,rt201,rt201,rt398,rt201,rt491,rt573,rt573,rt570,rt571],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt4,rt0,rt2,rt0,rt0,rt105,rt2,rt661,rt4,rt0,rt1,rt2,rt0,rt2,rt0,rt1,rt0,rt0,rt0,rt178,rt492,rt637,rt179,rt574,rt374] [rt6,rt6,rt6,rt6,rt6,rt6,rt365,rt365,rt4,rt2,rt4,rt98,rt98,rt98,rt575,rt98,rt98,rt98,rt575,rt98,rt493,rt39,rt39,rt574,rt374],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt0,rt4,rt1,rt1,rt1,rt148,rt0,rt2,rt0,rt1,rt2,rt0,rt2,rt0,rt1,rt1,rt2,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt489,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt1,rt1,rt1,rt4,rt1,rt0,rt11,rt0,rt0,rt576,rt0,rt20,rt2,rt4,rt1,rt0,rt1,rt2,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt2,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59]]
private theorem success : checkAll p_27_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_0_0_0 lg mn ≤ 88005438005541283 := by decide +kernel
theorem cert : Cert p_27_3_0_0_0 vx1 88005438005541283 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_0_0_0 88005438005541283 ≤ 90900485253294099 := by decide +kernel
end p_27_3_0_0_0_v

namespace p_27_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463983,76355444412,0,962330230],
![0,0,20466858414,0],
![1826066639286,0,0,0],
vx0,
![0,88036757346,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1513761727765,663090332286,24115679711,1383460699],
![17780971077000,0,89367939954,0],
vx0,
![17700784218660,611004224314,1572088163,0],
![24830758742341,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx63
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901556,249721277]
    | 3 => ![585363810036,51513383226,11046669506,249721277]
    | 4 => ![585363810036,51513383226,11046669506,249721277]
    | 5 => ![1240277826965,87647904617,15551151494,488401361]
    | 7 => ![1032521267966,87647904617,15551151494,488401361]
    | 9 => ![1032521267966,87647904617,15551151455,488401361]
    | 10 => vx63
    | 12 => ![1032521267966,87647904617,15947328716,488401361]
    | 13 => vx63
    | 15 => ![1625121733966,87941629678,15785890481,483893401]
    | 16 => ![2271035278582,121684695154,29681063398,399557401]
    | 17 => ![1211761180966,87647904617,15551151518,488401361]
    | 18 => ![1032521267966,87647904617,15551151494,488401361]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt4,rt5,rt2,rt2,rt357,rt1,rt629,rt0,rt0,rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt0,rt0,(91804758,2970122),rt247,rt305,(168028744,1557156),rt324,rt177] [rt13,rt13,rt13,rt13,rt13,rt13,rt362,rt362,rt634,rt2,rt395,rt199,rt199,rt199,rt395,rt199,rt199,rt199,rt395,rt199,rt248,rt562,rt562,rt324,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt5,rt0,rt391,rt252,rt1,rt363,rt4,rt5,rt0,rt0,rt2,rt4,rt0,rt2,rt0,rt2,rt0,rt563,rt132,rt168,rt564,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt396,rt396,rt234,rt97,rt97,rt97,rt234,rt97,rt97,rt97,rt234,rt97,rt133,rt325,rt325,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt4,rt2,rt1,rt4,rt4,rt0,rt363,rt0,rt4,(173099935,1507538),rt1,rt4,rt1,rt1,rt2,(245852089,1018106),rt0,rt0,rt563,rt132,rt168,rt564,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt210,rt210,rt396,rt396,rt234,rt97,rt97,rt97,rt234,rt97,rt97,rt97,rt234,rt97,rt133,rt325,rt325,rt53,rt91],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt2,rt2,rt2,rt2,rt105,rt0,rt0,rt1,rt0,rt1,rt0,rt1,rt1,rt0,rt1,rt5,rt0,rt5,rt178,rt487,rt635,rt179,rt565,rt372] [rt6,rt6,rt6,rt6,rt6,rt6,rt364,rt364,rt0,rt2,rt397,rt98,rt98,rt98,rt397,rt98,rt98,rt98,rt397,rt98,rt488,rt39,rt39,rt565,rt372],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt4,rt0,rt4,rt0,rt105,rt4,rt148,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt1,rt2,rt4,rt4,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt1,rt1,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt5,rt1,rt1,rt4,rt0,rt0,rt4,rt148,rt1,rt2,rt1,rt5,rt0,rt5,rt0,rt1,rt2,rt2,rt2,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt0,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt0,rt56,rt0,rt2,rt0,rt1,rt148,rt1,rt0,rt576,rt4,rt2,rt2,rt2,rt0,rt1,rt4,rt0,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt0,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt1,rt23,rt0,rt1,rt1,rt1,rt148,rt2,rt1,rt20,rt1,rt20,rt0,rt20,rt2,rt20,rt4,rt1,(95826762,2837193),rt85,rt124,(169759618,1537390),rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt0,rt2,rt4,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt566,rt566,rt39,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt2,rt2,rt1,rt1,rt0,rt0,rt148,rt1,rt1,rt576,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt4,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt2,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt0,rt1,rt1,rt0,rt1,rt1,rt0,rt2,rt1,rt5,rt1,rt2,rt1,rt1,rt5,rt2,rt1,rt4,rt1,(95401924,2849508),(52845644,5255278),(92366929,2950651),(169576789,1539478),rt373,rt435] [rt180,rt180,rt180,rt180,rt180,rt180,rt567,rt567,rt1,rt4,rt568,rt200,rt200,rt200,rt568,rt200,rt200,rt200,rt568,rt200,(139097675,1916097),rt569,rt569,rt373,rt435],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt2,rt1,rt5,rt0,rt0,rt0,rt1,rt56,rt0,rt2,rt1,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt4,(131968168,2023459),rt490,rt636,(185313111,1406384),rt570,rt571] [rt113,rt113,rt113,rt113,rt113,rt113,rt572,rt572,rt5,rt5,rt398,rt201,rt201,rt201,rt398,rt201,rt201,rt201,rt398,rt201,rt491,rt573,rt573,rt570,rt571],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt1,rt4,rt0,rt0,rt105,rt11,rt661,rt2,rt0,rt576,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt178,rt492,rt637,rt179,rt574,rt374] [rt6,rt6,rt6,rt6,rt6,rt6,rt365,rt365,rt4,rt2,rt4,rt98,rt98,rt98,rt575,rt98,rt98,rt98,rt4,rt98,rt493,rt39,rt39,rt574,rt374],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt2,rt5,rt0,rt0,rt105,rt0,rt148,rt1,rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt4,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt489,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt20,rt11,rt4,rt4,rt20,rt4,rt1,rt11,rt4,rt4,rt576,rt1,rt20,rt2,rt0,rt2,rt2,rt0,rt0,rt178,rt85,rt124,rt179,rt39,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt57,rt57,rt2,rt0,rt68,rt22,rt22,rt22,rt68,rt22,rt22,rt22,rt68,rt22,rt86,rt39,rt39,rt39,rt59]]
private theorem success : checkAll p_27_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_3_1_0_0 lg mn ≤ 86052066393930725 := by decide +kernel
theorem cert : Cert p_27_3_1_0_0 vx1 86052066393930725 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_3_1_0_0 86052066393930725 ≤ 88882212767910141 := by decide +kernel
end p_27_3_1_0_0_v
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

namespace p_27_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![1097403288367,74852169264,15281949043,0],
vx64,
vx0,
vx65,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,704952028658,37493429128,1276064318],
![17256144161000,0,79063006935,0],
![18753295401306,0,0,0],
vx66,
![24447458199695,242185208051,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1338519965038,95737736321,16617081460,456013698]
  | some i => match i.val with
    | 1 => ![635935335965,51513263387,12004901818,249721230]
    | 3 => ![585363818747,51513496085,11046669229,249721289]
    | 4 => ![585363818747,51513496085,11046669229,249721289]
    | 5 => ![1582229779038,95737736321,16617081675,456013698]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => ![1338519965038,95737736321,17742281890,456013698]
    | 13 => vx11
    | 15 => ![1963380459039,95737736321,16617081675,456013698]
    | 16 => ![2624527525038,133524096434,35287846477,363763668]
    | 17 => ![1472091219039,95737736321,16617081460,456013698]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt0,rt0,rt4,rt0,rt173,rt1,rt0,(170330969,1530865),rt0,rt4,rt0,rt1,rt0,rt1,rt1,rt0,(87854891,3106927),rt366,rt367,rt577,rt181,rt177] [rt7,rt7,rt7,rt7,rt7,rt7,rt218,rt218,rt0,rt638,rt399,rt202,rt202,rt202,rt399,rt202,rt202,rt202,rt399,rt202,rt368,rt181,rt181,rt181,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt2,rt2,rt251,rt1,rt2,rt90,rt0,rt1,rt1,rt0,rt0,rt0,rt0,rt4,rt0,rt2,rt0,rt578,rt213,rt214,rt326,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt327,rt327,rt235,rt99,rt99,rt99,rt235,rt99,rt99,rt99,rt235,rt99,rt230,rt53,rt53,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt5,rt2,rt0,rt4,rt0,rt90,rt2,rt1,rt1,rt2,rt2,rt2,rt1,rt0,(234975644,1079526),rt2,rt2,rt578,rt213,rt214,rt326,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt327,rt327,rt235,rt99,rt99,rt99,rt235,rt99,rt99,rt99,rt235,rt99,rt230,rt53,rt53,rt53,rt91],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt0,rt4,rt0,rt2,rt38,rt0,rt14,rt2,rt0,rt0,rt0,rt0,rt0,rt0,rt4,rt639,rt0,rt5,rt164,rt684,rt685,rt188,rt30,rt328] [rt3,rt3,rt3,rt3,rt3,rt3,rt221,rt221,rt0,rt0,rt400,rt18,rt18,rt18,rt400,rt18,rt18,rt18,rt400,rt18,(153285967,1725513),rt30,rt30,rt30,rt328],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt1,rt1,rt0,rt0,rt38,rt0,rt14,rt0,rt4,rt494,rt0,rt0,rt2,rt4,rt0,rt2,rt0,rt2,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt0,rt0,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt4,rt0,rt4,rt1,rt1,rt4,rt14,rt0,rt1,rt0,rt4,rt2,rt1,rt4,rt1,rt1,rt2,rt5,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt0,rt1,rt0,rt2,rt38,rt427,rt14,rt5,rt0,rt1,rt0,rt1,rt5,rt2,rt1,rt0,rt1,rt2,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt0,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt11,rt11,rt23,rt2,rt2,rt1,rt0,rt176,rt5,rt1,rt20,rt1,rt20,rt1,rt4,rt2,rt20,rt20,rt11,(93685252,2904991),rt151,rt152,rt4,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt0,rt62,rt203,rt203,rt203,rt62,rt203,rt203,rt203,rt62,rt203,rt182,rt579,rt579,rt30,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt0,rt4,rt2,rt0,rt38,rt1,rt14,rt0,rt2,rt0,rt0,rt2,rt1,rt1,rt0,rt2,rt0,rt4,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt0,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt0,rt2,rt1,rt0,rt0,rt14,rt2,rt5,rt0,rt5,rt1,rt2,rt5,rt1,rt2,rt0,rt0,rt164,rt686,rt687,rt188,rt30,rt329] [rt3,rt3,rt3,rt3,rt3,rt3,rt223,rt223,rt1,rt0,rt436,rt18,rt18,rt18,rt436,rt18,rt18,rt18,rt436,rt18,rt688,rt30,rt30,rt30,rt329],
quote90 0 133523302147 0 250671290 990891 0 0 [rt0,rt0,rt1,rt1,rt1,rt0,rt1,rt689,rt1,rt0,rt2,rt2,rt1,rt1,rt1,rt0,rt1,rt2,rt1,(139857790,1904650),rt690,rt691,(192188392,1349440),rt580,rt581] [rt190,rt190,rt0,rt190,rt190,rt190,rt582,rt582,rt0,rt0,rt401,rt204,rt204,rt204,rt401,rt204,rt204,rt204,rt401,rt204,(187578844,1387618),rt583,rt583,rt580,rt581],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt1,rt2,rt1,rt1,rt1,rt14,rt0,rt0,rt1,rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt164,rt692,rt693,rt0,rt30,rt330] [rt3,rt3,rt3,rt3,rt3,rt3,rt225,rt225,rt584,rt584,rt402,rt18,rt18,rt18,rt402,rt18,rt18,rt18,rt402,rt18,(149662274,1766894),rt30,rt30,rt30,rt330],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt2,rt2,rt2,rt4,rt0,rt1,rt14,rt1,rt0,rt0,rt1,rt4,rt0,rt0,rt2,rt0,rt2,rt1,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt20,rt20,rt11,rt4,rt11,rt11,rt0,rt14,rt1,rt2,rt1,rt0,rt11,rt2,rt2,rt4,rt1,rt5,rt1,rt164,rt151,rt152,rt0,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt1,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt4,rt30,rt30,rt30,rt43]]
private theorem success : checkAll p_27_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_0_0_0 lg mn ≤ 93749632139746748 := by decide +kernel
theorem cert : Cert p_27_8_0_0_0 vx1 93749632139746748 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_0_0_0 93749632139746748 ≤ 96741001236023948 := by decide +kernel
end p_27_8_0_0_0_v

namespace p_27_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![406923705223,0,11849165900,0],
![0,0,959931797,0],
![0,45384504481,2724508277,0],
vx16,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx54,
![16907999857001,270653930373,0,1247365665],
![0,0,0,5275],
![16945028558206,584682347285,0,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1338519965037,95737736321,16617081476,456014153]
  | some i => match i.val with
    | 1 => ![635935335964,51513252455,12004901817,249721334]
    | 3 => ![585363818747,51513487353,11046669219,249721334]
    | 4 => ![585363818747,51513487353,11046669219,249721334]
    | 5 => ![1582229779037,95737736321,16617081476,456014153]
    | 7 => vx38
    | 9 => vx38
    | 10 => vx38
    | 12 => ![1338519965037,95737738081,17742281996,456014153]
    | 13 => vx38
    | 15 => ![1963380459038,95737736321,16617081506,456014153]
    | 16 => ![2549998171038,132557432428,36598016401,359743103]
    | 17 => ![1472091219038,95737736321,16617081476,456014153]
    | 18 => vx38
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt0,rt0,rt1,rt0,rt1,rt173,rt1,rt0,(158471145,1666300),rt2,rt0,rt1,rt1,rt2,rt4,rt1,rt1,rt527,rt245,rt246,rt275,rt145,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt218,rt218,rt312,rt312,rt219,rt25,rt25,rt25,rt219,rt25,rt25,rt25,rt219,rt25,rt1,rt236,rt236,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt5,rt2,rt251,rt1,rt0,rt90,rt2,rt0,rt1,rt2,rt0,rt0,rt2,rt2,rt2,rt0,rt0,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt0,rt114,rt114,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt0,rt5,rt1,rt2,rt1,rt1,rt90,rt0,rt1,rt1,rt1,rt2,rt0,rt0,rt0,rt2,rt654,rt0,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt389,rt114,rt114,rt72,rt73],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt4,rt1,rt1,rt0,rt0,rt38,rt2,rt14,rt2,rt0,rt1,rt0,rt0,rt1,rt2,rt0,rt626,rt0,(318323584,753179),rt78,rt351,rt352,rt48,rt19,rt227] [rt3,rt3,rt3,rt3,rt3,rt3,rt221,rt221,rt1,rt1,rt222,rt8,rt8,rt8,rt222,rt8,rt8,rt8,rt222,rt8,rt0,rt40,rt40,rt19,rt227],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt5,rt2,rt2,rt1,rt5,rt38,rt4,rt14,rt1,rt0,rt109,rt0,rt0,rt1,rt4,rt0,rt626,rt360,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt5,rt1,rt0,rt4,rt2,rt38,rt1,rt14,rt1,rt2,rt109,rt5,rt0,rt2,rt0,rt1,rt1,rt1,rt2,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt14,rt0,rt1,rt109,rt4,rt1,rt0,rt1,rt2,rt1,rt0,rt2,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt2,rt0,rt2,rt1,rt2,rt1,rt176,rt0,rt1,(169774907,1537215),rt2,rt0,rt1,rt1,rt1,rt2,rt0,rt0,rt528,rt50,rt51,rt388,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt94,rt94,rt94,rt27,rt94,rt94,rt94,rt27,rt94,rt0,rt375,rt375,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt0,rt20,rt11,rt14,rt11,rt11,rt109,rt11,rt5,rt1,rt4,rt1,rt11,rt1,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt14,rt0,rt5,rt109,rt5,rt1,rt2,rt0,rt0,rt0,rt0,rt0,rt78,rt353,rt354,rt48,rt19,rt228] [rt3,rt3,rt3,rt3,rt3,rt3,rt223,rt223,rt0,(176204584,1481824),rt224,rt8,rt8,rt8,rt224,rt8,rt8,rt8,rt224,rt8,rt4,rt40,rt40,rt19,rt228],
quote90 0 132556646510 0 250671290 990891 0 0 [rt4,rt2,rt0,rt1,rt2,rt0,rt0,rt5,rt1,rt4,rt0,rt2,rt4,rt0,rt2,rt1,rt2,rt2,rt0,(137188432,1944848),(56766514,4885248),(90380450,3019454),(184038888,1416938),(117172397,2295800),(129692592,2057726)] [rt585,rt585,rt585,rt585,rt585,rt585,(115020210,2337833),(115020210,2337833),(219812800,1165151),(219812800,1165151),(133374911,2002275),rt495,rt495,rt495,(133374911,2002275),rt495,rt495,rt495,(133374911,2002275),rt495,rt4,(129487081,2060821),(129487081,2060821),(117172397,2295800),(129692592,2057726)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt4,rt1,rt0,rt2,rt1,rt38,rt1,rt14,rt2,rt4,rt1,rt0,rt4,rt1,rt1,rt0,rt1,rt0,rt2,rt78,rt355,rt356,rt48,rt19,rt229] [rt3,rt3,rt3,rt3,rt3,rt3,rt225,rt225,rt314,rt314,rt226,rt8,rt8,rt8,rt226,rt8,rt8,rt8,rt226,rt8,rt0,rt40,rt40,rt19,rt229],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt2,rt5,rt1,rt38,rt0,rt14,rt1,rt2,rt109,rt1,rt5,rt0,rt0,rt1,rt2,rt0,rt2,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt1,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt20,rt11,rt23,rt11,rt20,rt11,rt0,rt14,rt0,rt1,rt1,rt2,rt11,rt0,rt4,rt5,rt2,rt0,rt0,rt78,rt50,rt51,rt4,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt1,rt40,rt40,rt19,rt28]]
private theorem success : checkAll p_27_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_8_8_0_0 lg mn ≤ 91030357988771874 := by decide +kernel
theorem cert : Cert p_27_8_8_0_0 vx1 91030357988771874 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_8_8_0_0 91030357988771874 ≤ 94021727085049074 := by decide +kernel
end p_27_8_8_0_0_v

namespace p_27_9_0_0_0_v
private def lg : Ledger := ⟨vx1,vx34,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![1097403288366,0,15281949043,0],
vx64,
![0,74852169264,0,0],
vx65,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,432800923445,37493429128,149162026],
![17256144161000,272151105213,79063006935,1126902292],
![18753295401306,0,0,0],
![0,600498258351,221219,0],
![24447458199695,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![635935335967,51513263387,12004901818,249721230]
    | 3 => ![585363818748,51513468655,11046669229,249721289]
    | 4 => ![585363818748,51513468655,11046669229,249721289]
    | 5 => ![1582229779039,95737736321,16617081675,456013698]
    | 7 => vx22
    | 9 => vx22
    | 10 => vx22
    | 12 => ![1338519965039,95737736321,17742281890,456013698]
    | 13 => vx22
    | 15 => ![1963380459040,95737736321,16617081675,456013698]
    | 16 => ![2624527525039,213457569091,35287846477,363763668]
    | 17 => ![1472091219040,95737736321,16617081675,456013698]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt0,rt2,rt0,rt2,rt173,rt0,rt0,(170330969,1530865),rt2,rt0,rt0,rt1,rt2,rt0,rt5,rt0,(87854891,3106927),rt366,rt367,rt577,rt181,rt177] [rt7,rt7,rt7,rt7,rt7,rt7,rt218,rt218,rt638,rt638,rt399,rt202,rt202,rt202,rt399,rt202,rt202,rt202,rt399,rt202,rt368,rt181,rt181,rt181,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt5,rt2,rt0,rt251,rt163,rt2,rt90,rt1,rt0,rt694,rt0,rt2,rt0,rt2,rt4,rt1,rt0,rt2,rt578,rt213,rt214,rt326,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt327,rt327,rt235,rt99,rt99,rt99,rt235,rt99,rt99,rt99,rt235,rt99,rt230,rt53,rt53,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt0,rt2,rt4,rt2,rt163,rt2,rt90,rt0,rt0,rt694,rt0,rt4,rt0,rt0,rt1,rt1,rt0,rt4,rt578,rt213,rt214,rt326,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt327,rt327,rt235,rt99,rt99,rt99,rt235,rt99,rt99,rt99,rt235,rt99,rt230,rt53,rt53,rt53,rt91],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt2,rt0,rt2,rt1,rt38,rt0,rt14,rt0,rt0,rt1,rt2,rt2,rt0,rt2,rt2,rt639,rt1,rt5,rt164,rt684,rt685,rt188,rt30,rt328] [rt3,rt3,rt3,rt3,rt3,rt3,rt221,rt221,rt4,(199199597,1291371),rt400,rt18,rt18,rt18,rt400,rt18,rt18,rt18,rt400,rt18,rt4,rt30,rt30,rt30,rt328],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt2,rt2,rt0,rt0,rt38,rt2,rt14,rt2,rt4,rt4,rt2,rt0,rt0,rt1,rt1,rt639,rt4,rt0,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt1,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt0,rt38,rt0,rt14,rt0,rt2,rt494,rt0,rt0,rt2,rt1,rt5,rt0,rt0,rt0,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt2,rt1,rt1,rt0,rt0,rt427,rt14,rt2,rt2,rt0,rt0,rt0,rt5,rt5,rt1,rt0,rt0,rt1,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt4,rt1,rt4,rt0,rt2,rt83,rt4,rt176,rt4,rt11,rt11,rt0,rt20,rt4,rt11,rt2,rt4,rt1,rt1,(93685252,2904991),rt151,rt152,rt1,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt1,rt165,rt62,rt203,rt203,rt203,rt62,rt203,rt203,rt203,rt62,rt203,rt182,rt579,rt579,rt30,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt5,rt1,rt1,rt4,rt0,rt0,rt14,rt2,rt1,rt1,rt1,rt0,rt0,rt2,rt0,rt1,rt2,rt2,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt2,rt0,rt2,rt0,rt38,rt0,rt14,rt2,rt2,rt0,rt5,rt4,rt2,(307814366,790106),rt2,rt0,rt1,rt4,rt164,rt686,rt687,rt188,rt30,rt329] [rt3,rt3,rt3,rt3,rt3,rt3,rt223,rt223,rt0,rt4,rt4,rt18,rt18,rt18,rt436,rt18,rt18,rt18,rt436,rt18,rt688,rt30,rt30,rt30,rt329],
quote90 0 213456788272 0 250671290 990891 0 0 [rt2,rt4,rt1,rt2,rt0,rt0,rt1,rt689,rt1,rt4,rt1,rt0,rt2,rt2,rt0,rt1,rt1,rt2,rt4,(139857790,1904650),rt690,rt691,(192188392,1349440),rt580,rt581] [rt190,rt190,rt190,rt190,rt190,rt190,rt582,rt582,rt2,rt0,rt401,rt204,rt204,rt204,rt401,rt204,rt204,rt204,rt401,rt204,rt0,rt583,rt583,rt580,rt581],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt5,rt2,rt1,rt0,rt38,rt2,rt14,rt0,rt1,rt494,rt0,rt1,rt2,rt0,rt0,rt2,rt2,rt2,rt164,rt692,rt693,rt188,rt30,rt330] [rt3,rt3,rt3,rt3,rt3,rt3,rt225,rt225,rt584,rt584,rt402,rt18,rt18,rt18,rt402,rt18,rt18,rt18,rt402,rt18,(149662274,1766894),rt30,rt30,rt30,rt330],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt0,rt1,rt2,rt0,rt0,rt1,rt14,rt1,rt1,rt494,rt0,rt1,rt1,rt1,rt2,rt0,rt0,rt0,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt4,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt4,rt4,rt1,rt11,rt4,rt0,rt14,rt0,rt1,rt0,rt1,rt20,rt1,rt0,rt0,rt1,rt0,rt0,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt4,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43]]
private theorem success : checkAll p_27_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_0_0_0 lg mn ≤ 91941001508332726 := by decide +kernel
theorem cert : Cert p_27_9_0_0_0 vx1 91941001508332726 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_0_0_0 91941001508332726 ≤ 94836048756085542 := by decide +kernel
end p_27_9_0_0_0_v

namespace p_27_9_1_0_0_v
private def lg : Ledger := ⟨vx1,vx34,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![1097403288366,74852169264,15281949043,0],
vx64,
vx0,
vx65,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723595,432800923445,37493429128,149162026],
![17256144161000,272151105213,79063006935,1126902292],
vx0,
![18753295401306,358313050300,221218,0],
![24447458199695,242185208051,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1338519965038,95737736321,16617081515,456013698]
  | some i => match i.val with
    | 1 => ![635935335966,51513263387,12004901818,249721230]
    | 3 => ![585363818748,51513496085,11046669229,249721289]
    | 4 => ![585363818748,51513496085,11046669229,249721289]
    | 5 => ![1582229779038,95737736321,16617081675,456013698]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => ![1338519965038,95737736321,17742281890,456013698]
    | 13 => vx11
    | 15 => ![1963380459039,95737736321,16617081500,456013698]
    | 16 => ![2624527525038,133524096434,35287846477,363763668]
    | 17 => ![1472091219039,95737736321,16617081675,456013698]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt0,rt1,rt4,rt1,rt1,rt173,rt1,rt0,rt4,rt0,rt2,rt0,rt1,rt0,rt11,rt0,rt2,(87854891,3106927),rt366,rt367,rt577,rt181,rt177] [rt7,rt7,rt7,rt7,rt7,rt7,rt218,rt218,rt638,rt638,rt399,rt202,rt202,rt202,rt399,rt202,rt202,rt202,rt399,rt202,rt368,rt181,rt181,rt181,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt5,rt2,rt1,rt2,rt163,rt2,rt90,rt0,rt0,rt694,rt1,rt0,rt1,rt2,rt1,rt0,rt1,rt1,rt578,rt213,rt214,rt326,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt327,rt327,rt235,rt99,rt99,rt99,rt235,rt99,rt99,rt99,rt235,rt99,rt230,rt53,rt53,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt5,rt0,rt1,rt4,(205190268,1247726),rt90,rt0,rt2,rt694,rt5,rt0,rt0,rt2,rt0,rt0,rt2,rt1,rt578,rt213,rt214,rt326,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt327,rt327,rt235,rt99,rt99,rt99,rt235,rt99,rt99,rt99,rt235,rt99,rt230,rt53,rt53,rt53,rt91],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt0,rt4,rt0,rt1,rt38,rt2,rt14,rt0,rt1,rt1,rt1,rt2,rt4,rt4,rt1,rt639,rt0,rt5,rt164,rt684,rt685,rt188,rt30,rt328] [rt3,rt3,rt3,rt3,rt3,rt3,rt221,rt221,rt0,rt0,rt400,rt18,rt18,rt18,rt400,rt18,rt18,rt18,rt400,rt18,(153285967,1725513),rt30,rt30,rt30,rt328],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt1,rt2,rt0,rt38,rt1,rt14,rt0,rt2,rt1,rt4,rt0,rt0,rt2,rt0,rt639,rt2,rt0,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt0,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt4,rt38,rt0,rt14,rt1,rt2,rt0,rt1,rt0,rt2,rt1,rt0,rt4,rt0,rt0,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt0,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt0,rt4,rt0,rt1,rt2,rt14,rt0,rt0,rt494,rt1,rt1,rt5,rt5,rt0,rt0,rt0,rt4,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt20,rt23,rt11,rt4,rt0,rt1,rt4,rt176,rt0,rt11,rt11,rt0,rt1,rt0,rt20,rt1,rt23,rt23,rt83,(93685252,2904991),rt151,rt152,rt0,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt1,rt1,rt62,rt203,rt203,rt203,rt62,rt203,rt203,rt203,rt62,rt203,rt4,rt579,rt579,rt30,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt0,rt2,rt2,rt0,rt0,rt2,rt14,rt0,rt0,rt494,rt0,rt2,rt0,rt1,rt0,rt2,rt0,rt0,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt1,rt1,rt0,rt4,rt1,rt14,rt0,rt56,rt0,rt56,rt2,rt1,rt5,rt0,rt0,rt0,rt0,rt164,rt686,rt687,rt0,rt30,rt329] [rt3,rt3,rt3,rt3,rt3,rt3,rt223,rt223,rt0,rt0,rt436,rt18,rt18,rt18,rt436,rt18,rt18,rt18,rt436,rt18,rt688,rt30,rt30,rt30,rt329],
quote90 0 133523302147 0 250671290 990891 0 0 [rt0,rt4,rt20,rt1,rt4,rt1,rt2,rt689,rt0,rt0,rt2,rt4,rt0,rt2,rt2,rt2,rt1,rt0,rt0,(139857790,1904650),rt690,rt691,(192188392,1349440),rt580,rt581] [rt190,rt190,rt190,rt190,rt190,rt190,rt582,rt582,rt2,rt2,rt401,rt204,rt204,rt204,rt401,rt204,rt204,rt204,rt401,rt204,rt1,rt583,rt583,rt580,rt581],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt1,rt1,rt0,rt14,rt0,rt1,rt1,rt2,rt4,rt0,rt2,rt0,rt4,rt1,rt2,rt164,rt692,rt693,rt188,rt30,rt330] [rt3,rt3,rt3,rt3,rt3,rt3,rt225,rt225,rt584,rt584,rt402,rt18,rt18,rt18,rt402,rt18,rt18,rt18,rt402,rt18,rt11,rt30,rt30,rt30,rt330],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt14,rt2,rt1,rt0,rt1,rt0,rt1,rt1,rt2,rt2,rt1,rt4,rt164,rt151,rt152,rt188,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt165,rt165,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt23,rt4,rt20,rt4,rt4,rt4,rt0,rt14,rt2,rt0,rt494,rt1,rt11,rt0,rt2,rt0,rt0,rt0,rt0,rt164,rt151,rt152,rt0,rt30,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt1,rt0,rt62,rt18,rt18,rt18,rt62,rt18,rt18,rt18,rt62,rt18,rt182,rt30,rt30,rt30,rt43]]
private theorem success : checkAll p_27_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_1_0_0 lg mn ≤ 89871837770952241 := by decide +kernel
theorem cert : Cert p_27_9_1_0_0 vx1 89871837770952241 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_1_0_0 89871837770952241 ≤ 92701984144931657 := by decide +kernel
end p_27_9_1_0_0_v

namespace p_27_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![406923705223,0,8077298578,0],
![0,0,7456307395,0],
vx44,
vx16,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx54,
![16907999857001,270653930373,0,1247370939],
vx33,
![0,584682347285,0,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx49
  | some i => match i.val with
    | 1 => ![635935335964,51513252455,12004901818,249721334]
    | 3 => vx18
    | 4 => vx18
    | 5 => ![1582229779037,95737736321,16617081477,456014154]
    | 7 => ![1338519965037,95737736321,16617081477,456014154]
    | 9 => ![1338519965037,95737736321,16617081477,456014154]
    | 10 => vx49
    | 12 => ![1338519965037,95737738081,17742281997,456014154]
    | 13 => vx49
    | 15 => ![1963380459038,95737736321,16617081507,456014154]
    | 16 => ![2553392427037,132405726165,36538348818,359499634]
    | 17 => ![1472091219038,95737736321,16617081477,456014154]
    | 18 => vx49
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt4,rt1,rt2,rt0,rt0,rt173,rt2,rt4,(158471145,1666300),rt2,rt2,rt2,rt1,rt0,rt0,(189079604,1375189),rt2,rt527,rt245,rt246,rt275,rt145,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt218,rt218,rt312,rt312,rt219,rt25,rt25,rt25,rt219,rt25,rt25,rt25,rt219,rt25,rt0,rt236,rt236,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt2,rt1,rt251,rt163,rt0,rt90,rt1,rt2,rt4,rt0,rt2,rt0,rt1,rt1,rt2,rt654,rt1,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt1,rt114,rt114,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt2,rt1,rt0,rt163,rt1,rt90,rt1,rt0,rt1,rt1,rt2,rt2,rt1,rt4,rt1,rt654,rt4,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt0,rt114,rt114,rt72,rt73],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt2,rt38,rt0,rt14,rt2,rt2,rt4,rt1,rt5,rt1,rt1,rt0,rt2,rt0,rt5,rt78,rt351,rt352,rt48,rt19,rt227] [rt3,rt3,rt3,rt3,rt3,rt3,rt221,rt221,rt628,rt628,rt222,rt8,rt8,rt8,rt222,rt8,rt8,rt8,rt222,rt8,rt651,rt40,rt40,rt19,rt227],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt2,rt4,rt2,rt38,rt4,rt14,rt4,rt1,rt1,rt0,rt2,rt2,rt2,rt1,rt0,rt0,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt1,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt2,rt0,rt2,rt38,rt4,rt14,rt2,rt2,rt1,rt2,rt0,rt5,rt0,rt0,rt2,rt4,rt1,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt1,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt2,rt1,rt0,rt4,rt4,rt14,rt1,rt1,rt109,rt0,rt2,rt2,rt0,rt0,rt2,rt1,rt1,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt0,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt1,rt4,rt2,rt1,rt2,rt0,rt176,rt0,rt2,rt1,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt0,rt528,rt50,rt51,rt388,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt94,rt94,rt94,rt27,rt94,rt94,rt94,rt27,rt94,rt175,rt375,rt375,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt4,rt0,rt0,rt0,rt1,rt20,rt14,rt1,rt83,rt109,rt23,rt0,rt20,rt4,rt0,rt4,rt0,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt2,rt0,rt2,rt2,rt4,rt0,rt14,rt1,rt5,rt109,rt56,rt1,rt2,rt2,rt1,rt2,rt4,rt2,rt78,rt353,rt354,rt48,rt19,rt228] [rt3,rt3,rt3,rt3,rt3,rt3,rt223,rt223,rt4,rt1,rt224,rt8,rt8,rt8,rt224,rt8,rt8,rt8,rt224,rt8,rt0,rt40,rt40,rt19,rt228],
quote90 0 132404933300 0 250671290 990891 0 0 [rt1,rt2,rt0,rt4,rt1,rt2,rt2,(250262609,993199),rt0,rt0,rt1,rt2,rt1,rt1,rt0,rt0,rt1,rt1,rt1,(137031413,1947212),(56801505,4882161),(90394136,3018980),(183971315,1417497),rt695,rt696] [rt331,rt331,rt331,rt331,rt331,rt331,rt11,rt11,(220065119,1163726),rt2,rt586,rt285,rt285,rt285,rt586,rt285,rt285,rt285,rt586,rt285,rt0,rt697,rt697,rt695,rt696],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt4,rt2,rt5,rt38,rt0,rt14,rt0,rt0,rt4,rt0,rt0,rt2,rt0,rt2,rt1,rt1,rt1,rt78,rt355,rt356,rt48,rt19,rt229] [rt3,rt3,rt3,rt3,rt3,rt3,rt225,rt225,rt314,rt314,rt226,rt8,rt8,rt8,rt226,rt8,rt8,rt8,rt226,rt8,rt698,rt40,rt40,rt19,rt229],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt14,rt0,rt1,rt109,rt4,rt2,rt2,rt2,rt0,rt0,rt0,rt1,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt11,rt20,rt1,rt4,rt4,rt4,rt2,rt14,rt0,rt0,rt109,rt1,rt11,rt0,rt1,rt4,rt0,rt4,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt40,rt40,rt19,rt28]]
private theorem success : checkAll p_27_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_8_0_0 lg mn ≤ 89221728918332597 := by decide +kernel
theorem cert : Cert p_27_9_8_0_0 vx1 89221728918332597 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_8_0_0 89221728918332597 ≤ 92116776166085413 := by decide +kernel
end p_27_9_8_0_0_v

namespace p_27_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![406923705222,0,7922789345,0],
![0,0,7610816628,0],
vx44,
vx16,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2549430114738,479581674134,49652860783,72832333],
![16907999857001,270653930373,60721919444,1247365665],
vx33,
![0,584682347285,0,5275],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1338519965038,95737736321,16617081477,456014153]
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901818,249721334]
    | 3 => vx18
    | 4 => vx18
    | 5 => ![1582229779038,95737736321,16617081507,456014153]
    | 7 => ![1338519965038,95737736321,16617081507,456014153]
    | 9 => vx50
    | 10 => vx50
    | 12 => ![1338519965038,95737738081,17742281997,456014153]
    | 13 => vx50
    | 15 => ![1963380459039,95737736321,16617081500,456014153]
    | 16 => ![2553392427038,132405726165,36538348818,359499633]
    | 17 => ![1472091219039,95737736321,16617081507,456014153]
    | 18 => vx50
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt0,rt1,rt587,rt0,rt173,rt2,rt0,rt1,rt1,rt0,rt1,rt2,rt0,rt4,rt0,rt0,rt527,rt245,rt246,rt275,rt145,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt218,rt218,rt312,rt312,rt219,rt25,rt25,rt25,rt219,rt25,rt25,rt25,rt219,rt25,rt0,rt236,rt236,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,(264881988,940959),rt5,rt1,rt2,rt163,rt0,rt90,rt4,rt0,rt625,rt1,rt4,rt2,rt0,rt4,rt0,rt0,rt2,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt0,rt114,rt114,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt2,rt0,rt1,rt163,rt0,rt90,rt2,rt2,rt1,rt1,rt4,rt0,rt0,rt2,rt4,rt0,rt1,rt313,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt111,rt111,rt174,rt174,rt112,rt25,rt25,rt25,rt112,rt25,rt25,rt25,rt112,rt25,rt389,rt114,rt114,rt72,rt73],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt1,rt0,rt1,rt38,rt1,rt14,rt1,rt0,rt109,rt1,rt0,rt0,rt2,rt2,rt2,rt2,rt5,rt78,rt351,rt352,rt48,rt19,rt227] [rt3,rt3,rt3,rt3,rt3,rt3,rt221,rt221,rt1,rt628,rt222,rt8,rt8,rt8,rt222,rt8,rt8,rt8,rt222,rt8,rt4,rt40,rt40,rt19,rt227],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt2,rt2,rt4,rt38,rt1,rt14,rt0,rt2,rt109,rt1,rt0,rt0,rt0,rt2,rt626,rt0,rt2,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt1,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt1,rt1,rt1,rt0,rt38,rt0,rt14,rt2,rt5,rt109,rt5,rt1,rt2,rt2,rt0,rt0,rt0,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt1,rt2,rt2,rt38,rt1,rt14,rt0,rt0,rt109,rt1,rt1,rt0,rt2,rt1,rt0,rt360,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt5,rt0,rt2,rt1,rt1,rt4,rt2,rt176,rt0,rt0,(169774907,1537215),rt2,rt0,rt2,rt0,rt5,rt1,rt0,rt0,rt528,rt50,rt51,rt388,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt94,rt94,rt94,rt27,rt94,rt94,rt94,rt27,rt94,rt175,rt375,rt375,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt4,rt1,rt0,rt0,rt4,rt4,rt14,rt4,rt23,rt109,rt11,rt2,rt1,rt4,rt0,rt4,rt360,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt14,rt2,rt5,rt4,rt5,rt1,rt0,rt5,rt1,rt0,rt0,rt1,rt78,rt353,rt354,rt48,rt19,rt228] [rt3,rt3,rt3,rt3,rt3,rt3,rt223,rt223,rt1,(176204584,1481824),rt224,rt8,rt8,rt8,rt224,rt8,rt8,rt8,rt224,rt8,rt0,rt40,rt40,rt19,rt228],
quote90 0 132404933300 0 327800896 719879 0 0 [rt0,rt0,rt2,rt0,rt1,rt1,rt2,(250262609,993199),rt0,rt0,rt1,rt2,rt2,rt2,rt4,rt5,rt0,rt0,rt0,(137031413,1947212),(56801505,4882161),(90394136,3018980),(183971315,1417497),rt695,rt696] [rt331,rt331,rt331,rt331,rt331,rt331,rt11,rt11,(220065119,1163726),(220065119,1163726),rt586,rt285,rt285,rt285,rt586,rt285,rt285,rt285,rt586,rt285,rt0,rt697,rt697,rt695,rt696],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt1,rt4,rt2,rt38,rt0,rt14,rt2,rt2,rt109,rt2,rt4,rt0,rt4,rt0,rt0,rt0,rt4,rt78,rt355,rt356,rt48,rt19,rt229] [rt3,rt3,rt3,rt3,rt3,rt3,rt225,rt225,rt314,rt314,rt226,rt8,rt8,rt8,rt226,rt8,rt8,rt8,rt226,rt8,rt4,rt40,rt40,rt19,rt229],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt1,rt2,rt2,rt0,rt0,rt1,rt14,rt0,rt1,rt109,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt23,rt4,rt11,rt1,rt23,rt0,rt14,rt2,rt1,rt1,rt1,rt0,rt1,rt0,rt1,rt0,rt360,rt0,rt78,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt26,rt26,rt47,rt47,rt27,rt8,rt8,rt8,rt27,rt8,rt8,rt8,rt27,rt8,rt4,rt40,rt40,rt19,rt28]]
private theorem success : checkAll p_27_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_27_9_9_0_0 lg mn ≤ 87152563108811392 := by decide +kernel
theorem cert : Cert p_27_9_9_0_0 vx1 87152563108811392 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_27_9_9_0_0 87152563108811392 ≤ 89982709482790808 := by decide +kernel
end p_27_9_9_0_0_v

namespace p_30_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![787853083000,0,9450396357,0],
![78142317773,152161247020,0,0],
vx0,
vx15,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,606854174377,34989666367,2099019139],
![19090484699017,0,41898530122,0],
vx67,
![0,655503712146,33814269229,0],
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![635935335963,51513249772,12004901708,249721230]
    | 3 => ![585363842948,51513339612,11046669530,249722045]
    | 4 => ![585363842948,51513339612,11046669530,249722045]
    | 5 => ![1582229789021,95737736321,16617081792,456013298]
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => ![1338519965036,95737736321,17742282162,456013298]
    | 13 => vx6
    | 15 => ![1963380493021,95737736321,16617081792,456013298]
    | 16 => ![2748211898036,135056312955,33113569007,216925076]
    | 17 => ![1472091253021,95737736321,16617081792,456013298]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt4,rt1,rt0,rt587,rt0,rt173,rt5,rt2,rt332,rt5,rt0,rt5,rt2,rt1,rt0,rt0,rt2,rt333,rt247,rt699,rt700,rt249,rt250] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt286,rt286,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt437,rt437,rt249,rt250],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,(309968292,782537),rt0,rt251,rt163,rt2,rt90,rt5,rt0,rt184,rt5,rt4,rt5,rt1,rt1,rt403,rt0,rt0,rt185,rt132,rt23,rt438,rt135,rt136] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt254,rt254,rt135,rt136],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt0,rt5,rt1,rt0,rt163,rt1,rt90,rt5,rt0,rt184,rt5,rt2,rt2,rt0,rt0,rt0,rt2,rt1,rt185,rt132,rt23,rt438,rt135,rt136] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt254,rt254,rt135,rt136],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt4,rt0,rt0,rt38,rt0,rt14,rt0,rt0,rt76,rt0,rt0,rt0,rt1,rt4,rt154,rt0,rt5,rt63,rt404,(96346137,2822137),rt237,rt422,rt423] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt37,rt37,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt439,rt116,rt116,rt422,rt423],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt0,rt2,rt4,rt38,rt2,rt14,rt1,rt1,rt76,rt1,rt0,rt2,rt0,rt2,rt154,rt0,rt1,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt1,rt14,rt2,rt2,rt76,rt5,rt0,rt5,rt2,rt4,rt1,rt1,rt2,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt4,rt2,rt2,rt1,rt0,rt0,rt2,rt14,rt5,rt5,rt76,rt5,rt4,rt5,rt0,rt2,rt1,rt0,rt0,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt1,rt4,rt11,rt1,rt1,rt4,rt1,rt176,rt0,rt23,rt20,rt0,rt4,rt2,rt23,rt1,rt20,rt11,rt11,rt496,rt64,rt287,(117871813,2282371),rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt405,rt20,rt10,rt10,rt10,rt11,rt10,rt10,rt10,rt11,rt10,rt65,rt701,rt701,rt35,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt2,rt4,rt0,rt1,rt0,rt14,rt2,rt2,rt76,rt5,rt4,rt2,rt1,rt1,rt0,rt0,rt2,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt2,rt0,rt0,rt1,rt1,rt4,rt14,rt0,rt2,rt76,rt5,rt0,rt2,rt588,rt0,rt154,(250648741,991019),rt2,rt63,rt406,(97883035,2777585),rt237,rt702,rt424] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt37,rt37,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt440,rt116,rt116,rt702,rt424],
quote90 0 135055527141 0 202924386 1260521 0 0 [rt0,rt0,rt20,rt0,rt0,rt2,rt0,rt2,rt0,rt2,rt0,rt1,rt1,rt1,rt0,rt0,rt1,rt0,rt2,rt497,rt407,(101047677,2685848),(135279839,1973589),rt703,rt704] [rt80,rt80,rt80,rt80,rt80,rt80,rt288,rt288,rt0,rt0,rt0,rt87,rt87,rt87,rt2,rt87,rt87,rt87,rt1,rt87,rt441,rt705,rt705,rt703,rt704],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt4,rt0,rt1,rt14,rt2,rt0,rt76,rt5,rt0,rt5,rt2,rt0,rt154,(250648741,991019),rt1,rt63,rt408,(95902030,2835011),rt237,rt425,rt426] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt37,rt37,rt205,rt16,rt16,rt16,rt205,rt16,rt16,rt16,rt205,rt16,rt409,rt116,rt116,rt425,rt426],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt1,rt1,rt1,rt14,rt5,rt0,rt76,rt5,rt0,rt5,rt0,rt2,rt0,rt1,rt4,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt11,rt20,rt1,rt2,rt11,rt23,rt2,rt14,rt4,rt1,rt20,rt1,rt4,rt2,rt0,rt1,rt154,rt0,rt5,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt1,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt23,rt10,rt65,rt116,rt116,rt35,rt71]]
private theorem success : checkAll p_30_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_16_16_0_0 lg mn ≤ 93868442159526263 := by decide +kernel
theorem cert : Cert p_30_16_16_0_0 vx1 93868442159526263 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_16_16_0_0 93868442159526263 ≤ 97011186948977007 := by decide +kernel
end p_30_16_16_0_0_v

namespace p_30_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
vx68,
![0,83562929966,0,0],
vx0,
![0,0,0,1504443913],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,475619925920,63187860148,924499339],
![16907999857001,270653930373,47268414479,0],
vx0,
![15021219562311,584682347285,1432322207,0],
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![635935335963,51513249772,12004901908,249721230]
    | 3 => ![585363813137,51513487353,11046669504,249721464]
    | 4 => ![585363813137,51513487353,11046669504,249721464]
    | 5 => ![1582229779036,95737736321,16617081510,456013510]
    | 7 => vx23
    | 9 => vx23
    | 10 => vx23
    | 12 => ![1338519965036,95737736321,17742282185,456013510]
    | 13 => vx23
    | 15 => ![1963380459038,95737736321,16617081510,456013510]
    | 16 => ![2435646511017,126762091047,38608233160,358280385]
    | 17 => ![1472091219038,95737736321,16617081510,456013510]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt4,rt0,rt1,rt0,rt2,rt587,rt1,rt173,rt2,rt1,rt589,rt5,rt0,rt5,rt0,rt4,rt1,rt590,rt0,rt591,rt245,rt246,(152035357,1739794),rt249,rt250] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt442,rt442,rt238,rt100,rt100,rt100,rt238,rt100,rt100,rt100,rt238,rt100,rt0,rt648,rt648,rt249,rt250],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt0,rt5,rt1,rt2,rt163,rt0,rt90,(304720953,800975),rt1,rt334,rt5,rt0,rt5,rt0,rt2,rt410,rt4,rt0,rt335,rt129,rt130,rt649,rt135,rt136] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt255,rt255,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt1,rt421,rt421,rt135,rt136],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt5,rt0,rt2,rt163,rt4,rt90,rt5,rt2,rt334,rt5,rt4,rt5,rt0,rt1,rt410,rt359,rt0,rt335,rt129,rt130,rt649,rt135,rt136] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt255,rt255,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt389,rt421,rt421,rt135,rt136],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt0,rt1,rt0,rt38,rt2,rt14,rt0,rt0,rt134,rt2,rt1,rt0,rt1,rt0,rt306,rt0,rt2,rt118,rt351,rt352,rt220,rt422,rt423] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt443,rt443,rt336,rt12,rt12,rt12,rt336,rt12,rt12,rt12,rt336,rt12,rt0,rt35,rt35,rt422,rt423],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt0,rt0,rt1,rt1,rt38,rt2,rt14,rt0,rt0,rt134,rt1,rt0,rt4,rt1,rt0,rt306,rt411,rt2,rt118,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt1,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt5,rt1,rt1,rt2,rt4,rt0,rt4,rt14,rt1,rt5,rt134,rt5,rt1,rt5,rt4,rt1,rt0,rt4,rt0,rt118,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt175,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt0,rt0,rt2,rt1,rt0,rt14,rt5,rt0,rt134,(290662044,850374),rt2,rt2,rt0,rt2,rt1,rt1,rt0,rt118,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt175,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt4,rt11,rt11,rt4,rt0,rt11,rt0,rt176,rt0,rt11,rt11,rt2,rt20,rt2,rt11,rt0,rt4,rt20,rt11,rt706,rt50,rt51,(154544460,1711141),rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt155,rt155,rt155,rt45,rt155,rt155,rt155,rt45,rt155,rt4,rt650,rt650,rt35,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt4,rt1,rt4,rt0,rt14,rt5,rt0,rt134,rt5,rt1,rt2,rt2,rt1,rt306,rt1,rt1,rt118,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt175,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt2,rt2,rt1,rt4,rt0,rt14,rt4,rt0,rt134,rt5,rt4,rt2,rt707,rt0,rt0,rt0,rt4,rt118,rt353,rt354,rt220,rt35,rt424] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt1,(147832807,1787786),rt337,rt12,rt12,rt12,rt337,rt12,rt12,rt12,rt337,rt12,rt2,rt35,rt35,rt35,rt424],
quote90 0 126761304877 0 250671290 990891 0 0 [rt1,rt1,rt2,rt2,rt0,rt1,rt2,rt5,rt5,rt0,rt0,rt2,rt0,rt2,rt2,rt2,rt0,rt1,rt1,rt708,rt468,rt469,(178175208,1465503),(111104818,2431188),(126143931,2123546)] [rt104,rt104,rt104,rt104,rt104,rt104,rt444,rt444,rt709,rt709,rt338,rt156,rt156,rt156,rt338,rt156,rt156,rt156,rt338,rt156,rt1,(125361515,2138569),(125361515,2138569),(111104818,2431188),(126143931,2123546)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt0,rt38,rt0,rt14,rt4,rt0,rt134,rt1,rt2,rt1,rt0,rt0,rt1,rt1,rt0,rt118,rt355,rt356,rt220,rt425,rt426] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt445,rt445,rt339,rt12,rt12,rt12,rt339,rt12,rt12,rt12,rt339,rt12,rt4,rt35,rt35,rt425,rt426],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt2,rt0,rt0,rt0,rt2,rt14,rt2,rt0,rt134,rt5,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt118,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt1,rt35,rt35,rt35,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt11,rt4,rt0,rt20,rt11,rt0,rt20,rt1,rt2,rt20,rt0,rt23,rt1,rt0,rt2,rt1,rt411,rt1,rt118,rt50,rt51,rt220,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt0,rt35,rt35,rt35,rt71]]
private theorem success : checkAll p_30_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_24_0_0 lg mn ≤ 91662496476600225 := by decide +kernel
theorem cert : Cert p_30_24_24_0_0 vx1 91662496476600225 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_24_0_0 91662496476600225 ≤ 94805241266050969 := by decide +kernel
end p_30_24_24_0_0_v

namespace p_30_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
vx68,
vx0,
vx0,
![0,83562929966,0,1504443913],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,117644120958,753118926],
![16907999857001,0,0,0],
![0,0,0,5754],
![16945028558206,584682347285,0,0],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901819,249721230]
    | 3 => vx51
    | 4 => vx51
    | 5 => vx69
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![1338519965037,95737736321,17742282009,456014154]
    | 13 => vx7
    | 15 => vx70
    | 16 => ![2435646487082,126762091047,38608233269,367945784]
    | 17 => ![1472091219038,95737736321,16617081489,456014154]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt4,rt1,rt1,rt0,rt2,rt173,rt5,rt2,rt589,rt5,rt0,rt5,rt1,rt0,rt1,rt590,rt0,rt591,rt245,rt246,rt275,rt145,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt442,rt442,rt238,rt100,rt100,rt100,rt238,rt100,rt100,rt100,rt238,rt100,rt1,rt361,rt361,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt1,rt251,rt1,rt1,rt90,rt2,rt1,rt334,rt5,rt498,rt5,rt0,rt2,rt410,rt359,rt0,rt335,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt255,rt255,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt0,rt209,rt209,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt5,rt0,rt0,rt1,rt2,rt90,rt5,rt1,rt334,rt5,rt498,rt5,rt2,rt1,rt410,rt359,rt0,rt335,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt255,rt255,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt0,rt209,rt209,rt72,rt73],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt2,rt38,rt1,rt14,rt0,rt2,rt134,rt2,rt0,rt0,rt4,rt0,rt306,rt0,(246349913,1015294),rt118,rt351,rt352,rt48,rt19,rt227] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt443,rt443,rt336,rt12,rt12,rt12,rt336,rt12,rt12,rt12,rt336,rt12,rt0,rt52,rt52,rt19,rt227],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt4,rt38,rt0,rt14,rt0,rt0,rt134,rt0,rt0,rt2,rt2,rt0,rt306,rt4,rt2,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt1,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt1,rt0,rt2,rt0,rt38,rt2,rt14,rt2,rt1,rt134,rt5,rt1,rt2,rt2,rt0,rt4,rt1,rt0,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt1,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt1,rt1,rt1,rt1,rt427,rt14,rt2,rt0,rt134,rt5,rt0,rt5,rt2,rt0,rt0,rt1,rt0,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt4,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt2,rt2,rt0,rt2,rt0,rt2,rt176,rt5,rt1,(132686434,2012643),rt5,rt0,rt2,rt0,rt0,rt4,rt411,rt1,rt706,rt50,rt51,rt388,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt155,rt155,rt155,rt45,rt155,rt155,rt155,rt45,rt155,rt0,rt428,rt428,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt1,rt4,rt1,rt2,rt23,rt4,rt14,rt23,rt20,rt134,rt20,rt0,rt4,rt4,rt1,rt23,rt4,rt0,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt1,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt2,rt2,rt4,rt4,rt0,rt2,rt14,rt2,rt2,rt134,rt5,rt2,rt0,rt707,rt5,rt0,rt1,rt1,rt118,rt353,rt354,rt48,rt19,rt228] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,(147832807,1787786),rt4,rt337,rt12,rt12,rt12,rt337,rt12,rt12,rt12,rt337,rt12,rt2,rt52,rt52,rt19,rt228],
quote90 0 126761304877 0 250671290 990891 0 0 [rt0,rt2,rt20,rt2,rt2,rt2,rt2,rt2,rt2,rt1,rt2,rt0,rt2,rt1,rt1,rt5,rt0,rt0,rt1,rt708,rt468,rt469,rt627,rt315,rt316] [rt104,rt104,rt104,rt104,rt104,rt104,rt444,rt444,rt1,rt1,rt338,rt156,rt156,rt156,rt338,rt156,rt156,rt156,rt338,rt156,rt653,rt429,rt429,rt315,rt316],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt4,rt1,rt0,rt38,rt0,rt14,rt2,rt2,rt134,rt5,rt1,rt56,rt0,rt0,rt0,rt0,rt1,rt118,rt355,rt356,rt48,rt19,rt229] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt445,rt445,rt339,rt12,rt12,rt12,rt339,rt12,rt12,rt12,rt339,rt12,rt698,rt52,rt52,rt19,rt229],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt4,rt1,rt1,rt0,rt2,rt14,rt56,rt0,rt134,rt5,rt0,rt5,rt2,rt4,rt0,rt1,rt1,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt4,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt23,rt4,rt20,rt0,rt11,rt20,rt4,rt20,rt0,rt2,rt11,rt0,rt11,rt2,rt1,rt4,rt0,rt411,rt2,rt118,rt50,rt51,rt1,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt0,rt52,rt52,rt19,rt28]]
private theorem success : checkAll p_30_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_24_8_0_0 lg mn ≤ 92389234511537306 := by decide +kernel
theorem cert : Cert p_30_24_8_0_0 vx1 92389234511537306 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_24_8_0_0 92389234511537306 ≤ 95531979300988050 := by decide +kernel
end p_30_24_8_0_0_v

namespace p_30_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![25266567190,0,4948261543,0],
![0,83562929966,3316003699,0],
vx0,
![0,0,0,1504443913],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,475619925920,117644120958,753124680],
![16907999857001,270653930373,0,0],
vx33,
vx55,
vx56] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901818,249721230]
    | 3 => ![585363813137,51513487353,11046669220,249721464]
    | 4 => ![585363813137,51513487353,11046669220,249721464]
    | 5 => vx69
    | 7 => vx24
    | 9 => vx24
    | 10 => vx24
    | 12 => ![1338519965037,95737736321,17742282008,456014154]
    | 13 => vx24
    | 15 => vx70
    | 16 => ![2435646487082,126762091047,38608233268,367945784]
    | 17 => ![1472091219038,95737736321,16617081488,456014154]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt4,rt2,rt2,rt2,rt0,rt2,rt173,rt5,rt0,rt589,rt5,rt1,rt2,rt0,rt2,rt1,rt590,rt0,rt591,rt245,rt246,rt275,rt145,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt442,rt442,rt238,rt100,rt100,rt100,rt238,rt100,rt100,rt100,rt238,rt100,rt0,rt236,rt236,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt5,rt0,rt251,rt163,rt0,rt90,rt5,rt0,rt334,rt5,rt1,rt5,(203864050,1255215),rt1,rt4,rt359,rt2,rt335,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt255,rt255,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt1,rt114,rt114,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt1,rt5,rt0,rt4,rt163,rt0,rt90,rt5,rt1,rt334,rt2,rt1,rt2,rt1,rt1,rt1,rt359,rt2,rt335,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt255,rt255,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt1,rt114,rt114,rt72,rt73],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt1,rt2,rt1,rt1,rt38,rt0,rt14,rt0,rt0,rt134,rt2,rt0,rt2,rt0,rt2,rt306,rt0,(246349913,1015294),rt118,rt351,rt352,rt48,rt19,rt227] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt443,rt443,rt336,rt12,rt12,rt12,rt336,rt12,rt12,rt12,rt336,rt12,rt651,rt40,rt40,rt19,rt227],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt2,rt38,rt0,rt14,rt0,rt0,rt134,rt2,rt0,rt1,rt0,rt0,rt306,rt411,rt2,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt0,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt2,rt2,rt2,rt0,rt0,rt14,rt2,(282742531,878201),rt134,rt5,rt0,rt2,rt0,rt0,rt0,rt411,rt1,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt2,rt1,rt4,rt2,rt0,rt1,rt14,rt2,rt0,rt134,rt5,rt0,rt56,rt0,rt0,rt1,rt1,rt2,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt4,rt23,rt20,rt0,rt2,rt1,rt2,rt176,rt4,rt4,rt11,rt0,rt11,rt5,rt20,rt1,rt4,rt23,rt4,rt706,rt50,rt51,rt388,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt155,rt155,rt155,rt45,rt155,rt155,rt155,rt45,rt155,rt1,rt375,rt375,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt14,rt5,rt4,rt134,rt5,rt0,rt0,rt0,rt0,rt306,rt1,rt0,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt0,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt4,rt1,rt0,rt2,rt14,rt0,rt5,rt134,rt2,rt2,rt2,rt707,rt2,rt306,(230541030,1104568),rt2,rt118,rt353,rt354,rt48,rt19,rt228] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt4,rt1,rt337,rt12,rt12,rt12,rt337,rt12,rt12,rt12,rt337,rt12,rt0,rt40,rt40,rt19,rt228],
quote90 0 126761304877 0 202924386 1260521 0 0 [rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt5,rt56,rt2,rt4,rt2,rt0,rt5,rt2,rt2,rt1,rt1,rt0,rt708,rt468,rt469,rt627,rt315,rt316] [rt104,rt104,rt104,rt104,rt104,rt104,rt444,rt444,rt709,rt709,rt338,rt156,rt156,rt156,rt338,rt156,rt156,rt156,rt338,rt156,rt1,rt710,rt710,rt315,rt316],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt1,rt2,rt1,rt38,rt1,rt14,rt0,rt2,rt134,rt1,rt4,rt0,rt2,rt1,rt306,(173586569,1503508),rt1,rt118,rt355,rt356,rt48,rt19,rt229] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt445,rt445,rt339,rt12,rt12,rt12,rt339,rt12,rt12,rt12,rt339,rt12,rt0,rt40,rt40,rt19,rt229],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt1,rt4,rt2,rt0,rt4,rt1,rt14,rt5,rt0,rt134,rt5,rt4,rt2,rt0,rt0,rt306,rt411,rt1,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt1,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt11,rt4,rt4,rt4,rt11,rt0,rt14,rt2,rt2,rt134,rt2,rt11,rt1,rt4,rt0,rt0,rt1,rt0,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt4,rt40,rt40,rt19,rt28]]
private theorem success : checkAll p_30_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_30_8_8_0_0 lg mn ≤ 92331024770322343 := by decide +kernel
theorem cert : Cert p_30_8_8_0_0 vx1 92331024770322343 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_30_8_8_0_0 92331024770322343 ≤ 95473769559773087 := by decide +kernel
end p_30_8_8_0_0_v

namespace p_31_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![865995400772,2953604025,9450396357,0],
![0,4038933085,0,0],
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
vx71,
![17780971077000,272439444732,88542448064,724030186],
vx46,
![0,619351833432,1432277963,0],
vx72] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335966,51513249772,12004901907,249721230]
    | 3 => ![585363824751,51513383225,11046669345,249721316]
    | 4 => ![585363824751,51513383225,11046669345,249721316]
    | 5 => vx73
    | 7 => vx3
    | 9 => vx3
    | 10 => vx3
    | 12 => vx74
    | 13 => vx3
    | 15 => vx75
    | 16 => ![2748211898039,135056312955,33113569007,354891093]
    | 17 => vx76
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt2,rt4,rt1,rt2,rt173,rt2,rt1,rt332,rt5,rt2,rt2,rt4,rt2,rt1,rt1,rt1,rt333,rt247,rt305,(168187080,1555348),rt324,rt177] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt286,rt286,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt592,rt592,rt324,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt5,rt5,rt4,rt251,rt1,rt0,rt90,rt56,rt0,rt184,rt2,rt0,rt5,rt1,rt1,rt0,rt0,rt0,rt185,rt132,rt168,rt593,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt340,rt340,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt5,rt2,rt4,rt1,rt0,rt90,rt5,rt0,rt184,rt5,rt0,rt5,rt0,rt2,rt403,rt1,rt0,rt185,rt132,rt168,rt593,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt340,rt340,rt53,rt91],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt2,rt38,rt2,rt14,rt2,rt2,rt76,rt0,rt0,rt2,rt4,rt0,rt154,rt1,rt5,rt63,rt404,rt499,rt166,rt594,rt328] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt1,rt37,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt439,rt36,rt36,rt594,rt328],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt0,rt1,rt4,rt1,rt38,rt1,rt14,rt2,rt2,rt76,rt0,rt1,rt2,rt0,rt1,rt154,rt2,rt4,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt4,rt0,rt2,rt0,rt4,rt0,rt14,rt1,rt5,rt76,rt5,rt0,rt2,rt0,rt0,rt0,rt1,rt4,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt0,rt0,rt2,rt0,rt2,rt14,rt5,rt2,rt4,rt2,rt1,rt2,rt0,rt0,rt154,rt0,rt2,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt4,rt20,rt11,rt4,rt0,rt4,rt0,rt176,rt0,rt20,rt4,rt0,rt20,rt1,rt1,rt0,rt83,rt11,rt11,rt496,rt64,rt88,rt0,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt405,rt24,rt10,rt10,rt10,rt11,rt10,rt10,rt10,rt20,rt10,rt65,rt595,rt595,rt36,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt4,rt2,rt0,rt2,rt4,rt2,rt14,rt5,rt1,rt76,rt5,rt0,rt5,rt0,rt2,rt0,rt1,rt2,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt4,rt2,rt0,rt0,rt38,rt0,rt14,rt2,rt5,rt76,rt56,rt0,rt2,rt2,rt4,rt4,rt2,rt2,rt63,rt406,rt500,rt166,rt30,rt329] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt37,rt1,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt440,rt36,rt36,rt30,rt329],
quote90 0 135055527141 0 250671290 990891 0 0 [rt2,rt1,rt0,rt1,rt1,rt2,rt4,rt501,rt2,rt0,rt0,rt2,rt2,rt5,rt0,rt4,rt4,rt1,rt1,rt497,rt407,rt502,(188104208,1383267),rt596,rt597] [rt80,rt80,rt80,rt80,rt80,rt80,rt288,rt288,rt5,rt0,rt598,rt87,rt87,rt87,rt598,rt87,rt87,rt87,rt2,rt87,rt441,rt599,rt599,rt596,rt597],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt1,rt2,rt1,rt38,rt1,rt14,rt0,rt2,rt76,rt1,rt0,rt2,rt1,rt0,rt1,rt0,rt2,rt63,rt408,rt503,rt166,rt600,rt330] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt37,rt37,rt205,rt16,rt16,rt16,rt205,rt16,rt16,rt16,rt205,rt16,rt409,rt36,rt36,rt600,rt330],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt14,rt5,rt0,rt76,rt5,rt2,rt5,rt1,rt1,rt1,rt0,rt0,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt4,rt11,rt4,rt11,rt23,rt1,rt14,rt2,rt0,rt4,rt0,rt4,rt2,rt4,rt2,rt0,rt0,rt0,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43]]
private theorem success : checkAll p_31_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_0_0_0_0 lg mn ≤ 92953279611251090 := by decide +kernel
theorem cert : Cert p_31_0_0_0_0 vx1 92953279611251090 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_0_0_0_0 92953279611251090 ≤ 95944648707528290 := by decide +kernel
end p_31_0_0_0_0_v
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

namespace p_31_11_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx13,
vx0,
![593634496691,0,10558167391,0],
![61052236571,114755480412,0,0],
vx0,
vx39,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,694219552902,37664951508,0],
![17256144161000,0,87299226125,708247913],
![18790716631905,0,0,0],
vx66,
![24410036969096,233837598933,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901818,249721277]
    | 3 => ![585363821984,51513496086,11046669345,249721296]
    | 4 => ![585363821984,51513496086,11046669345,249721296]
    | 5 => ![1240277826965,87647904617,15551151903,488400999]
    | 7 => vx25
    | 9 => vx25
    | 10 => vx25
    | 12 => ![1032521344331,87647904617,15947329048,488400999]
    | 13 => vx25
    | 15 => ![1624141257966,87830933696,15815019418,483334564]
    | 16 => ![2162855533965,127391731159,31582782943,407317959]
    | 17 => ![1211761180966,87647904617,15551151903,488400999]
    | 18 => vx25
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt2,rt1,rt4,rt11,rt0,rt446,rt2,rt2,(127434329,2098771),rt56,rt0,rt5,rt1,rt0,(180993692,1442159),rt0,rt0,(65729255,4197675),rt366,rt367,rt577,rt181,rt177] [rt13,rt13,rt13,rt13,rt13,rt13,rt256,rt256,rt711,rt711,rt412,rt206,rt206,rt206,rt412,rt206,rt206,rt206,rt412,rt206,rt368,rt181,rt181,rt181,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt390,rt5,rt0,rt391,rt1,rt376,rt257,rt5,rt1,rt601,rt2,rt0,rt5,rt2,rt0,(174049980,1499669),rt0,rt4,rt602,rt213,rt214,rt326,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt447,rt447,rt239,rt15,rt15,rt15,rt239,rt15,rt15,rt15,rt239,rt15,rt230,rt53,rt53,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,(286398559,865355),rt4,rt1,rt1,rt0,rt257,rt2,rt2,rt601,rt5,rt0,rt5,rt1,rt1,rt1,rt0,rt0,rt602,rt213,rt214,rt326,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt447,rt447,rt239,rt15,rt15,rt15,rt239,rt15,rt15,rt15,rt239,rt15,rt4,rt53,rt53,rt53,rt91],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt2,rt1,rt0,rt1,rt105,rt2,rt66,rt1,rt0,rt307,rt0,rt1,rt2,rt0,rt0,rt603,rt1,rt2,rt258,(47389687,5877147),(88116708,3097859),rt259,rt61,rt372] [rt6,rt6,rt6,rt6,rt6,rt6,rt260,rt260,rt187,rt187,rt604,rt46,rt46,rt46,rt604,rt46,rt46,rt46,rt604,rt46,rt4,rt61,rt61,rt61,rt372],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt0,rt2,rt5,rt1,rt105,rt2,rt66,rt0,rt2,rt307,rt4,rt0,rt4,rt1,rt0,rt603,rt1,rt0,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt1,rt1,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt61,rt61,rt61,rt59],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt4,rt1,rt4,rt0,rt4,rt0,rt66,rt1,rt5,rt307,rt0,rt1,rt5,rt1,rt1,rt1,rt0,rt1,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt187,rt187,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt61,rt61,rt61,rt59],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt1,rt5,rt2,rt0,rt105,rt0,rt66,rt2,rt2,rt307,rt5,rt4,rt5,rt0,rt0,rt1,rt4,rt2,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt187,rt187,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt4,rt61,rt61,rt61,rt59],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt2,rt2,rt5,rt1,rt0,rt0,rt0,rt448,rt2,rt0,(135232093,1974308),rt5,rt2,rt2,rt4,rt0,(192068778,1350431),rt1,rt4,(69751260,3947333),rt195,rt196,(171539762,1520460),rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt712,rt712,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt713,rt713,rt61,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt0,rt2,rt0,rt11,rt20,rt66,rt1,rt1,rt307,rt11,rt0,rt11,rt20,rt0,rt23,rt1,rt0,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt20,rt11,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt61,rt61,rt61,rt59],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt0,rt0,rt0,rt5,rt1,rt1,rt2,(108321996,2497540),rt0,rt2,(134557042,1984473),rt2,rt0,rt0,(235474843,1076707),rt1,(191110010,1358372),rt1,rt1,(69403076,3969005),(51347044,5414802),(89664545,3044249),(171389921,1521701),rt714,(133274054,2003794)] [rt605,rt605,rt605,rt605,rt605,rt605,(83236848,3289815),(83236848,3289815),(157923204,1672557),(157923204,1672557),(137074402,1946565),rt504,rt504,rt504,(137074402,1946565),rt504,rt504,rt504,(137074402,1946565),rt504,rt1,rt714,rt714,rt714,(133274054,2003794)],
quote90 0 127390948846 0 250671290 990891 0 0 [rt0,rt2,rt4,rt2,rt0,rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt4,rt2,rt1,rt2,rt2,rt0,(110897190,2436139),(56900799,4873401),(91836780,2969013),(189246958,1373803),rt715,rt716] [rt304,rt304,rt304,rt304,rt1,rt0,rt717,rt717,rt1,rt0,rt640,rt289,rt289,rt289,rt640,rt289,rt289,rt289,rt640,rt289,rt1,rt718,rt718,rt715,rt716],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt56,rt1,rt0,rt0,rt0,rt66,rt5,rt0,rt307,rt0,rt0,rt5,rt0,rt2,rt1,rt2,rt1,rt258,(47095703,5915330),(88001722,3101842),rt259,rt61,rt374] [rt6,rt6,rt6,rt6,rt6,rt6,rt261,rt261,rt187,rt187,rt606,rt46,rt46,rt46,rt606,rt46,rt46,rt46,rt606,rt46,rt1,rt61,rt61,rt61,rt374],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt5,rt1,rt1,rt0,rt1,rt66,rt5,rt0,rt307,rt5,rt4,rt5,rt2,rt0,rt0,rt0,rt1,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt187,rt187,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt61,rt61,rt61,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt4,rt4,rt4,rt11,rt4,rt1,rt23,rt0,rt0,rt4,rt0,rt11,rt0,rt1,rt0,rt603,rt2,rt0,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt187,rt187,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt61,rt61,rt61,rt59]]
private theorem success : checkAll p_31_11_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_0_0_0 lg mn ≤ 84839912432211802 := by decide +kernel
theorem cert : Cert p_31_11_0_0_0 vx1 84839912432211802 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_0_0_0 84839912432211802 ≤ 87734959679964618 := by decide +kernel
end p_31_11_0_0_0_v

namespace p_31_11_1_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx13,
vx0,
![593634496691,114755480412,10558167391,0],
vx0,
![61052236571,0,0,0],
vx39,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,694219552902,44789532920,708247913],
![17256144161001,0,80174644713,0],
vx0,
![18790716631905,592150649232,221218,0],
![24410036969096,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![635935335963,51513251478,12004901818,249721277]
    | 3 => ![585363821984,51513468656,11046669345,249721296]
    | 4 => ![585363821984,51513468656,11046669345,249721296]
    | 5 => ![1240277826964,87647904617,15551151903,488400999]
    | 7 => vx26
    | 9 => vx26
    | 10 => vx26
    | 12 => ![1032521344330,87647904617,15947329048,488400999]
    | 13 => vx26
    | 15 => ![1625121733966,87941629678,15785890200,483894294]
    | 16 => ![2162855533964,127391731159,31582782943,407317959]
    | 17 => ![1211761180966,87647904617,15551151903,488400999]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt5,rt0,rt0,rt357,rt4,rt446,rt5,rt0,(127434329,2098771),rt5,rt2,rt5,rt1,rt4,rt1,(200865653,1277572),rt1,(65729255,4197675),rt366,rt367,rt577,rt181,rt177] [rt13,rt13,rt13,rt13,rt13,rt13,rt256,rt256,rt711,rt711,rt412,rt206,rt206,rt206,rt412,rt206,rt206,rt206,rt412,rt206,rt368,rt181,rt181,rt181,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt390,rt5,rt0,rt2,rt4,rt376,rt257,rt5,rt0,rt601,rt2,rt1,rt5,rt2,rt4,(174049980,1499669),(195002993,1326129),rt2,rt602,rt213,rt214,rt326,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt447,rt447,rt239,rt15,rt15,rt15,rt239,rt15,rt15,rt15,rt239,rt15,rt230,rt53,rt53,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt4,rt5,rt0,rt2,rt252,rt0,rt257,rt5,rt0,rt601,rt5,rt1,rt5,rt2,rt0,rt0,rt0,rt1,rt602,rt213,rt214,rt326,rt53,rt91] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt447,rt447,rt239,rt15,rt15,rt15,rt239,rt15,rt15,rt15,rt239,rt15,rt230,rt53,rt53,rt53,rt91],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt2,rt1,rt0,rt2,rt105,rt0,rt66,rt2,rt1,rt307,rt1,rt1,rt0,rt2,rt1,rt603,rt0,rt0,rt258,(47389687,5877147),(88116708,3097859),rt259,rt61,rt372] [rt6,rt6,rt6,rt6,rt6,rt6,rt260,rt260,rt1,rt187,rt604,rt46,rt46,rt46,rt604,rt46,rt46,rt46,rt604,rt46,(151240368,1748873),rt61,rt61,rt61,rt372],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt4,rt4,rt0,rt1,rt105,rt2,rt66,rt1,rt0,rt307,rt1,rt0,rt0,rt0,rt0,rt603,rt4,rt1,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt187,rt187,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt61,rt61,rt61,rt59],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt1,rt2,rt4,rt2,rt1,rt1,rt66,rt0,rt5,rt307,rt2,rt0,rt5,rt0,rt0,rt0,rt2,rt2,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt187,rt187,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt4,rt61,rt61,rt61,rt59],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt0,rt2,rt0,rt0,rt105,rt0,rt66,rt5,rt0,rt4,rt5,rt0,rt5,rt2,rt2,rt603,rt2,rt2,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt187,rt187,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt61,rt61,rt61,rt59],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt2,rt0,rt5,rt1,rt0,(180510702,1446159),rt1,rt448,rt2,rt0,(135232093,1974308),rt2,rt2,rt56,rt1,rt0,(192068778,1350431),(211093145,1214392),rt4,(69751260,3947333),rt195,rt196,(171539762,1520460),rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt712,rt712,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt713,rt713,rt61,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt4,rt0,rt0,rt4,rt11,rt66,rt20,rt4,rt307,rt11,rt2,rt1,rt20,rt0,rt4,rt0,rt1,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt11,rt83,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt61,rt61,rt61,rt59],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt2,rt0,rt4,rt2,rt2,(181446947,1438405),rt2,(108122484,2502297),rt0,rt5,(134408426,1986711),rt5,rt0,rt2,(235214765,1078175),rt0,rt0,rt0,rt2,(69326421,3973776),(51357152,5413710),(89668499,3044112),(171356932,1521974),rt373,rt435] [rt180,rt180,rt180,rt180,rt180,rt180,(83083539,3296068),(83083539,3296068),(157748780,1674549),rt1,(137130112,1945726),rt505,rt505,rt505,(137130112,1945726),rt505,rt505,rt505,(137130112,1945726),rt505,(163902211,1604279),rt373,rt373,rt373,rt435],
quote90 0 127390948846 0 250671290 990891 0 0 [rt1,rt1,rt20,rt2,rt2,rt0,rt2,rt4,rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt0,rt4,(110897190,2436139),(56900799,4873401),(91836780,2969013),(189246958,1373803),rt715,rt716] [rt304,rt304,rt0,rt304,rt0,rt304,rt717,rt717,rt1,rt1,rt640,rt289,rt289,rt289,rt640,rt289,rt289,rt289,rt1,rt289,(181594313,1437184),rt718,rt718,rt715,rt716],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt4,rt1,rt56,rt2,rt2,rt105,rt2,rt66,rt5,rt0,rt307,rt5,rt0,rt56,rt4,rt0,rt4,rt1,rt1,rt258,(47095703,5915330),(88001722,3101842),rt259,rt61,rt374] [rt6,rt6,rt6,rt6,rt6,rt6,rt261,rt261,rt187,rt187,rt606,rt46,rt46,rt46,rt606,rt46,rt46,rt46,rt606,rt46,(150302139,1759587),rt61,rt61,rt61,rt374],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt56,rt0,rt1,rt0,rt4,rt66,rt2,rt0,rt307,rt5,rt0,rt5,rt0,rt1,rt1,rt2,rt1,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt187,rt187,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt4,rt61,rt61,rt61,rt59],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt20,rt20,rt83,rt20,rt1,rt20,rt2,rt66,rt0,rt4,rt4,rt2,rt11,rt2,rt2,rt1,rt4,rt2,rt0,rt258,rt195,rt196,rt259,rt61,rt59] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt4,rt187,rt101,rt33,rt33,rt33,rt101,rt33,rt33,rt33,rt101,rt33,rt231,rt61,rt61,rt61,rt59]]
private theorem success : checkAll p_31_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_1_0_0 lg mn ≤ 82886546848630391 := by decide +kernel
theorem cert : Cert p_31_11_1_0_0 vx1 82886546848630391 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_1_0_0 82886546848630391 ≤ 85716693222609807 := by decide +kernel
end p_31_11_1_0_0_v

namespace p_31_11_8_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx13,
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
![2931087252771,475619925920,117644120958,0],
![16907999857001,270653930373,0,764638348],
![0,0,0,5275],
![16982449788805,576334738167,0,0],
![24282261553196,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901819,249721277]
    | 3 => ![585363813384,51513487353,11046669221,249721464]
    | 4 => ![585363813384,51513487353,11046669221,249721464]
    | 5 => ![1240277826965,87647904617,15551151904,488401234]
    | 7 => vx27
    | 9 => vx27
    | 10 => vx27
    | 12 => ![1032521344331,87647904617,15947328944,488401234]
    | 13 => vx27
    | 15 => ![1624163858967,87874613324,15814348403,482125234]
    | 16 => ![1997651909951,122903807368,34486940132,409996364]
    | 17 => ![1211761180967,87647904617,15551151904,488401234]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,(306786480,793718),rt0,rt0,rt357,rt0,rt446,rt5,rt0,rt589,rt0,rt0,rt5,rt2,rt1,rt0,rt590,rt1,rt591,rt245,rt246,rt275,rt145,rt146] [rt13,rt13,rt13,rt13,rt13,rt13,rt256,rt256,rt719,rt719,rt238,rt100,rt100,rt100,rt238,rt100,rt100,rt100,rt238,rt100,rt0,rt236,rt236,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt2,rt0,rt391,rt252,rt376,rt257,rt2,rt1,rt334,rt5,rt498,rt5,rt2,rt5,rt410,rt359,rt2,rt335,rt129,rt130,rt147,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt449,rt449,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt4,rt114,rt114,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt5,rt2,rt0,rt252,rt376,rt257,rt2,rt0,rt334,(255492803,973950),rt498,rt2,rt1,rt0,rt410,rt359,rt2,rt335,rt129,rt130,rt147,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt449,rt449,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt0,rt114,rt114,rt72,rt73],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt1,rt0,rt4,rt2,rt105,rt2,rt66,rt1,rt4,rt290,rt2,rt1,rt2,rt1,rt0,rt506,rt0,(246764245,1012955),rt262,(46148551,6038348),(86227456,3167845),rt263,rt119,rt720] [rt6,rt6,rt6,rt6,rt6,rt6,rt260,rt260,rt4,(139368896,1912013),rt607,rt32,rt32,rt32,rt607,rt32,rt32,rt32,rt607,rt32,rt1,rt138,rt138,rt119,rt720],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt0,rt0,rt4,rt105,rt2,rt66,rt0,rt0,rt290,rt0,rt2,rt0,rt4,rt0,rt506,rt1,rt0,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt721,rt138,rt138,rt119,rt157],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt1,rt1,rt0,rt2,rt105,rt0,rt66,rt0,rt5,rt290,rt2,rt2,rt5,rt2,rt0,rt1,rt4,rt0,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt4,rt138,rt138,rt119,rt157],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt1,rt5,rt4,rt0,rt1,rt0,rt66,rt2,rt4,rt290,rt5,rt2,rt5,rt0,rt0,rt506,rt1,rt4,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt0,rt138,rt138,rt119,rt157],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt1,rt4,rt0,rt4,rt11,rt0,rt448,rt2,rt11,rt23,rt0,rt4,rt2,rt4,rt1,rt20,rt4,rt4,(66629879,4141618),rt192,rt193,rt1,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt291,rt291,rt291,rt102,rt291,rt291,rt291,rt102,rt291,rt721,rt722,rt722,rt119,rt157],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt0,rt2,rt4,rt0,rt2,rt66,rt0,rt0,rt290,rt5,rt2,rt2,rt0,rt0,rt506,rt450,rt1,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt1,rt138,rt138,rt119,rt157],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt0,rt0,rt4,rt0,rt0,rt1,rt2,(108317402,2497649),rt0,rt5,(128501964,2078272),rt2,rt0,rt0,rt2,rt0,(182510044,1429600),rt2,rt2,(66279930,4163400),(50106141,5549178),(87775384,3109681),(161755887,1628790),rt723,rt724] [rt341,rt341,rt341,rt341,rt341,rt341,rt725,rt725,(150816645,1753712),(150816645,1753712),rt608,rt292,rt292,rt292,rt608,rt292,rt292,rt292,rt608,rt292,rt2,rt726,rt726,rt723,rt724],
quote90 0 122903019346 0 250671290 990891 0 0 [rt2,rt0,rt5,rt0,rt2,rt0,rt2,(236211865,1072544),rt2,rt1,rt1,rt5,rt0,rt5,rt1,rt0,rt0,rt0,rt2,(115418329,2329478),(53956532,5146541),(89281384,3057520),(182902650,1426348),rt727,rt728] [rt342,rt342,rt342,rt342,rt342,rt342,rt729,rt729,(207674642,1233696),rt2,rt609,rt293,rt293,rt293,rt609,rt293,rt293,rt293,rt609,rt293,rt2,rt730,rt730,rt727,rt728],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt4,rt1,rt0,rt105,rt2,rt66,rt0,rt0,rt290,rt4,rt1,rt4,rt1,rt2,rt1,rt1,rt4,rt262,(45854567,6076532),(86112470,3172535),rt263,rt119,rt731] [rt6,rt6,rt6,rt6,rt6,rt6,rt261,rt261,rt732,rt732,rt610,rt32,rt32,rt32,rt610,rt32,rt32,rt32,rt610,rt32,(195202889,1324473),rt138,rt138,rt119,rt731],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt4,rt5,rt2,rt2,rt0,rt2,rt66,rt2,rt4,rt290,rt2,rt0,rt2,rt1,rt0,rt1,rt450,rt0,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt0,rt138,rt138,rt119,rt157],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt83,rt4,rt11,rt1,rt4,rt11,rt1,rt66,rt0,rt4,rt11,rt0,rt11,rt1,rt0,rt4,rt0,rt1,rt1,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt721,rt138,rt138,rt119,rt157]]
private theorem success : checkAll p_31_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_8_0_0 lg mn ≤ 82499883686079068 := by decide +kernel
theorem cert : Cert p_31_11_8_0_0 vx1 82499883686079068 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_8_0_0 82499883686079068 ≤ 85394930933831884 := by decide +kernel
end p_31_11_8_0_0_v

namespace p_31_11_9_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx13,
vx0,
![171363139447,0,7723465359,0],
![0,78517088088,1648577375,0],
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
![2931087252771,475619925920,56380939118,0],
![16907999857001,270653930373,61263181840,764643623],
![16982449788805,0,0,0],
vx55,
![24282261553196,215265965476,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901818,249721277]
    | 3 => ![585363813384,51513487353,11046669220,249721464]
    | 4 => ![585363813384,51513487353,11046669220,249721464]
    | 5 => ![1240277826965,87647904617,15551151903,488401234]
    | 7 => vx28
    | 9 => vx28
    | 10 => vx28
    | 12 => ![1032521344331,87647904617,15947328944,488401234]
    | 13 => vx28
    | 15 => ![1624163858967,87874613324,15814348402,482124979]
    | 16 => ![1997651909951,122903807368,34486940131,409996364]
    | 17 => ![1211761180967,87647904617,15551151903,488401234]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt5,rt1,rt0,rt357,rt2,rt446,(317575886,755806),rt0,rt589,rt5,rt0,rt2,rt0,rt2,rt0,rt590,rt0,rt591,rt245,rt246,rt275,rt145,rt146] [rt13,rt13,rt13,rt13,rt13,rt13,rt256,rt256,rt719,rt719,rt238,rt100,rt100,rt100,rt238,rt100,rt100,rt100,rt238,rt100,(183464881,1421692),rt236,rt236,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt390,(286398559,865355),rt1,rt391,rt252,rt376,rt257,rt2,rt0,rt334,rt5,rt498,rt5,rt4,rt0,rt4,rt359,rt2,rt335,rt129,rt130,rt147,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt449,rt449,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt0,rt114,rt114,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt2,rt0,rt1,rt1,rt0,rt257,rt5,rt1,rt334,rt5,rt1,rt5,rt0,rt0,rt410,rt359,rt4,rt335,rt129,rt130,rt147,rt72,rt73] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt449,rt449,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt389,rt114,rt114,rt72,rt73],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt0,rt2,rt0,rt2,rt105,rt2,rt66,rt2,rt2,rt290,rt2,rt1,rt2,rt0,rt2,rt506,rt1,(246764245,1012955),rt262,(46148551,6038348),(86227456,3167845),rt263,rt119,rt720] [rt6,rt6,rt6,rt6,rt6,rt6,rt260,rt260,(139368896,1912013),(139368896,1912013),rt607,rt32,rt32,rt32,rt607,rt32,rt32,rt32,rt607,rt32,rt0,rt138,rt138,rt119,rt720],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt0,rt2,rt2,rt0,rt0,rt1,rt66,rt2,rt0,rt290,rt1,rt2,rt2,rt0,rt1,rt506,rt450,rt0,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt0,rt138,rt138,rt119,rt157],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt0,rt1,rt1,rt4,rt1,rt1,rt66,rt1,rt5,rt290,rt2,rt1,rt5,rt4,rt0,rt506,rt450,rt0,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt1,rt138,rt138,rt119,rt157],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt0,rt5,rt2,rt1,rt4,rt1,rt66,rt56,rt0,rt290,rt2,rt4,rt5,rt0,rt0,rt0,rt450,rt1,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt0,rt138,rt138,rt119,rt157],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt1,rt20,rt2,rt1,rt20,rt2,rt448,rt1,rt4,rt11,rt0,rt11,rt1,rt11,rt0,rt20,rt20,rt4,(66629879,4141618),rt192,rt193,rt1,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt291,rt291,rt291,rt102,rt291,rt291,rt291,rt102,rt291,rt4,rt722,rt722,rt119,rt157],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt2,rt2,rt2,rt0,rt1,rt0,rt66,rt5,rt0,rt290,rt2,rt0,rt56,rt0,rt2,rt0,rt450,rt2,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt0,rt138,rt138,rt119,rt157],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt1,rt2,rt0,rt0,rt2,rt4,rt0,(108317402,2497649),rt2,rt5,(128501964,2078272),rt5,rt0,rt0,rt2,rt4,rt1,rt1,rt1,(66279930,4163400),(50106141,5549178),(87775384,3109681),(161755887,1628790),rt723,rt724] [rt341,rt341,rt341,rt341,rt341,rt341,rt725,rt725,rt4,(150816645,1753712),rt608,rt292,rt292,rt292,rt608,rt292,rt292,rt292,rt608,rt292,rt0,rt726,rt726,rt723,rt724],
quote90 0 122903019346 0 202924386 1260521 0 0 [rt0,rt4,rt5,rt4,rt2,rt1,rt0,(236211865,1072544),rt2,rt5,rt2,rt2,rt0,rt5,rt1,rt1,rt0,rt1,rt1,(115418329,2329478),(53956532,5146541),(89281384,3057520),(182902650,1426348),rt727,rt728] [rt342,rt342,rt342,rt342,rt342,rt342,rt729,rt729,(207674642,1233696),(207674642,1233696),rt609,rt293,rt293,rt293,rt609,rt293,rt293,rt293,rt609,rt293,rt0,rt730,rt730,rt727,rt728],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt4,rt0,rt2,rt0,rt0,rt105,rt1,rt66,rt4,rt0,rt290,rt0,rt2,rt1,rt1,rt0,rt0,(175841155,1484834),rt4,rt262,(45854567,6076532),(86112470,3172535),rt263,rt119,rt731] [rt6,rt6,rt6,rt6,rt6,rt6,rt261,rt261,rt732,rt732,rt610,rt32,rt32,rt32,rt610,rt32,rt32,rt32,rt610,rt32,rt4,rt138,rt138,rt119,rt731],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt5,rt0,rt2,rt105,rt2,rt66,rt5,rt0,rt290,(285073717,870010),rt2,rt5,rt1,rt2,rt4,rt450,rt0,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt721,rt138,rt138,rt119,rt157],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt23,rt11,rt20,rt11,rt11,rt11,rt2,rt66,rt0,rt2,rt23,rt2,rt1,rt1,rt0,rt0,rt1,rt450,rt1,rt262,rt192,rt193,rt263,rt119,rt157] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt158,rt158,rt102,rt32,rt32,rt32,rt102,rt32,rt32,rt32,rt102,rt32,rt0,rt138,rt138,rt119,rt157]]
private theorem success : checkAll p_31_11_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_11_9_0_0 lg mn ≤ 80546519831013865 := by decide +kernel
theorem cert : Cert p_31_11_9_0_0 vx1 80546519831013865 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_11_9_0_0 80546519831013865 ≤ 83376666204993281 := by decide +kernel
end p_31_11_9_0_0_v

namespace p_31_13_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx77,
vx0,
![0,5413505168,7783018416,0],
vx0,
![0,93352138247,0,0],
![0,0,0,1662184373],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2956353819960,745252634294,59947554459,0],
![16907999857001,0,58177813325,701122051],
vx0,
![16945028558206,361068772691,0,5275],
vx56] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901818,249721230]
    | 3 => ![585363809157,51513487353,11046669220,249721252]
    | 4 => ![585363809157,51513487353,11046669220,249721252]
    | 5 => ![1582229779038,95737736321,16617081554,456014154]
    | 7 => vx29
    | 9 => vx29
    | 10 => vx29
    | 12 => ![1338519965038,95737736321,17742282014,456014154]
    | 13 => vx29
    | 15 => ![1963380459039,95737736321,16617081554,456014154]
    | 16 => ![2435646487083,126762091047,38608233058,367945784]
    | 17 => ![1472091219039,95737736321,16617081554,456014154]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt2,rt4,rt0,rt2,rt173,rt1,rt5,(118927331,2262105),rt2,rt0,rt0,(208122849,1231165),rt1,(168911290,1547078),(141905514,1873814),rt0,(61341435,4508820),rt245,rt246,rt275,rt145,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt611,rt611,(90995908,2998137),(90995908,2998137),(84454047,3240173),rt507,rt507,rt507,(84454047,3240173),rt507,rt507,rt507,(84454047,3240173),rt507,rt0,rt236,rt236,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt5,rt1,rt251,rt1,rt0,rt90,rt1,rt5,(114038391,2361243),rt1,rt0,rt0,(199567204,1288326),rt1,rt1,(136042854,1962099),rt1,(58819771,4708180),rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt7,rt7,rt612,rt294,rt294,rt294,rt612,rt294,rt294,rt294,rt612,rt294,rt0,rt114,rt114,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt5,rt0,rt0,rt163,rt1,rt90,rt2,rt2,(114038391,2361243),rt0,rt0,rt2,(199567204,1288326),rt1,(161967578,1626372),(136042854,1962099),rt1,(58819771,4708180),rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt7,rt7,rt612,rt294,rt294,rt294,rt612,rt294,rt294,rt294,rt612,rt294,rt389,rt114,rt114,rt72,rt73],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt0,rt5,rt2,rt0,rt38,rt0,rt14,rt2,rt0,rt451,rt1,rt0,rt2,rt0,rt1,rt641,(183425654,1422017),(241585093,1042202),rt413,rt351,rt352,rt48,rt19,rt227] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,(117620405,2287198),(117620405,2287198),(109164460,2477453),rt67,rt67,rt67,(109164460,2477453),rt67,rt67,rt67,(109164460,2477453),rt67,rt0,rt40,rt40,rt19,rt227],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt2,rt38,rt0,rt14,rt1,rt4,rt451,rt1,rt0,rt1,rt2,rt0,rt641,rt1,(241585093,1042202),rt413,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt3,rt3,rt167,rt67,rt67,rt67,rt167,rt67,rt67,rt67,rt167,rt67,rt0,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt1,rt2,rt1,rt0,rt0,rt1,rt14,rt0,rt2,rt451,rt2,rt0,rt0,(217858000,1176190),rt2,rt0,rt1,rt2,rt413,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt3,rt3,rt167,rt67,rt67,rt67,rt167,rt67,rt67,rt67,rt167,rt67,rt0,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt1,rt2,rt4,rt0,rt427,rt14,rt1,(277273817,897417),rt451,rt1,rt0,rt1,(217858000,1176190),rt2,rt4,rt1,rt2,rt413,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt3,rt3,rt167,rt67,rt67,rt67,rt167,rt67,rt67,rt67,rt167,rt67,rt1,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt4,rt0,rt23,rt4,rt11,rt1,rt0,rt176,rt0,rt11,rt11,rt2,rt11,rt1,rt4,rt2,rt20,rt1,rt11,(67171797,4107887),rt50,rt51,rt388,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,rt3,rt3,rt167,rt508,rt508,rt508,rt167,rt508,rt508,rt508,rt167,rt508,rt175,rt375,rt375,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt1,rt0,rt2,rt0,rt0,rt14,rt4,rt2,rt451,rt1,rt0,rt0,rt2,rt0,rt641,rt1,rt0,rt413,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt3,rt3,rt167,rt67,rt67,rt67,rt167,rt67,rt67,rt67,rt167,rt67,rt4,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt14,rt5,rt2,rt451,rt1,rt1,rt2,rt2,rt4,rt641,rt1,rt2,rt413,rt353,rt354,rt48,rt19,rt228] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,(145954531,1812841),(145954531,1812841),(128421501,2079817),rt67,rt67,rt67,(128421501,2079817),rt67,rt67,rt67,(128421501,2079817),rt67,rt0,rt40,rt40,rt19,rt228],
quote90 0 126761304877 0 250671290 990891 0 0 [rt0,rt0,rt1,rt2,rt0,rt0,rt2,rt0,rt4,rt5,rt2,rt2,rt4,rt5,rt2,rt0,rt0,rt1,rt2,(122082194,2201532),rt468,rt469,rt0,rt315,rt316] [rt104,rt104,rt104,rt104,rt104,rt104,rt733,rt733,rt0,rt0,rt733,rt509,rt509,rt509,rt733,rt509,rt509,rt509,rt1,rt509,rt1,rt710,rt710,rt315,rt316],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt5,rt38,rt0,rt14,rt0,rt1,rt451,rt1,rt0,rt1,rt2,rt2,rt0,rt0,rt2,rt413,rt355,rt356,rt48,rt19,rt229] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,(109432885,2471052),(109432885,2471052),(101565556,2670835),rt67,rt67,rt67,(101565556,2670835),rt67,rt67,rt67,(101565556,2670835),rt67,rt698,rt40,rt40,rt19,rt229],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt2,rt0,rt0,rt4,rt0,rt14,rt0,rt5,rt451,rt2,rt0,rt0,(217858000,1176190),rt4,rt641,(155172704,1703967),rt1,rt413,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt3,rt3,rt167,rt67,rt67,rt67,rt167,rt67,rt67,rt67,rt167,rt67,rt175,rt40,rt40,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt23,rt11,rt20,rt11,rt23,rt11,rt1,rt14,rt2,rt0,rt11,rt2,rt4,rt2,rt1,rt1,rt4,rt1,rt0,rt413,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt3,rt3,rt167,rt67,rt67,rt67,rt167,rt67,rt67,rt67,rt167,rt67,rt175,rt40,rt40,rt19,rt28]]
private theorem success : checkAll p_31_13_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_13_9_0_0 lg mn ≤ 85169858194897862 := by decide +kernel
theorem cert : Cert p_31_13_9_0_0 vx1 85169858194897862 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_13_9_0_0 85169858194897862 ≤ 88000004568877278 := by decide +kernel
end p_31_13_9_0_0_v

namespace p_31_15_11_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![151524193602,37121422081,0,373270624],
vx0,
![379829594280,0,9570285972,0],
![0,91660976449,0,0],
vx0,
![0,0,0,1404010669],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2987500060239,473339837788,56902265696,0],
![16907999857001,270653930373,61816337771,666051264],
vx0,
![17026905558652,565710591666,0,0],
vx60] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002790878,77543387789,14326504868,532028408]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901819,249721244]
    | 3 => ![585363812853,51513487354,11046669256,249721276]
    | 4 => ![585363812853,51513487354,11046669256,249721276]
    | 5 => ![888100506877,77543387789,14326504868,532028408]
    | 7 => vx40
    | 9 => vx40
    | 10 => vx40
    | 12 => vx40
    | 13 => ![760936548762,77543387789,14326504868,532028408]
    | 15 => ![1266441862878,78221676128,14968968571,516709878]
    | 16 => ![1545057033877,118627640135,29978680383,463766448]
    | 17 => ![940742580877,77543387789,14326504868,532028408]
    | 18 => vx40
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt2,rt541,rt475,rt476,rt734,(90042697,3031152),rt1,rt2,(115900619,2320218),rt0,rt1,rt2,(202826102,1261335),rt0,rt1,(138294774,1928188),rt1,(59780289,4632243),rt245,rt246,rt275,rt145,rt146] [rt29,rt29,rt29,rt29,rt29,rt29,(56099153,4944122),(56099153,4944122),(136027059,1962337),(136027059,1962337),(82305141,3327814),rt510,rt510,rt510,(82305141,3327814),rt510,rt510,rt510,(82305141,3327814),rt510,rt1,rt236,rt236,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt671,rt2,rt2,rt279,rt280,rt281,rt452,rt735,rt0,(247253307,1010193),(111011679,2433409),rt0,(186477215,1396743),rt0,(194270457,1332196),rt4,rt1,(132432114,2016472),rt2,(57258625,4841834),rt129,rt130,rt147,rt72,rt73] [rt29,rt29,rt29,rt29,rt29,rt29,rt41,rt41,rt736,rt736,rt613,rt295,rt295,rt295,rt613,rt295,rt295,rt295,rt613,rt295,rt389,rt114,rt114,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt671,rt0,rt478,rt279,rt280,rt281,rt452,rt735,rt0,(247253307,1010193),(111011679,2433409),rt2,rt0,rt0,(194270457,1332196),rt0,(157668769,1675463),(132432114,2016472),rt4,(57258625,4841834),rt129,rt130,rt147,rt72,rt73] [rt29,rt29,rt29,rt29,rt29,rt29,rt41,rt41,rt736,rt736,rt613,rt295,rt295,rt295,rt613,rt295,rt295,rt295,rt613,rt295,rt389,rt114,rt114,rt72,rt73],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt0,rt4,rt1,rt2,rt479,rt207,rt170,rt0,rt4,rt511,rt0,rt2,rt2,rt1,rt2,rt737,rt4,(236601830,1070342),rt414,(45432516,6135890),(85947394,3179267),rt169,rt79,rt544] [rt9,rt9,rt9,rt9,rt9,rt9,(71727918,3838604),(71727918,3838604),rt240,rt240,(97933907,2776110),rt159,rt159,rt159,(97933907,2776110),rt159,rt159,rt159,(97933907,2776110),rt159,rt0,rt120,rt120,rt79,rt544],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt0,rt4,rt0,rt1,rt131,rt1,rt170,rt0,rt1,rt511,rt2,rt2,rt0,rt1,rt1,rt737,rt642,(233476439,1087992),rt414,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt377,rt377,rt240,rt240,rt273,rt125,rt125,rt125,rt273,rt125,rt125,rt125,rt273,rt125,rt4,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt1,rt0,rt0,rt1,rt131,rt0,rt170,rt0,rt5,rt511,rt0,rt2,rt2,rt0,rt1,rt0,rt642,rt2,rt414,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt377,rt377,rt240,rt240,rt273,rt125,rt125,rt125,rt273,rt125,rt125,rt125,rt273,rt125,rt665,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt0,rt5,rt2,rt215,rt131,rt207,rt170,rt4,rt5,rt511,rt2,rt0,rt2,rt2,rt2,rt0,rt642,rt2,rt414,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt377,rt377,rt240,rt240,rt273,rt125,rt125,rt125,rt273,rt125,rt125,rt125,rt273,rt125,rt1,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt1,rt1,rt4,rt1,rt1,rt131,rt0,rt170,rt1,rt11,rt11,rt0,rt1,rt1,rt1,rt1,rt11,rt642,rt83,rt414,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt377,rt377,rt240,rt240,rt273,rt125,rt125,rt125,rt273,rt125,rt125,rt125,rt273,rt125,rt0,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt1,rt5,rt2,rt2,rt633,rt207,rt170,rt0,rt0,rt511,rt2,rt4,rt0,(213364165,1201567),rt4,rt737,(149813393,1765168),rt1,rt414,(44121549,6321462),(85434637,3200180),rt169,rt79,rt546] [rt9,rt9,rt9,rt9,rt9,rt9,(62954376,4391648),(62954376,4391648),rt240,rt240,(89160364,3061712),rt159,rt159,rt159,(89160364,3061712),rt159,rt159,rt159,(89160364,3061712),rt159,rt0,rt120,rt120,rt79,rt546],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt0,rt1,rt0,rt0,rt1,rt0,rt2,(102527130,2642961),rt1,rt5,(125200247,2141665),rt1,rt0,rt0,rt2,rt2,(177820649,1468439),rt0,rt0,(64576939,4277420),(49332943,5640967),(87472965,3120156),(162239857,1623263),rt666,rt667] [rt320,rt320,rt320,rt320,rt320,rt320,(78783967,3482198),(78783967,3482198),(146941592,1797977),(146941592,1797977),(124037224,2163995),rt512,rt512,rt512,(124037224,2163995),rt512,rt512,rt512,(124037224,2163995),rt512,rt4,(114149595,2358591),(114149595,2358591),rt666,rt667],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt0,rt2,rt2,rt5,rt5,rt4,rt5,rt1,rt0,rt5,rt0,rt1,rt0,rt0,rt5,rt1,rt2,rt1,rt4,(104076180,2598773),(52205264,5322074),(88596413,3081245),(179238398,1456697),rt548,rt549] [rt321,rt321,rt321,rt321,rt321,rt1,(117054024,2298073),(117054024,2298073),rt1,rt2,(143260013,1853417),rt513,rt513,rt513,(143260013,1853417),rt513,rt513,rt513,(143260013,1853417),rt513,rt0,rt738,rt738,rt548,rt549],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt1,rt0,rt0,rt0,rt483,rt0,rt170,rt2,rt0,rt511,rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt1,rt414,(45975218,6060861),(86159661,3170610),rt169,rt79,rt550] [rt9,rt9,rt9,rt9,rt9,rt9,(75359912,3644619),(75359912,3644619),rt240,rt240,(101565900,2670825),rt159,rt159,rt159,(101565900,2670825),rt159,rt159,rt159,(101565900,2670825),rt159,rt0,rt120,rt120,rt79,rt550],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt4,rt1,rt5,rt0,rt215,rt131,rt207,rt170,rt0,rt2,rt511,rt0,rt1,rt1,rt2,rt1,rt0,rt642,rt2,rt414,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt377,rt377,rt240,rt240,rt273,rt125,rt125,rt125,rt273,rt125,rt125,rt125,rt273,rt125,rt0,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt11,rt23,rt20,rt20,rt20,rt11,rt207,rt170,rt1,rt2,rt23,rt2,rt1,rt0,rt0,rt0,rt737,(150168855,1761109),rt2,rt414,(44153160,6316987),(85447001,3199676),rt4,rt79,rt552] [rt9,rt9,rt9,rt9,rt9,rt9,(63165927,4376755),(63165927,4376755),rt240,rt240,(89371915,3054385),rt159,rt159,rt159,(89371915,3054385),rt159,rt159,rt159,(89371915,3054385),rt159,rt0,rt120,rt120,rt79,rt552]]
private theorem success : checkAll p_31_15_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_11_0_0 lg mn ≤ 74845860402810788 := by decide +kernel
theorem cert : Cert p_31_15_11_0_0 vx1 74845860402810788 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_11_0_0 74845860402810788 ≤ 77676006776790204 := by decide +kernel
end p_31_15_11_0_0_v

namespace p_31_15_15_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15915512977,0,297389453],
vx0,
![350385968210,0,6123431161,0],
![0,125007040666,0,0],
vx0,
![0,0,0,1944230933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,122165458278,0],
![16907999857000,270653930373,0,201706896],
![17026905558652,0,0,0],
![0,565710591666,0,5275],
vx60] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002790879,77543387789,14326504868,532028663]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901819,249721244]
    | 3 => ![585363813149,51513487354,11046669243,249721355]
    | 4 => ![585363813149,51513487354,11046669243,249721355]
    | 5 => ![888100506878,77543387789,14326504868,532028663]
    | 7 => vx41
    | 9 => vx41
    | 10 => vx41
    | 12 => vx41
    | 13 => ![760936559361,77543387789,14326504868,532028663]
    | 15 => ![1265409542879,77840270320,14999634755,523990133]
    | 16 => ![1545057033878,171161543271,29978680383,463766448]
    | 17 => ![940742580878,77543387789,14326504868,532028663]
    | 18 => vx41
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt4,rt2,rt541,rt475,rt476,rt734,(89839345,3038195),rt2,rt0,(98314625,2765074),rt0,(165191463,1589557),rt0,rt0,rt0,(139635272,1908001),(117315430,2293054),rt0,(50709618,5483674),rt245,rt246,rt275,rt145,rt146] [rt29,rt29,rt29,rt29,rt29,rt29,rt739,rt739,(115387209,2330076),(115387209,2330076),(94136084,2889376),rt514,rt514,rt514,(94136084,2889376),rt514,rt514,rt514,(94136084,2889376),rt514,(183464881,1421692),rt236,rt236,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt673,rt478,rt279,rt280,rt281,rt452,rt740,rt1,rt1,(93425685,2913981),rt2,(156936272,1683828),rt2,(163494967,1608930),rt1,(132691560,2012565),(111452771,2422892),rt0,(48187954,5776893),rt129,rt130,rt147,rt72,rt73] [rt29,rt29,rt29,rt29,rt29,rt29,rt453,rt453,rt741,rt741,rt614,rt296,rt296,rt296,rt614,rt296,rt296,rt296,rt614,rt296,rt389,rt114,rt114,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt2,rt279,rt280,rt281,rt452,rt740,rt1,rt0,(93425685,2913981),rt0,(156936272,1683828),rt1,(163494967,1608930),rt1,(132691560,2012565),(111452771,2422892),rt0,(48187954,5776893),rt129,rt130,rt147,rt72,rt73] [rt29,rt29,rt29,rt29,rt29,rt29,rt453,rt453,rt741,rt741,rt614,rt296,rt296,rt296,rt614,rt296,rt296,rt296,rt614,rt296,rt0,rt114,rt114,rt72,rt73],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt0,rt2,rt4,rt1,rt479,rt1,rt170,rt0,rt2,rt454,rt0,(194761231,1328131),rt1,rt0,rt1,rt643,(143575960,1848659),rt0,rt415,(45432516,6135890),(85947394,3179267),rt169,rt79,rt544] [rt9,rt9,rt9,rt9,rt9,rt9,rt455,rt455,rt241,rt241,rt615,rt160,rt160,rt160,rt615,rt160,rt160,rt160,rt615,rt160,(193406219,1339354),rt120,rt120,rt79,rt544],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt1,rt2,rt1,rt0,rt131,rt207,rt378,rt1,rt0,rt454,rt2,rt742,rt2,rt4,rt0,rt643,rt743,(199663319,1287530),rt415,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt241,rt241,rt274,rt126,rt126,rt126,rt274,rt126,rt126,rt126,rt274,rt126,rt1,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt4,rt0,rt5,rt393,rt215,rt131,rt207,rt378,rt0,rt0,rt454,rt0,rt742,rt1,rt0,rt1,rt643,rt743,rt1,rt415,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt241,rt241,rt274,rt126,rt126,rt126,rt274,rt126,rt126,rt126,rt274,rt126,rt665,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt0,rt0,rt2,rt0,rt131,rt207,rt378,rt0,rt2,rt454,rt2,rt742,rt4,rt1,rt0,rt4,rt743,rt0,rt415,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt241,rt241,rt274,rt126,rt126,rt126,rt274,rt126,rt126,rt126,rt274,rt126,rt0,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt11,rt0,rt11,rt2,rt0,rt131,rt4,rt378,rt0,rt1,rt454,rt2,rt11,rt0,rt11,rt0,rt1,rt23,rt20,rt415,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt241,rt241,rt274,rt126,rt126,rt126,rt274,rt126,rt126,rt126,rt274,rt126,rt0,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt1,rt2,rt677,rt215,rt633,rt207,rt170,rt4,rt0,rt454,rt0,(181410792,1438704),rt0,(182588675,1428949),rt1,rt1,(128834049,2071896),rt0,rt415,(44121549,6321462),(85434637,3200180),rt169,rt79,rt546] [rt9,rt9,rt9,rt9,rt9,rt9,rt744,rt744,rt241,rt241,(103378838,2618271),rt160,rt160,rt160,(103378838,2618271),rt160,rt160,rt160,(103378838,2618271),rt160,(187825436,1385576),rt120,rt120,rt79,rt546],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt2,rt1,rt0,rt2,rt0,(172409527,1513256),rt2,(102737172,2636872),rt2,rt2,(107770713,2510684),rt0,(201171996,1275035),rt0,rt4,rt2,rt1,rt0,rt0,(55586969,4989307),(49322302,5642231),(87468802,3120300),(162274587,1622866),(113906128,2364396),(128221943,2083649)] [rt83,rt83,rt83,rt83,rt83,rt83,(78945388,3474541),(78945388,3474541),(126485373,2116991),(126485373,2116991),(111173973,2429539),rt515,rt515,rt515,(111173973,2429539),rt515,rt515,rt515,(111173973,2429539),rt515,rt0,(114174030,2358009),(114174030,2358009),(113906128,2364396),(128221943,2083649)],
quote90 0 171160762452 0 202924386 1260521 0 0 [rt2,rt2,rt4,rt2,rt0,rt2,rt4,rt0,rt4,rt0,rt0,rt2,rt1,rt2,rt1,rt1,rt1,rt2,rt4,(95005509,2861000),(52205264,5322074),(88596413,3081245),(179238398,1456697),rt548,rt549] [rt321,rt321,rt0,rt0,rt1,rt1,(143726218,1846396),(143726218,1846396),rt0,rt1,rt0,rt516,rt516,rt516,rt1,rt516,rt516,rt516,rt0,rt516,(222237807,1151457),rt738,rt738,rt548,rt549],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt1,rt0,rt2,rt677,rt2,rt483,rt207,rt170,rt0,rt4,rt454,rt4,rt0,rt2,rt0,rt0,rt643,rt1,rt0,rt415,(45975218,6060861),(86159661,3170610),rt169,rt79,rt550] [rt9,rt9,rt9,rt9,rt9,rt9,rt455,rt455,rt241,rt241,rt615,rt160,rt160,rt160,rt615,rt160,rt160,rt160,rt615,rt160,rt1,rt120,rt120,rt79,rt550],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt0,rt5,rt2,rt215,rt131,rt207,rt378,rt1,rt1,rt454,rt1,rt742,rt0,(182588675,1428949),rt0,rt1,rt743,(199663319,1287530),rt415,rt268,rt269,rt169,rt79,rt142] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt241,rt241,rt274,rt126,rt126,rt126,rt274,rt126,rt126,rt126,rt274,rt126,rt1,rt120,rt120,rt79,rt142],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt1,rt4,rt11,rt20,rt1,rt11,rt1,rt170,rt0,rt0,rt20,rt1,rt11,rt0,(182588675,1428949),rt0,rt643,(129189512,2065302),(202474555,1264247),rt415,(44153160,6316987),(85447001,3199676),rt169,rt79,rt552] [rt9,rt9,rt9,rt9,rt9,rt9,rt745,rt745,rt241,rt241,(103664067,2610003),rt160,rt160,rt160,(103664067,2610003),rt160,rt160,rt160,(103664067,2610003),rt160,(187960001,1384462),rt120,rt120,rt79,rt552]]
private theorem success : checkAll p_31_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_15_0_0 lg mn ≤ 74288559347362278 := by decide +kernel
theorem cert : Cert p_31_15_15_0_0 vx1 74288559347362278 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_15_0_0 74288559347362278 ≤ 77118705721341694 := by decide +kernel
end p_31_15_15_0_0_v

namespace p_31_15_7_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,15915512977,0,297389453],
vx0,
![658994105381,2582319179,5946517921,0],
![0,174190839809,0,0],
vx0,
![0,0,0,1973670589],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2980249934740,664271583661,45125248216,0],
![17256144161000,0,85723304634,0],
![18835172401752,0,0,0],
vx66,
![24365581199249,223213452432,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002790879,77543387789,14326504419,532028328]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901819,249721244]
    | 3 => ![585363811047,51513496085,11046669203,249721244]
    | 4 => ![585363811047,51513496085,11046669203,249721244]
    | 5 => ![888100506878,77543387789,14326504419,532028328]
    | 7 => vx42
    | 9 => vx42
    | 10 => vx42
    | 12 => vx42
    | 13 => ![760936554143,77543387789,14326504419,532028328]
    | 15 => ![1266050518879,78077086001,14980594236,519469624]
    | 16 => ![1684838942879,111071024488,27521417630,462689578]
    | 17 => ![940742580878,77543387789,14326504419,532028328]
    | 18 => vx42
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt5,rt541,rt475,rt476,rt734,(89839345,3038195),rt1,rt0,(97412006,2791239),rt2,rt0,rt4,(170471030,1529312),rt2,(138353292,1927306),(153091936,1727729),rt0,(50244057,5533977),rt366,rt367,rt577,rt181,rt177] [rt29,rt29,rt29,rt29,rt29,rt29,rt739,rt739,(114327849,2354341),(114327849,2354341),(100488149,2702067),rt517,rt517,rt517,(100488149,2702067),rt517,rt517,rt517,(100488149,2702067),rt517,rt368,rt181,rt181,rt181,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt673,rt2,rt279,rt280,rt281,rt452,rt740,rt0,rt1,(92523066,2945244),rt0,rt0,rt0,rt4,rt2,rt4,(147229276,1794678),rt0,(47722393,5833934),rt213,rt214,rt326,rt53,rt91] [rt29,rt29,rt29,rt29,rt29,rt29,rt453,rt453,rt746,rt746,rt616,rt297,rt297,rt297,rt616,rt297,rt297,rt297,rt616,rt297,rt230,rt53,rt53,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt478,rt279,rt280,rt281,rt452,rt740,rt1,rt2,(92523066,2945244),rt0,rt1,rt1,(161915385,1626968),rt0,(131409580,2031871),rt1,rt0,(47722393,5833934),rt213,rt214,rt326,rt53,rt91] [rt29,rt29,rt29,rt29,rt29,rt29,rt453,rt453,rt746,rt746,rt616,rt297,rt297,rt297,rt616,rt297,rt297,rt297,rt616,rt297,rt230,rt53,rt53,rt53,rt91],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt2,rt11,rt2,rt0,rt479,rt207,rt170,rt1,rt4,rt416,rt1,(193076343,1342086),rt0,rt4,rt2,rt456,rt0,(200722939,1278754),rt417,(46673652,5970147),(87836646,3107559),rt457,rt121,(132350798,2017697)] [rt9,rt9,rt9,rt9,rt9,rt9,rt455,rt455,rt242,rt242,rt171,rt161,rt161,rt161,rt171,rt161,rt161,rt161,rt171,rt161,(148955198,1774969),rt121,rt121,rt121,(132350798,2017697)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt4,rt2,rt0,rt1,rt2,rt131,rt1,rt378,rt2,rt1,rt416,rt1,(193076343,1342086),rt0,rt4,rt1,rt456,rt747,rt1,rt417,rt271,rt272,rt457,rt121,rt379] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt242,rt242,rt171,rt127,rt127,rt127,rt171,rt127,rt127,rt127,rt171,rt127,rt4,rt121,rt121,rt121,rt379],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt0,rt1,rt1,rt1,rt131,rt1,rt378,rt0,rt0,rt416,rt1,(193076343,1342086),rt2,rt4,rt0,rt456,rt747,rt0,rt417,rt271,rt272,rt457,rt121,rt379] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt242,rt242,rt171,rt127,rt127,rt127,rt171,rt127,rt127,rt127,rt171,rt127,rt323,rt121,rt121,rt121,rt379],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt1,rt2,rt393,rt2,rt131,rt207,rt378,rt0,(230375208,1105504),rt416,rt0,rt0,rt2,(181009093,1442031),rt4,rt456,rt747,rt1,rt417,rt271,rt272,rt457,rt121,rt379] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt242,rt242,rt171,rt127,rt127,rt127,rt171,rt127,rt127,rt127,rt171,rt127,rt323,rt121,rt121,rt121,rt379],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt4,rt1,rt5,rt393,rt215,rt131,rt207,rt378,rt4,rt0,rt416,rt0,rt1,rt1,rt1,rt2,rt456,rt1,(200722939,1278754),rt417,rt271,rt272,rt457,rt121,rt379] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt242,rt242,rt171,rt127,rt127,rt127,rt171,rt127,rt127,rt127,rt171,rt127,rt323,rt121,rt121,rt121,rt379],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt2,rt0,rt0,rt2,rt0,rt11,rt11,rt170,rt11,rt23,rt416,rt20,rt1,rt11,rt4,rt2,rt20,(164610555,1596190),rt4,rt417,(45362685,6145775),(87323889,3125319),rt457,rt121,(132091808,2021597)] [rt9,rt9,rt9,rt9,rt9,rt9,rt744,rt744,rt242,rt242,rt23,rt161,rt161,rt161,rt23,rt161,rt161,rt161,rt171,rt161,(144771355,1830658),rt121,rt121,rt121,(132091808,2021597)],
quote90 12055 78076300108 5434260628 137436572 1941111 0 0 [rt0,rt2,rt4,rt1,rt0,rt4,rt4,(102606756,2640653),rt1,rt2,(106770948,2534521),rt2,(199305768,1290492),rt0,(186849178,1393662),rt0,(151645703,1744244),rt0,rt0,(55071301,5037425),(50570045,5498755),(89360639,3054775),(171886298,1517590),rt748,(133120553,2006105)] [rt617,rt617,rt617,rt617,rt617,rt617,(78845174,3479295),(78845174,3479295),(125311996,2139520),(125311996,2139520),(110142636,2454130),rt518,rt518,rt518,(110142636,2454130),rt518,rt518,rt518,(110142636,2454130),rt518,rt4,rt748,rt748,rt748,(133120553,2006105)],
quote90 12055 111070239516 537426023 202924386 1260521 0 0 [rt2,rt0,rt5,rt2,rt2,rt5,rt2,rt4,rt1,rt2,(170754740,1526962),rt1,rt0,rt5,rt0,rt2,rt0,rt1,rt0,(88073467,3099357),(54887451,5055420),(91049302,2996288),(186088816,1399959),(123293141,2178282),(133973483,1993261)] [rt253,rt253,rt253,rt253,rt253,rt253,(144849507,1829481),(144849507,1829481),(200406746,1281373),rt0,rt0,rt519,rt519,rt519,rt0,rt519,rt519,rt519,(176146970,1482301),rt519,(175168877,1490402),(130929380,2039102),(130929380,2039102),(123293141,2178282),(133973483,1993261)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt4,rt0,rt0,rt215,rt483,rt0,rt170,rt1,rt4,rt416,rt4,rt0,rt0,(181009093,1442031),rt0,rt456,rt0,rt0,rt417,(47216354,5899660),(88048913,3100207),rt457,rt121,(132458012,2016082)] [rt9,rt9,rt9,rt9,rt9,rt9,rt455,rt455,rt242,rt242,rt171,rt161,rt161,rt161,rt171,rt161,rt161,rt161,rt171,rt161,(150687188,1755190),rt121,rt121,rt121,(132458012,2016082)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt0,(287055203,863048),rt2,rt215,rt131,rt207,rt378,rt0,rt0,rt416,rt4,rt1,rt0,rt0,rt0,rt456,rt747,rt0,rt417,rt271,rt272,rt457,rt121,rt379] [rt9,rt9,rt9,rt9,rt9,rt9,rt217,rt217,rt242,rt242,rt171,rt127,rt127,rt127,rt171,rt127,rt127,rt127,rt171,rt127,rt323,rt121,rt121,rt121,rt379],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt20,rt1,rt23,rt20,rt1,rt23,rt207,rt23,rt0,rt0,rt416,rt0,rt20,rt0,rt0,rt2,rt456,rt4,rt0,rt417,(45394296,6141300),(87336253,3124891),rt1,rt121,(132098053,2021503)] [rt9,rt9,rt9,rt9,rt9,rt9,rt745,rt745,rt242,rt242,rt171,rt161,rt161,rt161,rt171,rt161,rt161,rt161,rt171,rt161,(144872237,1829139),rt121,rt121,rt121,(132098053,2021503)]]
private theorem success : checkAll p_31_15_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_15_7_0_0 lg mn ≤ 76490868582545191 := by decide +kernel
theorem cert : Cert p_31_15_7_0_0 vx1 76490868582545191 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_15_7_0_0 76490868582545191 ≤ 79321014956524607 := by decide +kernel
end p_31_15_7_0_0_v

namespace p_31_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![865995400772,0,9450396357,0],
![0,152161247020,0,0],
vx0,
vx15,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,643006053091,34989666367,0],
![17780971077000,0,58591504295,1470201892],
vx0,
![15955587327360,390113521440,24862957082,0],
![24732343923640,229238311992,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx30
  | some i => match i.val with
    | 1 => ![635935335966,51513249772,12004901696,249721230]
    | 3 => ![585363824751,51513481147,11046669345,249721542]
    | 4 => ![585363824751,51513481147,11046669345,249721542]
    | 5 => ![1582229779039,95737736321,16617081617,456013812]
    | 7 => vx30
    | 9 => vx30
    | 10 => vx30
    | 12 => ![1338519965039,95737736321,17742281890,456013298]
    | 13 => vx30
    | 15 => ![1963380459039,95737736321,16617081617,456013812]
    | 16 => ![2748211898039,205829776264,33113569358,216925076]
    | 17 => ![1472091219039,95737736321,16617081617,456013812]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt0,rt2,rt1,rt2,rt173,rt5,rt0,rt332,rt5,rt1,rt5,rt1,rt0,rt749,rt2,rt1,rt333,rt247,rt305,rt750,rt211,rt212] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt286,rt286,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt458,rt458,rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,(264881988,940959),rt5,rt0,rt251,rt163,rt0,rt90,rt2,rt2,rt184,rt2,rt0,rt5,rt2,rt0,rt0,rt1,rt0,rt185,rt132,rt168,rt459,rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt264,rt264,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt2,rt0,rt2,rt163,rt0,rt90,rt5,rt2,rt184,rt2,rt2,rt5,rt1,rt4,rt403,rt1,rt0,rt185,rt132,rt168,rt459,rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt264,rt264,rt106,rt107],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt1,rt2,rt0,rt38,rt1,rt14,rt2,rt1,rt76,rt0,rt0,rt2,rt1,rt1,rt154,rt1,rt5,rt63,rt404,rt499,rt122,rt380,rt381] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt1,rt37,rt108,rt16,rt16,rt16,rt4,rt16,rt16,rt16,rt108,rt16,rt439,rt55,rt55,rt380,rt381],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt1,rt1,rt2,rt38,rt2,rt14,rt0,rt0,rt76,rt0,rt0,rt0,rt2,rt2,rt154,rt4,rt4,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt4,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt0,rt2,rt2,rt0,rt0,rt0,rt14,rt5,rt2,rt76,rt5,rt2,rt5,rt4,rt2,rt0,rt1,rt0,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt1,rt0,rt2,rt1,rt2,rt14,rt2,rt5,rt76,rt0,rt1,rt2,rt588,rt2,rt0,rt2,rt2,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt0,rt1,rt0,rt0,rt1,rt0,rt176,rt5,rt1,(138738123,1921511),rt2,rt1,rt2,rt1,rt2,rt1,rt0,rt0,rt496,rt64,rt88,rt751,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt405,rt405,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt460,rt460,rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt2,rt1,rt0,rt4,rt11,rt14,rt20,rt11,rt76,rt4,rt2,rt4,rt11,rt1,rt11,rt0,rt2,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt23,rt23,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt20,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt1,rt0,rt0,rt1,rt38,rt0,rt14,rt4,rt2,rt76,rt2,rt0,rt0,rt588,rt4,rt154,rt0,rt2,rt63,rt406,rt500,rt122,rt382,rt383] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt37,rt37,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt440,rt55,rt55,rt382,rt383],
quote90 0 205828995445 0 250671290 990891 0 0 [rt0,rt1,rt4,rt1,rt0,rt0,rt0,rt501,rt0,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt497,rt407,rt502,rt752,rt461,rt462] [rt80,rt80,rt80,rt80,rt80,rt80,rt288,rt288,rt0,rt2,rt2,rt87,rt87,rt87,rt2,rt87,rt87,rt87,rt0,rt87,rt441,rt463,rt463,rt461,rt462],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt0,rt1,rt0,rt38,rt0,rt14,rt2,rt1,rt76,rt5,rt1,rt5,rt2,rt4,rt4,rt2,rt1,rt63,rt408,rt503,rt122,rt384,rt385] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt37,rt37,rt205,rt16,rt16,rt16,rt205,rt16,rt16,rt16,rt205,rt16,rt409,rt55,rt55,rt384,rt385],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt2,rt0,rt2,rt0,rt0,rt2,rt14,rt5,rt0,rt76,rt5,rt4,rt2,rt2,rt1,rt154,rt0,rt0,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt83,rt23,rt11,rt4,rt4,rt11,rt2,rt23,rt1,rt2,rt76,rt0,rt11,rt0,rt2,rt1,rt154,rt1,rt1,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60]]
private theorem success : checkAll p_31_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_16_0_0_0 lg mn ≤ 92108017762066052 := by decide +kernel
theorem cert : Cert p_31_16_0_0_0 vx1 92108017762066052 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_16_0_0_0 92108017762066052 ≤ 95099386858343252 := by decide +kernel
end p_31_16_0_0_0_v

namespace p_31_17_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![851873822505,0,9450396357,0],
vx0,
![14121578267,152161247020,0,0],
vx15,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,643006053091,34989666367,1470201892],
![17780971077000,0,58591504295,0],
vx52,
![0,619351833432,24862957082,0],
vx78] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx31
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901696,249721230]
    | 3 => ![585363824751,51513383227,11046669345,249721542]
    | 4 => ![585363824751,51513383227,11046669345,249721542]
    | 5 => ![1582229779038,95737736321,16617081617,456013812]
    | 7 => vx31
    | 9 => vx31
    | 10 => vx31
    | 12 => ![1338519965038,95737736321,17742281890,456013298]
    | 13 => vx31
    | 15 => ![1963380459039,95737736321,16617081617,456013812]
    | 16 => ![2748211898038,205829776264,33113569358,216925076]
    | 17 => ![1472091219039,95737736321,16617081617,456013812]
    | 18 => vx31
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt173,rt5,rt2,rt332,rt5,rt0,rt5,rt0,rt1,rt1,rt2,rt0,rt333,rt247,rt305,rt750,rt211,rt212] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt286,rt286,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt458,rt458,rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt5,rt5,rt0,rt251,rt163,rt0,rt90,rt2,rt4,rt184,rt5,rt0,rt5,rt2,rt1,rt403,rt2,rt0,rt185,rt132,rt168,rt459,rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt264,rt264,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt0,rt1,rt1,rt163,rt1,rt90,rt0,rt1,rt184,rt2,rt1,rt5,rt2,rt0,rt0,rt1,rt0,rt185,rt132,rt168,rt459,rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt264,rt264,rt106,rt107],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt4,rt38,rt0,rt14,rt2,rt0,rt76,rt2,rt4,rt2,rt2,rt0,rt154,rt2,rt5,rt63,rt404,rt499,rt122,rt380,rt381] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt37,rt4,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt4,rt55,rt55,rt380,rt381],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt2,rt2,rt1,rt0,rt38,rt1,rt14,rt2,rt2,rt76,rt2,rt2,rt1,rt0,rt4,rt154,rt2,rt0,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt1,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt4,rt1,rt2,rt2,rt38,rt0,rt14,rt5,rt4,rt76,rt2,rt1,rt2,rt0,rt0,rt154,rt4,rt1,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt0,rt38,rt427,rt14,rt5,rt5,rt76,rt56,rt2,rt2,rt2,rt0,rt1,rt0,rt2,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt0,rt2,rt0,rt0,rt4,rt0,rt176,rt5,rt0,(138738123,1921511),rt5,rt0,rt56,rt4,rt2,rt0,rt2,rt0,rt496,rt64,rt88,rt751,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt405,rt405,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt460,rt460,rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt4,rt0,rt1,rt1,rt1,rt20,rt14,rt4,rt11,rt76,rt20,rt4,rt1,rt11,rt2,rt20,rt0,rt0,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt23,rt20,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt11,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt1,rt0,rt1,rt4,rt0,rt2,rt14,rt0,rt5,rt76,rt5,rt0,rt0,rt588,rt1,rt1,rt1,rt0,rt63,rt406,rt500,rt122,rt382,rt383] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt1,rt37,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt440,rt55,rt55,rt382,rt383],
quote90 0 205828995445 0 250671290 990891 0 0 [rt0,rt0,rt1,rt0,rt2,rt0,rt2,rt2,rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt497,rt407,rt502,rt752,rt461,rt462] [rt80,rt80,rt80,rt80,rt80,rt80,rt288,rt288,rt1,rt0,rt2,rt87,rt87,rt87,rt0,rt87,rt87,rt87,rt1,rt87,rt441,rt463,rt463,rt461,rt462],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt14,rt5,rt0,rt76,rt5,rt4,rt2,rt2,rt0,rt0,rt0,rt1,rt63,rt408,rt503,rt122,rt384,rt385] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt37,rt37,rt205,rt16,rt16,rt16,rt205,rt16,rt16,rt16,rt205,rt16,rt409,rt55,rt55,rt384,rt385],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt0,rt1,rt0,rt4,rt0,rt14,rt2,rt2,rt76,rt56,rt2,rt0,rt2,rt0,rt0,rt2,rt0,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt1,rt4,rt20,rt4,rt11,rt0,rt14,rt4,rt0,rt4,rt0,rt4,rt0,rt0,rt0,rt154,rt2,rt2,rt63,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt1,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt55,rt55,rt42,rt60]]
private theorem success : checkAll p_31_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_0_0_0 lg mn ≤ 90299382178795883 := by decide +kernel
theorem cert : Cert p_31_17_0_0_0 vx1 90299382178795883 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_0_0_0 90299382178795883 ≤ 93194429426548699 := by decide +kernel
end p_31_17_0_0_0_v

namespace p_31_17_17_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![787853083000,0,9450396357,0],
vx0,
![78142317773,152161247020,0,0],
vx15,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx71,
![19090484699017,236287566018,41898530122,2099019139],
vx67,
![0,655503712146,33814269229,0],
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![635935335963,51513249772,12004901708,249721230]
    | 3 => ![585363842948,51513339611,11046669530,249722045]
    | 4 => ![585363842948,51513339611,11046669530,249722045]
    | 5 => ![1582229789021,95737736321,16617081792,456013298]
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => ![1338519965036,95737736321,17742282162,456013298]
    | 13 => vx6
    | 15 => ![1963380493021,95737736321,16617081792,456013298]
    | 16 => ![2748211898036,205829776264,33113569007,216925076]
    | 17 => ![1472091253021,95737736321,16617081792,456013298]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt4,rt2,rt0,rt0,rt0,rt173,rt56,rt0,rt332,rt5,rt2,rt5,rt0,rt0,rt0,rt4,rt0,rt333,rt247,rt699,rt700,rt249,rt250] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt286,rt286,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt437,rt437,rt249,rt250],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt5,rt2,rt0,rt2,rt1,rt0,rt90,rt5,rt0,rt184,rt5,rt2,rt5,rt1,rt2,rt0,rt1,rt4,rt185,rt132,rt23,rt438,rt135,rt136] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt254,rt254,rt135,rt136],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt2,rt0,rt2,rt163,rt0,rt90,rt2,rt2,rt184,rt2,rt0,(324579793,731197),rt4,rt0,rt0,rt4,rt1,rt185,rt132,rt23,rt438,rt135,rt136] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt254,rt254,rt135,rt136],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt2,rt4,rt2,rt2,rt38,rt1,rt14,rt0,rt1,rt76,rt2,rt2,rt0,rt2,rt2,rt154,rt0,rt0,rt63,rt404,(96346137,2822137),rt237,rt422,rt423] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt1,rt37,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt439,rt116,rt116,rt422,rt423],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt1,rt0,rt2,rt38,rt0,rt14,rt0,rt0,rt76,rt2,(248261634,1004499),rt0,rt2,rt0,rt154,rt2,rt0,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt1,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt14,rt1,rt2,rt76,rt5,rt4,rt5,rt0,rt1,rt1,rt0,rt0,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt0,rt4,rt2,rt0,rt38,rt0,rt14,rt0,rt0,rt76,rt5,rt0,rt5,rt0,rt0,rt154,rt4,rt2,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt23,rt23,rt4,rt2,rt4,rt4,rt1,rt176,rt2,rt20,(138738123,1921511),rt0,rt11,rt0,rt20,rt4,rt1,rt11,rt4,rt496,rt64,rt287,(117871813,2282371),rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,(158071128,1670868),rt24,rt10,rt10,rt10,rt20,rt10,rt10,rt10,rt11,rt10,rt65,rt701,rt701,rt35,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt1,rt1,rt2,rt4,rt0,rt14,rt5,rt1,rt76,rt5,rt2,rt2,rt1,rt2,rt0,rt1,rt1,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt14,rt0,rt5,rt76,rt2,rt0,rt1,rt2,rt0,rt0,rt0,rt1,rt63,rt406,(97883035,2777585),rt237,rt702,rt424] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt1,rt37,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt440,rt116,rt116,rt702,rt424],
quote90 0 205828995445 0 250671290 990891 0 0 [rt0,rt0,rt4,rt2,rt1,rt1,rt2,rt501,rt0,rt0,rt0,rt1,rt0,rt2,rt1,rt0,rt2,rt1,rt0,rt497,rt407,(101047677,2685848),(135279839,1973589),rt703,rt704] [rt80,rt80,rt80,rt80,rt80,rt80,rt288,rt288,rt0,rt1,rt1,rt87,rt87,rt87,rt1,rt87,rt87,rt87,rt4,rt87,rt441,rt705,rt705,rt703,rt704],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt14,rt2,rt0,rt76,rt2,rt2,rt56,rt2,rt2,rt4,rt2,rt0,rt63,rt408,(95902030,2835011),rt237,rt425,rt426] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt37,rt37,rt205,rt16,rt16,rt16,rt205,rt16,rt16,rt16,rt205,rt16,rt409,rt116,rt116,rt425,rt426],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt2,rt4,rt4,rt0,rt0,rt0,rt14,rt5,rt4,rt76,rt56,rt2,rt5,rt0,rt0,rt154,rt1,rt2,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt23,rt20,rt4,rt11,rt4,rt4,rt4,rt14,rt1,rt2,rt23,rt0,rt4,rt2,rt0,rt0,rt0,rt4,rt0,rt63,rt64,rt287,rt237,rt35,rt71] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt1,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt116,rt116,rt35,rt71]]
private theorem success : checkAll p_31_17_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_17_17_0_0 lg mn ≤ 87148277300055388 := by decide +kernel
theorem cert : Cert p_31_17_17_0_0 vx1 87148277300055388 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_17_17_0_0 87148277300055388 ≤ 89978423674034804 := by decide +kernel
end p_31_17_17_0_0_v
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

namespace p_31_19_0_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx13,
vx0,
![580381372845,0,10558173849,0],
![431710600185,0,0,0],
![0,147115405142,0,0],
vx39,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,643006053091,33985657376,0],
![17780971077000,0,58751173286,1505981478],
vx52,
![0,611004224314,25707297080,0],
vx78] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901644,249721277]
    | 3 => ![585363824750,51513383227,11046669345,249721296]
    | 4 => ![585363824750,51513383227,11046669345,249721296]
    | 5 => ![1240277826965,87647904617,15551151650,488400654]
    | 7 => vx8
    | 9 => vx8
    | 10 => vx8
    | 12 => ![1032521267966,87647904617,15947329026,488400276]
    | 13 => vx8
    | 15 => ![1624188762965,87922767179,15813609272,480792844]
    | 16 => ![2271035278582,121684695154,29681063596,255415904]
    | 17 => ![1211761180966,87647904617,15551151650,488400654]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt5,rt0,rt0,rt357,rt1,rt446,rt5,rt2,rt332,rt5,rt0,rt2,rt0,rt0,rt749,rt1,rt0,rt333,rt247,rt305,(133311334,2003232),rt211,rt212] [rt13,rt13,rt13,rt13,rt13,rt13,rt256,rt256,rt464,rt464,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt753,rt753,rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt390,rt2,rt2,rt391,rt252,rt376,rt257,rt2,rt1,rt184,rt5,rt2,rt2,rt2,rt0,rt403,rt0,rt2,rt185,rt132,rt168,rt754,rt106,rt107] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt265,rt265,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt465,rt465,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt5,rt0,rt0,rt252,rt1,rt257,rt2,rt0,rt184,rt5,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt185,rt132,rt168,rt754,rt106,rt107] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt265,rt265,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt465,rt465,rt106,rt107],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt2,rt0,rt1,rt105,rt1,rt66,rt0,rt1,rt189,rt2,rt4,rt4,rt2,rt1,rt344,rt0,rt5,rt139,rt487,rt635,rt172,rt537,rt538] [rt6,rt6,rt6,rt6,rt6,rt6,rt260,rt260,rt1,rt82,rt345,rt46,rt46,rt46,rt345,rt46,rt46,rt46,rt345,rt46,rt488,rt23,rt23,rt537,rt538],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt0,rt0,rt2,rt4,rt105,rt0,rt66,rt0,rt4,rt4,rt2,rt1,rt2,rt0,rt0,rt344,rt0,rt0,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt1,rt4,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt66,rt2,rt5,rt189,rt0,rt2,rt2,rt4,rt1,rt344,rt2,rt1,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt4,rt0,rt2,rt2,rt4,rt0,rt0,rt66,rt5,rt0,rt189,rt2,rt0,rt2,rt0,rt1,rt0,rt4,rt2,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt11,rt0,rt23,rt4,rt0,rt11,rt0,rt448,rt4,rt20,rt4,rt1,rt11,rt0,rt11,rt0,rt4,rt20,rt20,rt755,rt85,rt124,(135042208,1977167),rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,(157520212,1677159),rt618,rt49,rt17,rt17,rt17,rt23,rt17,rt17,rt17,rt49,rt17,rt86,rt756,rt756,rt70,rt96],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt5,rt2,(239248441,1055397),rt0,rt4,rt66,rt0,rt2,rt189,rt2,rt1,rt5,rt2,rt1,rt0,rt0,rt0,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87921978776 4961084304 145078911 1826026 0 0 [rt2,rt0,rt0,rt2,rt1,rt1,rt0,(108312338,2497770),rt0,rt5,(134549881,1984581),rt5,rt1,rt0,(235462311,1076777),rt2,rt1,rt2,rt0,(69399382,3969235),(52836025,5256219),(92363167,2950782),(134890770,1979448),rt757,rt758] [rt346,rt346,rt346,rt346,rt346,rt346,rt759,rt759,(157914799,1672653),(157914799,1672653),rt619,rt298,rt298,rt298,rt619,rt298,rt298,rt298,rt619,rt298,(139072357,1916478),rt760,rt760,rt757,rt758],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt0,rt1,rt4,rt0,rt2,rt1,rt2,rt1,rt2,rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt5,rt5,rt0,rt761,rt490,rt636,(150595701,1756235),rt762,rt763] [rt113,rt113,rt113,rt113,rt113,rt0,rt466,rt466,rt1,rt2,rt1,rt162,rt162,rt162,rt0,rt162,rt162,rt162,rt0,rt162,rt491,rt764,rt764,rt762,rt763],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt5,rt2,rt1,rt1,rt0,rt66,rt2,rt2,rt189,rt5,rt0,rt5,rt0,rt2,rt0,rt1,rt0,rt139,rt492,rt637,rt172,rt539,rt540] [rt6,rt6,rt6,rt6,rt6,rt6,rt261,rt261,rt82,rt82,rt347,rt46,rt46,rt46,rt347,rt46,rt46,rt46,rt347,rt46,rt493,rt23,rt23,rt539,rt540],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt5,rt0,rt1,rt0,rt1,rt66,rt5,rt0,rt189,rt5,rt1,rt5,rt2,rt0,rt4,rt1,rt1,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt4,rt4,rt20,rt11,rt4,rt11,rt2,rt66,rt1,rt1,rt20,rt2,rt1,rt0,rt0,rt2,rt0,rt1,rt0,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt1,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96]]
private theorem success : checkAll p_31_19_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_0_0_0 lg mn ≤ 85118424009925891 := by decide +kernel
theorem cert : Cert p_31_19_0_0_0 vx1 85118424009925891 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_0_0_0 85118424009925891 ≤ 88013471257678707 := by decide +kernel
end p_31_19_0_0_0_v

namespace p_31_19_16_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx13,
vx0,
![1012091973029,0,10558173849,0],
vx0,
![0,147115405142,0,0],
vx39,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,606854174377,33986783803,2099019139],
![19090484699017,0,42901412686,0],
vx0,
![12573960804294,448189766995,33814269229,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901708,249721277]
    | 3 => ![585363842949,51513399081,11046669530,249722045]
    | 4 => ![585363842949,51513399081,11046669530,249722045]
    | 5 => ![1240277826965,87647904617,15551151714,488400276]
    | 7 => vx9
    | 9 => vx9
    | 10 => vx9
    | 12 => ![1032521301950,87647904617,15947329420,488400276]
    | 13 => vx9
    | 15 => ![1624215865907,87975298412,15812802430,479337854]
    | 16 => ![2271035285950,121684695154,29681063409,300253567]
    | 17 => ![1211761180967,87647904617,15551151714,488400276]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt4,rt5,rt1,rt0,rt357,rt1,rt446,rt5,rt0,rt332,rt2,rt1,rt2,rt0,rt0,rt749,rt4,rt2,rt333,rt247,rt699,rt700,rt249,rt250] [rt13,rt13,rt13,rt13,rt13,rt13,rt256,rt256,rt464,rt464,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt437,rt437,rt249,rt250],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt390,rt2,rt1,rt2,rt252,rt376,rt257,rt2,rt2,rt184,(324579782,731197),rt2,rt5,rt2,rt2,rt403,rt0,rt2,rt185,rt132,rt23,rt438,rt135,rt136] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt265,rt265,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt254,rt254,rt135,rt136],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt0,rt1,rt252,rt376,rt257,rt2,rt1,rt184,rt5,rt0,rt2,rt0,rt2,rt4,rt4,rt2,rt185,rt132,rt23,rt438,rt135,rt136] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt265,rt265,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt254,rt254,rt135,rt136],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt0,rt0,rt2,rt105,rt0,rt66,rt1,rt0,rt189,rt4,rt1,rt4,rt0,rt0,rt344,rt2,rt2,rt139,rt487,(96095435,2829405),rt266,rt532,rt533] [rt6,rt6,rt6,rt6,rt6,rt6,rt260,rt260,rt82,rt82,rt345,rt46,rt46,rt46,rt345,rt46,rt46,rt46,rt345,rt46,rt488,rt140,rt140,rt532,rt533],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt4,rt4,rt0,rt0,rt0,rt105,rt2,rt66,rt1,rt2,rt189,rt0,rt0,rt0,rt2,rt1,rt344,rt1,rt1,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt0,rt0,rt0,rt4,rt0,rt1,rt66,rt4,rt5,rt189,rt56,rt0,rt5,rt0,rt4,rt0,rt1,rt0,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt1,rt2,rt0,rt0,rt0,rt4,rt66,rt5,rt0,rt189,rt5,rt4,rt2,rt2,rt1,rt0,rt0,rt0,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt448,rt2,rt1,(135232126,1974308),rt5,rt2,rt0,rt2,rt0,rt0,rt1,rt1,rt755,rt85,rt299,(117093585,2297313),rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt618,rt618,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt765,rt765,rt69,rt95],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt1,rt0,rt0,rt2,rt4,rt4,rt66,rt20,rt20,rt189,rt1,rt0,rt11,rt11,rt0,rt20,rt0,rt0,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt1,rt4,rt49,rt17,rt17,rt17,rt20,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87974514089 4958559494 145071511 1826138 0 0 [rt0,rt2,rt0,rt2,rt0,rt1,rt0,(108306813,2497902),rt2,rt2,(134545766,1984643),rt2,rt2,rt0,rt2,rt2,rt1,rt0,rt0,(69397259,3969367),(52836305,5256192),(97643573,2784527),(116941233,2300238),rt766,rt767] [rt348,rt348,rt348,rt348,rt348,rt348,rt768,rt768,rt769,rt769,rt620,rt300,rt300,rt300,rt620,rt300,rt300,rt300,rt620,rt300,(139073094,1916467),rt770,rt770,rt766,rt767],
quote90 1413 121683910002 4958077 202924386 1260521 0 0 [rt0,rt1,rt83,rt0,rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt2,rt4,rt2,rt2,rt2,rt0,rt2,rt0,rt761,rt490,(100251716,2708921),(132647078,2013235),rt771,rt772] [rt113,rt113,rt113,rt113,rt1,rt1,rt466,rt466,rt0,rt2,rt1,rt162,rt162,rt162,(194136860,1333303),rt162,rt162,rt162,rt0,rt162,rt491,rt773,rt773,rt771,rt772],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt4,rt1,rt2,rt0,rt2,rt1,rt2,rt66,rt5,rt0,rt189,rt2,rt1,rt2,rt0,rt0,rt0,rt2,rt0,rt139,rt492,(95980449,2832738),rt266,rt534,rt535] [rt6,rt6,rt6,rt6,rt6,rt6,rt261,rt261,rt82,rt82,rt347,rt46,rt46,rt46,rt347,rt46,rt46,rt46,rt347,rt46,rt493,rt140,rt140,rt534,rt535],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt56,rt0,rt0,rt0,rt2,rt66,rt5,rt1,rt189,rt5,rt2,rt2,rt2,rt0,rt4,rt0,rt0,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt23,rt11,rt11,rt11,rt1,rt1,rt1,rt66,rt1,rt1,rt4,rt0,rt4,rt0,rt0,rt4,rt1,rt1,rt0,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95]]
private theorem success : checkAll p_31_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_16_0_0 lg mn ≤ 84040637202678982 := by decide +kernel
theorem cert : Cert p_31_19_16_0_0 vx1 84040637202678982 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_16_0_0 84040637202678982 ≤ 86935684450431798 := by decide +kernel
end p_31_19_16_0_0_v

namespace p_31_19_17_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx13,
vx0,
![1012091973029,0,10558173849,0],
![0,2014777484,0,0],
vx0,
![0,145100627658,0,1273472933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,33986783803,0],
![19090484699017,236287566018,42901412686,2099019139],
vx67,
![0,448189766995,33814269229,0],
vx59] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901708,249721277]
    | 3 => ![585363842949,51513399080,11046669530,249722045]
    | 4 => ![585363842949,51513399080,11046669530,249722045]
    | 5 => ![1240277826965,87647904617,15551151714,488400276]
    | 7 => vx9
    | 9 => vx9
    | 10 => vx9
    | 12 => ![1032521301950,87647904617,15947329420,488400276]
    | 13 => vx9
    | 15 => ![1624215865907,87975303038,15812802430,479337854]
    | 16 => ![2271035285950,121684695154,29681063409,300253567]
    | 17 => ![1211761180967,87647904617,15551151714,488400276]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt5,rt1,rt0,rt1,rt4,rt446,rt56,rt0,rt332,rt5,rt2,rt5,rt0,rt0,rt0,rt1,rt1,rt333,rt247,rt699,rt700,rt249,rt250] [rt13,rt13,rt13,rt13,rt13,rt13,rt256,rt256,rt464,rt464,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt437,rt437,rt249,rt250],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt390,rt5,rt2,rt391,rt1,rt376,rt257,rt2,rt0,rt184,rt5,rt2,rt2,rt1,rt1,rt0,rt0,rt0,rt185,rt132,rt23,rt438,rt135,rt136] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt265,rt265,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt254,rt254,rt135,rt136],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt1,rt5,rt2,rt0,rt1,rt0,rt257,rt2,rt2,rt184,rt5,rt2,rt2,rt1,rt2,rt0,rt0,rt0,rt185,rt132,rt23,rt438,rt135,rt136] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt265,rt265,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt254,rt254,rt135,rt136],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt4,rt0,rt1,rt1,rt4,rt105,rt0,rt66,rt0,rt2,rt189,rt0,rt2,rt5,rt1,rt0,rt0,rt0,rt2,rt139,rt487,(96095435,2829405),rt266,rt532,rt533] [rt6,rt6,rt6,rt6,rt6,rt6,rt260,rt260,rt4,rt82,rt345,rt46,rt46,rt46,rt345,rt46,rt46,rt46,rt345,rt46,rt488,rt140,rt140,rt532,rt533],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt2,rt0,rt1,rt0,rt105,rt0,rt66,rt4,rt0,rt189,rt0,rt2,rt0,rt0,rt0,rt344,rt2,rt2,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt1,rt1,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt0,rt0,rt2,rt2,rt105,rt0,rt66,rt2,rt2,rt4,rt5,rt0,rt5,rt0,rt1,rt344,rt0,rt0,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt5,rt0,rt2,rt0,rt0,rt105,rt2,rt66,rt5,rt1,rt189,rt56,rt2,rt2,rt0,rt2,rt1,rt2,rt2,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt4,rt2,rt5,rt0,rt0,rt0,rt2,rt448,rt5,rt4,(135232126,1974308),rt0,rt2,rt5,rt1,rt1,(192068825,1350431),rt2,rt1,rt755,rt85,rt299,(117093585,2297313),rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt618,rt618,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt765,rt765,rt69,rt95],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt1,rt4,rt4,rt1,rt20,rt83,rt66,rt20,rt20,rt4,rt4,rt0,rt4,rt4,rt0,rt11,rt4,rt1,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt4,rt20,rt20,rt17,rt17,rt17,rt11,rt17,rt17,rt17,rt11,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87974514089 4958559494 145071511 1826138 0 0 [rt11,rt0,rt2,rt1,rt2,rt0,(222715479,1148759),(108306813,2497902),rt0,rt2,(134545766,1984643),rt5,rt0,rt0,rt2,rt0,rt0,rt0,rt0,(69397259,3969367),(52836305,5256192),(97643573,2784527),(116941233,2300238),rt766,rt767] [rt348,rt348,rt348,rt348,rt348,rt348,rt768,rt768,rt769,rt769,rt620,rt300,rt300,rt300,rt620,rt300,rt300,rt300,rt620,rt300,(139073094,1916467),rt770,rt770,rt766,rt767],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt0,rt2,rt20,rt1,rt2,rt2,rt4,rt2,rt0,rt4,rt1,rt0,rt0,rt0,rt4,rt0,rt0,rt0,rt0,rt761,rt490,(100251716,2708921),(132647078,2013235),rt771,rt772] [rt113,rt113,rt113,rt113,rt1,rt0,rt466,rt466,rt0,rt2,rt0,rt162,rt162,rt162,rt0,rt162,rt162,rt162,rt0,rt162,rt491,rt773,rt773,rt771,rt772],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt5,rt0,rt0,rt0,rt0,rt66,rt5,rt1,rt189,rt5,rt0,rt5,rt0,rt1,rt0,rt2,rt0,rt139,rt492,(95980449,2832738),rt266,rt534,rt535] [rt6,rt6,rt6,rt6,rt6,rt6,rt261,rt261,rt82,rt82,rt347,rt46,rt46,rt46,rt347,rt46,rt46,rt46,rt347,rt46,rt493,rt140,rt140,rt534,rt535],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt5,rt0,rt0,rt105,rt0,rt66,rt5,rt1,rt189,rt5,rt0,rt5,rt0,rt0,rt0,rt4,rt0,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt11,rt0,rt23,rt11,rt23,rt20,rt1,rt66,rt2,rt2,rt11,rt1,rt20,rt2,rt0,rt5,rt344,rt1,rt2,rt139,rt85,rt299,rt266,rt69,rt95] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt1,rt4,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt140,rt140,rt69,rt95]]
private theorem success : checkAll p_31_19_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_17_0_0 lg mn ≤ 82087273919907447 := by decide +kernel
theorem cert : Cert p_31_19_17_0_0 vx1 82087273919907447 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_17_0_0 82087273919907447 ≤ 84917420293886863 := by decide +kernel
end p_31_19_17_0_0_v

namespace p_31_19_1_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx13,
vx0,
![593634925472,147115405142,10558173849,0],
![418457047558,0,0,0],
vx0,
vx39,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,33985657376,0],
![17780971077000,272439444732,58751173286,1505981478],
vx0,
![15955587327360,390113521440,25707297080,0],
![24732343923641,220890702874,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901644,249721277]
    | 3 => ![585363824750,51513481146,11046669345,249721296]
    | 4 => ![585363824750,51513481146,11046669345,249721296]
    | 5 => ![1240277826965,87647904617,15551151650,488400654]
    | 7 => vx8
    | 9 => vx8
    | 10 => vx8
    | 12 => ![1032521267966,87647904617,15947329026,488400276]
    | 13 => vx8
    | 15 => ![1624188762965,87922767179,15813609272,480792844]
    | 16 => ![2271035278582,121684695154,29681063596,255415904]
    | 17 => ![1211761180966,87647904617,15551151650,488400654]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt2,rt2,rt1,rt357,rt0,rt446,rt5,rt1,rt332,rt5,rt0,rt5,rt1,rt0,rt0,rt0,rt0,rt333,rt247,rt305,(133311334,2003232),rt211,rt212] [rt13,rt13,rt13,rt13,rt13,rt13,rt256,rt256,rt464,rt464,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt753,rt753,rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt0,rt0,rt391,rt252,rt376,rt257,rt56,rt2,rt184,rt5,rt0,rt2,rt1,rt1,rt0,rt1,rt2,rt185,rt132,rt168,rt754,rt106,rt107] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt265,rt265,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt465,rt465,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt5,rt2,rt0,rt1,rt0,rt257,rt5,rt1,rt184,rt5,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt185,rt132,rt168,rt754,rt106,rt107] [rt13,rt13,rt13,rt13,rt13,rt13,rt137,rt137,rt265,rt265,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt465,rt465,rt106,rt107],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt0,rt0,rt1,rt105,rt0,rt66,rt2,rt4,rt189,rt2,rt0,rt0,rt0,rt1,rt344,rt0,rt5,rt139,rt487,rt635,rt172,rt537,rt538] [rt6,rt6,rt6,rt6,rt6,rt6,rt260,rt260,rt82,rt82,rt345,rt46,rt46,rt46,rt345,rt46,rt46,rt46,rt345,rt46,rt488,rt23,rt23,rt537,rt538],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt4,rt0,rt0,rt105,rt2,rt66,rt2,rt2,rt4,rt2,rt0,rt0,rt2,rt0,rt344,rt0,rt1,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt4,rt0,rt2,rt2,rt1,rt1,rt66,rt0,rt2,rt189,rt2,rt1,rt5,rt2,rt4,rt1,rt2,rt2,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt2,rt5,rt0,rt2,rt1,rt4,rt66,rt5,rt0,rt189,rt2,rt2,rt5,rt0,rt0,rt0,rt1,rt2,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt11,rt2,rt1,rt1,rt0,rt11,rt1,rt448,rt2,rt23,rt4,rt2,rt20,rt2,rt4,rt0,rt11,rt11,rt11,rt755,rt85,rt124,(135042208,1977167),rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt618,rt1,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt23,rt17,rt86,rt756,rt756,rt70,rt96],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt5,rt4,rt1,rt0,rt1,rt66,rt5,rt1,rt189,rt56,rt1,rt5,rt2,rt0,rt344,rt1,rt1,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87921978776 4961084304 145078911 1826026 0 0 [rt1,rt1,rt4,rt0,rt1,rt1,rt4,(108312338,2497770),rt0,rt5,(134549881,1984581),rt5,rt0,rt4,rt2,rt0,rt1,rt2,rt1,(69399382,3969235),(52836025,5256219),(92363167,2950782),(134890770,1979448),rt757,rt758] [rt346,rt346,rt346,rt346,rt346,rt346,rt759,rt759,rt4,rt1,rt619,rt298,rt298,rt298,rt619,rt298,rt298,rt298,rt619,rt298,(139072357,1916478),rt760,rt760,rt757,rt758],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt4,rt1,rt2,rt0,rt761,rt490,rt636,(150595701,1756235),rt762,rt763] [rt113,rt113,rt113,rt0,rt113,rt113,rt466,rt466,rt4,rt0,rt0,rt162,rt162,rt162,rt0,rt162,rt162,rt162,rt0,rt162,rt491,rt764,rt764,rt762,rt763],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt2,rt2,rt2,rt0,rt4,rt1,rt66,rt5,rt0,rt4,rt5,rt0,rt5,rt0,rt0,rt0,rt1,rt0,rt139,rt492,rt637,rt172,rt539,rt540] [rt6,rt6,rt6,rt6,rt6,rt6,rt261,rt261,rt82,rt82,rt347,rt46,rt46,rt46,rt347,rt46,rt46,rt46,rt347,rt46,rt493,rt23,rt23,rt539,rt540],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt2,rt0,rt2,rt105,rt0,rt66,rt5,rt0,rt189,rt5,rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt20,rt11,rt4,rt11,rt11,rt11,rt2,rt66,rt0,rt2,rt20,rt1,rt1,rt2,rt0,rt2,rt344,rt0,rt1,rt139,rt85,rt124,rt172,rt70,rt96] [rt6,rt6,rt6,rt6,rt6,rt6,rt31,rt31,rt82,rt82,rt49,rt17,rt17,rt17,rt49,rt17,rt17,rt17,rt49,rt17,rt86,rt23,rt23,rt70,rt96]]
private theorem success : checkAll p_31_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_1_0_0 lg mn ≤ 83165067175365516 := by decide +kernel
theorem cert : Cert p_31_19_1_0_0 vx1 83165067175365516 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_1_0_0 83165067175365516 ≤ 85995213549344932 := by decide +kernel
end p_31_19_1_0_0_v

namespace p_31_19_3_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![195455276147,63064012932,0,525739630],
vx0,
![1233040152786,0,11830899597,0],
vx0,
![0,132036614520,0,0],
![0,0,0,1019346837],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,643006053091,32631191943,1524630251],
![17780971077000,0,60057560087,0],
vx52,
![0,390113521440,25755375712,0],
![24732343923641,210266556374,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902488,77543387789,14326504534,532028552]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901809,249721244]
    | 3 => ![585363824750,51513481148,11046669718,249721296]
    | 4 => ![585363824750,51513481148,11046669718,249721296]
    | 5 => ![888100506877,77543387789,14326504534,532028552]
    | 7 => vx43
    | 9 => vx43
    | 10 => vx43
    | 12 => vx43
    | 13 => ![760936716008,77543387789,14326504534,532028552]
    | 15 => ![1265409542878,77840270320,14999635055,523990277]
    | 16 => ![1776371819588,106278521525,25912336955,345046641]
    | 17 => ![940742580877,77543387789,14326504534,532028552]
    | 18 => vx43
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt541,rt475,rt476,rt734,(90042697,3031152),rt0,rt0,rt332,rt5,rt1,rt2,rt1,rt1,rt1,rt1,rt0,rt333,rt247,rt305,(133256885,2004052),rt211,rt212] [rt29,rt29,rt29,rt29,rt29,rt29,(48695011,5716699),(48695011,5716699),(149563667,1768020),rt1,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,(93757607,2902485),(93757607,2902485),rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt673,rt2,rt279,rt280,rt281,rt452,rt735,rt5,rt0,rt184,rt2,rt2,rt5,rt2,rt0,rt403,rt0,rt0,rt185,rt132,rt168,(132171684,2020394),rt106,rt107] [rt29,rt29,rt29,rt29,rt29,rt29,rt141,rt141,rt774,rt774,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt775,rt775,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt478,rt279,rt280,rt281,rt452,rt735,rt5,rt0,rt184,rt5,rt0,rt2,rt0,rt0,rt403,rt0,rt2,rt185,rt132,rt168,(132171684,2020394),rt106,rt107] [rt29,rt29,rt29,rt29,rt29,rt29,rt141,rt141,rt774,rt774,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt775,rt775,rt106,rt107],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt2,rt2,rt2,rt2,rt479,rt0,rt170,rt2,rt2,rt621,rt2,rt0,rt1,rt0,rt0,(189546370,1371323),rt2,rt2,rt418,(48162144,5779958),(90535076,3014098),rt172,rt675,rt676] [rt9,rt9,rt9,rt9,rt9,rt9,(61565655,4491094),(61565655,4491094),rt349,rt1,rt4,rt301,rt301,rt301,(131624755,2028630),rt301,rt301,rt301,(131624755,2028630),rt301,(126769999,2111526),rt23,rt23,rt675,rt676],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt1,rt0,rt1,rt0,rt131,rt0,rt170,rt1,rt0,rt621,rt0,rt2,rt2,rt0,rt1,(189546370,1371323),rt2,rt0,rt418,rt644,rt645,rt172,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt386,rt386,rt1,rt349,rt308,rt128,rt128,rt128,rt308,rt128,rt128,rt128,rt308,rt128,rt646,rt23,rt23,rt110,rt216],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt2,rt1,rt2,rt0,rt131,rt207,rt170,rt1,rt2,rt621,rt2,rt1,rt5,rt0,rt1,rt4,rt1,rt0,rt418,rt644,rt645,rt172,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt386,rt386,rt4,rt349,rt308,rt128,rt128,rt128,rt308,rt128,rt128,rt128,rt308,rt128,rt646,rt23,rt23,rt110,rt216],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt2,rt393,rt2,rt131,rt207,rt170,rt5,rt2,rt621,rt56,rt0,rt56,rt0,rt0,rt1,rt0,rt2,rt418,rt644,rt645,rt172,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt386,rt386,rt349,rt349,rt308,rt128,rt128,rt128,rt308,rt128,rt128,rt128,rt308,rt128,rt646,rt23,rt23,rt110,rt216],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt20,rt2,rt1,rt0,rt215,rt131,rt1,rt170,rt0,rt1,rt4,rt1,rt11,rt4,rt11,rt2,rt4,rt23,rt11,rt418,rt644,rt645,rt172,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt386,rt386,rt349,rt349,rt308,rt128,rt128,rt128,rt11,rt128,rt128,rt128,rt11,rt128,rt646,rt23,rt23,rt110,rt216],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt0,rt5,rt2,rt215,rt633,rt207,rt170,rt56,rt2,rt4,rt2,rt0,rt5,rt2,rt2,rt1,rt1,rt0,rt418,(46851177,5947090),(90022319,3031858),rt172,rt678,rt679] [rt9,rt9,rt9,rt9,rt9,rt9,(54340444,5108963),(54340444,5108963),rt349,rt349,(124399543,2157039),rt520,rt520,rt520,(124399543,2157039),rt520,rt520,rt520,(124399543,2157039),rt520,(123319339,2177779),rt23,rt23,rt678,rt679],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt1,rt2,rt0,rt1,rt1,rt0,rt4,(102737172,2636872),rt1,rt5,(136890450,1949335),rt2,rt4,rt1,(239558307,1053647),rt1,(194424125,1330923),rt1,rt0,(70606623,3899814),(52051930,5338641),(92056484,2961404),(135355858,1972444),(115464247,2328597),(129364438,2062668)] [rt83,rt83,rt83,rt83,rt83,rt83,(78945352,3474543),(78945352,3474543),(160661830,1641283),rt1,(141213244,1884239),rt521,rt521,rt521,(141213244,1884239),rt521,rt521,rt521,(141213244,1884239),rt521,(137008500,1947557),(94919009,2863507),(95234415,2854364),(115464247,2328597),(129364438,2062668)],
quote90 12055 106277732654 904814470 237727788 1063984 0 0 [rt0,rt4,rt4,rt0,rt0,rt0,rt0,rt4,rt4,rt2,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt4,rt0,(99324259,2735807),(57319582,4836457),(94116816,2890044),(147714523,1789137),(116985376,2299391),(130405094,2046997)] [rt776,rt776,rt776,rt776,rt4,rt1,(112035628,2408995),(112035628,2408995),rt0,rt2,(182094728,1433040),rt522,rt522,rt522,rt0,rt522,rt522,rt522,rt0,rt522,(150873752,1753059),(103929795,2602300),(103929795,2602300),(116985376,2299391),(130405094,2046997)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt0,rt5,rt0,rt215,rt483,rt207,rt170,rt5,rt2,rt621,rt5,rt0,rt2,rt4,rt0,rt0,rt1,rt0,rt418,(48704846,5715531),(90747343,3006746),rt172,rt680,rt681] [rt9,rt9,rt9,rt9,rt9,rt9,(64556684,4278845),(64556684,4278845),rt349,rt349,(134615784,1983589),rt301,rt301,rt301,(134615784,1983589),rt301,rt301,rt301,(134615784,1983589),rt301,(128198473,2084099),rt23,rt23,rt680,rt681],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt0,rt5,rt2,rt215,rt131,rt207,rt170,rt56,rt5,rt621,rt5,rt0,rt5,rt0,rt2,(189546370,1371323),rt0,rt0,rt418,rt644,rt645,rt172,rt110,rt216] [rt9,rt9,rt9,rt9,rt9,rt9,rt386,rt386,rt1,rt349,rt308,rt128,rt128,rt128,rt308,rt128,rt128,rt128,rt308,rt128,rt646,rt23,rt23,rt110,rt216],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt1,rt4,rt20,rt11,rt20,rt11,rt1,rt170,rt0,rt0,rt11,rt1,rt4,rt1,rt2,rt0,rt0,rt4,rt1,rt418,(46882788,5942984),(90034683,3031430),rt172,rt682,rt683] [rt9,rt9,rt9,rt9,rt9,rt9,(54514661,5091910),(54514661,5091910),rt1,rt1,(124573760,2153694),rt523,rt523,rt523,(124573760,2153694),rt523,rt523,rt523,(124573760,2153694),rt523,(123402542,2176181),rt23,rt23,rt682,rt683]]
private theorem success : checkAll p_31_19_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_19_3_0_0 lg mn ≤ 77865441294676940 := by decide +kernel
theorem cert : Cert p_31_19_3_0_0 vx1 77865441294676940 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_19_3_0_0 77865441294676940 ≤ 80695587668656356 := by decide +kernel
end p_31_19_3_0_0_v

namespace p_31_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx34,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![851873822505,5247141805,9450396357,0],
vx0,
![14121578267,146914105216,0,0],
vx15,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx71,
![17780971077000,272439444732,88542448064,724030186],
vx0,
![17700784218660,619351833432,1432277963,0],
vx72] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335967,51513249772,12004901907,249721230]
    | 3 => ![585363824752,51513383225,11046669345,249721316]
    | 4 => ![585363824752,51513383225,11046669345,249721316]
    | 5 => vx73
    | 7 => vx3
    | 9 => vx3
    | 10 => vx3
    | 12 => vx74
    | 13 => vx3
    | 15 => vx75
    | 16 => ![2748211898039,135056313488,33113569007,354891093]
    | 17 => vx76
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt0,rt0,rt4,rt1,rt173,rt56,rt2,rt332,rt56,rt0,rt5,rt2,rt1,rt749,rt1,rt0,rt333,rt247,rt305,(168187080,1555348),rt324,rt177] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt286,rt286,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt592,rt592,rt324,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt5,rt1,rt251,rt1,rt4,rt90,rt5,rt0,rt184,(324579782,731197),rt4,rt2,rt0,rt1,rt0,rt0,rt2,rt185,rt132,rt168,rt593,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt340,rt340,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt2,rt0,rt163,rt4,rt90,rt5,rt0,rt184,rt5,rt0,rt5,rt4,rt4,rt0,rt0,rt0,rt185,rt132,rt168,rt593,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt340,rt340,rt53,rt91],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt0,rt38,rt1,rt14,rt0,rt0,rt76,rt0,rt1,rt0,rt0,rt2,rt154,rt0,rt2,rt63,rt404,rt499,rt166,rt594,rt328] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt4,rt1,rt108,rt16,rt16,rt16,rt4,rt16,rt16,rt16,rt108,rt16,rt439,rt36,rt36,rt594,rt328],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt38,rt0,rt14,rt1,rt0,rt76,rt0,rt1,rt0,rt1,rt2,rt154,rt1,rt0,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt1,rt2,rt2,rt1,rt0,rt14,rt1,rt2,rt76,rt2,rt2,rt56,rt0,rt0,rt0,rt0,rt0,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt2,rt1,rt4,rt1,rt2,rt14,rt2,rt0,rt76,rt5,rt0,rt5,rt1,rt0,rt1,rt1,rt4,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt4,rt11,rt11,rt1,rt2,rt11,rt1,rt176,rt2,rt11,rt4,rt2,rt1,rt1,rt4,rt0,rt11,rt4,rt1,rt496,rt64,rt88,rt0,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt405,rt1,rt24,rt10,rt10,rt10,rt11,rt10,rt10,rt10,rt24,rt10,rt65,rt595,rt595,rt36,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt4,rt4,rt2,rt2,rt1,rt0,rt14,rt5,rt1,rt76,rt56,rt0,rt5,rt4,rt0,rt0,rt2,rt1,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt4,rt2,rt0,rt1,rt1,rt1,rt14,rt1,rt5,rt76,rt2,rt1,rt0,rt588,rt2,rt1,rt1,rt1,rt63,rt406,rt500,rt166,rt30,rt329] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt37,rt1,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt440,rt36,rt36,rt30,rt329],
quote90 0 135055527141 0 250671290 990891 0 0 [rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt501,rt2,rt0,rt1,rt0,rt0,rt56,rt0,rt0,rt0,rt2,rt2,rt497,rt407,rt502,(188104208,1383267),rt596,rt597] [rt80,rt80,rt80,rt80,rt80,rt80,rt288,rt288,rt5,(254873962,976124),rt598,rt87,rt87,rt87,rt598,rt87,rt87,rt87,rt0,rt87,rt441,rt599,rt599,rt596,rt597],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt0,rt38,rt0,rt14,rt0,rt1,rt76,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt1,rt63,rt408,rt503,rt166,rt600,rt330] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt4,rt37,rt205,rt16,rt16,rt16,rt205,rt16,rt16,rt16,rt205,rt16,rt409,rt36,rt36,rt600,rt330],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt0,rt2,rt38,rt2,rt14,rt5,rt2,rt76,rt2,rt0,rt5,rt1,rt2,rt0,rt0,rt2,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt11,rt20,rt11,rt4,rt11,rt0,rt14,rt0,rt0,rt11,rt2,rt23,rt0,rt0,rt4,rt154,(250648741,991019),rt2,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt1,rt1,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43]]
private theorem success : checkAll p_31_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_0_0_0 lg mn ≤ 91144650616818935 := by decide +kernel
theorem cert : Cert p_31_1_0_0_0 vx1 91144650616818935 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_0_0_0 91144650616818935 ≤ 94039697864571751 := by decide +kernel
end p_31_1_0_0_0_v

namespace p_31_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![851873822505,2953604025,9450396357,0],
![14121578267,0,0,0],
![0,149207642995,0,0],
vx15,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,34989666367,724030186],
![17780971077000,272439444732,88542448064,0],
vx46,
![0,619351833432,1432277963,0],
vx72] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![635935335966,51513249772,12004901907,249721230]
    | 3 => ![585363824751,51513383226,11046669345,249721316]
    | 4 => ![585363824751,51513383226,11046669345,249721316]
    | 5 => vx73
    | 7 => vx3
    | 9 => vx3
    | 10 => vx3
    | 12 => vx74
    | 13 => vx3
    | 15 => vx75
    | 16 => ![2748211898039,135056312955,33113569007,354891093]
    | 17 => vx76
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt0,rt0,rt587,rt2,rt173,rt5,rt0,rt332,rt5,rt2,rt0,rt0,rt1,rt1,rt0,rt1,rt333,rt247,rt305,(168187080,1555348),rt324,rt177] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt286,rt286,rt115,rt44,rt44,rt44,rt115,rt44,rt44,rt44,rt115,rt44,rt248,rt592,rt592,rt324,rt177],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt2,rt0,rt251,rt163,rt0,rt90,rt5,rt2,rt184,rt5,rt2,rt5,rt0,rt1,rt403,rt1,rt0,rt185,rt132,rt168,rt593,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt340,rt340,rt53,rt91],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt2,rt2,rt4,rt163,rt0,rt90,rt5,rt0,rt184,rt5,rt0,rt5,rt2,rt2,rt0,rt0,rt0,rt185,rt132,rt168,rt593,rt53,rt91] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt153,rt153,rt54,rt15,rt15,rt15,rt54,rt15,rt15,rt15,rt54,rt15,rt133,rt340,rt340,rt53,rt91],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt2,rt1,rt0,rt1,rt38,rt1,rt14,rt0,rt2,rt76,rt0,rt0,rt0,rt2,rt2,rt154,rt2,rt5,rt63,rt404,rt499,rt166,rt594,rt328] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt37,rt37,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt439,rt36,rt36,rt594,rt328],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt2,rt0,rt0,rt1,rt38,rt0,rt14,rt2,rt0,rt76,rt1,rt0,rt2,rt1,rt0,rt154,rt0,rt2,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt4,rt0,rt0,rt1,rt2,rt4,rt2,rt14,rt2,rt2,rt76,rt5,rt1,rt5,rt2,rt2,rt0,rt2,rt2,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt1,rt0,rt0,rt2,rt1,rt0,rt14,rt56,rt0,rt76,rt5,rt0,rt5,rt2,rt5,rt0,rt2,rt0,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt1,rt11,rt11,rt0,rt0,rt4,rt1,rt176,rt0,rt1,rt20,rt1,rt4,rt0,rt11,rt2,rt23,rt20,rt11,rt496,rt64,rt88,(170696182,1527447),rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt405,rt405,rt20,rt10,rt10,rt10,rt83,rt10,rt10,rt10,rt11,rt10,rt65,rt595,rt595,rt36,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt5,rt1,rt1,rt5,rt0,rt0,rt14,rt5,rt0,rt76,rt5,rt1,rt5,rt1,rt2,rt1,rt1,rt4,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt14,rt1,rt5,rt76,rt5,rt0,rt1,rt588,rt2,rt154,rt2,rt2,rt63,rt406,rt500,rt166,rt30,rt329] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt1,rt37,rt108,rt16,rt16,rt16,rt108,rt16,rt16,rt16,rt108,rt16,rt440,rt36,rt36,rt30,rt329],
quote90 0 135055527141 0 202924386 1260521 0 0 [rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt501,rt0,rt0,rt2,rt5,rt1,rt5,rt2,rt2,rt1,rt1,rt2,rt497,rt407,rt502,(188104208,1383267),rt596,rt597] [rt80,rt80,rt80,rt80,rt80,rt80,rt288,rt288,rt5,rt2,rt598,rt87,rt87,rt87,rt2,rt87,rt87,rt87,rt598,rt87,rt4,rt599,rt599,rt596,rt597],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt1,rt1,rt0,rt1,rt0,rt38,rt0,rt14,rt2,rt0,rt76,rt0,rt2,rt0,rt1,rt0,rt1,rt2,rt1,rt63,rt408,rt503,rt166,rt600,rt330] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt37,rt1,rt205,rt16,rt16,rt16,rt205,rt16,rt16,rt16,rt205,rt16,rt409,rt36,rt36,rt600,rt330],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt1,rt0,rt0,rt0,rt0,rt2,rt14,rt2,rt2,rt76,rt5,rt0,rt5,rt1,rt0,rt154,rt1,rt0,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt4,rt4,rt11,rt4,rt20,rt0,rt14,rt0,rt2,rt4,rt0,rt4,rt1,rt0,rt1,rt4,rt1,rt4,rt63,rt64,rt88,rt166,rt36,rt43] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt37,rt37,rt24,rt10,rt10,rt10,rt24,rt10,rt10,rt10,rt24,rt10,rt65,rt36,rt36,rt36,rt43]]
private theorem success : checkAll p_31_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_1_1_0_0 lg mn ≤ 89075484917837522 := by decide +kernel
theorem cert : Cert p_31_1_1_0_0 vx1 89075484917837522 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_1_1_0_0 89075484917837522 ≤ 91905631291816938 := by decide +kernel
end p_31_1_1_0_0_v

namespace p_31_20_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx77,
vx0,
![515113517083,2228224593,5269681890,0],
![0,188872973211,0,0],
![0,0,48435689,0],
![0,0,0,1958458328],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2706014218878,618247593758,34633195812,1005830544],
![17780971077001,0,63080253627,0],
vx0,
![15955587327360,390113521440,24862957082,0],
![24732343923641,229238311992,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901697,249721230]
    | 3 => vx53
    | 4 => vx53
    | 5 => ![1582229779037,95737736321,16617081618,456013811]
    | 7 => vx10
    | 9 => vx10
    | 10 => vx10
    | 12 => ![1338519965037,95737736321,17742281932,456013298]
    | 13 => vx10
    | 15 => ![1963380459038,95737736321,16617081618,456013811]
    | 16 => ![2748211898037,205829776264,33113569359,216925076]
    | 17 => ![1472091219038,95737736321,16617081618,456013811]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt2,rt0,rt587,rt1,rt173,rt1,rt0,(106351307,2544527),rt2,rt0,rt0,(186114806,1399744),rt2,(151049690,1751050),rt0,rt0,(54854854,5058611),rt247,rt305,rt750,rt211,rt212] [rt7,rt7,rt7,rt7,rt7,rt7,rt611,rt611,(124529418,2154545),(124529418,2154545),rt622,rt302,rt302,rt302,rt622,rt302,rt302,rt302,rt622,rt302,rt248,rt458,rt458,rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt2,(309968292,782537),rt1,rt251,rt163,rt2,rt90,rt1,(225433980,1133408),rt777,rt1,rt0,rt1,rt778,rt2,(144105978,1840678),rt1,rt1,rt779,rt132,rt168,rt459,rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt780,rt780,rt350,rt141,rt141,rt141,rt350,rt141,rt141,rt141,rt350,rt141,rt133,rt264,rt264,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt2,rt5,rt2,rt1,rt163,rt2,rt90,rt1,(225433980,1133408),rt777,rt1,(189396416,1372565),rt0,rt778,rt2,rt4,rt1,(196897271,1310440),rt779,rt132,rt168,rt459,rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt780,rt780,rt350,rt141,rt141,rt141,rt350,rt141,rt141,rt141,rt350,rt141,rt133,rt264,rt264,rt106,rt107],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt0,rt2,rt4,rt0,rt38,rt1,rt14,rt0,rt0,rt243,rt0,rt2,rt2,rt0,rt2,rt309,rt1,(217180134,1180018),rt244,rt404,rt499,rt122,rt380,rt381] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt4,rt267,rt89,rt103,rt103,rt103,rt89,rt103,rt103,rt103,rt89,rt103,rt439,rt55,rt55,rt380,rt381],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt2,rt38,rt1,rt14,rt0,rt0,rt243,rt4,rt0,rt0,rt0,rt2,rt309,rt0,rt0,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt267,rt267,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt0,rt4,rt0,rt0,rt0,rt2,rt14,rt2,rt647,rt243,rt2,rt1,rt4,rt0,rt0,rt309,rt0,rt1,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt267,rt267,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt0,rt0,rt5,rt0,rt1,rt0,rt14,rt2,rt647,rt243,rt0,rt1,rt1,rt387,rt2,rt4,rt0,rt2,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt267,rt267,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt0,rt1,rt4,rt2,rt0,rt0,rt176,rt0,rt5,(117655068,2286533),rt0,rt4,rt2,rt0,rt2,(167104308,1567713),rt1,rt1,(60685215,4560700),rt64,rt88,rt751,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,(137796109,1935697),(137796109,1935697),rt623,rt34,rt34,rt34,rt623,rt34,rt34,rt34,rt623,rt34,rt65,rt460,rt460,rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt1,rt1,rt1,rt83,rt83,rt14,rt20,rt83,rt243,rt20,rt1,rt83,rt4,rt0,rt4,rt2,rt0,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt4,rt267,rt89,rt34,rt34,rt34,rt23,rt34,rt34,rt34,rt11,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt1,rt4,rt11,rt0,rt38,rt1,rt14,rt0,rt647,rt243,rt0,rt1,rt0,rt387,rt0,rt309,rt1,rt0,rt244,rt406,rt500,rt122,rt382,rt383] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt267,rt267,rt89,rt103,rt103,rt103,rt89,rt103,rt103,rt103,rt89,rt103,rt4,rt55,rt55,rt382,rt383],
quote90 0 205828995445 0 250671290 990891 0 0 [rt0,rt2,rt11,rt1,rt4,rt0,rt0,rt501,rt0,rt2,rt1,rt1,rt0,rt2,rt4,rt2,rt2,rt2,rt0,(101135971,2683288),rt407,rt502,rt752,rt461,rt462] [rt80,rt80,rt80,rt80,rt80,rt80,rt781,rt781,rt2,rt1,rt0,rt303,rt303,rt303,rt4,rt303,rt303,rt303,(202271956,1265925),rt303,rt441,rt463,rt463,rt461,rt462],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt4,rt0,rt0,rt2,rt38,rt0,rt14,rt0,rt647,rt243,rt0,rt1,rt0,rt387,rt0,rt309,rt0,rt1,rt244,rt408,rt503,rt122,rt384,rt385] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt267,rt267,rt89,rt103,rt103,rt103,rt89,rt103,rt103,rt103,rt89,rt103,rt409,rt55,rt55,rt384,rt385],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt0,rt38,rt0,rt14,rt2,rt647,rt243,rt2,rt1,rt0,rt387,rt0,rt309,rt0,rt0,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt267,rt267,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt11,rt4,rt4,rt11,rt0,rt23,rt0,rt23,rt1,rt1,rt243,rt2,rt1,rt0,rt1,rt1,rt309,rt0,(217180134,1180018),rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt267,rt267,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60]]
private theorem success : checkAll p_31_20_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_20_0_0_0 lg mn ≤ 91568102145834076 := by decide +kernel
theorem cert : Cert p_31_20_0_0_0 vx1 91568102145834076 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_20_0_0_0 91568102145834076 ≤ 94559471242111276 := by decide +kernel
end p_31_20_0_0_0_v

namespace p_31_21_0_0_0_v
private def lg : Ledger := ⟨vx1,vx34,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx77,
vx0,
![454994315817,2228224593,5318117579,0],
![60119201267,0,0,0],
![0,188872973211,0,0],
![0,0,0,1958458328],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2706014218878,618247593758,39121945144,0],
![17780971077000,0,58591504295,1005830544],
vx52,
![0,390113521440,24862957082,0],
![24732343923641,229238311992,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901697,249721230]
    | 3 => vx53
    | 4 => vx53
    | 5 => ![1582229779037,95737736321,16617081618,456013811]
    | 7 => vx10
    | 9 => vx10
    | 10 => vx10
    | 12 => ![1338519965037,95737736321,17742281890,456013298]
    | 13 => vx10
    | 15 => ![1963380459038,95737736321,16617081618,456013811]
    | 16 => ![2748211898037,135056312955,33113569359,216925076]
    | 17 => ![1472091219038,95737736321,16617081618,456013811]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt0,rt1,rt1,rt587,rt4,rt173,rt2,(236873389,1068809),(106351307,2544527),rt0,(198522437,1296980),rt2,(186114806,1399744),rt1,(151049690,1751050),rt0,rt1,(54854854,5058611),rt247,rt305,rt750,rt211,rt212] [rt7,rt7,rt7,rt7,rt7,rt7,rt611,rt611,(124819452,2148976),(124819452,2148976),rt622,rt302,rt302,rt302,rt622,rt302,rt302,rt302,rt622,rt302,rt248,rt458,rt458,rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt5,rt5,rt0,rt2,rt163,rt1,rt90,rt0,(225984385,1130300),rt777,rt0,rt1,rt0,rt778,rt1,(144105978,1840678),rt0,rt0,rt779,rt132,rt168,rt459,rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt782,rt782,rt350,rt141,rt141,rt141,rt350,rt141,rt141,rt141,rt350,rt141,rt133,rt264,rt264,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt2,rt1,rt1,rt2,rt90,rt0,(225984385,1130300),rt777,rt1,rt0,rt2,rt778,rt0,(144105978,1840678),rt1,rt0,rt779,rt132,rt168,rt459,rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt782,rt782,rt350,rt141,rt141,rt141,rt350,rt141,rt141,rt141,rt350,rt141,rt133,rt264,rt264,rt106,rt107],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt1,rt2,rt2,rt0,rt38,rt0,rt14,rt2,rt4,rt243,rt0,rt0,rt0,rt4,rt4,rt309,rt1,(217180134,1180018),rt244,rt404,rt499,rt122,rt380,rt381] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt310,rt310,rt89,rt103,rt103,rt103,rt89,rt103,rt103,rt103,rt89,rt103,rt439,rt55,rt55,rt380,rt381],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt1,rt1,rt1,rt38,rt0,rt14,rt0,rt0,rt243,rt0,rt0,rt2,rt0,rt1,rt309,rt2,rt1,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt4,rt310,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt0,rt4,rt2,rt0,rt4,rt14,rt1,rt2,rt243,rt2,rt0,rt1,rt387,rt0,rt309,(210915291,1215396),rt0,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt310,rt4,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt4,rt0,rt0,rt38,rt0,rt14,rt1,rt783,rt243,rt0,rt0,rt0,rt387,rt2,rt309,rt1,rt0,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt4,rt310,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt2,rt2,rt0,rt1,rt0,rt0,rt0,rt176,rt0,rt0,(117655068,2286533),rt0,rt1,rt2,(205896389,1243738),rt1,(167104308,1567713),rt2,rt1,(60685215,4560700),rt64,rt88,rt751,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt167,rt167,rt4,(137796109,1935697),rt623,rt34,rt34,rt34,rt623,rt34,rt34,rt34,rt623,rt34,rt65,rt460,rt460,rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt1,rt2,rt5,rt2,rt1,rt4,rt14,rt11,rt23,rt243,rt4,rt2,rt11,rt1,rt2,rt20,rt0,rt2,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt4,rt20,rt20,rt34,rt34,rt34,rt11,rt34,rt34,rt34,rt11,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt4,rt38,rt0,rt14,rt0,rt783,rt243,rt0,rt1,rt4,rt387,rt2,rt1,rt0,rt1,rt244,rt406,rt500,rt122,rt382,rt383] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt310,rt310,rt89,rt103,rt103,rt103,rt89,rt103,rt103,rt103,rt89,rt103,rt440,rt55,rt55,rt382,rt383],
quote90 0 135055527141 0 250671290 990891 0 0 [rt0,rt2,rt4,rt2,rt1,rt1,rt2,rt501,rt4,rt2,rt0,rt4,rt1,rt0,rt0,rt0,rt4,rt0,rt0,(101135971,2683288),rt407,rt502,rt752,rt461,rt462] [rt80,rt80,rt80,rt80,rt80,rt80,rt781,rt781,rt1,rt0,rt0,rt303,rt303,rt303,rt0,rt303,rt303,rt303,rt0,rt303,rt441,rt463,rt463,rt461,rt462],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt2,rt4,rt0,rt0,rt0,rt14,rt1,rt783,rt243,rt2,rt0,rt1,rt387,rt0,rt1,rt0,rt0,rt244,rt408,rt503,rt122,rt384,rt385] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt310,rt310,rt89,rt103,rt103,rt103,rt89,rt103,rt103,rt103,rt89,rt103,rt409,rt55,rt55,rt384,rt385],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt5,rt1,rt4,rt0,rt2,rt14,rt1,rt783,rt243,rt2,rt2,rt1,rt387,rt1,rt309,rt2,rt0,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt310,rt310,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt20,rt20,rt11,rt11,rt20,rt20,rt0,rt14,rt0,rt0,rt243,rt0,rt4,rt0,rt387,rt1,rt309,rt1,rt1,rt244,rt64,rt88,rt122,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt81,rt81,rt310,rt310,rt89,rt34,rt34,rt34,rt89,rt34,rt34,rt34,rt89,rt34,rt65,rt55,rt55,rt42,rt60]]
private theorem success : checkAll p_31_21_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_21_0_0_0 lg mn ≤ 89759473229443374 := by decide +kernel
theorem cert : Cert p_31_21_0_0_0 vx1 89759473229443374 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_21_0_0_0 89759473229443374 ≤ 92654520477196190 := by decide +kernel
end p_31_21_0_0_0_v

namespace p_31_24_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
![508590161004,119801322290,9450389899,0],
vx0,
vx0,
vx15,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,422068447690,45901170698,0],
![17256144161001,272151105213,71110665450,856013672],
vx0,
![16624797967360,600498258351,1432298053,0],
vx78] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx32
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901908,249721230]
    | 3 => ![585363821985,51513468655,11046669345,249721316]
    | 4 => ![585363821985,51513468655,11046669345,249721316]
    | 5 => ![1582229779037,95737736321,16617081510,456013817]
    | 7 => vx32
    | 9 => vx32
    | 10 => vx32
    | 12 => ![1338519965037,95737736321,17742281973,456013817]
    | 13 => vx32
    | 15 => ![1963380459038,95737736321,16617081510,456013817]
    | 16 => ![2624527525037,133524096434,35287846210,356969217]
    | 17 => ![1472091219038,95737736321,16617081510,456013817]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt1,rt0,rt2,rt0,rt1,rt173,rt5,rt1,(127434329,2098771),rt2,rt0,rt5,rt4,rt1,(180993692,1442159),rt0,rt0,(65729255,4197675),rt366,rt367,(160802839,1639673),rt211,rt212] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,(128803681,2072479),(128803681,2072479),rt412,rt206,rt206,rt206,rt412,rt206,rt206,rt206,rt412,rt206,rt368,(113138546,2382698),(113138546,2382698),rt211,rt212],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt1,rt2,rt4,rt0,rt90,rt5,rt0,rt601,rt5,rt0,(324579705,731197),(214454449,1195410),rt1,rt0,rt4,rt0,rt602,rt213,rt214,(159717638,1652066),rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt784,rt784,rt239,rt15,rt15,rt15,rt239,rt15,rt15,rt15,rt239,rt15,rt230,rt785,rt785,rt106,rt107],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt56,rt2,rt5,rt0,rt1,rt4,rt0,rt90,rt5,rt1,rt601,rt2,rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt602,rt213,rt214,(159717638,1652066),rt106,rt107] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt784,rt784,rt239,rt15,rt15,rt15,rt239,rt15,rt15,rt15,rt239,rt15,rt230,rt785,rt785,rt106,rt107],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt2,rt38,rt0,rt14,rt2,rt1,rt4,rt0,rt0,rt0,rt0,rt1,rt624,rt0,rt5,rt419,rt684,rt685,rt420,rt380,rt381] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,(155428178,1701050),(155428178,1701050),(118796582,2264616),rt16,rt16,rt16,(118796582,2264616),rt16,rt16,rt16,(118796582,2264616),rt16,(153285967,1725513),rt42,rt42,rt380,rt381],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt2,rt0,rt1,rt38,rt2,rt14,rt1,rt0,rt524,rt4,rt2,rt0,rt1,rt0,rt624,rt2,rt2,rt419,rt151,rt152,rt420,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt311,rt311,rt208,rt16,rt16,rt16,rt208,rt16,rt16,rt16,rt208,rt16,rt182,rt42,rt42,rt42,rt60],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt2,rt2,rt1,rt38,rt0,rt14,rt5,rt0,rt524,rt2,rt0,rt5,rt2,rt1,rt624,rt0,rt2,rt419,rt151,rt152,rt420,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt311,rt311,rt208,rt16,rt16,rt16,rt208,rt16,rt16,rt16,rt208,rt16,rt182,rt42,rt42,rt42,rt60],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt5,rt2,rt2,rt2,rt38,rt427,rt14,rt5,rt5,rt524,rt5,rt2,rt5,rt2,rt0,rt624,rt2,rt0,rt419,rt151,rt152,rt420,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt311,rt311,rt208,rt16,rt16,rt16,rt208,rt16,rt16,rt16,rt208,rt16,rt182,rt42,rt42,rt42,rt60],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt2,rt4,rt2,rt0,rt0,rt0,rt176,rt56,rt0,(138738091,1921512),rt2,rt1,rt56,rt1,rt0,rt1,rt0,rt0,(71559616,3847791),rt151,rt152,(163311941,1611020),rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt311,rt311,rt208,rt525,rt525,rt525,rt208,rt525,rt525,rt525,rt208,rt525,rt182,(114903914,2340606),(114903914,2340606),rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt1,rt1,rt2,rt1,rt23,rt14,rt11,rt23,rt524,rt4,rt0,rt11,rt23,rt0,rt11,rt0,rt0,rt419,rt151,rt152,rt420,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt11,rt311,rt208,rt16,rt16,rt16,rt208,rt16,rt16,rt16,rt208,rt16,rt182,rt42,rt42,rt42,rt60],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt1,rt0,rt2,rt1,rt38,rt0,rt14,rt0,rt5,rt524,rt2,rt1,rt0,(232745245,1092121),rt0,rt624,rt0,rt4,rt419,rt686,rt687,rt420,rt382,rt383] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,(156092561,1693463),(156092561,1693463),(137197124,1944717),rt16,rt16,rt16,(137197124,1944717),rt16,rt16,rt16,(137197124,1944717),rt16,rt688,rt42,rt42,rt382,rt383],
quote90 0 133523302147 0 323741639 734142 0 0 [rt0,rt2,rt11,rt0,rt0,rt2,rt1,rt689,rt1,rt1,rt0,rt2,rt1,rt2,rt0,rt4,rt0,rt0,rt4,(117732154,2285053),rt690,rt691,(183182342,1424032),(117835769,2283063),(130986878,2038236)] [rt190,rt0,rt190,rt190,rt190,rt190,(149120874,1773077),(149120874,1773077),rt2,rt2,rt1,rt526,rt526,rt526,(178018043,1466804),rt526,rt526,rt526,rt0,rt526,rt0,(128884443,2070929),(128884443,2070929),(117835769,2283063),(130986878,2038236)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt2,rt1,rt0,rt14,rt2,rt0,rt524,rt5,rt0,rt5,rt4,rt1,rt1,rt0,rt0,rt419,rt692,rt693,rt420,rt384,rt385] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,(147240658,1794548),(147240658,1794548),(112538712,2397000),rt16,rt16,rt16,(112538712,2397000),rt16,rt16,rt16,(112538712,2397000),rt16,(149662274,1766894),rt42,rt42,rt384,rt385],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt0,rt2,rt1,rt1,rt0,rt14,rt5,rt0,rt524,rt5,rt0,rt5,rt0,rt1,rt624,rt2,rt2,rt419,rt151,rt152,rt420,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt311,rt311,rt208,rt16,rt16,rt16,rt208,rt16,rt16,rt16,rt208,rt16,rt182,rt42,rt42,rt42,rt60],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt11,rt4,rt4,rt20,rt20,rt2,rt20,rt0,rt4,rt4,rt0,rt11,rt1,rt4,rt2,rt4,rt2,rt0,rt419,rt151,rt152,rt420,rt42,rt60] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt311,rt311,rt208,rt16,rt16,rt16,rt208,rt16,rt16,rt16,rt208,rt16,rt4,rt42,rt42,rt42,rt60]]
private theorem success : checkAll p_31_24_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_0_0_0 lg mn ≤ 91035429975608039 := by decide +kernel
theorem cert : Cert p_31_24_0_0_0 vx1 91035429975608039 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_0_0_0 91035429975608039 ≤ 94026799071885239 := by decide +kernel
end p_31_24_0_0_0_v

namespace p_31_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx5,
vx0,
vx68,
vx0,
vx0,
![0,83562929966,0,1504443913],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,117644120958,753118926],
![16907999857001,0,0,0],
vx0,
![16945028558206,584682347285,0,5754],
vx19] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901819,249721230]
    | 3 => vx51
    | 4 => vx51
    | 5 => vx69
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![1338519965037,95737736321,17742282009,456014154]
    | 13 => vx7
    | 15 => vx70
    | 16 => ![2435646487082,126762091047,38608233269,367945784]
    | 17 => ![1472091219038,95737736321,16617081489,456014154]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt4,rt1,rt1,rt0,rt2,rt173,rt5,rt2,rt589,rt5,rt0,rt5,rt1,rt0,rt1,rt590,rt0,rt591,rt245,rt246,rt275,rt145,rt146] [rt7,rt7,rt7,rt7,rt7,rt7,rt183,rt183,rt442,rt442,rt238,rt100,rt100,rt100,rt238,rt100,rt100,rt100,rt238,rt100,rt1,rt361,rt361,rt145,rt146],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt5,rt0,rt5,rt1,rt251,rt1,rt1,rt90,rt2,rt1,rt334,rt5,rt498,rt5,rt0,rt2,rt410,rt359,rt0,rt335,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt255,rt255,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt0,rt209,rt209,rt72,rt73],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt5,rt0,rt0,rt1,rt2,rt90,rt5,rt1,rt334,rt5,rt498,rt5,rt2,rt1,rt410,rt359,rt0,rt335,rt129,rt130,rt147,rt72,rt73] [rt7,rt7,rt7,rt7,rt7,rt7,rt92,rt92,rt255,rt255,rt117,rt41,rt41,rt41,rt117,rt41,rt41,rt41,rt117,rt41,rt0,rt209,rt209,rt72,rt73],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt2,rt38,rt1,rt14,rt0,rt2,rt134,rt2,rt0,rt0,rt4,rt0,rt306,rt0,(246349913,1015294),rt118,rt351,rt352,rt48,rt19,rt227] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,rt443,rt443,rt336,rt12,rt12,rt12,rt336,rt12,rt12,rt12,rt336,rt12,rt0,rt52,rt52,rt19,rt227],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt4,rt38,rt0,rt14,rt0,rt0,rt134,rt0,rt0,rt2,rt2,rt0,rt306,rt4,rt2,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt1,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt1,rt0,rt2,rt0,rt38,rt2,rt14,rt2,rt1,rt134,rt5,rt1,rt2,rt2,rt0,rt4,rt1,rt0,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt1,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt1,rt1,rt1,rt1,rt427,rt14,rt2,rt0,rt134,rt5,rt0,rt5,rt2,rt0,rt0,rt1,rt0,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt4,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt0,rt2,rt2,rt0,rt2,rt0,rt2,rt176,rt5,rt1,(132686434,2012643),rt5,rt0,rt2,rt0,rt0,rt4,rt411,rt1,rt706,rt50,rt51,rt388,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt155,rt155,rt155,rt45,rt155,rt155,rt155,rt45,rt155,rt0,rt428,rt428,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt4,rt1,rt4,rt1,rt2,rt23,rt4,rt14,rt23,rt20,rt134,rt20,rt0,rt4,rt4,rt1,rt23,rt4,rt0,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt1,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt5,rt2,rt4,rt4,rt0,rt2,rt14,rt2,rt2,rt134,rt5,rt2,rt0,rt707,rt5,rt0,rt1,rt1,rt118,rt353,rt354,rt48,rt19,rt228] [rt3,rt3,rt3,rt3,rt3,rt3,rt93,rt93,(147832807,1787786),rt4,rt337,rt12,rt12,rt12,rt337,rt12,rt12,rt12,rt337,rt12,rt2,rt52,rt52,rt19,rt228],
quote90 0 126761304877 0 250671290 990891 0 0 [rt0,rt2,rt20,rt2,rt2,rt2,rt2,rt2,rt2,rt1,rt2,rt0,rt2,rt1,rt1,rt5,rt0,rt0,rt1,rt708,rt468,rt469,rt627,rt315,rt316] [rt104,rt104,rt104,rt104,rt104,rt104,rt444,rt444,rt1,rt1,rt338,rt156,rt156,rt156,rt338,rt156,rt156,rt156,rt338,rt156,rt653,rt429,rt429,rt315,rt316],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt4,rt1,rt0,rt38,rt0,rt14,rt2,rt2,rt134,rt5,rt1,rt56,rt0,rt0,rt0,rt0,rt1,rt118,rt355,rt356,rt48,rt19,rt229] [rt3,rt3,rt3,rt3,rt3,rt3,rt186,rt186,rt445,rt445,rt339,rt12,rt12,rt12,rt339,rt12,rt12,rt12,rt339,rt12,rt698,rt52,rt52,rt19,rt229],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt1,rt4,rt1,rt1,rt0,rt2,rt14,rt56,rt0,rt134,rt5,rt0,rt5,rt2,rt4,rt0,rt1,rt1,rt118,rt50,rt51,rt48,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt4,rt52,rt52,rt19,rt28],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt23,rt4,rt20,rt4,rt11,rt20,rt4,rt20,rt0,rt2,rt11,rt0,rt11,rt2,rt1,rt4,rt0,rt411,rt2,rt118,rt50,rt51,rt1,rt19,rt28] [rt3,rt3,rt3,rt3,rt3,rt3,rt21,rt21,rt77,rt77,rt45,rt12,rt12,rt12,rt45,rt12,rt12,rt12,rt45,rt12,rt0,rt52,rt52,rt19,rt28]]
private theorem success : checkAll p_31_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_24_8_0_0 lg mn ≤ 89546862964293996 := by decide +kernel
theorem cert : Cert p_31_24_8_0_0 vx1 89546862964293996 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_24_8_0_0 89546862964293996 ≤ 92538232060571196 := by decide +kernel
end p_31_24_8_0_0_v
end
end Band78A1.Early80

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
def p_0_0_0_0_0 : Profile := ⟨HS3, ML7, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = (15841219919813192833702 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_0_0_0_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_0_0_0_0_0

section Prof_p_10_0_0_0_0
def p_10_0_0_0_0 : Profile := ⟨HS4, ML10, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_10_0_0_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 0) i k = p_10_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_seedLimit_eq : p_10_0_0_0_0.seedLimit = (288982117362986490451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0.history p_10_0_0_0_0_seedTab p_10_0_0_0_0_seedRun]; decide +kernel
private def p_10_0_0_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 2) i k = p_10_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 2) p_10_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_pointLimit_eq : p_10_0_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 2) (fun _ => p_10_0_0_0_0.initialMass) p_10_0_0_0_0_pointTab p_10_0_0_0_0_pointRun]; decide +kernel
theorem p_10_0_0_0_0_valid : p_10_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_10_0_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_10_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_10_0_0_0_0

section Prof_p_11_0_0_0_0
def p_11_0_0_0_0 : Profile := ⟨HS5, ML13, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_0_0_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 0) i k = p_11_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_seedLimit_eq : p_11_0_0_0_0.seedLimit = (286383552013792153201 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0.history p_11_0_0_0_0_seedTab p_11_0_0_0_0_seedRun]; decide +kernel
private def p_11_0_0_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 2) i k = p_11_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 2) p_11_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_pointLimit_eq : p_11_0_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 2) (fun _ => p_11_0_0_0_0.initialMass) p_11_0_0_0_0_pointTab p_11_0_0_0_0_pointRun]; decide +kernel
theorem p_11_0_0_0_0_valid : p_11_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_0_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_0_0_0_0

section Prof_p_11_11_10_0_0
def p_11_11_10_0_0 : Profile := ⟨HS6, ML14, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_11_11_10_0_0_seedTab (i : ℕ) : Mass := ML15.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 0) i k = p_11_11_10_0_0_seedTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_seedLimit_eq : p_11_11_10_0_0.seedLimit = (47681941612310336 / 51565815 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0.history p_11_11_10_0_0_seedTab p_11_11_10_0_0_seedRun]; decide +kernel
private def p_11_11_10_0_0_pointTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 2) i k = p_11_11_10_0_0_pointTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 2) p_11_11_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_pointLimit_eq : p_11_11_10_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 2) (fun _ => p_11_11_10_0_0.initialMass) p_11_11_10_0_0_pointTab p_11_11_10_0_0_pointRun]; decide +kernel
theorem p_11_11_10_0_0_valid : p_11_11_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_11_10_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_11_10_0_0

section Prof_p_11_1_0_0_0
def p_11_1_0_0_0 : Profile := ⟨HS7, ML17, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_1_0_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 0) i k = p_11_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_seedLimit_eq : p_11_1_0_0_0.seedLimit = (284291887943861877451 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0.history p_11_1_0_0_0_seedTab p_11_1_0_0_0_seedRun]; decide +kernel
private def p_11_1_0_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 2) i k = p_11_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 2) p_11_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_pointLimit_eq : p_11_1_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 2) (fun _ => p_11_1_0_0_0.initialMass) p_11_1_0_0_0_pointTab p_11_1_0_0_0_pointRun]; decide +kernel
theorem p_11_1_0_0_0_valid : p_11_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_0_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_0_0_0

section Prof_p_11_1_1_0_0
def p_11_1_1_0_0 : Profile := ⟨HS8, ML18, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_1_1_0_0_seedTab (i : ℕ) : Mass := ML11.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 0) i k = p_11_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_seedLimit_eq : p_11_1_1_0_0.seedLimit = (282860309605720516951 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0.history p_11_1_1_0_0_seedTab p_11_1_1_0_0_seedRun]; decide +kernel
private def p_11_1_1_0_0_pointTab (i : ℕ) : Mass := ML12.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 2) i k = p_11_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 2) p_11_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_pointLimit_eq : p_11_1_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 2) (fun _ => p_11_1_1_0_0.initialMass) p_11_1_1_0_0_pointTab p_11_1_1_0_0_pointRun]; decide +kernel
theorem p_11_1_1_0_0_valid : p_11_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_1_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_1_0_0

section Prof_p_11_3_1_0_0
def p_11_3_1_0_0 : Profile := ⟨HS9, ML19, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_3_1_0_0_seedTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 0) i k = p_11_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_seedLimit_eq : p_11_3_1_0_0.seedLimit = (11885206992901588141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0.history p_11_3_1_0_0_seedTab p_11_3_1_0_0_seedRun]; decide +kernel
private def p_11_3_1_0_0_pointTab (i : ℕ) : Mass := ML21.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 2) i k = p_11_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 2) p_11_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_pointLimit_eq : p_11_3_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 2) (fun _ => p_11_3_1_0_0.initialMass) p_11_3_1_0_0_pointTab p_11_3_1_0_0_pointRun]; decide +kernel
theorem p_11_3_1_0_0_valid : p_11_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_3_1_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_3_1_0_0

section Prof_p_11_8_8_0_0
def p_11_8_8_0_0 : Profile := ⟨HS10, ML22, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_11_8_8_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 0) i k = p_11_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_seedLimit_eq : p_11_8_8_0_0.seedLimit = (75347248882426034 / 72079875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0.history p_11_8_8_0_0_seedTab p_11_8_8_0_0_seedRun]; decide +kernel
private def p_11_8_8_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 2) i k = p_11_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 2) p_11_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_pointLimit_eq : p_11_8_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 2) (fun _ => p_11_8_8_0_0.initialMass) p_11_8_8_0_0_pointTab p_11_8_8_0_0_pointRun]; decide +kernel
theorem p_11_8_8_0_0_valid : p_11_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_8_8_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_8_8_0_0

section Prof_p_11_9_1_0_0
def p_11_9_1_0_0 : Profile := ⟨HS11, ML25, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_11_9_1_0_0_seedTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 0) i k = p_11_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_seedLimit_eq : p_11_9_1_0_0.seedLimit = (1343530243758779003801 / 1275020908875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0.history p_11_9_1_0_0_seedTab p_11_9_1_0_0_seedRun]; decide +kernel
private def p_11_9_1_0_0_pointTab (i : ℕ) : Mass := ML27.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 2) i k = p_11_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 2) p_11_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_pointLimit_eq : p_11_9_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 2) (fun _ => p_11_9_1_0_0.initialMass) p_11_9_1_0_0_pointTab p_11_9_1_0_0_pointRun]; decide +kernel
theorem p_11_9_1_0_0_valid : p_11_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_1_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_1_0_0

section Prof_p_11_9_8_0_0
def p_11_9_8_0_0 : Profile := ⟨HS12, ML28, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_11_9_8_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 0) i k = p_11_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_seedLimit_eq : p_11_9_8_0_0.seedLimit = (74774207677306784 / 72079875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0.history p_11_9_8_0_0_seedTab p_11_9_8_0_0_seedRun]; decide +kernel
private def p_11_9_8_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 2) i k = p_11_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 2) p_11_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_pointLimit_eq : p_11_9_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 2) (fun _ => p_11_9_8_0_0.initialMass) p_11_9_8_0_0_pointTab p_11_9_8_0_0_pointRun]; decide +kernel
theorem p_11_9_8_0_0_valid : p_11_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_8_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_8_0_0

section Prof_p_11_9_9_0_0
def p_11_9_9_0_0 : Profile := ⟨HS13, ML29, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_11_9_9_0_0_seedTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 0) i k = p_11_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_seedLimit_eq : p_11_9_9_0_0.seedLimit = (74382006373137284 / 72079875 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0.history p_11_9_9_0_0_seedTab p_11_9_9_0_0_seedRun]; decide +kernel
private def p_11_9_9_0_0_pointTab (i : ℕ) : Mass := ML24.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 2) i k = p_11_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 2) p_11_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_pointLimit_eq : p_11_9_9_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 2) (fun _ => p_11_9_9_0_0.initialMass) p_11_9_9_0_0_pointTab p_11_9_9_0_0_pointRun]; decide +kernel
theorem p_11_9_9_0_0_valid : p_11_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_9_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_9_0_0

section Prof_p_15_0_0_0_0
def p_15_0_0_0_0 : Profile := ⟨HS14, ML30, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_0_0_0_0_seedTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 0) i k = p_15_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_seedLimit_eq : p_15_0_0_0_0.seedLimit = (282634033139877921601 / 263099552625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0.history p_15_0_0_0_0_seedTab p_15_0_0_0_0_seedRun]; decide +kernel
private def p_15_0_0_0_0_pointTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 2) i k = p_15_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 2) p_15_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_pointLimit_eq : p_15_0_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 2) (fun _ => p_15_0_0_0_0.initialMass) p_15_0_0_0_0_pointTab p_15_0_0_0_0_pointRun]; decide +kernel
theorem p_15_0_0_0_0_valid : p_15_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_0_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_0_0_0_0

section Prof_p_15_11_11_0_0
def p_15_11_11_0_0 : Profile := ⟨HS15, ML33, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_11_11_0_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 0) i k = p_15_11_11_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_seedLimit_eq : p_15_11_11_0_0.seedLimit = (117779106170244319628 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0.history p_15_11_11_0_0_seedTab p_15_11_11_0_0_seedRun]; decide +kernel
private def p_15_11_11_0_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 2) i k = p_15_11_11_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 2) p_15_11_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_pointLimit_eq : p_15_11_11_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 2) (fun _ => p_15_11_11_0_0.initialMass) p_15_11_11_0_0_pointTab p_15_11_11_0_0_pointRun]; decide +kernel
theorem p_15_11_11_0_0_valid : p_15_11_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_11_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_11_0_0

section Prof_p_15_11_1_0_0
def p_15_11_1_0_0 : Profile := ⟨HS16, ML36, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_11_1_0_0_seedTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 0) i k = p_15_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_seedLimit_eq : p_15_11_1_0_0.seedLimit = (55587582338803332491 / 56416854375 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0.history p_15_11_1_0_0_seedTab p_15_11_1_0_0_seedRun]; decide +kernel
private def p_15_11_1_0_0_pointTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 2) i k = p_15_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 2) p_15_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_pointLimit_eq : p_15_11_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 2) (fun _ => p_15_11_1_0_0.initialMass) p_15_11_1_0_0_pointTab p_15_11_1_0_0_pointRun]; decide +kernel
theorem p_15_11_1_0_0_valid : p_15_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_1_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_1_0_0

section Prof_p_15_11_8_0_0
def p_15_11_8_0_0 : Profile := ⟨HS17, ML39, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_11_8_0_0_seedTab (i : ℕ) : Mass := ML40.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 0) i k = p_15_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_seedLimit_eq : p_15_11_8_0_0.seedLimit = (7800194997526926338 / 8059550625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0.history p_15_11_8_0_0_seedTab p_15_11_8_0_0_seedRun]; decide +kernel
private def p_15_11_8_0_0_pointTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 2) i k = p_15_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 2) p_15_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_pointLimit_eq : p_15_11_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 2) (fun _ => p_15_11_8_0_0.initialMass) p_15_11_8_0_0_pointTab p_15_11_8_0_0_pointRun]; decide +kernel
theorem p_15_11_8_0_0_valid : p_15_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_8_0_0

section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile := ⟨HS18, ML42, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ML43.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = (115074578299821831644 / 130306814505 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_15_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_15_0_0

section Prof_p_15_15_6_0_0
def p_15_15_6_0_0 : Profile := ⟨HS19, ML45, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_15_6_0_0_seedTab (i : ℕ) : Mass := ML46.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 0) i k = p_15_15_6_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_seedLimit_eq : p_15_15_6_0_0.seedLimit = (831393573756783782273 / 912147701535 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0.history p_15_15_6_0_0_seedTab p_15_15_6_0_0_seedRun]; decide +kernel
private def p_15_15_6_0_0_pointTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 2) i k = p_15_15_6_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 2) p_15_15_6_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_pointLimit_eq : p_15_15_6_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 2) (fun _ => p_15_15_6_0_0.initialMass) p_15_15_6_0_0_pointTab p_15_15_6_0_0_pointRun]; decide +kernel
theorem p_15_15_6_0_0_valid : p_15_15_6_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_6_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_6_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_6_0_0

section Prof_p_15_3_0_0_0
def p_15_3_0_0_0 : Profile := ⟨HS20, ML48, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_3_0_0_0_seedTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 0) i k = p_15_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_seedLimit_eq : p_15_3_0_0_0.seedLimit = (11782643252380664641 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0.history p_15_3_0_0_0_seedTab p_15_3_0_0_0_seedRun]; decide +kernel
private def p_15_3_0_0_0_pointTab (i : ℕ) : Mass := ML50.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 2) i k = p_15_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 2) p_15_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_pointLimit_eq : p_15_3_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 2) (fun _ => p_15_3_0_0_0.initialMass) p_15_3_0_0_0_pointTab p_15_3_0_0_0_pointRun]; decide +kernel
theorem p_15_3_0_0_0_valid : p_15_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_0_0_0

section Prof_p_15_3_1_0_0
def p_15_3_1_0_0 : Profile := ⟨HS21, ML51, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_3_1_0_0_seedTab (i : ℕ) : Mass := ML49.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 0) i k = p_15_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_seedLimit_eq : p_15_3_1_0_0.seedLimit = (11719299078126622141 / 11641573125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0.history p_15_3_1_0_0_seedTab p_15_3_1_0_0_seedRun]; decide +kernel
private def p_15_3_1_0_0_pointTab (i : ℕ) : Mass := ML50.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 2) i k = p_15_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 2) p_15_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_pointLimit_eq : p_15_3_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 2) (fun _ => p_15_3_1_0_0.initialMass) p_15_3_1_0_0_pointTab p_15_3_1_0_0_pointRun]; decide +kernel
theorem p_15_3_1_0_0_valid : p_15_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_1_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_1_0_0

section Prof_p_15_3_2_0_0
def p_15_3_2_0_0 : Profile := ⟨HS22, ML52, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_15_3_2_0_0_seedTab (i : ℕ) : Mass := ML53.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 0) i k = p_15_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_seedLimit_eq : p_15_3_2_0_0.seedLimit = (179487279697494019471 / 188220954285 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0.history p_15_3_2_0_0_seedTab p_15_3_2_0_0_seedRun]; decide +kernel
private def p_15_3_2_0_0_pointTab (i : ℕ) : Mass := ML54.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 2) i k = p_15_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 2) p_15_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_pointLimit_eq : p_15_3_2_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 2) (fun _ => p_15_3_2_0_0.initialMass) p_15_3_2_0_0_pointTab p_15_3_2_0_0_pointRun]; decide +kernel
theorem p_15_3_2_0_0_valid : p_15_3_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_2_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_2_0_0

section Prof_p_15_8_8_0_0
def p_15_8_8_0_0 : Profile := ⟨HS23, ML55, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_8_8_0_0_seedTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 0) i k = p_15_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_seedLimit_eq : p_15_8_8_0_0.seedLimit = (187601073153698851118 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0.history p_15_8_8_0_0_seedTab p_15_8_8_0_0_seedRun]; decide +kernel
private def p_15_8_8_0_0_pointTab (i : ℕ) : Mass := ML57.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 2) i k = p_15_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 2) p_15_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_pointLimit_eq : p_15_8_8_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 2) (fun _ => p_15_8_8_0_0.initialMass) p_15_8_8_0_0_pointTab p_15_8_8_0_0_pointRun]; decide +kernel
theorem p_15_8_8_0_0_valid : p_15_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_8_8_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_8_8_0_0

section Prof_p_15_9_8_0_0
def p_15_9_8_0_0 : Profile := ⟨HS24, ML58, [], [], ![0, 0, 0, 0], 0, 0, 247, 6198⟩
private def p_15_9_8_0_0_seedTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 0) i k = p_15_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_seedLimit_eq : p_15_9_8_0_0.seedLimit = (186152998028362506368 / 182145844125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0.history p_15_9_8_0_0_seedTab p_15_9_8_0_0_seedRun]; decide +kernel
private def p_15_9_8_0_0_pointTab (i : ℕ) : Mass := ML57.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 2) i k = p_15_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 2) p_15_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_pointLimit_eq : p_15_9_8_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 2) (fun _ => p_15_9_8_0_0.initialMass) p_15_9_8_0_0_pointTab p_15_9_8_0_0_pointRun]; decide +kernel
theorem p_15_9_8_0_0_valid : p_15_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_9_8_0_0 W17 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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
def p_16_0_0_0_0 : Profile := ⟨HS25, ML59, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ML60.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = (15841219919813192833702 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0

section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile := ⟨HS26, ML62, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = (15841219919813192833702 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0

section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS27, ML65, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML60.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = (15711038694664616345452 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML61.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0

section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile := ⟨HS28, ML66, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ML63.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = (15711038694664616345452 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ML64.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0

section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile := ⟨HS29, ML67, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = (15711038694664616345452 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 W20 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0

section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile := ⟨HS30, ML70, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := ML71.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = (7621146306477971203966 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]; decide +kernel
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]; decide +kernel
theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_18_16_16_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_16_0_0

section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS31, ML73, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = (7554583055610147026716 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0

section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile := ⟨HS32, ML76, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = (7554583055610147026716 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0

section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile := ⟨HS33, ML79, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ML71.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = (7554583055610147026716 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_16_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_16_0_0

section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile := ⟨HS34, ML80, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = (7501004275972702270966 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0

section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS35, ML81, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML71.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = (7501004275972702270966 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML72.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile := ⟨HS36, ML82, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML83.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = (315746301144040059256 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML84.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0

section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS37, ML85, [], [], ![0, 0, 0, 0], 0, 0, 247, 4549⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML86.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = (4822845635086850706814 / 4821352136685 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML87.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W25 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0

section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS38, ML88, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML89.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = (314123715757378816756 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML90.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0

section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile := ⟨HS39, ML91, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = (7501004275972702270966 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 586111873505 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_0_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_0_0_0

section Prof_p_19_1_1_0_0
def p_19_1_1_0_0 : Profile := ⟨HS40, ML92, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ML74.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = (7464333846234158190466 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ML75.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
theorem p_19_1_1_0_0_valid : p_19_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_1_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_1_0_0

section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile := ⟨HS41, ML93, [], [], ![0, 0, 0, 0], 0, 0, 247, 6632⟩
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = (15711038694664616345452 / 13180589092125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 605787615395 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_0_0_0_0 W2 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_0_0_0_0

section Prof_p_22_16_0_0_0
def p_22_16_0_0_0 : Profile := ⟨HS42, ML94, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_22_16_0_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 0) i k = p_22_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_seedLimit_eq : p_22_16_0_0_0.seedLimit = (7525100938400014348366 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0.history p_22_16_0_0_0_seedTab p_22_16_0_0_0_seedRun]; decide +kernel
private def p_22_16_0_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 2) i k = p_22_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 2) p_22_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_pointLimit_eq : p_22_16_0_0_0.pointLimit = 630231646265 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 2) (fun _ => p_22_16_0_0_0.initialMass) p_22_16_0_0_0_pointTab p_22_16_0_0_0_pointRun]; decide +kernel
theorem p_22_16_0_0_0_valid : p_22_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_22_16_0_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_16_0_0_0

section Prof_p_23_17_1_0_0
def p_23_17_1_0_0 : Profile := ⟨HS43, ML97, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_23_17_1_0_0_seedTab (i : ℕ) : Mass := ML95.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 0) i k = p_23_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_seedLimit_eq : p_23_17_1_0_0.seedLimit = (7368288478156201334866 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0.history p_23_17_1_0_0_seedTab p_23_17_1_0_0_seedRun]; decide +kernel
private def p_23_17_1_0_0_pointTab (i : ℕ) : Mass := ML96.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 2) i k = p_23_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 2) p_23_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_pointLimit_eq : p_23_17_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 2) (fun _ => p_23_17_1_0_0.initialMass) p_23_17_1_0_0_pointTab p_23_17_1_0_0_pointRun]; decide +kernel
theorem p_23_17_1_0_0_valid : p_23_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_17_1_0_0 W27 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_17_1_0_0

section Prof_p_23_1_1_0_0
def p_23_1_1_0_0 : Profile := ⟨HS44, ML98, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_23_1_1_0_0_seedTab (i : ℕ) : Mass := ML99.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 0) i k = p_23_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_seedLimit_eq : p_23_1_1_0_0.seedLimit = (7368288478156201334866 / 6739396232625 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0.history p_23_1_1_0_0_seedTab p_23_1_1_0_0_seedRun]; decide +kernel
private def p_23_1_1_0_0_pointTab (i : ℕ) : Mass := ML100.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 2) i k = p_23_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 2) p_23_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_pointLimit_eq : p_23_1_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 2) (fun _ => p_23_1_1_0_0.initialMass) p_23_1_1_0_0_pointTab p_23_1_1_0_0_pointRun]; decide +kernel
theorem p_23_1_1_0_0_valid : p_23_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_1_1_0_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_1_1_0_0

section Prof_p_23_23_7_0_0
def p_23_23_7_0_0 : Profile := ⟨HS45, ML101, [], [], ![0, 0, 0, 0], 0, 0, 247, 5228⟩
private def p_23_23_7_0_0_seedTab (i : ℕ) : Mass := ML102.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 0) i k = p_23_23_7_0_0_seedTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_seedLimit_eq : p_23_23_7_0_0.seedLimit = (10350638766550309915622 / 10815465603915 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0.history p_23_23_7_0_0_seedTab p_23_23_7_0_0_seedRun]; decide +kernel
private def p_23_23_7_0_0_pointTab (i : ℕ) : Mass := ML103.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 2) i k = p_23_23_7_0_0_pointTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 2) p_23_23_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_pointLimit_eq : p_23_23_7_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 2) (fun _ => p_23_23_7_0_0.initialMass) p_23_23_7_0_0_pointTab p_23_23_7_0_0_pointRun]; decide +kernel
theorem p_23_23_7_0_0_valid : p_23_23_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_23_7_0_0 W29 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_23_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_23_7_0_0

section Prof_p_23_3_1_0_0
def p_23_3_1_0_0 : Profile := ⟨HS46, ML104, [], [], ![0, 0, 0, 0], 0, 0, 247, 5829⟩
private def p_23_3_1_0_0_seedTab (i : ℕ) : Mass := ML105.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 0) i k = p_23_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_seedLimit_eq : p_23_3_1_0_0.seedLimit = (309873920709681610756 / 298203373125 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0.history p_23_3_1_0_0_seedTab p_23_3_1_0_0_seedRun]; decide +kernel
private def p_23_3_1_0_0_pointTab (i : ℕ) : Mass := ML106.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 2) i k = p_23_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 2) p_23_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_pointLimit_eq : p_23_3_1_0_0.pointLimit = 572645387045 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 2) (fun _ => p_23_3_1_0_0.initialMass) p_23_3_1_0_0_pointTab p_23_3_1_0_0_pointRun]; decide +kernel
theorem p_23_3_1_0_0_valid : p_23_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_3_1_0_0 W30 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  wid_bound := by decide +kernel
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

namespace p_0_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,13546105444,0,200583871],
![0,0,0,0],
![1304985387669,118618108831,6666330708,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,771359968],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9062092254,0,207342527],
![0,0,0,0],
![0,461845064439,76943538394,1454706652],
![8493376447025,0,0,0],
![38573923764408,0,0,0],
![0,910808063961,57873140839,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218989529859,119131368892,24492698929,389893477]
  | some i => match i.val with
    | 1 => ![449053918085,132194097300,16817480905,402137066]
    | 3 => ![414342916038,132194106189,16817480905,437540770]
    | 4 => ![414342916038,132194106189,16817480905,437540770]
    | 5 => ![1842475964588,119973449710,18233869910,531785201]
    | 7 => ![2032392768174,116494077173,20113360267,430148378]
    | 9 => ![1829645072941,118293512766,24425790395,481107223]
    | 10 => ![2029779504400,116457573223,20087497065,430872266]
    | 12 => ![1706725617109,117988524342,23216844923,517045734]
    | 13 => ![2017632727974,116288107355,19967288114,435052631]
    | 15 => ![2507623933850,116232251896,19293566010,458479061]
    | 16 => ![4320562684236,140163202525,45343637724,332468804]
    | 17 => ![2048675080040,116232251896,19293566010,458479061]
    | 18 => ![2536963048085,120092444341,23057189741,381677325]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132171842946,16813670329,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 111504922, 111541394, 147760845, 175818840],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2697420, 5206122, 5206122, 5206122, 2697420, 5577972, 6319644, 3533002, 3531733, 2609444, 2166531]⟩,
⟨67524,132171851833,16813670329,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111541394, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3545153, 3531733, 2611164, 2166531]⟩,
⟨67524,132171851833,16813670329,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 111541394, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3545153, 3531733, 2611164, 2166531]⟩,
⟨52162,119953180530,18229885729,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 167048785, 167048785, 128300340, 81607379, 81607379, 81607379, 153643617, 81607379, 81607379, 81607379, 153643617, 76350462, 78291719, 113114533, 113114533, 149508516, 177085148],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2288099, 2288099, 3037690, 4896547, 4896547, 4896547, 2511434, 4896547, 4896547, 4896547, 2511434, 5248673, 5114330, 3477011, 3477011, 2580327, 2151230]⟩,
⟨53724,116474373196,20109066594,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 179657789, 170456466, 137984575, 87767188, 87767188, 87767188, 165240787, 87767188, 87767188, 87767188, 165240787, 82113473, 82976148, 115202024, 115202024, 150073671, 177471790],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2120143, 2231326, 2819895, 4537204, 4537204, 4537204, 2318221, 4537204, 4537204, 4537204, 2318221, 4866434, 4815104, 3404592, 3404592, 2570911, 2146558]⟩,
⟨51492,118273516482,24420803342,0,0,0,0,[121474246, 121474246, 121474246, 121474246, 121474246, 121474246, 103017910, 103017910, 170456466, 202924353, 160204745, 95336519, 95336519, 95336519, 175439944, 95336519, 95336519, 95336519, 175439944, 95336519, 77975232, 117285998, 119348452, 149470334, 177059026],[3228898, 3228898, 3228898, 3228898, 3228898, 3228898, 3835124, 3835124, 2231326, 1839006, 2402124, 4159983, 4159983, 4159983, 2171109, 4159983, 4159983, 4159983, 2171109, 4159983, 5136232, 3346217, 3288445, 2580963, 2151545]⟩,
⟨54930,116437875177,20083210308,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 179484281, 170456466, 137851314, 87682425, 87682425, 87682425, 165081203, 87682425, 87682425, 87682425, 165081203, 82034170, 82911687, 115173298, 115173298, 150065894, 177466470],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2122240, 2231326, 2822823, 4541487, 4541487, 4541487, 2320880, 4541487, 4541487, 4541487, 2320880, 4871153, 4818939, 3405396, 3405396, 2571041, 2146622]⟩,
⟨51440,117968577601,23212046906,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 170456466, 146945235, 153975548, 91629574, 91629574, 91629574, 146945235, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 116049006, 118648967, 149104550, 176808781],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2231326, 2623032, 2505904, 4342036, 4342036, 4342036, 2623032, 4342036, 4342036, 4342036, 2261950, 4342036, 5346053, 3380867, 3308038, 2587057, 2154569]⟩,
⟨59598,116268436837,19962982305,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 178677831, 178677831, 137231927, 87288454, 87288454, 87288454, 164339468, 87288454, 87288454, 87288454, 129133695, 81665578, 82612079, 115039786, 115039786, 150029748, 177441741],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2131985, 2131985, 2836430, 4561394, 4561394, 4561394, 2333238, 4561394, 4561394, 4561394, 3014346, 4893084, 4836766, 3410041, 3410041, 2571643, 2146921]⟩,
⟨49350,116212590451,19289421619,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 174158007, 170456466, 133760515, 85080409, 85080409, 85080409, 160182346, 85080409, 85080409, 85080409, 160182346, 79599769, 94698049, 114291504, 114291504, 151487865, 178439289],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2186599, 2231326, 2912696, 4689898, 4689898, 4689898, 2402497, 4689898, 4689898, 4689898, 2402497, 5023806, 4186985, 3436070, 3436070, 2547350, 2134867]⟩,
⟨29424,140139653636,45335347465,0,0,0,0,[209274882, 170456466, 202924353, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 159476141, 139415437, 142353206, 143224501, 156882812, 182130158],[1786686, 2231326, 1839006, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2414262, 2788459, 2723917, 2704775, 2457468, 2090269]⟩,
⟨50208,116212590451,19289414296,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 174158007, 174158007, 133760515, 85080409, 85080409, 85080409, 160182346, 85080409, 85080409, 85080409, 160182346, 79599769, 83377760, 114291504, 114291504, 150122124, 177504938],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2186599, 2186599, 2912696, 4689898, 4689898, 4689898, 2402497, 4689898, 4689898, 4689898, 2402497, 5023806, 4791207, 3436070, 3436070, 2570104, 2146157]⟩,
⟨47855,120072155831,23052436191,0,0,0,0,[150633466, 150633466, 150633466, 150633466, 150633466, 150633466, 142271536, 142271536, 170456466, 170456466, 153152911, 97415244, 97415244, 97415244, 183405338, 97415244, 97415244, 97415244, 183405338, 91140029, 95421719, 118471643, 118471643, 151575172, 178499019],[2561585, 2561585, 2561585, 2561585, 2561585, 2561585, 2725712, 2725712, 2231326, 2231326, 2519610, 4072070, 4072070, 4072070, 2074861, 4072070, 4072070, 4072070, 2074861, 4366773, 4156380, 3313005, 3313005, 2545895, 2134145]⟩,
⟨67749,119111236503,24487592394,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 202924353, 209037619, 160549496, 102119957, 102119957, 102119957, 170456466, 102119957, 102119957, 102119957, 192262977, 95541678, 87578684, 120066018, 120066018, 150628946, 177851673],[2616726, 2616726, 2616726, 2616726, 2616726, 2616726, 3140637, 3140637, 1839006, 1788641, 2396380, 3873100, 3873100, 3873100, 2231326, 3873100, 3873100, 3873100, 1967831, 4151307, 4546729, 3268344, 3268344, 2561660, 2141967]⟩]  -- adjusted tangent
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg mn ≤ 120645162191695443 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 ![5000000000000,1490000000000,0,0] 120645162191695443 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_0_0_0_0_0 120645162191695443 ≤ 123121639837716130 := by decide +kernel
end p_0_0_0_0_0_v

namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![719988198888,88628471229,4575967849,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,965136146],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566247],
![0,0,0,0],
![0,490153226056,74674712412,1408888318],
![8265070188591,0,0,0],
![39466116065529,0,0,0],
![0,912089954994,60814372806,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686827831752,109818876915,26307922426,424417265]
  | some i => match i.val with
    | 1 => ![449053911388,125927590563,18235437650,402136969]
    | 3 => ![414342921272,120959148601,19359677907,437540770]
    | 4 => ![414342921272,125927590563,18235437643,437540770]
    | 5 => ![1380180865694,105744352252,18235437690,524693522]
    | 7 => ![1510947868519,105763286668,18249948722,477102209]
    | 9 => ![1354109265683,103731931207,20655888633,535643274]
    | 10 => ![1509746511832,105744352252,18235437690,477508271]
    | 12 => ![1289632427342,104978524100,20346444397,562722740]
    | 13 => ![1520035165734,105907372244,19207942025,474239069]
    | 15 => ![3229345623410,105744352252,18235437690,477508271]
    | 16 => ![3684894148177,153500557459,49092986852,274012940]
    | 17 => ![2854783523085,105744352252,18235437690,477508271]
    | 18 => ![2448104843669,117502446476,24397109193,349306401]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231396735,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 153035627, 153035627, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 108274660, 147760845, 175818840],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2521564, 2521564, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5742170, 8566579, 3855911, 3645368, 2609444, 2166531]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109523318, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 3870684, 3601933, 2611164, 2166531]⟩,
⟨67524,125906354167,18231396728,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 108274660, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5742170, 8728814, 3870684, 3645368, 2611164, 2166531]⟩,
⟨52162,105726394506,18231453253,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 106971673, 108274660, 149075332, 175818840],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 3690693, 3645368, 2587544, 2166531]⟩,
⟨53724,105745325847,18245957749,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 108287638, 108290777, 149464469, 175834957],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2519942, 2519942, 3337073, 5355337, 5355337, 5355337, 2808851, 5355337, 5355337, 5355337, 2808851, 5738627, 6553808, 3644917, 3644807, 2581061, 2166336]⟩,
⟨51492,103714300367,20651513979,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 106709303, 110962979, 148997748, 176735714],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2251030, 2251030, 3000075, 4831870, 4831870, 4831870, 3000075, 4831870, 4831870, 4831870, 3000075, 5178295, 7009265, 3699820, 3551854, 2588836, 2155452]⟩,
⟨54930,105726394506,18231451789,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 138420589, 69945687, 61521779, 108274660, 108274660, 149460894, 175818840],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2810316, 5358629, 5358629, 5358629, 2810316, 5742170, 6557226, 3645368, 3645368, 2581120, 2166531]⟩,
⟨51440,104960690759,20342112661,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167197814, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 106060444, 110619289, 148805878, 176604449],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2285617, 2285617, 3096382, 4892215, 4892215, 4892215, 3096382, 4892215, 4892215, 4892215, 3096382, 5243959, 7213955, 3722390, 3563809, 2592033, 2157038]⟩,
⟨59598,105889388017,19203759568,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 108379088, 109354790, 149491511, 176898970],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2412867, 2412867, 3198805, 5138055, 5138055, 5138055, 2797771, 5138055, 5138055, 5138055, 2797771, 5504687, 6528157, 3641735, 3607795, 2580610, 2153479]⟩,
⟨49350,105726394506,18231465186,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 103936881, 108274660, 108274660, 154578081, 175818840],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 3796259, 3645368, 3645368, 2495866, 2166531]⟩,
⟨29424,153474841994,49084087532,0,0,0,0,[250671240, 202924353, 250671240, 202924353, 250671240, 202924353, 219176752, 170456466, 250671240, 170456466, 202924353, 175893620, 175893620, 175893620, 170456466, 175893620, 175893620, 175893620, 250671240, 164563050, 115173298, 130165022, 142547171, 155933703, 181480840],[1445636, 1839006, 1445636, 1839006, 1445636, 1839006, 1705108, 2231326, 1445636, 2231326, 1839006, 2165627, 2165627, 2165627, 2231326, 2165627, 2165627, 2165627, 1445636, 2329513, 3405396, 2991688, 2719656, 2473281, 2098115]⟩,
⟨50208,105726394506,18231457862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 129133695, 69945687, 94698049, 108274660, 108274660, 153463458, 175818840],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 3014346, 5742170, 4186985, 3645368, 3645368, 2514436, 2166531]⟩,
⟨47855,117482578695,24392137981,0,0,0,0,[163673694, 163673694, 163673694, 163673694, 163673694, 163673694, 150539350, 150539350, 194372657, 170456466, 149286187, 94955776, 94955776, 94955776, 178774816, 94955776, 94955776, 94955776, 178774816, 88838993, 84667034, 115118235, 115118235, 152253262, 178962924],[2344330, 2344330, 2344330, 2344330, 2344330, 2344330, 2563153, 2563153, 1942339, 2231326, 2584031, 4176085, 4176085, 4176085, 2130813, 4176085, 4176085, 4176085, 2130813, 4483045, 4714494, 3407312, 3407312, 2534598, 2128540]⟩,
⟨67749,109800257286,26302521019,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 202924353, 202924353, 148247970, 100627164, 100627164, 100627164, 146945235, 100627164, 100627164, 100627164, 148247970, 94698049, 65889612, 110057596, 117240515, 149987853, 177413079],[2848429, 2848429, 2848429, 2848429, 2848429, 2848429, 3644793, 3644793, 1839006, 1839006, 2601328, 3936233, 3936233, 3936233, 2623032, 3936233, 3936233, 3936233, 2601328, 4186985, 6109529, 3583348, 3347491, 2572341, 2147267]⟩]  -- adjusted tangent
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg mn ≤ 114551303987534277 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 ![5000000000000,1490000000000,0,0] 114551303987534277 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_10_0_0_0_0 114551303987534277 ≤ 117027781633554964 := by decide +kernel
end p_10_0_0_0_0_v

namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![719988198888,88628471229,4575967849,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,965136146],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566247],
![0,0,0,0],
![0,490153226056,74638773185,1410137982],
![8265070188591,0,0,0],
![39466116065529,0,0,0],
![0,912089954994,60850312033,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694646,106619338475,21601405473,458842071]
  | some i => match i.val with
    | 1 => ![449053911388,125927590563,18235437650,402136969]
    | 3 => ![414342921272,120959148601,19359678034,437540770]
    | 4 => ![414342921272,125927590563,18235437643,437540770]
    | 5 => ![1380180865694,105744352252,18235437690,524693522]
    | 7 => ![1510947868519,105763286668,18249948722,477101402]
    | 9 => ![1354109265683,103731931207,20655888621,535643274]
    | 10 => ![1509746511832,105744352252,18235437690,477508305]
    | 12 => ![1289632427342,104978524100,20346444371,562722740]
    | 13 => ![1520035165734,105907372244,19207942025,474028096]
    | 15 => ![2544734356557,105744352252,18235437690,477508305]
    | 16 => ![3366734515972,132511820780,45436117940,332468804]
    | 17 => ![2176743621875,105744352252,18235437690,477508305]
    | 18 => ![2117304011593,108275414975,19911271905,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231396735,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 153035627, 153035627, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 108234743, 147760845, 175818840],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2521564, 2521564, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5742170, 8566579, 3855911, 3646757, 2609444, 2166531]⟩,
⟨67524,120938719300,19355454493,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109483402, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 3870684, 3603322, 2611164, 2166531]⟩,
⟨67524,125906354167,18231396728,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 108234743, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5742170, 8728814, 3870684, 3646757, 2611164, 2166531]⟩,
⟨52162,105726394506,18231453253,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 106971673, 108234743, 149075332, 175818840],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 3690693, 3646757, 2587544, 2166531]⟩,
⟨53724,105745325847,18245957749,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 153132975, 153132975, 117612410, 74809177, 74809177, 74809177, 138487260, 74809177, 74809177, 74809177, 138487260, 69990181, 61551412, 108250860, 108250860, 149464469, 175834957],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2519942, 2519942, 3337073, 5355337, 5355337, 5355337, 2808851, 5355337, 5355337, 5355337, 2808851, 5738627, 6553808, 3646196, 3646196, 2581061, 2166336]⟩,
⟨51492,103714300367,20651513967,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 169273795, 169273795, 129783285, 82694364, 82694364, 82694364, 129783285, 82694364, 82694364, 82694364, 129783285, 77367426, 57682883, 106709303, 110923062, 148997748, 176735714],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2251030, 2251030, 3000075, 4831870, 4831870, 4831870, 3000075, 4831870, 4831870, 4831870, 3000075, 5178295, 7009265, 3699820, 3553242, 2588836, 2155452]⟩,
⟨54930,105726394506,18231451789,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 129133695, 153035627, 117537643, 74761620, 74761620, 74761620, 138420589, 74761620, 74761620, 74761620, 138420589, 69945687, 61521779, 108234743, 108234743, 149460894, 175818840],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 3014346, 2521564, 3339168, 5358629, 5358629, 5358629, 2810316, 5358629, 5358629, 5358629, 2810316, 5742170, 6557226, 3646757, 3646757, 2581120, 2166531]⟩,
⟨51440,104960690759,20342112635,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 167197814, 167197814, 126205050, 81680197, 81680197, 81680197, 126205050, 81680197, 81680197, 81680197, 126205050, 76418589, 56092517, 106060444, 110579372, 148805878, 176604449],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2285617, 2285617, 3096382, 4892215, 4892215, 4892215, 3096382, 4892215, 4892215, 4892215, 3096382, 5243959, 7213955, 3722390, 3565198, 2592033, 2157038]⟩,
⟨59598,105889388017,19203759568,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 159559902, 159559902, 122548555, 77948889, 77948889, 77948889, 138991577, 77948889, 77948889, 77948889, 138991577, 72927641, 61775558, 108379088, 109314873, 149491511, 176898970],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2412867, 2412867, 3198805, 5138055, 5138055, 5138055, 2797771, 5138055, 5138055, 5138055, 2797771, 5504687, 6528157, 3641735, 3609184, 2580610, 2153479]⟩,
⟨49350,105726394506,18231465186,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 87050472, 108234743, 108234743, 152540813, 175818840],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 4573420, 3646757, 3646757, 2529808, 2166531]⟩,
⟨29424,132489514813,45427812658,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 163908661, 163908661, 163908661, 202924353, 163908661, 163908661, 163908661, 170456466, 153350128, 107325673, 126963242, 138445685, 154986923, 180833115],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 1839006, 2340415, 2340415, 2340415, 1839006, 2340415, 2340415, 2340415, 2231326, 2516324, 3678379, 3075144, 2809765, 2489054, 2105942]⟩,
⟨50208,105726394506,18231457862,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 77973727, 108234743, 108234743, 151445745, 175818840],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5136336, 3646757, 3646757, 2548052, 2166531]⟩,
⟨47855,108257046072,19907029391,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 164278356, 164278356, 126172523, 80253970, 80253970, 80253970, 129133695, 80253970, 80253970, 80253970, 146945235, 75084235, 76507608, 110096040, 110096040, 151268865, 177680136],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2334256, 2334256, 3097293, 4978533, 4978533, 4978533, 3014346, 4978533, 4978533, 4978533, 2623032, 5336302, 5237798, 3582011, 3582011, 2550999, 2144040]⟩,
⟨60285,106601238593,21596807808,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 170456466, 134881082, 85793184, 85793184, 85793184, 141483622, 85793184, 85793184, 85793184, 141483622, 80266630, 62883161, 108830983, 111973218, 149625138, 177164933],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2231326, 2231326, 2888078, 4647487, 4647487, 4647487, 2743022, 4647487, 4647487, 4647487, 2743022, 4977657, 6414397, 3626016, 3516712, 2578384, 2150265]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg mn ≤ 110470401124622059 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 ![5000000000000,1490000000000,0,0] 110470401124622059 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_0_0_0_0 110470401124622059 ≤ 112863317492839518 := by decide +kernel
end p_11_0_0_0_0_v

namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![80919287153,0,0,535400940],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![532501491536,56536154387,0,1306890215],
![0,0,0,0],
![35129398005,32489258279,1665742940,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11555651053,0,272074490],
![0,0,0,0],
![398440730161,1451970109088,136972825586,1623687335],
![7606895898853,0,0,0],
![39718797816406,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817664830739,86796682856,21184971750,578079729]
  | some i => match i.val with
    | 1 => ![449053924003,129374146522,17455566570,402136946]
    | 3 => ![414342916128,119488345329,19692481084,437540770]
    | 4 => ![414342916038,128157985223,17730754003,437540770]
    | 5 => ![763265999567,88560135212,17455566570,667395901]
    | 7 => ![837137398875,87088004634,18338099059,565644484]
    | 9 => ![749996640143,88560135212,17455566570,667395901]
    | 10 => ![822792695960,86768680259,18446788190,574050208]
    | 12 => ![725767125826,88560135212,17455566570,667395901]
    | 13 => ![850368143758,87235338469,23154321954,560576366]
    | 15 => ![1535907284605,86683126155,18338099059,565644357]
    | 16 => ![2048170804515,124567304574,33476125520,332468804]
    | 17 => ![1253772101899,86683126155,18338099059,565644357]
    | 18 => ![1197131128323,90680963691,19366833347,493570822]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129352350253,17451652341,140361184,2767682,103142248,3829866,[66088089, 66088089, 66088089, 66088089, 66088089, 66088089, 58963554, 58963554, 128279774, 128279774, 60913110, 62667794, 62667794, 62667794, 60913110, 62667794, 62667794, 62667794, 60913110, 58630909, 36900977, 91606920, 173368745, 145283841, 173368310],[6091506, 6091506, 6091506, 6091506, 6091506, 6091506, 6852295, 6852295, 3038266, 3038266, 6627431, 6436517, 6436517, 6436517, 6627431, 6436517, 6436517, 6436517, 6627431, 6890662, 11067780, 4343181, 2196136, 2659532, 2196141]⟩,
⟨67524,119468154951,19688203481,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 132543636, 132543636, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59931734, 36044806, 91257608, 175853216, 145180548, 173368310],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2939431, 2939431, 6849616, 6436517, 6436517, 6436517, 6849616, 6436517, 6436517, 6436517, 6849616, 6740624, 11334972, 4360832, 2166115, 2661802, 2196141]⟩,
⟨67524,128136386512,17726795071,129511539,3006045,95169554,4167044,[61759600, 61759600, 61759600, 61759600, 61759600, 61759600, 57037218, 57037218, 130125934, 130125934, 58986774, 62667794, 62667794, 62667794, 58986774, 62667794, 62667794, 62667794, 58986774, 59474706, 36044806, 91257608, 173674387, 145180548, 173368310],[6529796, 6529796, 6529796, 6529796, 6529796, 6529796, 7092366, 7092366, 2992547, 2992547, 6849616, 6436517, 6436517, 6436517, 6849616, 6436517, 6436517, 6436517, 6849616, 6793338, 11334972, 4360832, 2192443, 2661802, 2196141]⟩,
⟨52162,88544968942,17451708819,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 71910471, 71910471, 128279774, 128279774, 73860027, 62667794, 62667794, 62667794, 73860027, 62667794, 62667794, 62667794, 73860027, 58630909, 42655304, 93954649, 173368745, 145978074, 173368310],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5585695, 5585695, 3038266, 3038266, 5430432, 6436517, 6436517, 6436517, 5430432, 6436517, 6436517, 6436517, 5430432, 6890662, 9548010, 4224549, 2196136, 2644280, 2196141]⟩,
⟨53724,87073077504,18334093767,0,0,0,0,[104391705, 104391705, 104391705, 104391705, 104391705, 104391705, 76010067, 76010067, 134200451, 134200451, 77959623, 65560191, 65560191, 65560191, 77959623, 65560191, 65560191, 65560191, 77959623, 61336986, 44477391, 94698049, 174348946, 146197901, 174064316],[3780438, 3780438, 3780438, 3780438, 3780438, 3780438, 5272230, 5272230, 2903031, 2903031, 5137312, 6139443, 6139443, 6139443, 5137312, 6139443, 6139443, 6139443, 5137312, 6578541, 9149047, 4186985, 2184292, 2639451, 2187731]⟩,
⟨51492,88544968942,17451711790,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 71174070, 71174070, 128279774, 128279774, 73123627, 62667794, 62667794, 62667794, 73123627, 62667794, 62667794, 62667794, 73123627, 58630909, 42328006, 93821113, 173368745, 145938587, 173368310],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5644342, 5644342, 3038266, 3038266, 5489079, 6436517, 6436517, 6436517, 5489079, 6436517, 6436517, 6436517, 5489079, 6890662, 9621415, 4231297, 2196136, 2645148, 2196141]⟩,
⟨54930,86753805001,18442767956,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 75213985, 75213985, 134929616, 134929616, 77163541, 65916406, 65916406, 65916406, 77163541, 65916406, 65916406, 65916406, 77163541, 61670254, 44123568, 94553691, 174469664, 146155214, 174035112],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5327323, 5327323, 2887012, 2887012, 5192405, 6107096, 6107096, 6107096, 5192405, 6107096, 6107096, 6107096, 5192405, 6540101, 9222117, 4194280, 2182833, 2640388, 2188084]⟩,
⟨51440,88544968942,17451704440,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 69829419, 69829419, 128279774, 128279774, 71778975, 62667794, 62667794, 62667794, 71778975, 62667794, 62667794, 62667794, 71778975, 58630909, 41730369, 93577281, 170456466, 145866485, 173368310],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5751763, 5751763, 3038266, 3038266, 5596167, 6436517, 6436517, 6436517, 5596167, 6436517, 6436517, 6436517, 5596167, 6890662, 9763989, 4243618, 2231326, 2646732, 2196141]⟩,
⟨59598,87220387406,23149498430,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 76744319, 76744319, 166511220, 166511220, 78693875, 81344796, 81344796, 81344796, 78693875, 81344796, 81344796, 81344796, 78693875, 76104791, 44803734, 94831194, 179698174, 146237272, 174091252],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5221417, 5221417, 2297055, 2297055, 5086498, 4912171, 4912171, 4912171, 5086498, 4912171, 4912171, 4912171, 5086498, 5265675, 9081652, 4181354, 2119655, 2638586, 2187406]⟩,
⟨49350,86668264795,18334109879,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 113152949, 113152949, 134200451, 134200451, 103071429, 65560191, 65560191, 65560191, 116738864, 65560191, 65560191, 65560191, 116738864, 61336986, 61713035, 101730080, 174348946, 148277302, 174348511],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 3475675, 3475675, 2903031, 2903031, 3832861, 6139443, 6139443, 6139443, 3361543, 6139443, 6139443, 6139443, 3361543, 6578541, 6535167, 3889589, 2184292, 2600839, 2184297]⟩,
⟨29424,124546289149,33469763069,0,0,0,0,[170456466, 202924353, 202924353, 202924353, 170456466, 202924353, 143218104, 143218104, 202924353, 202924353, 145167660, 115173298, 115173298, 115173298, 145167660, 115173298, 115173298, 115173298, 145167660, 107754157, 74348367, 106885214, 191162277, 149801697, 176529797],[2231326, 1839006, 1839006, 1839006, 2231326, 1839006, 2704916, 2704916, 1839006, 1839006, 2662085, 3405396, 3405396, 3405396, 2662085, 3405396, 3405396, 3405396, 2662085, 3663474, 5391540, 3693700, 1981131, 2575442, 2157940]⟩,
⟨50208,86668264795,18334102555,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 99131810, 99131810, 134200451, 134200451, 101081366, 65560191, 65560191, 65560191, 101081366, 65560191, 65560191, 65560191, 101081366, 61336986, 54753975, 98890829, 174348946, 147437723, 174348511],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 3999474, 3999474, 2903031, 2903031, 3917024, 6139443, 6139443, 6139443, 3917024, 6139443, 6139443, 6139443, 3917024, 6578541, 7394537, 4009665, 2184292, 2614827, 2184297]⟩,
⟨47855,90665452905,19362679274,0,0,0,0,[118488011, 118488011, 118488011, 118488011, 118488011, 118488011, 95988432, 95988432, 141101959, 141101959, 97937988, 68931747, 68931747, 68931747, 97937988, 68931747, 68931747, 68931747, 97937988, 64491356, 53356884, 98320824, 170456466, 147269171, 174797209],[3312547, 3312547, 3312547, 3312547, 3312547, 3312547, 4132413, 4132413, 2751407, 2751407, 4049963, 5833279, 5833279, 5833279, 4049963, 5833279, 5833279, 5833279, 4049963, 6249222, 7594046, 4033772, 2231326, 2617635, 2178875]⟩,
⟨54277,86781803049,21180473281,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 74929402, 74929402, 153299371, 153299371, 76878958, 74890482, 74890482, 74890482, 76878958, 74890482, 74890482, 74890482, 76878958, 70066246, 43997084, 94502086, 177510878, 146139954, 174024673],[3879719, 3879719, 3879719, 3879719, 3879719, 3879719, 5347017, 5347017, 2517170, 2517170, 5212099, 5349711, 5349711, 5349711, 5212099, 5349711, 5349711, 5349711, 5212099, 5732569, 9248238, 4196887, 2146085, 2640724, 2188210]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg mn ≤ 98685267822314499 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 ![5000000000000,1490000000000,0,0] 98685267822314499 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_11_10_0_0 98685267822314499 ≤ 101010923183425609 := by decide +kernel
end p_11_11_10_0_0_v

namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![719988198888,89604650736,5319624115,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944313570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566247],
![0,0,0,0],
![0,489177046549,74075873392,1429710894],
![8265070188591,0,0,0],
![39466116065529,0,0,0],
![0,913066134502,61413211825,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828356346,105063777730,17717053923,492022691]
  | some i => match i.val with
    | 1 => ![449053911388,129214098833,17491781384,402136969]
    | 3 => ![414342921272,120959148601,19359677907,437540770]
    | 4 => ![414342921272,129214098833,17491781377,437540770]
    | 5 => ![1380180865694,104768172744,17491781424,524693522]
    | 7 => ![1510947868519,105763286668,18249948700,477102209]
    | 9 => ![1354109265683,103731931207,20655888660,535643274]
    | 10 => ![1509746511832,105744241752,18235437937,477507738]
    | 12 => ![1289632427342,104978524100,20346444424,562722740]
    | 13 => ![1520035165734,105907372244,19207941957,474239069]
    | 15 => ![1956093155436,104768172744,17491781450,498330864]
    | 16 => ![2676938758791,132511820780,36764073715,332468804]
    | 17 => ![1551809789956,104768172744,17491781424,498330864]
    | 18 => ![1612869289672,105673852309,18181817983,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129192328563,17487861272,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 153035627, 153035627, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69945687, 47430497, 102526396, 107609548, 147760845, 175818840],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2521564, 2521564, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5742170, 8566579, 3855911, 3668504, 2609444, 2166531]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109684162, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2623032, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 3870684, 3596338, 2611164, 2166531]⟩,
⟨67524,129192328563,17487861265,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69945687, 46574327, 102177084, 107609548, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5742170, 8728814, 3870684, 3668504, 2611164, 2166531]⟩,
⟨52162,104750373573,17487917791,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 131230166, 74761620, 74761620, 74761620, 131230166, 69945687, 58325957, 106971673, 107609548, 149075332, 175818840],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2968287, 5358629, 5358629, 5358629, 2968287, 5742170, 6926498, 3690693, 3668504, 2587544, 2166531]⟩,
⟨53724,105745325847,18245957727,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 108287638, 108451621, 149464469, 176660912],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2436823, 2436823, 3229741, 5186669, 5186669, 5186669, 2808851, 5186669, 5186669, 5186669, 2808851, 5557028, 6553808, 3644917, 3639212, 2581061, 2156356]⟩,
⟨51492,103714300367,20651514006,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 106709303, 111123823, 148997748, 176735714],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2185333, 2185333, 3000075, 4686851, 4686851, 4686851, 3000075, 4686851, 4686851, 4686851, 3000075, 5020491, 7009265, 3699820, 3546259, 2588836, 2155452]⟩,
⟨54930,105726284024,18231452036,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 108275548, 108435504, 149460894, 176644796],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2438445, 2438445, 3231835, 5189960, 5189960, 5189960, 2810316, 5189960, 5189960, 5189960, 2810316, 5560571, 6557226, 3645337, 3639773, 2581120, 2156550]⟩,
⟨51440,104960690759,20342112688,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 170456466, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 106060444, 110780133, 148805878, 176604449],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2231326, 2231326, 3096382, 4747195, 4747195, 4747195, 3096382, 4747195, 4747195, 4747195, 3096382, 5086155, 7213955, 3722390, 3558214, 2592033, 2157038]⟩,
⟨59598,105889388017,19203759500,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 108379088, 109515634, 149491511, 177073514],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2329748, 2329748, 3091473, 4969386, 4969386, 4969386, 2797771, 4969386, 4969386, 4969386, 2797771, 5327745, 6528157, 3641735, 3602200, 2580610, 2151370]⟩,
⟨49350,104750373573,17487929749,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 72531231, 107609548, 107609548, 150789133, 175818840],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5536257, 3668504, 3668504, 2558991, 2166531]⟩,
⟨29424,132489514813,36757177155,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 170456466, 163238826, 163238826, 250671240, 146945235, 202924353, 137924299, 137924299, 137924299, 202924353, 137924299, 137924299, 137924299, 203195603, 129039605, 90311385, 120021522, 129014678, 152934227, 179428795],[1839006, 2231326, 2231326, 1839006, 1839006, 2231326, 2351575, 2351575, 1445636, 2623032, 1839006, 2821219, 2821219, 2821219, 1839006, 2821219, 2821219, 2821219, 1836771, 3016982, 4408645, 3269591, 3017680, 2523253, 2122910]⟩,
⟨50208,104750373573,17487922400,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 100798178, 100798178, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 107609548, 107609548, 149586066, 175818840],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3929000, 3929000, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 6447660, 3668504, 3668504, 2579035, 2166531]⟩,
⟨47855,105655906016,18177856409,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 157664899, 157664899, 121093115, 77023133, 77023133, 77023133, 144143538, 77023133, 77023133, 77023133, 144143538, 72061520, 64065375, 108375950, 108375950, 149767767, 176585242],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2444438, 2444438, 3239574, 5202121, 5202121, 5202121, 2684584, 5202121, 5202121, 5202121, 2684584, 5573665, 6292973, 3641845, 3641845, 2576007, 2157270]⟩,
⟨54277,105045930540,17713118797,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 154546921, 154546921, 118698379, 75499924, 75499924, 75499924, 136038793, 75499924, 75499924, 75499924, 136038793, 70636432, 60463177, 107843645, 107859751, 149333178, 176069043],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2496385, 2496385, 3306654, 5307535, 5307535, 5307535, 2862643, 5307535, 5307535, 5307535, 2862643, 5687159, 6679327, 3660361, 3659801, 2583248, 2163507]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg mn ≤ 107873754471173831 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 ![5000000000000,1490000000000,0,0] 107873754471173831 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_0_0_0 107873754471173831 ≤ 110199409832284941 := by decide +kernel
end p_11_1_0_0_0_v

namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![719988198888,89604650736,5319624115,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,944313570],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264530,0,237566247],
![0,0,0,0],
![0,489177046549,74075873392,1429710894],
![8265070188591,0,0,0],
![39466116065529,0,0,0],
![0,912924478664,61460684183,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1408810371185,104926919820,17444309087,512669500]
  | some i => match i.val with
    | 1 => ![449053911388,129423897774,17444309020,402136969]
    | 3 => ![414342921272,120959148601,19359677907,437540770]
    | 4 => ![414342921272,129423897774,17444309020,437540770]
    | 5 => ![1380180865694,104926919820,17444309087,524693522]
    | 7 => ![1510947868519,105763286668,18249948700,477102209]
    | 9 => ![1354109265683,103731931207,20655888660,535643274]
    | 10 => ![1509746511832,105744241752,18235437885,477507738]
    | 12 => ![1289632427342,104978524100,20346444424,562722740]
    | 13 => ![1520035165734,105907372244,19207941957,474239069]
    | 15 => ![1741009573080,104768101010,17491781450,498330864]
    | 16 => ![2423245433465,129937038248,33848166554,332468804]
    | 17 => ![1448177608129,104768101010,17491781424,498330864]
    | 18 => ![1410279554804,104242100651,18214455029,512052394]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129402093423,17440396619,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 152717147, 152717147, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69800124, 47430497, 102526396, 107556822, 147760845, 175818840],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2526870, 2526870, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5754423, 8566579, 3855911, 3670338, 2609444, 2166531]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 153005123, 153005123, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 109684162, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2522072, 2522072, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 3870684, 3596338, 2611164, 2166531]⟩,
⟨67524,129402093423,17440396619,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 152717147, 152717147, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69800124, 46574327, 102177084, 107556822, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2526870, 2526870, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5754423, 8728814, 3870684, 3670338, 2611164, 2166531]⟩,
⟨52162,104909094861,17440453164,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 152717147, 152717147, 117293037, 74606035, 74606035, 74606035, 131230166, 74606035, 74606035, 74606035, 131230166, 69800124, 58325957, 106971673, 107556822, 149075332, 175818840],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2526870, 2526870, 3346020, 5371019, 5371019, 5371019, 2968287, 5371019, 5371019, 5371019, 2968287, 5754423, 6926498, 3690693, 3670338, 2587544, 2166531]⟩,
⟨53724,105745325847,18245957727,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 158121969, 158121969, 121444163, 77246423, 77246423, 77246423, 138487260, 77246423, 77246423, 77246423, 138487260, 72270426, 61551412, 108287638, 108451621, 149464469, 176713638],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2436823, 2436823, 3229741, 5186669, 5186669, 5186669, 2808851, 5186669, 5186669, 5186669, 2808851, 5557028, 6553808, 3644917, 3639212, 2581061, 2155719]⟩,
⟨51492,103714300367,20651514006,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 174262789, 174262789, 129783285, 85131610, 85131610, 85131610, 129783285, 85131610, 85131610, 85131610, 129783285, 79647672, 57682883, 106709303, 111123823, 148997748, 176735714],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2185333, 2185333, 3000075, 4686851, 4686851, 4686851, 3000075, 4686851, 4686851, 4686851, 3000075, 5020491, 7009265, 3699820, 3546259, 2588836, 2155452]⟩,
⟨54930,105726284024,18231451984,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 158024621, 158024621, 121369396, 77198866, 77198866, 77198866, 138420589, 77198866, 77198866, 77198866, 138420589, 72225933, 61521779, 108275548, 108435504, 149460894, 176697522],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2438445, 2438445, 3231835, 5189960, 5189960, 5189960, 2810316, 5189960, 5189960, 5189960, 2810316, 5560571, 6557226, 3645337, 3639773, 2581120, 2155913]⟩,
⟨51440,104960690759,20342112688,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 172186808, 172186808, 126205050, 84117443, 84117443, 84117443, 126205050, 84117443, 84117443, 84117443, 126205050, 78698834, 56092517, 106060444, 110780133, 148805878, 176604449],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2210418, 2210418, 3096382, 4747195, 4747195, 4747195, 3096382, 4747195, 4747195, 4747195, 3096382, 5086155, 7213955, 3722390, 3558214, 2592033, 2157038]⟩,
⟨59598,105889388017,19203759500,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 164548896, 164548896, 126380308, 80386135, 80386135, 80386135, 138991577, 80386135, 80386135, 80386135, 138991577, 75207887, 61775558, 108379088, 109515634, 149491511, 177073514],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2329748, 2329748, 3091473, 4969386, 4969386, 4969386, 2797771, 4969386, 4969386, 4969386, 2797771, 5327745, 6528157, 3641735, 3602200, 2580610, 2151370]⟩,
⟨49350,104750301850,17487929749,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 67226046, 107609548, 107609548, 150149087, 175871566],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 5988170, 3668504, 3668504, 2569655, 2165894]⟩,
⟨29424,129915150541,33841743667,0,0,0,0,[196358639, 170456466, 196358639, 170456466, 196358639, 196358639, 149159741, 149159741, 250671240, 250671240, 189116518, 128367754, 128367754, 128367754, 189116518, 128367754, 128367754, 128367754, 189116518, 120098665, 84053859, 117468492, 125776072, 152179286, 178912314],[1918341, 2231326, 1918341, 2231326, 1918341, 1918341, 2586137, 2586137, 1445636, 1445636, 2005850, 3035801, 3035801, 3035801, 2005850, 3035801, 3035801, 3035801, 2005850, 3267430, 4750979, 3341105, 3108398, 2535831, 2129151]⟩,
⟨50208,104750301850,17487922400,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 153035627, 153035627, 117537643, 74761620, 74761620, 74761620, 135003743, 74761620, 74761620, 74761620, 135003743, 69945687, 60003143, 107609548, 107609548, 149277677, 175871566],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2885383, 5358629, 5358629, 5358629, 2885383, 5742170, 6732387, 3668504, 3668504, 2584173, 2165894]⟩,
⟨47855,104224386938,18210488153,0,0,0,0,[114276732, 114276732, 114276732, 114276732, 114276732, 114276732, 92943752, 92943752, 157883852, 157883852, 121261279, 77130097, 77130097, 77130097, 132900529, 77130097, 77130097, 77130097, 132900529, 72161594, 59068359, 107274568, 108412199, 149164900, 176674217],[3436584, 3436584, 3436584, 3436584, 3436584, 3436584, 4275630, 4275630, 2440791, 2440791, 3234864, 5194719, 5194719, 5194719, 2931590, 5194719, 5194719, 5194719, 2931590, 5565695, 6840206, 3680157, 3640584, 2586051, 2156195]⟩,
⟨47901,104909094861,17440451749,0,0,0,0,[114157687, 114157687, 114157687, 114157687, 114157687, 114157687, 92862220, 92862220, 152717147, 152717147, 117293037, 74606035, 74606035, 74606035, 132818997, 74606035, 74606035, 74606035, 132818997, 69800124, 59032121, 107259784, 107556822, 149160528, 175818840],[3440725, 3440725, 3440725, 3440725, 3440725, 3440725, 4279750, 4279750, 2526870, 2526870, 3346020, 5371019, 5371019, 5371019, 2933381, 5371019, 5371019, 5371019, 2933381, 5754423, 6844386, 3680671, 3670338, 2586124, 2166531]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg mn ≤ 106578195627678934 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 ![5000000000000,1490000000000,0,0] 106578195627678934 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_1_1_0_0 106578195627678934 ≤ 108857816158360398 := by decide +kernel
end p_11_1_1_0_0_v

namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,43980870173,0,221477884],
![0,0,0,0],
![787420532709,83905872021,6693484870,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,869000722],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8415264529,0,237566247],
![0,0,0,0],
![0,489777987102,72716687432,1476971930],
![8265070188591,0,0,0],
![39466116065529,0,0,0],
![0,912381046655,62800597616,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1108332775955,96076604965,16089720851,546151988]
  | some i => match i.val with
    | 1 => ![449053911388,135410353635,16089720846,402136946]
    | 3 => ![414342921272,125076180512,18428091095,437540839]
    | 4 => ![414342921272,135410353635,16089720846,437540839]
    | 5 => ![1066035433505,96076604965,16089720851,568778589]
    | 7 => ![1159060991170,96861310114,16829097048,519178779]
    | 9 => ![1046604164656,94996251605,17796694110,579173247]
    | 10 => ![1158657780891,96854076810,16823242467,519382260]
    | 12 => ![1003826429521,94549555374,17362629277,605105194]
    | 13 => ![1180055722742,115720409798,17133931899,512563845]
    | 15 => ![1338823218966,95982511614,16117920924,543907127]
    | 16 => ![1951981959440,123363390042,28341981712,332468804]
    | 17 => ![1128956791031,95982511614,16117920924,543907127]
    | 18 => ![1071145215724,95283471422,16696889748,566045047]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135387576819,16086028490,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 152846456, 152846456, 106715987, 72436251, 72436251, 72436251, 106715987, 72436251, 72436251, 72436251, 106715987, 69859219, 47430497, 102526396, 106068622, 147760845, 175818840],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2524715, 2524715, 3699587, 5543821, 5543821, 5543821, 3699587, 5543821, 5543821, 5543821, 3699587, 5749057, 8566579, 3855911, 3722106, 2609444, 2166531]⟩,
⟨67524,125055082422,18424018884,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 168533965, 168533965, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 46574327, 102177084, 108665777, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2263356, 2263356, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 8728814, 3870684, 3631763, 2611164, 2166531]⟩,
⟨67524,135387576819,16086028490,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 152846456, 152846456, 104789651, 71128700, 71128700, 71128700, 104789651, 71128700, 71128700, 71128700, 104789651, 69859219, 46574327, 102177084, 106068622, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2524715, 2524715, 3766595, 5647955, 5647955, 5647955, 3766595, 5647955, 5647955, 5647955, 3766595, 5749057, 8728814, 3870684, 3722106, 2611164, 2166531]⟩,
⟨52162,96060217689,16086084974,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 152846456, 152846456, 117392341, 74669198, 74669198, 74669198, 125616208, 74669198, 74669198, 74669198, 125616208, 69859219, 55830803, 105953667, 106068622, 148774303, 175818840],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2524715, 2524715, 3343238, 5365989, 5365989, 5365989, 3112876, 5365989, 5365989, 5365989, 3112876, 5749057, 7247639, 3726105, 3722106, 2592559, 2166531]⟩,
⟨53724,96844795367,16825336884,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 157806735, 157806735, 121202040, 77092417, 77092417, 77092417, 130778797, 77092417, 77092417, 77092417, 130778797, 72126341, 58125343, 106889824, 106889824, 149051129, 176640042],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2442075, 2442075, 3236523, 5197327, 5197327, 5197327, 2978204, 5197327, 5197327, 5197327, 2978204, 5568503, 6952318, 3693540, 3693540, 2587947, 2156608]⟩,
⟨51492,94980039826,17792783916,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 164298090, 164298090, 124537837, 80263603, 80263603, 80263603, 124537837, 80263603, 80263603, 80263603, 124537837, 75093248, 55351515, 105758120, 107964504, 148716479, 176543289],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2333927, 2333927, 3143083, 4977866, 4977866, 4977866, 3143083, 4977866, 4977866, 4977866, 3143083, 5335678, 7309326, 3732907, 3656157, 2593522, 2157777]⟩,
⟨54930,96837563238,16819485969,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 157767459, 157767459, 121171874, 77073229, 77073229, 77073229, 130756420, 77073229, 77073229, 77073229, 130756420, 72108389, 58115398, 106883322, 106883322, 149049929, 176633539],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2442730, 2442730, 3237368, 5198655, 5198655, 5198655, 2978696, 5198655, 5198655, 5198655, 2978696, 5569932, 6953598, 3693766, 3693766, 2587967, 2156686]⟩,
⟨51440,94533416159,17358782244,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 161386062, 161386062, 122163824, 78841006, 78841006, 78841006, 122163824, 78841006, 78841006, 78841006, 122163824, 73762291, 54296372, 105327629, 107482402, 148589181, 176456200],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2382442, 2382442, 3209582, 5076316, 5076316, 5076316, 3209582, 5076316, 5076316, 5076316, 3209582, 5438215, 7459884, 3747882, 3672927, 2595643, 2158829]⟩,
⟨59598,115700831499,17130086352,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 159851791, 159851791, 122772727, 78091477, 78091477, 78091477, 131943929, 78091477, 78091477, 78091477, 131943929, 73061044, 58643193, 107101103, 107228395, 149113605, 176814976],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2408004, 2408004, 3192526, 5128187, 5128187, 5128187, 2952606, 5128187, 5128187, 5128187, 2952606, 5494063, 6889245, 3686191, 3681763, 2586906, 2154494]⟩,
⟨49350,95966139623,16114292398,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 97055924, 97055924, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 140754955, 74761620, 74761620, 74761620, 140754955, 69945687, 62559301, 106099943, 106099943, 149586066, 175850161],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4087267, 4087267, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 2759031, 5358629, 5358629, 5358629, 2759031, 5742170, 6447660, 3721016, 3721016, 2579035, 2166152]⟩,
⟨29424,123342570185,28336453273,0,0,0,0,[190138819, 190138819, 190138819, 190138819, 170456466, 190138819, 131084051, 131084051, 202924353, 202924353, 174783082, 114824547, 114824547, 114824547, 174783082, 114824547, 114824547, 114824547, 174783082, 107427874, 77683286, 114869339, 119676824, 151410705, 178386501],[1993498, 1993498, 1993498, 1993498, 2231326, 1993498, 2971498, 2971498, 1839006, 1839006, 2179046, 3417528, 3417528, 3417528, 2179046, 3417528, 3417528, 3417528, 2179046, 3674824, 5156436, 3415970, 3279246, 2548636, 2135505]⟩,
⟨50208,95966139623,16114285075,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 153035641, 153035641, 117537643, 74761620, 74761620, 74761620, 129108119, 74761620, 74761620, 74761620, 129108119, 69945687, 57382801, 106099943, 106099943, 148961545, 175850161],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4670341, 4670341, 2521564, 2521564, 3339168, 5358629, 5358629, 5358629, 3015063, 5358629, 5358629, 5358629, 3015063, 5742170, 7047888, 3721016, 3721016, 2589439, 2166152]⟩,
⟨47855,95267212986,16693169392,0,0,0,0,[104338198, 104338198, 104338198, 104338198, 104338198, 104338198, 82200752, 82200752, 156919791, 156919791, 120520830, 76659123, 76659123, 76659123, 125899783, 76659123, 76659123, 76659123, 125899783, 71720958, 55956839, 106005089, 106742986, 148789509, 176493203],[3782299, 3782299, 3782299, 3782299, 3782299, 3782299, 4861241, 4861241, 2456852, 2456852, 3255605, 5227313, 5227313, 5227313, 3104933, 5227313, 5227313, 5227313, 3104933, 5600787, 7231417, 3724316, 3698648, 2592306, 2158382]⟩,
⟨47901,96060217689,16086083558,0,0,0,0,[107941629, 107941629, 107941629, 107941629, 107941629, 107941629, 84264531, 84264531, 152846456, 152846456, 117392341, 74669198, 74669198, 74669198, 127963562, 74669198, 74669198, 74669198, 127963562, 69859219, 56874097, 106068622, 106068622, 148900172, 175818840],[3656953, 3656953, 3656953, 3656953, 3656953, 3656953, 4738443, 4738443, 2524715, 2524715, 3343238, 5365989, 5365989, 5365989, 3047123, 5365989, 5365989, 5365989, 3047123, 5749057, 7113361, 3722106, 3722106, 2590462, 2166531]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg mn ≤ 103507499419272416 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 ![5000000000000,1490000000000,0,0] 103507499419272416 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_3_1_0_0 103507499419272416 ≤ 105787119949953880 := by decide +kernel
end p_11_3_1_0_0_v

namespace p_11_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,384931182],
![0,0,0,0],
![0,40468783718,1768040372,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1010078954],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990990884,0,272079084],
![0,0,0,0],
![293098829920,1454410829557,136090657019,1603754881],
![7394697126186,0,0,0],
![39930996589073,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619338475,21601405462,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,125927590563,18235437643,402136946]
    | 3 => ![414342921044,120959148601,19359678299,437540916]
    | 4 => ![414342920156,125927590563,18235437643,437540916]
    | 5 => ![1380180871372,105744426020,18235437643,532984172]
    | 7 => ![1510947868519,105763286668,18249948552,477101617]
    | 9 => ![1354109258888,103731871354,20655888575,544915724]
    | 10 => ![1509746511832,105744426020,18235437643,477561700]
    | 12 => ![1289632427342,104978524100,20346444398,574424076]
    | 13 => ![1520035165734,105907372244,19207941960,474028096]
    | 15 => ![2544723531230,105743477264,18235801628,477524435]
    | 16 => ![3553714617399,135034015938,43068129836,332468804]
    | 17 => ![2176730708130,105743477264,18235801628,477524435]
    | 18 => ![2117304026381,108275414975,19911272170,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231396728,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 65558998, 65558998, 65558998, 66759210, 65558998, 65558998, 65558998, 66759210, 61335870, 36900977, 89471470, 173368745, 145283841, 173368310],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6139566, 6139566, 6139566, 6030563, 6139566, 6139566, 6139566, 6030563, 6578669, 11067780, 4451086, 2196136, 2659532, 2196141]⟩,
⟨67524,120938719300,19355454758,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 64783086, 36044806, 89122158, 174617404, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6219259, 11334972, 4468737, 2181048, 2661802, 2196141]⟩,
⟨67524,125906354167,18231396728,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 65558998, 65558998, 65558998, 64832874, 65558998, 65558998, 65558998, 64832874, 61335870, 36044806, 89122158, 173368745, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6139566, 6139566, 6139566, 6214145, 6139566, 6139566, 6139566, 6214145, 6578669, 11334972, 4468737, 2196136, 2661802, 2196141]⟩,
⟨52162,105726468262,18231453206,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65558998, 65558998, 65558998, 91273389, 65558998, 65558998, 65558998, 91273389, 61335870, 47796436, 93916747, 173368745, 146598328, 173368310],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6139566, 6139566, 6139566, 4360034, 6139566, 6139566, 6139566, 4360034, 6578669, 8497238, 4226465, 2196136, 2630653, 2196141]⟩,
⟨53724,105745325847,18245957579,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 134295329, 134295329, 98530483, 65606555, 65606555, 65606555, 98530483, 65606555, 65606555, 65606555, 98530483, 61380363, 51021891, 95232712, 173384862, 146987465, 173368310],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2900947, 2900947, 4024905, 6135233, 6135233, 6135233, 4024905, 6135233, 6135233, 6135233, 4024905, 6573537, 7951041, 4164373, 2195941, 2622328, 2196141]⟩,
⟨51492,103714240524,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 73491742, 73491742, 73491742, 89826508, 73491742, 73491742, 73491742, 89826508, 68757609, 47153362, 93654377, 176057064, 146520744, 174285184],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5459762, 5459762, 5459762, 4433146, 5459762, 5459762, 5459762, 4433146, 5849092, 8619093, 4239722, 2163652, 2632358, 2185062]⟩,
⟨54930,105726468262,18231451742,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 134197981, 134197981, 98463812, 65558998, 65558998, 65558998, 98463812, 65558998, 65558998, 65558998, 98463812, 61335870, 50992258, 95220622, 173368745, 146983890, 173368310],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2903085, 2903085, 4027725, 6139566, 6139566, 6139566, 4027725, 6139566, 6139566, 6139566, 4027725, 6578669, 7955712, 4164885, 2196136, 2622388, 2196141]⟩,
⟨51440,104960690759,20342112662,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 72477575, 72477575, 72477575, 86248273, 72477575, 72477575, 72477575, 86248273, 67808772, 45562996, 93005518, 146945235, 146328874, 174153919],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5540530, 5540530, 5540530, 4620408, 5540530, 5540530, 5540530, 4620408, 5935254, 8924853, 4272509, 2623032, 2636573, 2186649]⟩,
⟨59598,105889388017,19203759503,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 140722256, 140722256, 99034800, 68746267, 68746267, 68746267, 99034800, 68746267, 68746267, 68746267, 99034800, 64317824, 51246037, 95324162, 174448875, 147014507, 174448440],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2759749, 2759749, 4003577, 5850122, 5850122, 5850122, 4003577, 5850122, 5850122, 5850122, 4003577, 6267045, 7915709, 4160506, 2183085, 2621878, 2183090]⟩,
⟨49350,105725519661,18231829065,0,0,0,0,[122332709, 122332709, 122332709, 122332709, 122332709, 122332709, 112521735, 112521735, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 76520683, 105636055, 173369149, 150063777, 173368714],[3204851, 3204851, 3204851, 3204851, 3204851, 3204851, 3497632, 3497632, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5236893, 3737153, 2196131, 2571076, 2196136]⟩,
⟨29424,135011300256,43060209219,0,0,0,0,[202924353, 208662045, 170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 146945235, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 129133695, 202924353, 137479435, 101408143, 115789978, 200949637, 153066335, 178763248],[1839006, 1791735, 2231326, 1839006, 2231326, 2231326, 1839006, 2231326, 1839006, 2231326, 2623032, 2623032, 2623032, 2623032, 1839006, 2623032, 2623032, 3014346, 1839006, 2830993, 3903204, 3388122, 1862867, 2521052, 2130952]⟩,
⟨50208,105725519661,18231821741,0,0,0,0,[122332709, 122332709, 122332709, 122332709, 122332709, 122332709, 112521735, 112521735, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 123431218, 65560191, 65560191, 65560191, 123431218, 61336986, 67443886, 101932781, 173369149, 148968703, 173368714],[3204851, 3204851, 3204851, 3204851, 3204851, 3204851, 3497632, 3497632, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3174081, 6139443, 6139443, 6139443, 3174081, 6578541, 5968389, 3881016, 2196131, 2589320, 2196136]⟩,
⟨47855,108257046072,19907029656,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 145440711, 145440711, 111704434, 71051348, 71051348, 71051348, 132181094, 71051348, 71051348, 71051348, 132181094, 66474418, 65978087, 101334744, 175230042, 148791861, 175229606],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2656086, 2656086, 3526062, 5654115, 5654115, 5654115, 2947396, 5654115, 5654115, 5654115, 2947396, 6056424, 6101495, 3906308, 2173645, 2592266, 2173651]⟩,
⟨60285,106601238593,21596807797,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 148241046, 148241046, 101526845, 76590563, 76590563, 76590563, 101526845, 76590563, 76590563, 76590563, 101526845, 71656812, 52353640, 95776057, 177107220, 147148134, 174714403],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2601443, 2601443, 3898184, 5232057, 5232057, 5232057, 3898184, 5232057, 5232057, 5232057, 3898184, 5605896, 7741114, 4141394, 2150963, 2619652, 2179876]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg mn ≤ 107021275253934481 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 ![5000000000000,1490000000000,0,0] 107021275253934481 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_8_8_0_0 107021275253934481 ≤ 109414191622151940 := by decide +kernel
end p_11_8_8_0_0_v

namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,191741614],
![0,0,0,0],
![308029547759,68050907869,4014572480,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1048206535],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7300250573,0,251820333],
![0,0,0,0],
![78139656496,515321239547,69837741738,1521090013],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,908567897272,67299160923,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707581534,105790973802,17149015603,532032287]
  | some i => match i.val with
    | 1 => ![449053924003,130728915178,17149015569,402136969]
    | 3 => ![414342916038,120959148601,19359678176,437540770]
    | 4 => ![414342916038,130728915178,17149015569,437540770]
    | 5 => ![1380180872380,105790973802,17149015603,532032287]
    | 7 => ![1510947868519,105763286668,18249948429,477101402]
    | 9 => ![1354109258888,103731950280,20655888720,535643274]
    | 10 => ![1509746511832,105744241752,18235437734,477507738]
    | 12 => ![1289632427342,104978524100,20346444296,562722740]
    | 13 => ![1520035103940,105907372244,19207941937,474028096]
    | 15 => ![1741009576057,104768316786,17491781691,498330736]
    | 16 => ![2284105924474,125515632936,35610283306,332468804]
    | 17 => ![1448177637378,104768316786,17491781691,498330736]
    | 18 => ![1415259959559,104287352373,18086620168,510939357]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130706898834,17145151137,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 122436266, 122436266, 83853751, 68690821, 68690821, 68690821, 83853751, 68690821, 68690821, 68690821, 83853751, 64893059, 39196622, 96323350, 101072209, 147760845, 175818840],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 3201951, 3201951, 4762885, 5855157, 5855157, 5855157, 4762885, 5855157, 5855157, 5855157, 4762885, 6207963, 10405782, 4118248, 3917411, 2609444, 2166531]⟩,
⟨67524,120938719300,19355454635,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 38340451, 95974038, 103527523, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 10645157, 4133021, 3813572, 2611164, 2166531]⟩,
⟨67524,130706898834,17145151137,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 119623590, 119623590, 81927415, 67112816, 67112816, 67112816, 81927415, 67112816, 67112816, 67112816, 81927415, 64893059, 38340451, 95974038, 101072209, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 3280738, 3280738, 4877505, 5998452, 5998452, 5998452, 4877505, 5998452, 5998452, 5998452, 4877505, 6207963, 10645157, 4133021, 3917411, 2611164, 2166531]⟩,
⟨52162,105773008482,17145207649,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 141980854, 141980854, 108367931, 69361106, 69361106, 69361106, 108367931, 69361106, 69361106, 69361106, 108367931, 64893059, 50092081, 100768627, 101072209, 149075332, 175818840],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2732098, 2732098, 3642124, 5794289, 5794289, 5794289, 3642124, 5794289, 5794289, 5794289, 3642124, 6207963, 8098266, 3930250, 3917411, 2587544, 2166531]⟩,
⟨53724,105745325847,18245957456,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 149366721, 149366721, 114719772, 72969284, 72969284, 72969284, 115625024, 72969284, 72969284, 72969284, 115625024, 68268809, 53317536, 102084592, 102294981, 149464469, 177041611],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2582689, 2582689, 3421172, 5501371, 5501371, 5501371, 3392743, 5501371, 5501371, 5501371, 3392743, 5893479, 7599665, 3874596, 3865698, 2581061, 2151756]⟩,
⟨51492,103714319437,20651514066,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 156117213, 156117213, 106921049, 80854471, 80854471, 80854471, 106921049, 80854471, 80854471, 80854471, 106921049, 75646055, 49449007, 100506257, 104967183, 148997748, 176735714],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2470223, 2470223, 3692454, 4941346, 4941346, 4941346, 3692454, 4941346, 4941346, 4941346, 3692454, 5297422, 8209643, 3941346, 3760420, 2588836, 2155452]⟩,
⟨54930,105726284024,18231451833,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 149269373, 149269373, 114645005, 72921727, 72921727, 72921727, 115558353, 72921727, 72921727, 72921727, 115558353, 68224315, 53287903, 102072502, 102278864, 149460894, 177025495],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2584311, 2584311, 3423773, 5505158, 5505158, 5505158, 3394610, 5505158, 5505158, 5505158, 3394610, 5897519, 7603896, 3875107, 3866380, 2581120, 2151950]⟩,
⟨51440,104960690759,20342112560,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 150892573, 150892573, 103342815, 79840304, 79840304, 79840304, 103342815, 79840304, 79840304, 79840304, 103342815, 74697217, 47858641, 99857398, 104623493, 148805878, 176604449],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2557268, 2557268, 3821383, 5007160, 5007160, 5007160, 3821383, 5007160, 5007160, 5007160, 3821383, 5363758, 8485451, 3968788, 3772375, 2592033, 2157038]⟩,
⟨59598,105889388017,19203759480,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 129133695, 155793648, 116129342, 76108996, 76108996, 76108996, 116129342, 76108996, 76108996, 76108996, 116129342, 71206269, 53541682, 102176042, 103358994, 147657552, 177073514],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 3014346, 2475614, 3378616, 5265384, 5265384, 5265384, 3378616, 5265384, 5265384, 5265384, 3378616, 5641777, 7567656, 3870728, 3820699, 2611164, 2151370]⟩,
⟨49350,104750517591,17487929989,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 128392637, 70484481, 70484481, 70484481, 128392637, 65944070, 58992170, 101452909, 101452909, 150149087, 176199539],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 3035104, 5699261, 5699261, 5699261, 3035104, 6104584, 6848994, 3901311, 3901311, 2569655, 2161931]⟩,
⟨29424,125494463460,35603574174,0,0,0,0,[185083989, 185083989, 185083989, 185083989, 170456466, 185083989, 141437996, 141437996, 202924353, 231476010, 158532537, 129865747, 129865747, 129865747, 158532537, 129865747, 129865747, 129865747, 158532537, 121500162, 72388012, 109865224, 121576560, 151765234, 178629047],[2054577, 2054577, 2054577, 2054577, 2231326, 2054577, 2744024, 2744024, 1839006, 1603779, 2429983, 2998263, 2998263, 2998263, 2429983, 2998263, 2998263, 2998263, 2429983, 3228172, 5547663, 3590040, 3226032, 2542729, 2132574]⟩,
⟨50208,104750517591,17487922666,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 144280379, 144280379, 110813252, 70484481, 70484481, 70484481, 112141507, 70484481, 70484481, 70484481, 112141507, 65944070, 51769268, 101452909, 101452909, 149277677, 176199539],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2681578, 2681578, 3557062, 5699261, 5699261, 5699261, 3510858, 5699261, 5699261, 5699261, 3510858, 6104584, 7833230, 3901311, 3901311, 2584173, 2161931]⟩,
⟨47855,104269631308,18082674058,0,0,0,0,[114680304, 114680304, 114680304, 114680304, 114680304, 114680304, 93220149, 93220149, 148270995, 148270995, 110314690, 72433995, 72433995, 72433995, 110314690, 72433995, 72433995, 72433995, 110314690, 67768001, 50957329, 101121643, 102113577, 149179720, 176860208],[3422545, 3422545, 3422545, 3422545, 3422545, 3422545, 4261664, 4261664, 2600944, 2600944, 3574405, 5544001, 5544001, 5544001, 3574405, 5544001, 5544001, 5544001, 3574405, 5938956, 7961218, 3915320, 3873370, 2585805, 2153948]⟩,
⟨47901,105773008482,17145206234,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 141980854, 141980854, 107398223, 69361106, 69361106, 69361106, 107398223, 69361106, 69361106, 69361106, 107398223, 64893059, 49661089, 100592786, 101072209, 149023335, 175818840],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2732098, 2732098, 3675855, 5794289, 5794289, 5794289, 3675855, 5794289, 5794289, 5794289, 3675855, 6207963, 8172912, 3937687, 3917411, 2588410, 2166531]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg mn ≤ 105300372716764233 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 ![5000000000000,1490000000000,0,0] 105300372716764233 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_1_0_0 105300372716764233 ≤ 107579993247445697 := by decide +kernel
end p_11_9_1_0_0_v

namespace p_11_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,384931182],
![0,0,0,0],
![0,41444189323,2512060544,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989272887],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![293098829920,1454411836389,136090293112,1624619413],
![7394697126186,0,0,0],
![39930996589073,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828354258,105063777730,17717054016,493947478]
  | some i => match i.val with
    | 1 => ![449053924003,129214098833,17491781455,402136946]
    | 3 => ![414342921044,120959148601,19359677907,437540916]
    | 4 => ![414342920156,129214098833,17491781455,437540916]
    | 5 => ![1380180871372,104768246513,17491781455,532930303]
    | 7 => ![1510947868519,105763286668,18249948309,477101402]
    | 9 => ![1354109258888,103731871354,20655888806,544861854]
    | 10 => ![1509746511832,105744241752,18235437937,477507831]
    | 12 => ![1289632427342,104978524100,20346444570,574370206]
    | 13 => ![1520035165734,105907372244,19207942088,474028096]
    | 15 => ![1956093189654,104768246513,17491781455,498330503]
    | 16 => ![2667040796520,132511820780,36889425453,332468804]
    | 17 => ![1592771852453,104768246513,17491781455,498330503]
    | 18 => ![1612869289672,105673852309,18181817983,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129192328563,17487861343,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 65560191, 65560191, 65560191, 66759210, 65560191, 65560191, 65560191, 66759210, 61336986, 36900977, 89471470, 173368745, 145283841, 173368310],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6139443, 6139443, 6139443, 6030563, 6139443, 6139443, 6139443, 6030563, 6578541, 11067780, 4451086, 2196136, 2659532, 2196141]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 89122158, 170456466, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6111175, 11334972, 4468737, 2231326, 2661802, 2196141]⟩,
⟨67524,129192328563,17487861343,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 65560191, 65560191, 65560191, 64832874, 65560191, 65560191, 65560191, 64832874, 61336986, 36044806, 89122158, 173368745, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6139443, 6139443, 6139443, 6214145, 6139443, 6139443, 6139443, 6214145, 6578541, 11334972, 4468737, 2196136, 2661802, 2196141]⟩,
⟨52162,104750447330,17487917822,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 133269804, 133269804, 91273389, 65560191, 65560191, 65560191, 91273389, 65560191, 65560191, 65560191, 91273389, 61336986, 47796436, 93916747, 173368745, 146598328, 173368310],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2923477, 2923477, 4360034, 6139443, 6139443, 6139443, 4360034, 6139443, 6139443, 6139443, 4360034, 6578541, 8497238, 4226465, 2196136, 2630653, 2196141]⟩,
⟨53724,105745325847,18245957336,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95232712, 146945235, 146987465, 173368310],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2791286, 2791286, 4024905, 5913803, 5913803, 5913803, 4024905, 5913803, 5913803, 5913803, 4024905, 6334432, 7951041, 4164373, 2623032, 2622328, 2196141]⟩,
⟨51492,103714240524,20651514152,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93654377, 176883020, 146520744, 174285184],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5277759, 5277759, 5277759, 4433146, 5277759, 5277759, 5277759, 4433146, 5655101, 8619093, 4239722, 2153672, 2632358, 2185062]⟩,
⟨54930,105726284024,18231452036,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95220622, 174194701, 146983890, 174194266],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2793425, 2793425, 4027725, 5918122, 5918122, 5918122, 4027725, 5918122, 5918122, 5918122, 4027725, 6339002, 7955712, 4164885, 2186156, 2622388, 2186161]⟩,
⟨51440,104960690759,20342112834,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 93005518, 176539330, 146328874, 174153919],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5347944, 5347944, 5347944, 4620408, 5347944, 5347944, 5347944, 4620408, 5730667, 8924853, 4272509, 2157825, 2636573, 2186649]⟩,
⟨59598,105889388017,19203759631,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95324162, 175274831, 147014507, 174622984],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2674504, 2674504, 4003577, 5643495, 5643495, 5643495, 4003577, 5643495, 5643495, 5643495, 4003577, 6045094, 7915709, 4160506, 2173104, 2621878, 2180981]⟩,
⟨49350,104750447330,17487929754,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 129133695, 134200422, 103071429, 65560191, 65560191, 65560191, 123234467, 65560191, 65560191, 65560191, 123234467, 61336986, 62001710, 99712408, 173368745, 148312129, 173368310],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 3014346, 2903032, 3832861, 6139443, 6139443, 6139443, 3179592, 6139443, 6139443, 6139443, 3179592, 6578541, 6504929, 3974919, 2196136, 2600259, 2196141]⟩,
⟨29424,132489514813,36882508531,0,0,0,0,[202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 162689524, 162689524, 237545697, 202924353, 162689524, 129133695, 129133695, 129133695, 162689524, 129133695, 129133695, 129133695, 162689524, 120815265, 79537724, 106866988, 194913099, 150427769, 173368310],[1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 2360726, 2360726, 1553773, 1839006, 2360726, 3014346, 3014346, 3014346, 2360726, 3014346, 3014346, 3014346, 2360726, 3247357, 5028100, 3694334, 1935808, 2565012, 2196141]⟩,
⟨50208,104750447330,17487922431,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 103071429, 103071429, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 103071429, 65560191, 65560191, 65560191, 103071429, 61336986, 53040139, 96056144, 173368745, 147230957, 173368310],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3832861, 3832861, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3832861, 6139443, 6139443, 6139443, 3832861, 6578541, 7639278, 4129549, 2196136, 2618272, 2196141]⟩,
⟨47855,105655906016,18177856409,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 138829695, 138829695, 104186761, 67821704, 67821704, 67821704, 104186761, 67821704, 67821704, 67821704, 104186761, 63452819, 53535854, 96258393, 174135147, 147290763, 174134712],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2801328, 2801328, 3787567, 5934080, 5934080, 5934080, 3787567, 5934080, 5934080, 5934080, 3787567, 6355888, 7568488, 4120996, 2186875, 2617275, 2186881]⟩,
⟨54277,105045930540,17713118890,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 135711716, 135711716, 96082016, 66298495, 66298495, 66298495, 96082016, 66298495, 66298495, 66298495, 96082016, 62027731, 49933656, 94788719, 173618948, 146856174, 173618513],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2869829, 2869829, 4128455, 6072399, 6072399, 6072399, 4128455, 6072399, 6072399, 6072399, 4128455, 6502257, 8125705, 4183151, 2193113, 2624989, 2193118]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg mn ≤ 104428272812007956 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 ![5000000000000,1490000000000,0,0] 104428272812007956 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_8_0_0 104428272812007956 ≤ 106753928173119066 := by decide +kernel
end p_11_9_8_0_0_v

namespace p_11_9_9_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,29496277839,0,384931182],
![0,0,0,0],
![0,41444189323,2512060544,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,989272887],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,10990757955,0,272074489],
![0,0,0,0],
![293098829920,1453399468493,136429562511,1623687336],
![7404337962909,0,0,0],
![39921355752350,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707580852,105780614409,17152512104,537446707]
  | some i => match i.val with
    | 1 => ![449053924003,130713463176,17152512104,402136946]
    | 3 => ![414342921044,120959148601,19359677907,437540916]
    | 4 => ![414342920156,130713463176,17152512104,437540916]
    | 5 => ![1380180865694,105780614409,17152512104,537446521]
    | 7 => ![1510947868519,105763286668,18249948309,477101402]
    | 9 => ![1354109258888,103731871354,20655888920,541382175]
    | 10 => ![1509746511832,105744241752,18235438051,477507738]
    | 12 => ![1289632427342,104978524100,20346444685,570890526]
    | 13 => ![1520035165734,105907372244,19207942178,474028096]
    | 15 => ![1680334526574,104768438232,17491781491,498330503]
    | 16 => ![2504272255352,132511820780,32822009309,332468804]
    | 17 => ![1448177636696,104768438232,17491781491,498330630]
    | 18 => ![1421343877013,104342608084,17850250251,510611520]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,130691449342,17148647104,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 97476240, 97476240, 66759210, 64448275, 64448275, 64448275, 66759210, 64448275, 64448275, 64448275, 66759210, 60296697, 36900977, 89568490, 173368745, 145283841, 173368310],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 4069491, 4069491, 6030563, 6253646, 6253646, 6253646, 6030563, 6253646, 6253646, 6253646, 6030563, 6698529, 11067780, 4446183, 2196136, 2659532, 2196141]⟩,
⟨67524,120938719300,19355454366,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 68878715, 68878715, 68878715, 64832874, 68878715, 68878715, 68878715, 64832874, 65871487, 36044806, 89219178, 175820175, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 5838094, 5838094, 5838094, 6214145, 5838094, 5838094, 5838094, 6214145, 6111175, 11334972, 4463834, 2166515, 2661802, 2196141]⟩,
⟨67524,130691449342,17148647104,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 94663565, 94663565, 64832874, 64448275, 64448275, 64448275, 64832874, 64448275, 64448275, 64448275, 64832874, 60296697, 36044806, 89219178, 173368745, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 4188728, 4188728, 6214145, 6253646, 6253646, 6253646, 6214145, 6253646, 6253646, 6253646, 6214145, 6698529, 11334972, 4463834, 2196136, 2661802, 2196141]⟩,
⟨52162,105762650773,17148703583,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 131924353, 131924353, 91273389, 64448275, 64448275, 64448275, 91273389, 64448275, 64448275, 64448275, 91273389, 60296697, 47796436, 94013767, 173368745, 146598328, 173368310],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2953036, 2953036, 4360034, 6253646, 6253646, 6253646, 4360034, 6253646, 6253646, 6253646, 4360034, 6698529, 8497238, 4221562, 2196136, 2630653, 2196141]⟩,
⟨53724,105745325847,18245957336,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 139286764, 139286764, 98530483, 68044994, 68044994, 68044994, 98530483, 68044994, 68044994, 68044994, 98530483, 63661725, 51021891, 95329732, 174587633, 146987465, 174587198],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2791286, 2791286, 4024905, 5913803, 5913803, 5913803, 4024905, 5913803, 5913803, 5913803, 4024905, 6334432, 7951041, 4160270, 2181408, 2622328, 2181413]⟩,
⟨51492,103714240524,20651514266,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 131157188, 131157188, 89826508, 75930181, 75930181, 75930181, 89826508, 75930181, 75930181, 75930181, 89826508, 71038971, 47153362, 93751397, 177259836, 146520744, 174285184],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2969891, 2969891, 4433146, 5277759, 5277759, 5277759, 4433146, 5277759, 5277759, 5277759, 4433146, 5655101, 8619093, 4234820, 2149119, 2632358, 2185062]⟩,
⟨54930,105726284024,18231452150,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 139189416, 139189416, 98463812, 67997437, 67997437, 67997437, 98463812, 67997437, 67997437, 67997437, 98463812, 63617232, 50992258, 95317642, 174571517, 146983890, 174571082],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2793425, 2793425, 4027725, 5918122, 5918122, 5918122, 4027725, 5918122, 5918122, 5918122, 4027725, 6339002, 7955712, 4160782, 2181603, 2622388, 2181608]⟩,
⟨51440,104960690759,20342112948,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 125932548, 125932548, 86248273, 74916014, 74916014, 74916014, 86248273, 74916014, 74916014, 74916014, 86248273, 70090133, 45562996, 93102538, 176916146, 146328874, 174153919],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 3104015, 3104015, 4620408, 5347944, 5347944, 5347944, 4620408, 5347944, 5347944, 5347944, 4620408, 5730667, 8924853, 4267607, 2153272, 2636573, 2186649]⟩,
⟨59598,105889388017,19203759721,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 144602370, 144602370, 99034800, 71184706, 71184706, 71184706, 99034800, 71184706, 71184706, 71184706, 99034800, 66599186, 51246037, 95421182, 175651647, 147014507, 174622984],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2674504, 2674504, 4003577, 5643495, 5643495, 5643495, 4003577, 5643495, 5643495, 5643495, 4003577, 6045094, 7915709, 4156403, 2168551, 2621878, 2180981]⟩,
⟨49350,104750639018,17487929790,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 134200422, 134200422, 103071429, 65560191, 65560191, 65560191, 107930847, 65560191, 65560191, 65560191, 107930847, 61336986, 55199933, 97034346, 173745561, 147491526, 173745126],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2903032, 2903032, 3832861, 6139443, 6139443, 6139443, 3657328, 6139443, 6139443, 6139443, 3657328, 6578541, 7330853, 4088179, 2191583, 2613931, 2191588]⟩,
⟨29424,132489514813,32815753115,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 153656446, 153656446, 224356349, 202924353, 153656446, 115803216, 115803216, 115803216, 153656446, 115803216, 115803216, 115803216, 153656446, 108343497, 75522923, 105325996, 146945235, 149943402, 176626742],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2511221, 2511221, 1662435, 1839006, 2511221, 3387751, 3387751, 3387751, 2511221, 3387751, 3387751, 3387751, 2511221, 3642974, 5305943, 3747938, 2623032, 2573081, 2156769]⟩,
⟨50208,104750639018,17487922467,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 134200422, 134200422, 95046966, 65560191, 65560191, 65560191, 95046966, 65560191, 65560191, 65560191, 95046966, 61336986, 49473623, 94698049, 146945235, 146800673, 173745126],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2903032, 2903032, 4172229, 6139443, 6139443, 6139443, 4172229, 6139443, 6139443, 6139443, 4172229, 6578541, 8205380, 4186985, 2623032, 2626208, 2191588]⟩,
⟨47855,104324878044,17846342538,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 93557789, 93557789, 136605294, 136605294, 93557789, 66735030, 66735030, 66735030, 93557789, 66735030, 66735030, 66735030, 93557789, 62436145, 48811750, 94428009, 174143701, 146720821, 174143266],[3405396, 3405396, 3405396, 3405396, 3405396, 3405396, 4244603, 4244603, 2850197, 2850197, 4244603, 6032758, 6032758, 6032758, 4244603, 6032758, 6032758, 6032758, 4244603, 6460309, 8320012, 4200630, 2186772, 2627962, 2186777]⟩,
⟨47901,105762650773,17148702167,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 131853918, 131853918, 90303682, 64448275, 64448275, 64448275, 90303682, 64448275, 64448275, 64448275, 90303682, 60296697, 47365444, 93837926, 173368745, 146546331, 173368310],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2954584, 2954584, 4409034, 6253646, 6253646, 6253646, 4409034, 6253646, 6253646, 6253646, 4409034, 6698529, 8578906, 4230447, 2196136, 2631796, 2196141]⟩]  -- adjusted tangent
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg mn ≤ 103132882358344200 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 ![5000000000000,1490000000000,0,0] 103132882358344200 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_11_9_9_0_0 103132882358344200 ≤ 105412502889025664 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11418954594,0,228611133],
![0,0,0,0],
![831607113669,106800147744,4547768020,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,930511576],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237566247],
![0,0,0,0],
![0,488018088486,74666973015,1407893033],
![8417941703497,0,0,0],
![39466116065529,0,0,0],
![0,914141142394,60850312033,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619338475,21601405504,458842071]
  | some i => match i.val with
    | 1 => ![449053911388,125927590563,18235437687,402136946]
    | 3 => ![414342921612,119539154198,19680985394,437540780]
    | 4 => ![414342921612,125927590563,18235437687,437540780]
    | 5 => ![1380180881538,105744352252,18235437687,524693522]
    | 7 => ![1510947868519,105763286668,18249948722,477101402]
    | 9 => ![1354109254774,105783118606,20655888575,535643274]
    | 10 => ![1509746511832,105744352252,18235437687,477508305]
    | 12 => ![1289632431385,106399564642,20346444352,562722740]
    | 13 => ![1520035165734,105907372244,19207941956,474028096]
    | 15 => ![2428143878270,105744352252,18235437687,477508305]
    | 16 => ![3438299356306,135842789992,44529793275,332468804]
    | 17 => ![2176743602093,105744352252,18235437687,477508305]
    | 18 => ![2117304008824,108275414975,19911271905,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231396772,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 143430426, 143430426, 117392359, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 108234743, 147760845, 175818840],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2700251, 2700251, 3343237, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 3855911, 3646757, 2609444, 2166531]⟩,
⟨67524,119518955566,19676709658,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 109840268, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3590908, 2611164, 2166531]⟩,
⟨67524,125906354167,18231396772,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 140617750, 140617750, 117392359, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 108234743, 147657552, 175818840],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2762045, 2762045, 3343237, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3646757, 2611164, 2166531]⟩,
⟨52162,105726394506,18231453250,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54555276, 106971673, 108234743, 149075332, 175818840],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7422912, 3690693, 3646757, 2587544, 2166531]⟩,
⟨53724,105745325847,18245957749,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 152943790, 152943790, 117467126, 74716755, 74716755, 74716755, 140670509, 74716755, 74716755, 74716755, 140670509, 69903713, 57780730, 108250860, 108250860, 149464469, 175834957],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2523094, 2523094, 3341143, 5362202, 5362202, 5362202, 2760886, 5362202, 5362202, 5362202, 2760886, 5745513, 6996672, 3646196, 3646196, 2581061, 2166336]⟩,
⟨51492,105765154563,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 169084609, 169084609, 129863941, 82335163, 82335163, 82335163, 150616703, 82335163, 82335163, 82335163, 150616703, 77280958, 53912201, 106709303, 110923062, 148997748, 176735714],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2254182, 2254182, 2998303, 4853243, 4853243, 4853243, 2561864, 4853243, 4853243, 4853243, 2561864, 5184279, 7514745, 3699820, 3553242, 2588836, 2155452]⟩,
⟨54930,105726394506,18231451786,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 57751098, 108234743, 108234743, 149460894, 175818840],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7000486, 3646757, 3646757, 2581120, 2166531]⟩,
⟨51440,106381500461,20342112616,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 167008629, 167008629, 128269503, 79906343, 79906343, 79906343, 146173634, 79906343, 79906343, 79906343, 146173634, 76332121, 52321836, 106060444, 110579372, 148805878, 176604449],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2288768, 2288768, 3038554, 5002590, 5002590, 5002590, 2639984, 5002590, 5002590, 5002590, 2639984, 5249943, 7746128, 3722390, 3565198, 2592033, 2157038]⟩,
⟨59598,105889388017,19203759499,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 159370717, 159370717, 122403271, 77856467, 77856467, 77856467, 146581695, 77856467, 77856467, 77856467, 146581695, 72841173, 58004877, 108379088, 109314873, 149491511, 176898970],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2416019, 2416019, 3202875, 5144451, 5144451, 5144451, 2631019, 5144451, 5144451, 5144451, 2631019, 5511573, 6967823, 3641735, 3609184, 2580610, 2153479]⟩,
⟨49350,105726394506,18231465183,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 107634735, 107634735, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 80404006, 108234743, 108234743, 152193863, 175818840],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3667628, 3667628, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 4968150, 3646757, 3646757, 2535588, 2166531]⟩,
⟨29424,135819942929,44521635219,0,0,0,0,[202924353, 210501909, 202924353, 202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 202924353, 160845866, 160845866, 160845866, 202924353, 160845866, 160845866, 160845866, 250671240, 150484629, 105320187, 127683430, 137439059, 155199886, 180978810],[1839006, 1776577, 1839006, 1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1839006, 2391442, 2391442, 2391442, 1839006, 2391442, 2391442, 2391442, 1445636, 2564064, 3748140, 3054970, 2831880, 2485506, 2104181]⟩,
⟨50208,105726394506,18231457859,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 107634735, 107634735, 152846442, 152846442, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 74203045, 108234743, 108234743, 151445745, 175818840],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3667628, 3667628, 2524716, 2524716, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 5403114, 3646757, 3646757, 2548052, 2166531]⟩,
⟨47855,108257046072,19907029391,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 164089171, 164089171, 126027239, 80161548, 80161548, 80161548, 150921508, 80161548, 80161548, 80161548, 150921508, 74997767, 72736926, 110096040, 110096040, 151268865, 177680136],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190080, 3190080, 2337408, 2337408, 3101362, 4984929, 4984929, 4984929, 2556786, 4984929, 4984929, 4984929, 2556786, 5342286, 5519876, 3582011, 3582011, 2550999, 2144040]⟩,
⟨60285,106601238593,21596807839,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 170456466, 175427832, 134735798, 85700763, 85700763, 85700763, 161350277, 85700763, 85700763, 85700763, 161350277, 80180162, 59112479, 108830983, 111973218, 149625138, 177164933],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3660513, 3660513, 2231326, 2171255, 2891270, 4652986, 4652986, 4652986, 2383039, 4652986, 4652986, 4652986, 2383039, 4983641, 6835117, 3626016, 3516712, 2578384, 2150265]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg mn ≤ 109694608499930503 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 ![5000000000000,1490000000000,0,0] 109694608499930503 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_0_0_0_0 109694608499930503 ≤ 112087524868147962 := by decide +kernel
end p_15_0_0_0_0_v

namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78395281212,0,0,540810104],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250922388779,34360546060,0,304015246],
![0,0,0,0],
![221562033997,55173072536,2667074152,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1132569253],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964954,0,288605508],
![0,0,0,0],
![496111202867,1451241897505,137222931002,1507997373],
![7560774872625,0,0,0],
![39764918842634,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![854236471123,88891051614,16204129937,552235238]
  | some i => match i.val with
    | 1 => ![449053924003,134904735076,16204129880,402136946]
    | 3 => ![414342927746,124608119506,18534001976,437540819]
    | 4 => ![414342927746,133929977644,16424693594,437540819]
    | 5 => ![763265961356,93288636525,16204129937,626972403]
    | 7 => ![854236471123,96864446208,16204129937,552235238]
    | 9 => ![749996638656,91189164215,16204129937,640373196]
    | 10 => ![822792715215,88231282214,18116688949,574050227]
    | 12 => ![725767123920,93828524285,16355344201,664935211]
    | 13 => ![850367923693,115439994904,17193198106,554735543]
    | 15 => ![1047079185496,90667136724,17655244122,493753271]
    | 16 => ![1459259391542,115256489701,27124462999,313511094]
    | 17 => ![880734400289,88228984828,16370943066,535109144]
    | 18 => ![841796046178,87577912669,16843950787,560275781]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134882040395,16200418939,140361184,2767682,103142248,3829866,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 53637224, 53637224, 124692537, 124692537, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 91142784, 173368745, 145283841, 173368310],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7554012, 7554012, 3138749, 3138749, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4366634, 2196136, 2659532, 2196141]⟩,
⟨67524,124587097450,18529912561,129511539,3006045,95169554,4167044,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 90793472, 175956461, 145180548, 173368310],[6566099, 6566099, 6566099, 6566099, 6566099, 6566099, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4384285, 2164868, 2661802, 2196141]⟩,
⟨67524,133907441307,16420946824,129511539,3006045,95169554,4167044,[61444855, 61444855, 61444855, 61444855, 61444855, 61444855, 51245306, 51245306, 120364048, 120364048, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 90793472, 173613718, 145180548, 173368310],[6566099, 6566099, 6566099, 6566099, 6566099, 6566099, 7915824, 7915824, 3259996, 3259996, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4384285, 2193176, 2661802, 2196141]⟩,
⟨52162,93272702139,16200475475,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69887249, 69887249, 126601882, 126601882, 85154986, 61848103, 61848103, 61848103, 85154986, 61848103, 61848103, 61848103, 85154986, 57864020, 42717560, 93515912, 173368745, 145985585, 173368310],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5746824, 5746824, 3085266, 3085266, 4685460, 6520706, 6520706, 6520706, 4685460, 6520706, 6520706, 6520706, 4685460, 6985952, 9534048, 4246719, 2196136, 2644115, 2196141]⟩,
⟨53724,96847930952,16200471296,0,0,0,0,[106523985, 106523985, 106523985, 106523985, 106523985, 106523985, 76155985, 76155985, 126601882, 126601882, 91423722, 61848103, 61848103, 61848103, 91423722, 61848103, 61848103, 61848103, 91423722, 57864020, 44961410, 94431389, 173368745, 146256295, 173368310],[3706266, 3706266, 3706266, 3706266, 3706266, 3706266, 5262132, 5262132, 3085266, 3085266, 4352438, 6520706, 6520706, 6520706, 4352438, 6520706, 6520706, 6520706, 4352438, 6985952, 9049090, 4200460, 2196136, 2638168, 2196141]⟩,
⟨51492,91173570876,16200478446,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68972866, 68972866, 126601882, 126601882, 84240603, 61848103, 61848103, 61848103, 84240603, 61848103, 61848103, 61848103, 84240603, 57864020, 42390263, 93382377, 173368745, 145946098, 173368310],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5829545, 5829545, 3085266, 3085266, 4739867, 6520706, 6520706, 6520706, 4739867, 6520706, 6520706, 6520706, 4739867, 6985952, 9607452, 4253466, 2196136, 2644983, 2196141]⟩,
⟨54930,88216169365,18112722339,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73989200, 73989200, 139432737, 139432737, 89256937, 68116291, 68116291, 68116291, 89256937, 68116291, 68116291, 68116291, 89256937, 63728429, 44185825, 94114955, 175492964, 146162725, 174040251],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5420144, 5420144, 2788079, 2788079, 4461926, 5907329, 5907329, 5907329, 4461926, 5907329, 5907329, 5907329, 4461926, 6327581, 9209260, 4216449, 2170468, 2640223, 2188022]⟩,
⟨51440,93812502197,16351660796,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67303221, 67303221, 127616338, 127616338, 82570959, 62343689, 62343689, 62343689, 82570959, 62343689, 62343689, 62343689, 82570959, 58327682, 41792625, 93138545, 173536694, 145873996, 173536259],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5981162, 5981162, 3056850, 3056850, 4839213, 6469805, 6469805, 6469805, 4839213, 6469805, 6469805, 6469805, 4839213, 6926276, 9748875, 4265787, 2194107, 2646567, 2194112]⟩,
⟨59598,115420462157,17189342932,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75889405, 75889405, 133237279, 133237279, 91157142, 65089658, 65089658, 65089658, 91157142, 65089658, 65089658, 65089658, 91157142, 60896763, 44865990, 94392458, 174467272, 146244783, 174096390],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5280581, 5280581, 2924192, 2924192, 4365908, 6187771, 6187771, 6187771, 4365908, 6187771, 6187771, 6187771, 4365908, 6629316, 9068796, 4202427, 2182862, 2638421, 2187344]⟩,
⟨49350,90651628185,17651365867,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 89444686, 89444686, 136337025, 136337025, 104712424, 66603959, 66603959, 66603959, 104712424, 66603959, 66603959, 66603959, 104712424, 62313518, 49718009, 96372050, 174980452, 146830157, 174496864],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 4452439, 4452439, 2856091, 2856091, 3769282, 6044661, 6044661, 6044661, 3769282, 6044661, 6044661, 6044661, 3769282, 6472904, 8163053, 4116189, 2176661, 2625560, 2182505]⟩,
⟨29424,115236986763,27119132339,0,0,0,0,[181970822, 181970822, 181970822, 181970822, 181970822, 181970822, 117847826, 117847826, 199863520, 199863520, 133115563, 97638214, 97638214, 97638214, 133115563, 97638214, 97638214, 97638214, 133115563, 91348634, 59884715, 100520001, 185497616, 148056724, 175336001],[2092194, 2092194, 2092194, 2092194, 2092194, 2092194, 3330479, 3330479, 1875991, 1875991, 2926866, 4062641, 4062641, 4062641, 2926866, 4062641, 4062641, 4062641, 2926866, 4356232, 6746047, 3940765, 2049579, 2604514, 2172365]⟩,
⟨50208,88213872352,16367266115,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 77981940, 77981940, 127720987, 127720987, 93249677, 62394813, 62394813, 62394813, 93249677, 62394813, 62394813, 62394813, 93249677, 58375513, 45614998, 94698049, 173554019, 146335148, 173553584],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 5135768, 5135768, 3053918, 3053918, 4260172, 6464554, 6464554, 6464554, 4260172, 6464554, 6464554, 6464554, 4260172, 6920120, 8914114, 4186985, 2193897, 2636435, 2193903]⟩,
⟨47855,87562905956,16840206542,0,0,0,0,[104972636, 104972636, 104972636, 104972636, 104972636, 104972636, 75298711, 75298711, 130894270, 130894270, 90566448, 63945040, 63945040, 63945040, 90566448, 63945040, 63945040, 63945040, 90566448, 59825879, 44654555, 94306194, 174079374, 146219275, 174078939],[3760230, 3760230, 3760230, 3760230, 3760230, 3760230, 5321459, 5321459, 2975667, 2975667, 4395756, 6305333, 6305333, 6305333, 4395756, 6305333, 6305333, 6305333, 4395756, 6752833, 9112460, 4206786, 2187549, 2638981, 2187555]⟩,
⟨47901,88875831590,16200474059,0,0,0,0,[106523985, 106523985, 106523985, 106523985, 106523985, 106523985, 76155985, 76155985, 126601882, 126601882, 91423722, 61848103, 61848103, 61848103, 91423722, 61848103, 61848103, 61848103, 91423722, 57864020, 44961410, 94431389, 173368745, 146256295, 173368310],[3706266, 3706266, 3706266, 3706266, 3706266, 3706266, 5262132, 5262132, 3085266, 3085266, 4352438, 6520706, 6520706, 6520706, 4352438, 6520706, 6520706, 6520706, 4352438, 6985952, 9049090, 4200460, 2196136, 2638168, 2196141]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg mn ≤ 96929443114928200 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 ![5000000000000,1490000000000,0,0] 96929443114928200 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_11_0_0 96929443114928200 ≤ 99209063645609664 := by decide +kernel
end p_15_11_11_0_0_v

namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![547110984531,81654735839,5197652388,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,915679928],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7483823171,0,254730303],
![0,0,0,0],
![204810551498,515525512489,68753780377,1556881864],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,908159216178,68442862035,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1067025257580,96614138182,15906196019,565644300]
  | some i => match i.val with
    | 1 => ![449053924003,136221421964,15906195911,402136946]
    | 3 => ![414342916038,125827002353,18258198541,437540901]
    | 4 => ![414342916038,136221421964,15906195911,437540901]
    | 5 => ![1066035433505,96614138182,15906196019,566251720]
    | 7 => ![1159060988743,96861310114,16829097205,519178512]
    | 9 => ![1046604164656,94996319663,17796694049,578179003]
    | 10 => ![1158657813155,96854076810,16823242522,519381792]
    | 12 => ![1003826429521,96203810832,17362629122,604436555]
    | 13 => ![1180055716111,115720409798,17133931632,511136509]
    | 15 => ![1379470460158,95982527864,16117920682,543907761]
    | 16 => ![1851152623238,119265655753,29618924724,314715238]
    | 17 => ![1128956791031,95982527864,16117920661,543907761]
    | 18 => ![1094466308416,95702014031,16646191163,551789981]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,136198513394,15902533368,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 134842460, 134842460, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 62932205, 62932205, 95391791, 62932205, 39196622, 96323350, 99801936, 147760845, 175818840],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2888926, 2888926, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 6409360, 6409360, 4157646, 6409360, 10405782, 4118248, 3971133, 2609444, 2166531]⟩,
⟨67524,125805782297,18254153929,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 102414232, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4133021, 3860655, 2611164, 2166531]⟩,
⟨67524,136198513394,15902533368,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 131461329, 131461329, 92999873, 61354200, 61354200, 58649697, 92999873, 61354200, 61354200, 61354200, 92999873, 61354200, 38340451, 95974038, 99801936, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2963209, 2963209, 4272795, 6576555, 6576555, 6888495, 4272795, 6576555, 6576555, 6576555, 4272795, 6576555, 10645157, 4133021, 3971133, 2611164, 2166531]⟩,
⟨52162,96597663586,15902589954,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 141580089, 141580089, 108739325, 69165316, 69165316, 69165316, 118860066, 69165316, 69165316, 69165316, 118860066, 64709882, 47596927, 99750621, 99801936, 148774303, 175818840],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2740903, 2740903, 3629205, 5812069, 5812069, 5812069, 3302125, 5812069, 5812069, 5812069, 3302125, 6226777, 8535043, 3973303, 3971133, 2592559, 2166531]⟩,
⟨53724,96844795367,16825337041,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 147771589, 147771589, 113494652, 72190016, 72190016, 72190016, 125270416, 72190016, 72190016, 72190016, 125270416, 67539739, 49891467, 100686778, 100826974, 149051129, 176772234],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2609265, 2609265, 3463789, 5563432, 5563432, 5563432, 3122562, 5563432, 5563432, 5563432, 3122562, 5959684, 8133011, 3933712, 3927783, 2587947, 2155011]⟩,
⟨51492,94980107873,17792783855,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 154262943, 154262943, 117521059, 75361202, 75361202, 75361202, 117521059, 75361202, 75361202, 75361202, 117521059, 70506646, 47117639, 99555074, 101901653, 148716479, 176543289],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2501116, 2501116, 3339632, 5317135, 5317135, 5317135, 3339632, 5317135, 5317135, 5317135, 3339632, 5697495, 8625862, 3981573, 3882333, 2593522, 2157777]⟩,
⟨54930,96837563238,16819486024,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 147732313, 147732313, 113464486, 72170829, 72170829, 72170829, 125242631, 72170829, 72170829, 72170829, 125242631, 67521787, 49881522, 100682721, 100820471, 149049929, 176771413],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2609919, 2609919, 3464838, 5564960, 5564960, 5564960, 3123340, 5564960, 5564960, 5564960, 3123340, 5961314, 8134734, 3933883, 3928058, 2587967, 2155021]⟩,
⟨51440,96187402892,17358782089,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 151350916, 151350916, 114573263, 73938605, 73938605, 73938605, 114573263, 73938605, 73938605, 73938605, 114573263, 69175689, 46062496, 99124583, 101419551, 148589181, 176456200],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2549632, 2549632, 3426269, 5424174, 5424174, 5424174, 3426269, 5424174, 5424174, 5424174, 3426269, 5811127, 8825800, 3999780, 3902721, 2595643, 2158829]⟩,
⟨59598,115700831499,17130086085,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 149816645, 149816645, 115065339, 73189076, 73189076, 73189076, 126717152, 73189076, 73189076, 73189076, 126717152, 68474442, 50409317, 100898057, 101165544, 149113605, 176814976],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2575193, 2575193, 3409152, 5483866, 5483866, 5483866, 3082037, 5483866, 5483866, 5483866, 3082037, 5874806, 8047603, 3924776, 3913464, 2586906, 2154494]⟩,
⟨49350,95966155871,16114292156,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 131525120, 69859219, 69859219, 69859219, 131525120, 65359085, 55328019, 100037092, 100037092, 149707024, 176053996],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3985864, 3985864, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 2961807, 5749057, 5749057, 5749057, 2961807, 6160099, 7312562, 3961188, 3961188, 2577019, 2163689]⟩,
⟨29424,119245501549,29613188853,0,0,0,0,[180317223, 180317223, 180317223, 180317223, 180317223, 180317223, 135260962, 135260962, 202924353, 202924353, 172962127, 114107177, 114107177, 114107177, 172962127, 114107177, 114107177, 114107177, 172962127, 106756715, 66962384, 107651602, 115032234, 151110657, 178181228],[2112175, 2112175, 2112175, 2112175, 2112175, 2112175, 2879732, 2879732, 1839006, 1839006, 2201049, 3442482, 3442482, 3442482, 2201049, 3442482, 3442482, 3442482, 2201049, 3698170, 6012113, 3667041, 3410303, 2553634, 2137985]⟩,
⟨50208,95966155871,16114284812,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 143000495, 143000495, 109830255, 69859219, 69859219, 69859219, 123195946, 69859219, 69859219, 69859219, 123195946, 65359085, 49148926, 100037092, 100037092, 148961545, 176053996],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4665242, 4665242, 2709697, 2709697, 3591256, 5749057, 5749057, 5749057, 3180671, 5749057, 5749057, 5749057, 3180671, 6160099, 8261615, 3961188, 3961188, 2589439, 2163689]⟩,
⟨47855,95685687605,16642479043,0,0,0,0,[106609864, 106609864, 106609864, 106609864, 106609864, 106609864, 83118061, 83118061, 146544520, 146544520, 112552212, 71590563, 71590563, 71590563, 120819226, 71590563, 71590563, 71590563, 120819226, 66978901, 48298195, 100036733, 100623826, 148858908, 176640729],[3703279, 3703279, 3703279, 3703279, 3703279, 3703279, 4806660, 4806660, 2631836, 2631836, 3496572, 5611172, 5611172, 5611172, 3247246, 5611172, 5611172, 5611172, 3247246, 6010613, 8408957, 3961203, 3936374, 2591149, 2156600]⟩,
⟨47901,96597663586,15902588539,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 81227109, 81227109, 141580089, 141580089, 108739325, 69165316, 69165316, 69165316, 118928274, 69165316, 69165316, 69165316, 118928274, 64709882, 47621342, 99760582, 99801936, 148777249, 175818840],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 4919174, 4919174, 2740903, 2740903, 3629205, 5812069, 5812069, 5812069, 3300214, 5812069, 5812069, 5812069, 3300214, 6226777, 8530416, 3972882, 3971133, 2592510, 2166531]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg mn ≤ 101552086145395348 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 ![5000000000000,1490000000000,0,0] 101552086145395348 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_1_0_0 101552086145395348 ≤ 103831706676076812 := by decide +kernel
end p_15_11_1_0_0_v

namespace p_15_11_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![162739958828,55818301660,2214774746,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1158432145],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964953,0,284270508],
![0,0,0,0],
![496111202867,1451739661937,137056117890,1512535942],
![7480468011248,0,0,0],
![39845225704011,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944216795,104876255304,17640266305,530344363]
  | some i => match i.val with
    | 1 => ![449053924003,132168634402,16823242397,402136946]
    | 3 => ![414342921106,122075257509,19107126188,437540901]
    | 4 => ![414342921106,132168634402,16823242397,437540901]
    | 5 => ![1066035403761,96854258425,16823242397,566251720]
    | 7 => ![1159061017367,96861310114,16829097259,519178491]
    | 9 => ![1046604164656,94996257230,17796694102,578179003]
    | 10 => ![1158657778299,96854258425,16823242489,519381988]
    | 12 => ![1003826274804,96203810832,17362629207,604436555]
    | 13 => ![1180055721529,97238104648,21040212026,511136488]
    | 15 => ![1661196158713,96854258425,16823242489,519381988]
    | 16 => ![1934999247524,122673203375,37186711332,332468804]
    | 17 => ![1380696968370,96854258425,16823242489,519381988]
    | 18 => ![1346749622378,97754648168,17446589274,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384185,16819430885,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 97401615, 97401615, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 90334620, 173368745, 145283841, 173368310],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 4072647, 4072647, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4407471, 2196136, 2659532, 2196141]⟩,
⟨67524,122054646902,19102943672,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89985308, 175905383, 145180548, 173368310],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4425122, 2165485, 2661802, 2196141]⟩,
⟨67524,132146384185,16819430885,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 94020484, 94020484, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89985308, 173368745, 145180548, 173368310],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 4221223, 4221223, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4425122, 2196136, 2661802, 2196141]⟩,
⟨52162,96837744824,16819487364,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 127720972, 127720972, 92373236, 62394813, 62394813, 62394813, 92373236, 62394813, 62394813, 62394813, 92373236, 58375513, 45301282, 93761891, 173368745, 146297299, 173368310],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 3053919, 3053919, 4304459, 6464554, 6464554, 6464554, 4304459, 6464554, 6464554, 6464554, 4304459, 6920120, 8978901, 4234290, 2196136, 2637267, 2196141]⟩,
⟨53724,96844795367,16825337095,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 127760248, 127760248, 98125117, 62414001, 62414001, 62414001, 98783586, 62414001, 62414001, 62414001, 98783586, 58393464, 47595822, 94698049, 173375248, 146574125, 173374812],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 3052818, 3052818, 4042049, 6462583, 6462583, 6462583, 4014201, 6462583, 6462583, 6462583, 4014201, 6918049, 8535252, 4186985, 2196058, 2631185, 2196063]⟩,
⟨51492,94980045451,17792783908,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 128682765, 128682765, 91034230, 65585187, 65585187, 65585187, 91034230, 65585187, 65585187, 65585187, 91034230, 61360372, 44821994, 93566345, 170456466, 146239475, 174092759],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 3026977, 3026977, 4372119, 6137174, 6137174, 6137174, 4372119, 6137174, 6137174, 6137174, 4372119, 6575843, 9077882, 4244171, 2231326, 2638537, 2187388]⟩,
⟨54930,96837744824,16819485991,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 98755801, 62394813, 62394813, 62394813, 98755801, 58375513, 47585877, 94693991, 173368745, 146572925, 173368310],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 4015376, 6464554, 6464554, 6464554, 4015376, 6920120, 8537136, 4187190, 2196136, 2631211, 2196141]⟩,
⟨51440,96187402892,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 124515865, 124515865, 88086434, 64162590, 64162590, 64162590, 88086434, 64162590, 64162590, 64162590, 88086434, 60029414, 43766851, 93135853, 173967825, 146112177, 173967390],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 3143698, 3143698, 4521072, 6282989, 6282989, 6282989, 4521072, 6282989, 6282989, 6282989, 4521072, 6729357, 9298719, 4265923, 2188897, 2641334, 2188902]⟩,
⟨59598,97221528693,21035731926,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 141682037, 141682037, 100230323, 76215436, 76215436, 76215436, 100230323, 76215436, 76215436, 76215436, 100230323, 71305850, 48113672, 94909328, 178052401, 146636601, 174364446],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2738663, 2738663, 3953016, 5258018, 5258018, 5258018, 3953016, 5258018, 5258018, 5258018, 3953016, 5633847, 8440916, 4178050, 2139542, 2629813, 2184105]⟩,
⟨49350,96837744824,16819499389,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 59981333, 99751257, 173368745, 148068380, 173368310],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 6734903, 3973276, 2196136, 2604320, 2196141]⟩,
⟨29424,122652495635,37179746118,0,0,0,0,[188484555, 188484555, 170456466, 188484555, 170456466, 170456466, 141038789, 141038789, 170456466, 202924353, 152253124, 129133695, 129133695, 129133695, 152253124, 129133695, 129133695, 129133695, 152253124, 120815265, 66734872, 102506658, 195985811, 148883164, 175901397],[2013487, 2013487, 2231326, 2013487, 2231326, 2231326, 2752795, 2752795, 2231326, 1839006, 2534601, 3014346, 3014346, 3014346, 2534601, 3014346, 3014346, 3014346, 2534601, 3247357, 6032773, 3856746, 1922846, 2590745, 2165533]⟩,
⟨50208,96837744824,16819492065,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 127720972, 127720972, 98094952, 62394813, 62394813, 62394813, 114056408, 62394813, 62394813, 62394813, 114056408, 58375513, 53062623, 96928468, 173368745, 147233670, 173368310],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3842561, 3842561, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3444248, 6464554, 6464554, 6464554, 3444248, 6920120, 7636067, 4092657, 2196136, 2618226, 2196141]⟩,
⟨47855,97737988304,17442747133,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 131902840, 131902840, 101306798, 64437758, 64437758, 64437758, 111717123, 64437758, 64437758, 64437758, 111717123, 60286857, 52225292, 96586842, 174061077, 147132649, 174060641],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 3941493, 3941493, 2953509, 2953509, 3907490, 6254727, 6254727, 6254727, 3525621, 6254727, 6254727, 6254727, 3525621, 6699663, 7761346, 4107105, 2187770, 2619910, 2187776]⟩,
⟨54277,104858438576,17636343654,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 133202168, 133202168, 97259525, 65072512, 65072512, 65072512, 97259525, 65072512, 65072512, 65072512, 97259525, 60880722, 47050296, 94475477, 174276188, 146508310, 174275752],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4632492, 4632492, 2924963, 2924963, 4078656, 6189532, 6189532, 6189532, 4078656, 6189532, 6189532, 6189532, 4078656, 6631167, 8638623, 4198232, 2185171, 2632631, 2185176]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg mn ≤ 100636668173841909 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 ![5000000000000,1490000000000,0,0] 100636668173841909 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_11_8_0_0 100636668173841909 ≤ 102962323534953019 := by decide +kernel
end p_15_11_8_0_0_v

namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,6250806593,0,277326057],
![0,0,0,0],
![334920521863,86348048634,1535308470,23708337],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1263589817],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12606656504,0,303849871],
![0,0,0,0],
![638476401635,1447328930578,138304440977,1364713297],
![7555973574769,0,0,0],
![39769720140490,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![854991859161,88725363712,16254385700,551747051]
  | some i => match i.val with
    | 1 => ![449053924003,134682635428,16254385586,402136946]
    | 3 => ![414342918667,124402517509,18580524294,437541027]
    | 4 => ![414342918667,133645438699,16489077783,437541027]
    | 5 => ![763266007770,93055528742,16254385700,620826079]
    | 7 => ![854991859161,96634207645,16254385700,551747051]
    | 9 => ![749996645107,90955915282,16254385700,632692844]
    | 10 => ![822792561930,88228882486,18117230423,574050208]
    | 12 => ![725767212971,93826767300,16355711039,655441390]
    | 13 => ![850368040205,115439994904,17193198296,554735543]
    | 15 => ![1071714253288,90667138198,17655244305,493753271]
    | 16 => ![1366923596273,110140026717,28293840602,348878979]
    | 17 => ![880734360946,88228891094,16370943305,535109144]
    | 18 => ![849861141984,88864410191,16636940808,555063175]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,134659976825,16250666482,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 106939481, 106939481, 91194348, 50561924, 50561924, 50561924, 91194348, 50561924, 50561924, 50561924, 91194348, 48354404, 36900977, 91094466, 173368745, 145283841, 173368310],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3691813, 3691813, 4364028, 8023547, 8023547, 8023547, 4364028, 8023547, 8023547, 8023547, 4364028, 8399222, 11067780, 4369075, 2196136, 2659532, 2196141]⟩,
⟨67524,124381528852,18576427322,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 90745154, 175952314, 145180548, 173368310],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4386726, 2164918, 2661802, 2196141]⟩,
⟨67524,133622948583,16485320554,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 102610992, 102610992, 87503161, 48515377, 48515377, 48515377, 87503161, 48515377, 48515377, 48515377, 87503161, 46397208, 36044806, 90745154, 173629410, 145180548, 173368310],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3852333, 3852333, 4550545, 8371343, 8371343, 8371343, 4550545, 8371343, 8371343, 8371343, 4550545, 8762376, 11334972, 4386726, 2192986, 2661802, 2196141]⟩,
⟨52162,93039632222,16250723074,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 119346317, 119346317, 91662885, 58303581, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 42835987, 93515912, 173368745, 145999873, 173368310],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3288504, 3288504, 4340353, 6929378, 6929378, 6929378, 3593382, 6929378, 6929378, 6929378, 3593382, 7423976, 9507488, 4246719, 2196136, 2643801, 2196141]⟩,
⟨53724,96617729790,16250718895,0,0,0,0,[106618168, 106618168, 106618168, 106618168, 106618168, 106618168, 90920344, 90920344, 119346317, 119346317, 91662885, 58229542, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 45098467, 94438990, 173368745, 146272831, 173368310],[3702990, 3702990, 3702990, 3702990, 3702990, 3702990, 4377874, 4377874, 3288504, 3288504, 4340353, 6938907, 6929378, 6929378, 3593382, 6929378, 6929378, 6929378, 3593382, 7423976, 9020786, 4200075, 2196136, 2637804, 2196141]⟩,
⟨51492,90940359833,16250726045,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 119346317, 119346317, 91662885, 58303581, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 42508690, 93382377, 173368745, 145960386, 173368310],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3288504, 3288504, 4340353, 6929378, 6929378, 6929378, 3593382, 6929378, 6929378, 6929378, 3593382, 7423976, 9580892, 4253466, 2196136, 2644669, 2196141]⟩,
⟨54930,88213770027,18113263724,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 131843652, 131843652, 101261354, 64408836, 64408836, 64408836, 121263597, 64408836, 64408836, 64408836, 121263597, 60259798, 44304252, 94114955, 175437748, 146177012, 174050025],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4968150, 4968150, 2954809, 2954809, 3909412, 6257697, 6257697, 6257697, 3234799, 6257697, 6257697, 6257697, 3234799, 6702784, 9184803, 4216449, 2171136, 2639910, 2187904]⟩,
⟨51440,93810745497,16352027574,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 120026081, 120026081, 92184973, 58635662, 58635662, 58635662, 110394350, 58635662, 58635662, 58635662, 110394350, 54858516, 41911053, 93138545, 173481284, 145888284, 173480849],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3269463, 3269463, 4313972, 6890114, 6890114, 6890114, 3571634, 6890114, 6890114, 6890114, 3571634, 7379608, 9720125, 4265787, 2194776, 2646253, 2194782]⟩,
⟨59598,115420462157,17189343122,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 125644562, 125644562, 96500197, 61380428, 61380428, 61380428, 115561965, 61380428, 61380428, 61380428, 115561965, 57426472, 44984417, 94392458, 174411455, 146259071, 174106165],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4402720, 4402720, 3112082, 3112082, 4110769, 6573530, 6573530, 6573530, 3394509, 6573530, 6573530, 6573530, 3394509, 7042267, 9044339, 4202427, 2183537, 2638107, 2187226]⟩,
⟨49350,90651629658,17651366050,0,0,0,0,[118444327, 118444327, 118444327, 118444327, 118444327, 118444327, 101242059, 101242059, 128744307, 128744307, 98880930, 62894730, 62894730, 62894730, 118412965, 62894730, 62894730, 62894730, 118412965, 58843227, 50444074, 96619963, 174924635, 146917754, 174556792],[3313770, 3313770, 3313770, 3313770, 3313770, 3313770, 3910228, 3910228, 3025254, 3025254, 4010084, 6413209, 6413209, 6413209, 3314649, 6413209, 6413209, 6413209, 3314649, 6866173, 8042124, 4105704, 2177336, 2623636, 2181781]⟩,
⟨29424,110121354919,28288319983,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 145359471, 145359471, 200115848, 200115848, 153697216, 97761483, 97761483, 97761483, 170456466, 97761483, 97761483, 97761483, 180975124, 91463962, 57725615, 99590785, 186740590, 147796238, 175157794],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2657871, 2657871, 1872942, 1872942, 2510541, 4057427, 4057427, 4057427, 2231326, 4057427, 4057427, 4057427, 2104226, 4350405, 7003765, 3980063, 2034560, 2608854, 2174518]⟩,
⟨50208,88213778634,16367266354,0,0,0,0,[109828290, 109828290, 109828290, 109828290, 109828290, 109828290, 80404006, 80404006, 120128270, 120128270, 92263457, 58685584, 58685584, 58685584, 110488338, 58685584, 58685584, 58685584, 110488338, 54905222, 45733426, 94698049, 173498202, 146349435, 173497767],[3591324, 3591324, 3591324, 3591324, 3591324, 3591324, 4968150, 4968150, 3266601, 3266601, 4310006, 6884356, 6884356, 6884356, 3568364, 6884356, 6884356, 6884356, 3568364, 7372938, 8889657, 4186985, 2194572, 2636121, 2194577]⟩,
⟨47855,88849194495,16633230190,0,0,0,0,[105978361, 105978361, 105978361, 105978361, 105978361, 105978361, 90374738, 90374738, 121912778, 121912778, 93634033, 59557360, 59557360, 59557360, 112129645, 59557360, 59557360, 59557360, 112129645, 55720841, 44971914, 94387357, 173793637, 146257563, 173793202],[3725246, 3725246, 3725246, 3725246, 3725246, 3725246, 4405443, 4405443, 3216614, 3216614, 4240750, 6783804, 6783804, 6783804, 3511271, 6783804, 6783804, 6783804, 3511271, 7261792, 9046921, 4202685, 2191002, 2638140, 2191007]⟩,
⟨47901,88710170603,16250721659,0,0,0,0,[106618168, 106618168, 106618168, 106618168, 106618168, 106618168, 80404006, 89208722, 119346317, 119346317, 91662885, 58303581, 58303581, 58303581, 109769134, 58303581, 58303581, 58303581, 109769134, 54547826, 45098467, 94438990, 173368745, 146272831, 173368310],[3702990, 3702990, 3702990, 3702990, 3702990, 3702990, 4968150, 4464363, 3288504, 3288504, 4340353, 6929378, 6929378, 6929378, 3593382, 6929378, 6929378, 6929378, 3593382, 7423976, 9020786, 4200075, 2196136, 2637804, 2196141]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg mn ≤ 96092677840650348 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 ![5000000000000,1490000000000,0,0] 96092677840650348 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_15_0_0 96092677840650348 ≤ 98372298371331812 := by decide +kernel
end p_15_15_15_0_0_v

namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,277326057],
![0,0,0,0],
![677020318912,116033233970,2774656874,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1156554111],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,7805497522,193816337,262117062],
![0,0,0,0],
![389446978920,506775797252,70841677894,1330170256],
![7982495146531,0,0,0],
![40082510102223,0,0,0],
![0,908900424403,68420791410,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817664727186,94708326044,19633788961,578079729]
  | some i => match i.val with
    | 1 => ![449053924003,135499504248,16069548510,402136946]
    | 3 => ![414342916038,125158708981,18409416736,437540870]
    | 4 => ![414342916038,135499504248,16069548510,437540870]
    | 5 => ![763266007770,95012593752,16069548510,620826079]
    | 7 => ![850367941486,97273148377,16114919963,554735610]
    | 9 => ![749996645107,95012593752,16069548510,632692844]
    | 10 => ![822792586674,94479689078,16706642730,574050208]
    | 12 => ![725767212971,95197112992,16069548510,655441390]
    | 13 => ![850368040205,94479689078,21623211344,554735610]
    | 15 => ![1502114528190,94479965564,16248102219,539380895]
    | 16 => ![1886221989869,132641526813,32780616767,274012940]
    | 17 => ![1239995257422,94479965564,16248102219,539380895]
    | 18 => ![1125041720549,94787453043,18901548948,458856387]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135476712950,16065859432,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 126420753, 126420753, 97096344, 54538404, 54538404, 54538404, 116275869, 54538404, 54538404, 54538404, 117471790, 54538404, 39196622, 96323350, 99826450, 147760845, 175818840],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 3090340, 3090340, 4085557, 7425321, 7425321, 7425321, 3374512, 7425321, 7425321, 7425321, 3341012, 7425321, 10405782, 4118248, 3970096, 2609444, 2166531]⟩,
⟨67524,125137597485,18405347559,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 142118315, 142118315, 109152719, 52960399, 52960399, 52960399, 123882262, 52960399, 52960399, 52960399, 123882262, 52960399, 38340451, 95974038, 102425268, 147657552, 175818840],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 2729078, 2729078, 3614824, 7650665, 7650665, 7650665, 3161446, 7650665, 7650665, 7650665, 3161446, 7650665, 10645157, 4133021, 3860188, 2611164, 2166531]⟩,
⟨67524,135476712950,16065859432,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 126420753, 126420753, 97096344, 52960399, 52960399, 52960399, 116275869, 52960399, 52960399, 52960399, 117471790, 52960399, 38340451, 95974038, 99826450, 147657552, 175818840],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 3090340, 3090340, 4085557, 7650665, 7650665, 7650665, 3374512, 7650665, 7650665, 7650665, 3341012, 7650665, 10645157, 4133021, 3970096, 2611164, 2166531]⟩,
⟨52162,94996379319,16065915910,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 45131632, 98744796, 99826450, 148476877, 175818840],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 3090340, 3090340, 4085557, 6529796, 6529796, 6529796, 3374512, 6529796, 6529796, 6529796, 3341012, 6920120, 9013937, 4015841, 3970096, 2597514, 2166531]⟩,
⟨53724,97256566729,16111275814,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 126725139, 126725139, 97330125, 61908300, 61908300, 61908300, 116555829, 61908300, 61908300, 61908300, 117751750, 58514634, 47280062, 99621342, 99876842, 148736075, 175869233],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4402720, 4402720, 3081813, 3081813, 4075670, 6514523, 6514523, 6514523, 3366670, 6514523, 6514523, 6514523, 3333170, 6904073, 8595085, 3978771, 3967965, 2593196, 2165922]⟩,
⟨51492,94996379319,16065918881,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 44804335, 98611261, 99826450, 148437390, 175818840],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 3090340, 3090340, 4085557, 6529796, 6529796, 6529796, 3374512, 6529796, 6529796, 6529796, 3341012, 6920120, 9081528, 4021489, 3970096, 2598172, 2166531]⟩,
⟨54930,94463561212,16702905173,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 130694852, 130694852, 100379029, 63847603, 63847603, 63847603, 120206985, 63847603, 63847603, 63847603, 121402906, 60329012, 46599897, 99343839, 100534050, 148654016, 176500555],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4968150, 4968150, 2980048, 2980048, 3946727, 6315340, 6315340, 6315340, 3264396, 6315340, 6315340, 6315340, 3230896, 6694801, 8723968, 3990507, 3940171, 2594563, 2158293]⟩,
⟨51440,95180868584,16065911531,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 126420753, 126420753, 97096344, 61759600, 61759600, 61759600, 116275869, 61759600, 61759600, 61759600, 117471790, 58375513, 44206698, 98367429, 99826450, 148365288, 175818840],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 3090340, 3090340, 4085557, 6529796, 6529796, 6529796, 3374512, 6529796, 6529796, 6529796, 3341012, 6920120, 9204950, 4031801, 3970096, 2599373, 2166531]⟩,
⟨59598,94463561212,21618636540,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 80404006, 80404006, 163678814, 163678814, 125712072, 69436963, 69436963, 69436963, 150544086, 69436963, 69436963, 69436963, 151740007, 69436963, 47280062, 99621342, 105994729, 148736075, 176556695],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4968150, 4968150, 2344244, 2344244, 3110191, 5787401, 5787401, 5787401, 2563074, 5787401, 5787401, 5787401, 2543149, 5787401, 8595085, 3978771, 3724676, 2593196, 2157615]⟩,
⟨49350,94463837653,16244452546,0,0,0,0,[109004182, 109004182, 109004182, 109004182, 109004182, 109004182, 80404006, 80404006, 127618624, 127618624, 98016359, 62344790, 62344790, 62344790, 117377615, 62344790, 62344790, 62344790, 118573535, 58923006, 63355842, 100024764, 100024764, 150675544, 176017154],[3619991, 3619991, 3619991, 3619991, 3619991, 3619991, 4968150, 4968150, 3056786, 3056786, 4046648, 6469692, 6469692, 6469692, 3343650, 6469692, 6469692, 6469692, 3310151, 6856971, 6365848, 3961709, 3961709, 2560884, 2164134]⟩,
⟨29424,132619199776,32774367297,0,0,0,0,[202924353, 219916467, 202924353, 219916467, 202924353, 202924353, 192042816, 192042816, 202924353, 202924353, 183201567, 116528168, 116528168, 116528168, 202924353, 116528168, 116528168, 116528168, 202924353, 109616045, 72830115, 110045599, 118386909, 151818572, 178665537],[1839006, 1699014, 1839006, 1699014, 1839006, 1839006, 1970491, 1970491, 1839006, 1839006, 2077323, 3367445, 3367445, 3367445, 1839006, 3367445, 3367445, 3367445, 1839006, 3598707, 5512454, 3583765, 3315379, 2541840, 2132133]⟩,
⟨50208,94463837653,16244445223,0,0,0,0,[109004182, 109004182, 109004182, 109004182, 109004182, 109004182, 80404006, 80404006, 127618624, 127618624, 98016359, 62344790, 62344790, 62344790, 117377615, 62344790, 62344790, 62344790, 118573535, 58923006, 56890489, 100024764, 100024764, 149895529, 176017154],[3619991, 3619991, 3619991, 3619991, 3619991, 3619991, 4968150, 4968150, 3056786, 3056786, 4046648, 6469692, 6469692, 6469692, 3343650, 6469692, 6469692, 6469692, 3310151, 6856971, 7111251, 3961709, 3961709, 2573879, 2164134]⟩,
⟨47855,94771275182,18897470458,0,0,0,0,[126805456, 126805456, 126805456, 126805456, 126805456, 126805456, 87626273, 87626273, 145419898, 145419898, 111688471, 71041150, 71041150, 71041150, 133750391, 71041150, 71041150, 71041150, 134946312, 67059171, 54055080, 102385505, 102971864, 149553450, 177115889],[3079564, 3079564, 3079564, 3079564, 3079564, 3079564, 4544324, 4544324, 2656543, 2656543, 3526617, 5654927, 5654927, 5654927, 2912919, 5654927, 5654927, 5654927, 2886645, 6003324, 7494341, 3861870, 3837072, 2579578, 2150858]⟩,
⟨54277,94692161037,19629542473,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 86950954, 86950954, 150332303, 150332303, 115461400, 67950230, 67950230, 67950230, 138268591, 67950230, 67950230, 67950230, 139464511, 67950230, 46473412, 99292234, 103785140, 148638756, 176490116],[3879719, 3879719, 3879719, 3879719, 3879719, 3879719, 4578598, 4578598, 2566602, 2566602, 3397326, 5922408, 5922408, 5922408, 2813655, 5922408, 5922408, 5922408, 2787381, 5922408, 8747936, 3992689, 3802677, 2594817, 2158420]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg mn ≤ 99449411264708018 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 ![5000000000000,1490000000000,0,0] 99449411264708018 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_15_6_0_0 99449411264708018 ≤ 101775066625819128 := by decide +kernel
end p_15_15_6_0_0_v

namespace p_15_3_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![932869015756,102019148891,5959963265,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,823369266],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861432,0,237566246],
![0,0,0,0],
![0,490055419619,73450209036,1450201833],
![8417941703497,0,0,0],
![39466116065529,0,0,0],
![0,912103811261,62067076011,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944216795,104876255304,17640265981,530344363]
  | some i => match i.val with
    | 1 => ![449053911388,132168634401,16823242467,402136946]
    | 3 => ![414342921612,122075257507,19107126219,437540901]
    | 4 => ![414342921612,132168634401,16823242467,437540901]
    | 5 => ![1066035433505,96854184656,16823242467,566251720]
    | 7 => ![1159060988507,96861310114,16829096998,519178779]
    | 9 => ![1046604164656,94996305327,17796694071,578179003]
    | 10 => ![1158657778299,96854184656,16823242467,519382260]
    | 12 => ![1003826304322,96203810832,17362629277,604436555]
    | 13 => ![1180055716111,97238104648,21040211938,512563845]
    | 15 => ![1661196142717,96854184656,16823242467,519382260]
    | 16 => ![2303393481124,128697717398,32521222159,274012940]
    | 17 => ![1380696968370,96854184656,16823242467,519382260]
    | 18 => ![1346749636301,97754648168,17446589068,499595652]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384184,16819430955,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 152846456, 152846456, 117392359, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 106883322, 147760845, 175818840],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2524715, 2524715, 3343237, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 3855911, 3693766, 2609444, 2166531]⟩,
⟨67524,122054646900,19102943703,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 168168430, 168168430, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 109419960, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2269446, 2269446, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3605528, 2611164, 2166531]⟩,
⟨67524,132146384184,16819430955,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 152846456, 152846456, 117392359, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 106883322, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2524715, 2524715, 3343237, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3693766, 2611164, 2166531]⟩,
⟨52162,96837671066,16819487434,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 105953667, 106883322, 148774303, 175818840],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 3726105, 3693766, 2592559, 2166531]⟩,
⟨53724,96844795367,16825336834,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 152885732, 152885732, 117422524, 74688386, 74688386, 74688386, 140617097, 74688386, 74688386, 74688386, 140617097, 69867060, 54354662, 106889824, 106889824, 149051129, 175825342],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2524061, 2524061, 3342392, 5364461, 5364461, 5364461, 2762059, 5364461, 5364461, 5364461, 2762059, 5748432, 7451560, 3693540, 3693540, 2587947, 2166452]⟩,
⟨51492,94980093539,17792783877,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 159377086, 159377086, 122408152, 77859572, 77859572, 77859572, 144103467, 77859572, 77859572, 77859572, 144103467, 72844078, 51580834, 105758120, 107964504, 148716479, 176543289],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2415913, 2415913, 3202738, 5144236, 5144236, 5144236, 2685465, 5144236, 5144236, 5144236, 2685465, 5511342, 7862934, 3732907, 3656157, 2593522, 2157777]⟩,
⟨54930,96837671066,16819485969,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 54344716, 106883322, 106883322, 149049929, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7452980, 3693766, 3693766, 2587967, 2166531]⟩,
⟨51440,96187402892,17358782244,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 156465059, 156465059, 120171595, 76436975, 76436975, 76436975, 141155671, 76436975, 76436975, 76436975, 141155671, 71513121, 50525691, 105327629, 107482402, 148589181, 176417920],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2464428, 2464428, 3265387, 5242686, 5242686, 5242686, 2750227, 5242686, 5242686, 5242686, 2750227, 5617340, 8029259, 3747882, 3672927, 2595643, 2159292]⟩,
⟨59598,97221528693,21035731838,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 181136993, 170456466, 139120658, 83801756, 83801756, 83801756, 153299560, 83801756, 83801756, 83801756, 153299560, 82789557, 54872511, 107101103, 111566977, 149113605, 176814976],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2102270, 2231326, 2794936, 4765979, 4765979, 4765979, 2517167, 4765979, 4765979, 4765979, 2517167, 4826206, 7377609, 3686191, 3530844, 2586906, 2154494]⟩,
⟨49350,96837671066,16819499367,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 103805728, 103805728, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 66740172, 106883322, 106883322, 150545384, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3801806, 3801806, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6032291, 3693766, 3693766, 2563052, 2166531]⟩,
⟨29424,128676031010,32515014826,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 166424662, 166424662, 202924353, 202924353, 198277555, 126117487, 126117487, 126117487, 202924353, 126117487, 126117487, 126117487, 202924353, 117993354, 82580408, 118405747, 124318575, 152456436, 179101922],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2298498, 2298498, 1839006, 1839006, 1895154, 3098834, 3098834, 3098834, 1839006, 3098834, 3098834, 3098834, 1839006, 3326403, 4838651, 3314851, 3149224, 2531213, 2126860]⟩,
⟨50208,96837671066,16819492043,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 102842072, 102842072, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59821462, 106883322, 106883322, 149710674, 175818840],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 3842561, 3842561, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6753343, 3693766, 3693766, 2576959, 2166531]⟩,
⟨47855,97737988304,17442746927,0,0,0,0,[117044500, 117044500, 117044500, 117044500, 117044500, 117044500, 100502788, 100502788, 157028323, 157028323, 120604206, 76712143, 76712143, 76712143, 144427259, 76712143, 76712143, 76712143, 144427259, 71770564, 58984132, 107575653, 107575653, 149609653, 176511171],[3352981, 3352981, 3352981, 3352981, 3352981, 3352981, 3941493, 3941493, 2455044, 2455044, 3253269, 5223643, 5223643, 5223643, 2678351, 5223643, 5223643, 5223643, 2678351, 5596837, 6849921, 3669683, 3669683, 2578642, 2158165]⟩,
⟨54277,104858438576,17636343329,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 86045190, 86045190, 158327651, 158327651, 121602143, 77346897, 77346897, 77346897, 145622320, 77346897, 77346897, 77346897, 145622320, 72364428, 53809135, 106667253, 107790764, 148985314, 176726282],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4632492, 4632492, 2433397, 2433397, 3225316, 5179716, 5179716, 5179716, 2652096, 5179716, 5179716, 5179716, 2652096, 5549541, 7529463, 3701282, 3662201, 2589043, 2155566]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg mn ≤ 103997003468604893 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 ![5000000000000,1490000000000,0,0] 103997003468604893 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_0_0_0 103997003468604893 ≤ 106322658829716003 := by decide +kernel
end p_15_3_0_0_0_v

namespace p_15_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,25090121042,0,293879437],
![0,0,0,0],
![932869015756,102890974422,6665285040,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798844117],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8404861431,0,237566246],
![0,0,0,0],
![0,489183594089,72744887261,1474726982],
![8417941703497,0,0,0],
![39466116065529,0,0,0],
![0,912975636791,62772397786,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1110080537086,95982359125,16117920675,543907127]
  | some i => match i.val with
    | 1 => ![449053911388,135285727546,16117920675,402136946]
    | 3 => ![414342921612,124960811699,18454196091,437540901]
    | 4 => ![414342921612,135285727546,16117920675,437540901]
    | 5 => ![1066035433505,95982359125,16117920675,566251720]
    | 7 => ![1159060988507,96861310114,16829097005,519178779]
    | 9 => ![1046604164656,94996305327,17796694084,578179003]
    | 10 => ![1158657778299,96854076810,16823242615,519382260]
    | 12 => ![1003826429521,96203810832,17362629277,604436555]
    | 13 => ![1180055716111,115720409798,17133931899,512563845]
    | 15 => ![1379470472431,95982359125,16117920682,543907127]
    | 16 => ![1975375249584,122534149149,28045719828,332468804]
    | 17 => ![1128956791031,95982359125,16117920675,543907127]
    | 18 => ![1091333660016,95645796657,16726598481,553371649]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,135262970974,16114223739,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 146945235, 152846456, 117392359, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 106099943, 147760845, 175818840],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2623032, 2524715, 3343237, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 3855911, 3721016, 2609444, 2166531]⟩,
⟨67524,124939732350,18450119640,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 168519912, 168519912, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 108694771, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2263590, 2263590, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3630754, 2611164, 2166531]⟩,
⟨67524,135262970974,16114223739,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 152846456, 152846456, 117392359, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 106099943, 147657552, 175818840],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2524715, 2524715, 3343237, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3721016, 2611164, 2166531]⟩,
⟨52162,95965987159,16114280217,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 52060122, 105953667, 106099943, 148774303, 175818840],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7787382, 3726105, 3721016, 2592559, 2166531]⟩,
⟨53724,96844795367,16825336841,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 157617550, 157617550, 121056756, 76999995, 76999995, 76999995, 144969201, 76999995, 76999995, 76999995, 144969201, 72039873, 54354662, 106889824, 106889824, 149051129, 176608721],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2445227, 2445227, 3240593, 5203723, 5203723, 5203723, 2666445, 5203723, 5203723, 5203723, 2666445, 5575389, 7451560, 3693540, 3693540, 2587947, 2156986]⟩,
⟨51492,94980093539,17792783890,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 164108904, 164108904, 126042384, 78774679, 78774679, 78774679, 144103467, 78774679, 78774679, 78774679, 144103467, 75006780, 51580834, 105758120, 107964504, 148716479, 176543289],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2337079, 2337079, 3100938, 5080906, 5080906, 5080906, 2685465, 5080906, 5080906, 5080906, 2685465, 5341662, 7862934, 3732907, 3656157, 2593522, 2157777]⟩,
⟨54930,96837563238,16819486117,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 157578274, 157578274, 121026590, 76980808, 76980808, 76980808, 144933077, 76980808, 76980808, 76980808, 144933077, 72021921, 54344716, 106883322, 106883322, 149049929, 176602219],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2445882, 2445882, 3241438, 5205051, 5205051, 5205051, 2667238, 5205051, 5205051, 5205051, 2667238, 5576819, 7452980, 3693766, 3693766, 2587967, 2157065]⟩,
⟨51440,96187402892,17358782244,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 161196877, 161196877, 123805827, 77163256, 77163256, 77163256, 141155671, 77163256, 77163256, 77163256, 141155671, 73675823, 50525691, 105327629, 107482402, 148589181, 176456200],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2385594, 2385594, 3163587, 5192424, 5192424, 5192424, 2750227, 5192424, 5192424, 5192424, 2750227, 5445102, 8029259, 3747882, 3672927, 2595643, 2158829]⟩,
⟨59598,115700831499,17130086352,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 159662606, 159662606, 122627443, 77999055, 77999055, 77999055, 146850148, 77999055, 77999055, 77999055, 146850148, 72974576, 54872511, 107101103, 107228395, 149113605, 176814976],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2411156, 2411156, 3196595, 5134583, 5134583, 5134583, 2625121, 5134583, 5134583, 5134583, 2625121, 5500949, 7377609, 3686191, 3681763, 2586906, 2154494]⟩,
⟨49350,95965987159,16114292156,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 59791214, 106099943, 106099943, 149707024, 175818840],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3985864, 3985864, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6756831, 3721016, 3721016, 2577019, 2166531]⟩,
⟨29424,122513463998,28040239515,0,0,0,0,[188151277, 188151277, 188151277, 188151277, 188151277, 170456466, 143821088, 143821088, 202924353, 202924353, 178851374, 113761162, 113761162, 113761162, 202924353, 113761162, 113761162, 113761162, 202924353, 106432989, 74489616, 115104756, 119347775, 151480319, 178434126],[2017514, 2017514, 2017514, 2017514, 2017514, 2231326, 2691669, 2691669, 1839006, 1839006, 2129888, 3454518, 3454518, 3454518, 1839006, 3454518, 3454518, 3454518, 1839006, 3709431, 5380291, 3407781, 3288463, 2547476, 2134929]⟩,
⟨50208,95965987159,16114284826,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53612120, 106099943, 106099943, 148961545, 175818840],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4665242, 4665242, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7557597, 3721016, 3721016, 2589439, 2166531]⟩,
⟨47855,95629479363,16722873299,0,0,0,0,[106304716, 106304716, 106304716, 106304716, 106304716, 106304716, 82902190, 82902190, 156929915, 156929915, 120528624, 76664068, 76664068, 76664068, 144336747, 76664068, 76664068, 76664068, 144336747, 71725585, 52684120, 106208254, 106775982, 148849586, 176494879],[3713893, 3713893, 3713893, 3713893, 3713893, 3713893, 4819504, 4819504, 2456683, 2456683, 3255386, 5226970, 5226970, 5226970, 2680340, 5226970, 5226970, 5226970, 2680340, 5600419, 7690118, 3717249, 3697500, 2591305, 2158362]⟩,
⟨47901,95965987159,16114278802,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 84194029, 84194029, 152846456, 152846456, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 53146525, 106099943, 106099943, 148905373, 175818840],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4742638, 4742638, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7624086, 3721016, 3721016, 2590375, 2166531]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg mn ≤ 102747136631147309 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 ![5000000000000,1490000000000,0,0] 102747136631147309 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_1_0_0 102747136631147309 ≤ 105026757161828773 := by decide +kernel
end p_15_3_1_0_0_v

namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![78817502217,0,0,539905248],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![250500167774,36121387606,0,304920102],
![0,0,0,0],
![991691090925,100798508950,5046401530,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,768469317],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,8793005313,0,237566246],
![0,0,0,0],
![0,487827015427,72330222792,1489145518],
![8417941703497,0,0,0],
![39466116065529,0,0,0],
![0,911798404165,63906128216,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817664611351,87414609748,21063871811,578079749]
  | some i => match i.val with
    | 1 => ![449053911388,131309081403,17017738232,402136946]
    | 3 => ![414342921612,121279552457,19287174778,437540885]
    | 4 => ![414342921612,129323471044,17467033127,437540885]
    | 5 => ![763266061359,89514768071,17017738250,628512158]
    | 7 => ![837208143199,89842741788,17736804176,563241176]
    | 9 => ![749996698695,89449361544,17017738250,639896352]
    | 10 => ![822792572411,87386610397,18307401903,574050208]
    | 12 => ![725767266559,90656556439,17017738250,664458368]
    | 13 => ![850367949666,87235823401,23154321628,559095818]
    | 15 => ![1546390664779,87043784802,17736804176,563241176]
    | 16 => ![2068422991107,124567304574,33005227529,332468804]
    | 17 => ![1268277535822,87043784802,17736804176,563241176]
    | 18 => ![1185421121144,89631274929,19486617373,507405469]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131286970815,17013895125,140361184,2767682,103142248,3829866,[65825995, 65825995, 65825995, 65825995, 65825995, 65825995, 53637224, 53637224, 148022447, 148022447, 113687309, 66677635, 66677635, 66677635, 121974199, 66677635, 66677635, 66677635, 121974199, 66677635, 43659816, 102526396, 104840744, 147760845, 175818840],[6115306, 6115306, 6115306, 6115306, 6115306, 6115306, 7554012, 7554012, 2605085, 2605085, 3457087, 6037970, 6037970, 6037970, 3214894, 6037970, 6037970, 6037970, 3214894, 6037970, 9322724, 3855911, 3764818, 2609444, 2166531]⟩,
⟨67524,121259071107,19282963014,129511539,3006045,95169554,4167044,[61497506, 61497506, 61497506, 61497506, 61497506, 61497506, 51245306, 51245306, 163247499, 163247499, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 107361336, 147657552, 175818840],[6560026, 6560026, 6560026, 6560026, 6560026, 6560026, 7915824, 7915824, 2351430, 2351430, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3677138, 2611164, 2166531]⟩,
⟨67524,129301683006,17463117035,129511539,3006045,95169554,4167044,[61497506, 61497506, 61497506, 61497506, 61497506, 61497506, 51245306, 51245306, 151036648, 151036648, 116002340, 65370084, 65370084, 65370084, 119582281, 65370084, 65370084, 65370084, 119582281, 65370084, 42803645, 102177084, 105339762, 147657552, 175818840],[6560026, 6560026, 6560026, 6560026, 6560026, 6560026, 7915824, 7915824, 2554867, 2554867, 3382174, 6158969, 6158969, 6158969, 3281895, 6158969, 6158969, 6158969, 3281895, 6158969, 9514741, 3870684, 3747460, 2611164, 2166531]⟩,
⟨52162,89499446727,17013951621,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 69858154, 69858154, 148022447, 148022447, 113687309, 72312544, 72312544, 72312544, 136144062, 72312544, 72312544, 72312544, 136144062, 67654374, 49465985, 104840744, 104840744, 148461333, 175818840],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5749153, 5749153, 2605085, 2605085, 3457087, 5553673, 5553673, 5553673, 2860331, 5553673, 5553673, 5553673, 2860331, 5949275, 8206703, 3764818, 3764818, 2597773, 2166531]⟩,
⟨53724,89827367167,17732896561,0,0,0,0,[104400536, 104400536, 104400536, 104400536, 104400536, 104400536, 74953474, 74953474, 146945235, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 51289820, 105639388, 105639388, 148681370, 176519269],[3780131, 3780131, 3780131, 3780131, 3780131, 3780131, 5345351, 5345351, 2623032, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 7908807, 3737037, 3737037, 2594107, 2158067]⟩,
⟨51492,89434050825,17013954592,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 68943771, 68943771, 148022447, 148022447, 113687309, 72312544, 72312544, 72312544, 136144062, 72312544, 72312544, 72312544, 136144062, 67654374, 49138688, 104761741, 104840744, 148421846, 175818840],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5832187, 5832187, 2605085, 2605085, 3457087, 5553673, 5553673, 5553673, 2860331, 5553673, 5553673, 5553673, 2860331, 5949275, 8263389, 3767566, 3764818, 2598431, 2166531]⟩,
⟨54930,87371634760,18303404312,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73960105, 73960105, 156674460, 156674460, 120332412, 76539265, 76539265, 76539265, 142297079, 76539265, 76539265, 76539265, 142297079, 71608822, 50934250, 105494318, 106273133, 148638472, 176489921],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5422461, 5422461, 2460939, 2460939, 3260882, 5235607, 5235607, 5235607, 2725151, 5235607, 5235607, 5235607, 2725151, 5609718, 7964856, 3742083, 3714992, 2594822, 2158422]⟩,
⟨51440,90641049618,17013947242,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 67274126, 67274126, 148022447, 148022447, 113687309, 72312544, 72312544, 72312544, 135611101, 72312544, 72312544, 72312544, 135611101, 67654374, 48541050, 104517908, 104840744, 148349744, 175818840],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5983804, 5983804, 2605085, 2605085, 3457087, 5553673, 5553673, 5553673, 2872040, 5553673, 5553673, 5553673, 2872040, 5949275, 8366896, 3776048, 3764818, 2599632, 2166531]⟩,
⟨59598,87220872259,23149498104,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75860310, 75860310, 189191168, 189191168, 144197285, 78825965, 78825965, 78825965, 144197285, 78825965, 78825965, 78825965, 144197285, 78825965, 51614415, 105771821, 111656455, 148720531, 176546060],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5282594, 5282594, 2004948, 2004948, 2683404, 5077357, 5077357, 5077357, 2683404, 5077357, 5077357, 5077357, 2683404, 5077357, 7857640, 3732430, 3527731, 2593455, 2157744]⟩,
⟨49350,87028864856,17732912673,0,0,0,0,[105310221, 105310221, 105310221, 105310221, 105310221, 105310221, 109442752, 109442752, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 68782293, 105639388, 105639388, 150791757, 176617484],[3748487, 3748487, 3748487, 3748487, 3748487, 3748487, 3604736, 3604736, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 5846850, 3737037, 3737037, 2558947, 2156880]⟩,
⟨29424,124546289149,32998941572,0,0,0,0,[170456466, 202924353, 170456466, 170456466, 202924353, 170456466, 159795916, 159795916, 202924353, 202924353, 196064228, 124709666, 124709666, 124709666, 202924353, 124709666, 124709666, 124709666, 170456466, 116676221, 81658582, 118029648, 122597547, 152345222, 179025836],[2231326, 1839006, 2231326, 2231326, 1839006, 2231326, 2408935, 2408935, 1839006, 1839006, 1921899, 3138269, 3138269, 3138269, 1839006, 3138269, 3138269, 3138269, 2231326, 3363297, 4893501, 3325386, 3197433, 2533066, 2127780]⟩,
⟨50208,87028864856,17732905349,0,0,0,0,[105310221, 105310221, 105310221, 105310221, 105310221, 105310221, 104658267, 104658267, 152846471, 152846471, 117392359, 74669198, 74669198, 74669198, 140580973, 74669198, 74669198, 74669198, 140580973, 69859219, 61922444, 105639388, 105639388, 149964147, 176617484],[3748487, 3748487, 3748487, 3748487, 3748487, 3748487, 3771166, 3771166, 2524715, 2524715, 3343237, 5365989, 5365989, 5365989, 2762853, 5365989, 5365989, 5365989, 2762853, 5749057, 6513070, 3737037, 3737037, 2572736, 2156880]⟩,
⟨47855,89615934660,19482443842,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 98948665, 98948665, 164585506, 164585506, 126408422, 80404006, 80404006, 80404006, 151377987, 80404006, 80404006, 80404006, 151377987, 75224606, 59878731, 107582851, 107582851, 149717583, 177228178],[3405396, 3405396, 3405396, 3405396, 3405396, 3405396, 4007219, 4007219, 2329139, 2329139, 3090685, 4968150, 4968150, 4968150, 2549181, 4968150, 4968150, 4968150, 2549181, 5326588, 6746737, 3669433, 3669433, 2576844, 2149501]⟩,
⟨54277,87399629563,21059393015,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 73606740, 73606740, 175166891, 175166891, 134535362, 77594042, 77594042, 77594042, 141943714, 77594042, 77594042, 77594042, 141943714, 77594042, 50807765, 105442713, 109334658, 148623212, 176479481],[3879719, 3879719, 3879719, 3879719, 3879719, 3879719, 5450603, 5450603, 2174408, 2174408, 2895673, 5162612, 5162612, 5162612, 2732914, 5162612, 5162612, 5162612, 2732914, 5162612, 7984795, 3743878, 3608496, 2595076, 2158548]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg mn ≤ 101596467097144985 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 ![5000000000000,1490000000000,0,0] 101596467097144985 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_3_2_0_0 101596467097144985 ≤ 103922122458256095 := by decide +kernel
end p_15_3_2_0_0_v

namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13470141995,0,228611133],
![0,0,0,0],
![61478056742,58548310924,802579501,125041716],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1140482772],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608767141,0,284266605],
![0,0,0,0],
![496111202867,1451739661937,137056117890,1492441876],
![7394697126186,0,0,0],
![39930996589073,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619338475,21601405462,458841332]
  | some i => match i.val with
    | 1 => ![449053924003,125927590563,18235437643,402136946]
    | 3 => ![414342921106,117487966797,20145118699,437540783]
    | 4 => ![414342921106,125927590563,18235437643,437540783]
    | 5 => ![1380180869925,105744426020,18235437735,532984172]
    | 7 => ![1510947868519,105763286668,18249948722,477101617]
    | 9 => ![1354109258888,103731871354,20655888575,544915724]
    | 10 => ![1509746511832,105744426020,18235437735,477561700]
    | 12 => ![1289632427342,104348377242,20346444394,574424076]
    | 13 => ![1520035165734,105907372244,19207941960,474028096]
    | 15 => ![2544725211449,105743574716,18235746810,477526217]
    | 16 => ![2968263817219,141175580803,47120670751,332468804]
    | 17 => ![2176732687839,105743574716,18235746810,477526217]
    | 18 => ![2117304026381,108275414975,19911272170,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231396728,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89471470, 173368745, 145283841, 173368310],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4451086, 2196136, 2659532, 2196141]⟩,
⟨67524,117468101369,20140767567,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 53389890, 66513043, 56909178, 56909178, 53389890, 66513043, 54424538, 36044806, 89122158, 175489768, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7589332, 6052917, 7108846, 7108846, 7589332, 6052917, 7441581, 11334972, 4468737, 2170507, 2661802, 2196141]⟩,
⟨67524,125906354167,18231396728,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89122158, 173368745, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4468737, 2196136, 2661802, 2196141]⟩,
⟨52162,105726468262,18231453298,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93916747, 173368745, 146598328, 173368310],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 4043324, 6464554, 6464554, 6464554, 3990498, 6464554, 6464554, 6464554, 3990498, 6920120, 8497238, 4226465, 2196136, 2630653, 2196141]⟩,
⟨53724,105745325847,18245957749,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 98169719, 62442370, 62442370, 62442370, 108355132, 62442370, 62442370, 62442370, 108355132, 58420006, 51021891, 95232712, 173384862, 146987465, 173384427],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 4040162, 6459670, 6459670, 6459670, 3642569, 6459670, 6459670, 6459670, 3642569, 6914988, 7951041, 4164373, 2195941, 2622328, 2195947]⟩,
⟨51492,103714240524,20651513921,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 70327557, 70327557, 70327557, 97547466, 70327557, 70327557, 70327557, 97547466, 65797252, 47153362, 93654377, 176057064, 146520744, 174285184],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5711758, 5711758, 5711758, 4066478, 5711758, 5711758, 5711758, 4066478, 6117916, 8619093, 4239722, 2163652, 2632358, 2185062]⟩,
⟨54930,105726468262,18231451834,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 98094952, 62394813, 62394813, 62394813, 108272346, 62394813, 62394813, 62394813, 108272346, 58375513, 50992258, 95220622, 173368745, 146983890, 173368310],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 4043324, 6464554, 6464554, 6464554, 3645449, 6464554, 6464554, 6464554, 3645449, 6920120, 7955712, 4164885, 2196136, 2622388, 2196141]⟩,
⟨51440,104330646264,20342112658,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 69313390, 69313390, 69313390, 93104397, 69313390, 69313390, 69313390, 93104397, 64848415, 45562996, 93005518, 175713374, 146328874, 174153919],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5798622, 5798622, 5798622, 4267513, 5798622, 5798622, 5798622, 4267513, 6212549, 8924853, 4272509, 2167805, 2636573, 2186649]⟩,
⟨59598,105889388017,19203759503,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 103105864, 65582082, 65582082, 65582082, 108981339, 65582082, 65582082, 65582082, 108981339, 61357467, 51246037, 95324162, 174448875, 147014507, 174448440],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3831404, 6137455, 6137455, 6137455, 3620786, 6137455, 6137455, 6137455, 3620786, 6576178, 7915709, 4160506, 2183085, 2621878, 2183090]⟩,
⟨49350,105725617096,18231774256,0,0,0,0,[122332294, 122332294, 122332294, 122332294, 122332294, 122332294, 112521418, 112521418, 127723032, 127723032, 98096544, 62395826, 62395826, 62395826, 117473639, 62395826, 62395826, 62395826, 117473639, 58376461, 76520723, 105636071, 173369088, 150063782, 173368653],[3204863, 3204863, 3204863, 3204863, 3204863, 3204863, 3497643, 3497643, 3053861, 3053861, 4043257, 6464450, 6464450, 6464450, 3340961, 6464450, 6464450, 6464450, 3340961, 6920010, 5236891, 3737152, 2196132, 2571076, 2196137]⟩,
⟨29424,141151867459,47112091822,0,0,0,0,[170456466, 222633370, 202924353, 202924353, 222633370, 202924353, 202924353, 170456466, 245503829, 170456466, 170456466, 157062778, 157062778, 157062778, 170456466, 157062778, 157062778, 157062778, 202924353, 146945235, 86967597, 109898329, 205450667, 151324149, 177571359],[2231326, 1676630, 1839006, 1839006, 1676630, 1839006, 1839006, 2231326, 1488208, 2231326, 2231326, 2454470, 2454470, 2454470, 2231326, 2454470, 2454470, 2454470, 1839006, 2623032, 4577607, 3588888, 1818192, 2550078, 2145354]⟩,
⟨50208,105725617096,18231766932,0,0,0,0,[122332294, 122332294, 122332294, 122332294, 122332294, 122332294, 112521418, 112521418, 127723032, 127723032, 98096544, 62395826, 62395826, 62395826, 117473639, 62395826, 62395826, 62395826, 117473639, 58376461, 67443935, 101932800, 173369088, 148968709, 173368653],[3204863, 3204863, 3204863, 3204863, 3204863, 3204863, 3497643, 3497643, 3053861, 3053861, 4043257, 6464450, 6464450, 6464450, 3340961, 6464450, 6464450, 6464450, 3340961, 6920010, 5968384, 3881015, 2196132, 2589320, 2196137]⟩,
⟨47855,108257046072,19907029656,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860046, 122860046, 138963688, 138963688, 106729831, 67887163, 67887163, 67887163, 127812267, 67887163, 67887163, 67887163, 127812267, 63514061, 65978087, 101334744, 175230042, 148791861, 175229606],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190080, 3190080, 2798384, 2798384, 3699106, 5928135, 5928135, 5928135, 3051361, 5928135, 5928135, 5928135, 3051361, 6349598, 6101495, 3906308, 2173645, 2592266, 2173651]⟩,
⟨60285,106601238593,21596807797,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 107839269, 107839269, 131790695, 131790695, 112075694, 73426378, 73426378, 73426378, 112075694, 73426378, 73426378, 73426378, 112075694, 68696455, 52353640, 95776057, 177107220, 147148134, 174714403],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3660513, 3660513, 2955973, 2955973, 3513148, 5464967, 5464967, 5464967, 3513148, 5464967, 5464967, 5464967, 3513148, 5854645, 7741114, 4141394, 2150963, 2619652, 2179876]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg mn ≤ 106346593240774586 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 ![5000000000000,1490000000000,0,0] 106346593240774586 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_8_8_0_0 106346593240774586 ≤ 108739509608992045 := by decide +kernel
end p_15_8_8_0_0_v

namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,13470141995,0,228611133],
![0,0,0,0],
![61478056742,59524292620,1546235766,125041716],
![0,0,0,0],
![0,0,0,0],
![0,0,0,1119710164],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11608964953,0,284270508],
![0,0,0,0],
![496111202867,1451739661937,137056117890,1513264452],
![7394697126186,0,0,0],
![39930996589073,0,0,0],
![0,0,0,0],
![36370727045170,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828359820,105063777730,17717054045,493947478]
  | some i => match i.val with
    | 1 => ![449053924003,129214098833,17491781377,402136946]
    | 3 => ![414342921106,119340186050,19726005819,437540783]
    | 4 => ![414342921106,129214098833,17491781377,437540783]
    | 5 => ![1380180869925,104768246513,17491781469,532930303]
    | 7 => ![1510947868519,105763286668,18249948288,477101402]
    | 9 => ![1354109258888,103731871354,20655888806,544861854]
    | 10 => ![1509746511832,105744241752,18235437937,477507831]
    | 12 => ![1289632427342,104348377242,20346444243,574370206]
    | 13 => ![1520035165734,105907372244,19207942030,474028096]
    | 15 => ![1956093189654,104768246513,17491781469,498330559]
    | 16 => ![2504272255352,132511820780,38950791309,332468804]
    | 17 => ![1566269083816,104768246513,17491781469,498330559]
    | 18 => ![1571844872327,105673852309,18181817983,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129192328563,17487861265,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 81025890, 81025890, 68904962, 58955725, 58955725, 58955725, 68904962, 58955725, 58955725, 58955725, 68904962, 56381733, 36900977, 89471470, 173368745, 145283841, 173368310],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 4931147, 4931147, 5835711, 6853198, 6853198, 6853198, 5835711, 6853198, 6853198, 6853198, 5835711, 7176731, 11067780, 4451086, 2196136, 2659532, 2196141]⟩,
⟨67524,119320019740,19721722770,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89122158, 175850228, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4468737, 2166152, 2661802, 2196141]⟩,
⟨67524,129192328563,17487861265,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 78213214, 78213214, 66513043, 56909178, 56909178, 56909178, 66513043, 56909178, 56909178, 56909178, 66513043, 54424538, 36044806, 89122158, 170456466, 145180548, 173368310],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 5119762, 5119762, 6052917, 7108846, 7108846, 7108846, 6052917, 7108846, 7108846, 7108846, 6052917, 7441581, 11334972, 4468737, 2231326, 2661802, 2196141]⟩,
⟨52162,104750447330,17487917836,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 116819453, 116819453, 98094952, 62394813, 62394813, 62394813, 99344049, 62394813, 62394813, 62394813, 99344049, 58375513, 47796436, 93916747, 173368745, 146598328, 173368310],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 3359285, 3359285, 4043324, 6464554, 6464554, 6464554, 3990498, 6464554, 6464554, 6464554, 3990498, 6920120, 8497238, 4226465, 2196136, 2630653, 2196141]⟩,
⟨53724,105745325847,18245957315,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 127415657, 127415657, 102001472, 64879616, 64879616, 64879616, 108355132, 64879616, 64879616, 64879616, 108355132, 60700252, 51021891, 95232712, 174210817, 146987465, 174210382],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 3062471, 3062471, 3878111, 6209344, 6209344, 6209344, 3642569, 6209344, 6209344, 6209344, 3642569, 6651982, 7951041, 4164373, 2185961, 2622328, 2185966]⟩,
⟨51492,103714240524,20651514152,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 114706837, 114706837, 97547466, 72764804, 72764804, 72764804, 97547466, 72764804, 72764804, 72764804, 97547466, 68077498, 47153362, 93654377, 176883020, 146520744, 174285184],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 3421622, 3421622, 4066478, 5517655, 5517655, 5517655, 4066478, 5517655, 5517655, 5517655, 4066478, 5910851, 8619093, 4239722, 2153672, 2632358, 2185062]⟩,
⟨54930,105726284024,18231452036,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 127318309, 127318309, 101926705, 64832059, 64832059, 64832059, 108272346, 64832059, 64832059, 64832059, 108272346, 60655759, 50992258, 95220622, 174194701, 146983890, 174194266],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 3065198, 3065198, 3881273, 6214229, 6214229, 6214229, 3645449, 6214229, 6214229, 6214229, 3645449, 6657114, 7955712, 4164885, 2186156, 2622388, 2186161]⟩,
⟨51440,104330646264,20342112507,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 109482197, 109482197, 93104397, 71750636, 71750636, 71750636, 93104397, 71750636, 71750636, 71750636, 93104397, 67128660, 45562996, 93005518, 170456466, 146328874, 174153919],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 3603363, 3603363, 4267513, 5598424, 5598424, 5598424, 4267513, 5598424, 5598424, 5598424, 4267513, 5997014, 8924853, 4272509, 2231326, 2636573, 2186649]⟩,
⟨59598,105889388017,19203759573,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 128152019, 128152019, 106937617, 68019328, 68019328, 68019328, 108981339, 68019328, 68019328, 68019328, 108981339, 63637713, 51246037, 95324162, 146945235, 147014507, 174622984],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 3041844, 3041844, 3691878, 5916134, 5916134, 5916134, 3620786, 5916134, 5916134, 5916134, 3620786, 6336898, 7915709, 4160506, 2623032, 2621878, 2180981]⟩,
⟨49350,104750447330,17487929768,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 117471732, 62394813, 62394813, 62394813, 117471732, 58375513, 62001710, 99712408, 173368745, 148312129, 173368310],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657327, 3657327, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3341014, 6464554, 6464554, 6464554, 3341014, 6920120, 6504929, 3974919, 2196136, 2600259, 2196141]⟩,
⟨29424,132489514813,38943539530,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 176804659, 132724203, 132724203, 132724203, 176804659, 132724203, 132724203, 132724203, 176804659, 124174482, 75522923, 105228976, 197202594, 149943402, 176626742],[1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 1839006, 2154619, 2935464, 2935464, 2935464, 2154619, 2935464, 2935464, 2935464, 2154619, 3153261, 5305943, 3751313, 1908144, 2573081, 2156769]⟩,
⟨50208,104750447330,17487922445,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 127720958, 127720958, 98094952, 62394813, 62394813, 62394813, 112167293, 62394813, 62394813, 62394813, 112167293, 58375513, 52386427, 95789434, 173368745, 147152090, 173368310],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657327, 3657327, 3053919, 3053919, 4043324, 6464554, 6464554, 6464554, 3509961, 6464554, 6464554, 6464554, 3509961, 6920120, 7735946, 4140829, 2196136, 2619586, 2196141]⟩,
⟨47855,105655906016,18177856409,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 108315102, 108315102, 132350231, 132350231, 101650423, 64656327, 64656327, 64656327, 112551526, 64656327, 64656327, 64656327, 112551526, 60491346, 52523961, 95845547, 174135147, 147168682, 174134712],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3643961, 3643961, 2943680, 2943680, 3892957, 6232278, 6232278, 6232278, 3496596, 6232278, 6232278, 6232278, 3496596, 6676078, 7714266, 4138456, 2186875, 2619309, 2186881]⟩,
⟨54277,105045930540,17713118919,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 101078463, 101078463, 123840609, 123840609, 99255688, 63133118, 63133118, 63133118, 105314887, 63133118, 63133118, 63133118, 105314887, 59066258, 49933656, 94788719, 173618948, 146856174, 173618513],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 3917147, 3917147, 3162613, 3162613, 3994235, 6388724, 6388724, 6388724, 3748325, 6388724, 6388724, 6388724, 3748325, 6840449, 8125705, 4183151, 2193113, 2624989, 2193118]⟩]  -- adjusted tangent
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg mn ≤ 103745676911577333 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 ![5000000000000,1490000000000,0,0] 103745676911577333 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_15_9_8_0_0 103745676911577333 ≤ 106071332272688443 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,13739281983,0,200583871],
![0,0,0,0],
![1304985387669,118744146959,6622619593,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,773784677],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9090376486,0,207766501],
![0,0,0,0],
![0,396850820181,70649882585,1672042447],
![5965100034672,0,0,0],
![39117082418781,0,0,0],
![0,991194035538,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218989529859,119131368892,24492698795,389893477]
  | some i => match i.val with
    | 1 => ![449053918085,132000920761,16861192021,402137066]
    | 3 => ![414342916038,132000929649,16861192021,437540770]
    | 4 => ![414342916038,132000929649,16861192021,437540770]
    | 5 => ![1842475964588,119780279724,18233869964,531960394]
    | 7 => ![2032392768174,116494077173,20113360057,430148388]
    | 9 => ![1827857336359,118295734891,24451918800,481602697]
    | 10 => ![2029779504400,116457614020,20087497152,431047846]
    | 12 => ![1706725617109,117988429121,23260555911,517045734]
    | 13 => ![2017632727974,116288012134,19967288100,442241104]
    | 15 => ![3337734502263,116039026010,19293566371,458653740]
    | 16 => ![3629876735458,139970025986,39031854439,332468804]
    | 17 => ![2194214675552,116039026010,19293566371,458653740]
    | 18 => ![2539696273726,119929392788,23081772230,383071477]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131978697787,16857374344,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 104551248, 104551248, 141853527, 169960505],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2697420, 5206122, 5206122, 5206122, 2697420, 5577972, 6319644, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,131978706674,16857374344,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 129133695, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 3014346, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3774888, 3774888, 2737165, 2239589]⟩,
⟨67524,131978706674,16857374344,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,119760041923,18229885783,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 166755538, 166755538, 128075115, 81464121, 81464121, 81464121, 153373903, 81464121, 81464121, 81464121, 153373903, 76216432, 78291719, 106075838, 106075838, 143601198, 171226813],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2292985, 2292985, 3043999, 4905071, 4905071, 4905071, 2515928, 4905071, 4905071, 4905071, 2515928, 5257949, 5114330, 3721855, 3721855, 2696499, 2222018]⟩,
⟨53724,116474373196,20109066384,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 170456466, 179364542, 137759350, 87623930, 87623930, 87623930, 164971073, 87623930, 87623930, 87623930, 164971073, 81979443, 82976148, 108163329, 108163329, 144166353, 171613455],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2231326, 2123687, 2824843, 4544443, 4544443, 4544443, 2322715, 4544443, 4544443, 4544443, 2322715, 4874409, 4815104, 3649241, 3649241, 2684083, 2217346]⟩,
⟨51492,118275738246,24446927503,0,0,0,0,[121355554, 121355554, 121355554, 121355554, 121355554, 121355554, 102918698, 102918698, 170456466, 170456466, 160114148, 95282606, 95282606, 95282606, 170456466, 95282606, 95282606, 95282606, 175340732, 95282606, 77931137, 112007094, 112007094, 143557696, 171197052],[3232223, 3232223, 3232223, 3232223, 3232223, 3232223, 3839320, 3839320, 2231326, 2231326, 2403633, 4162263, 4162263, 4162263, 2231326, 4162263, 4162263, 4162263, 2172308, 4162263, 5139283, 3515534, 3515534, 2697455, 2222377]⟩,
⟨54930,116437915966,20083210395,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 179191034, 179191034, 137626088, 87539167, 87539167, 87539167, 164811489, 87539167, 87539167, 87539167, 164811489, 81900141, 82911687, 108134604, 108134604, 144158576, 171608135],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2125783, 2125783, 2827771, 4548726, 4548726, 4548726, 2325374, 4548726, 4548726, 4548726, 2325374, 4879128, 4818939, 3650240, 3650240, 2684254, 2217410]⟩,
⟨51440,117968482396,23255750794,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 170456466, 170456466, 153975548, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 110520167, 111359634, 143197232, 170950446],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2231326, 2231326, 2505904, 4342036, 4342036, 4342036, 2261950, 4342036, 4342036, 4342036, 2261950, 4342036, 5346053, 3567257, 3538056, 2705374, 2225357]⟩,
⟨59598,116268341632,19962982291,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 178384584, 178384584, 137006701, 87145196, 87145196, 87145196, 164069754, 87145196, 87145196, 87145196, 164069754, 81531548, 82612079, 107777074, 107777074, 144122430, 171583406],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2135528, 2135528, 2841379, 4568633, 4568633, 4568633, 2337731, 4568633, 4568633, 4568633, 2337731, 4901059, 4836766, 3662677, 3662677, 2685048, 2217709]⟩,
⟨49350,116019395954,19289421981,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 173864760, 133535290, 84937151, 84937151, 84937151, 159912632, 84937151, 84937151, 84937151, 159912632, 79465739, 115173298, 107252810, 107252810, 148050792, 172662067],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2231326, 2190143, 2917645, 4698422, 4698422, 4698422, 2406990, 4698422, 4698422, 4698422, 2406990, 5033082, 3405396, 3680913, 3680913, 2604613, 2204675]⟩,
⟨29424,139946508477,39024589492,0,0,0,0,[170456466, 170456466, 202924353, 202924353, 208811822, 202924353, 170456466, 202924353, 170456466, 146945235, 235238525, 149627078, 149627078, 149627078, 202924353, 149627078, 149627078, 149627078, 202924353, 139988523, 122379191, 129175507, 129175507, 148920149, 174865691],[2231326, 2231326, 1839006, 1839006, 1790501, 1839006, 2231326, 1839006, 2231326, 2623032, 1572781, 2578351, 2578351, 2578351, 1839006, 2578351, 2578351, 2578351, 1839006, 2775869, 3203549, 3013428, 3013428, 2590129, 2178048]⟩,
⟨50208,116019395954,19289414657,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 173864760, 173864760, 133535290, 84937151, 84937151, 84937151, 159912632, 84937151, 84937151, 84937151, 159912632, 79465739, 86967597, 107252810, 107252810, 144647903, 171942900],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2190143, 2190143, 2917645, 4698422, 4698422, 4698422, 2406990, 4698422, 4698422, 4698422, 2406990, 5033082, 4577607, 3680913, 3680913, 2673504, 2213365]⟩,
⟨47855,119909130764,23077014687,0,0,0,0,[150071904, 150071904, 150071904, 150071904, 150071904, 150071904, 142423220, 142423220, 146945235, 170456466, 153054350, 97352553, 97352553, 97352553, 170456466, 97352553, 97352553, 97352553, 183287308, 91081376, 95489135, 111460251, 111460251, 145675988, 172646248],[2570940, 2570940, 2570940, 2570940, 2570940, 2570940, 2722379, 2722379, 2623032, 2231326, 2521252, 4074722, 4074722, 4074722, 2231326, 4074722, 4074722, 4074722, 2076287, 4369737, 4153529, 3534556, 3534556, 2650917, 2204866]⟩,
⟨67749,119111236503,24487592260,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 202924353, 208744373, 160324271, 101976699, 101976699, 101976699, 191993263, 101976699, 101976699, 101976699, 170456466, 95407648, 87578684, 113027323, 113027323, 144721628, 171993338],[2616726, 2616726, 2616726, 2616726, 2616726, 2616726, 3140637, 3140637, 1839006, 1791056, 2400132, 3879159, 3879159, 3879159, 1971090, 3879159, 3879159, 3879159, 2231326, 4156975, 4546729, 3480045, 3480045, 2671884, 2212756]⟩]  -- adjusted tangent
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg mn ≤ 118383193404943296 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 ![5000000000000,1490000000000,0,0] 118383193404943296 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_0_0_0_0 118383193404943296 ≤ 120859671050963983 := by decide +kernel
end p_16_0_0_0_0_v

namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,13699703456,0,200583871],
![0,0,0,0],
![1304985387669,118718323930,6631575243,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,767100825],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9084581536,0,207679636],
![0,0,0,0],
![0,343774453461,66200614082,1837973843],
![4228028193261,0,0,0],
![39377743682600,0,0,0],
![0,1064977911500,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2218989529859,119131385065,24492698728,389893477]
  | some i => match i.val with
    | 1 => ![449053918085,132040499288,16852236370,402137066]
    | 3 => ![414342916038,132040508177,16852236370,437540770]
    | 4 => ![414342916038,132040508177,16852236370,437540770]
    | 5 => ![1842475964588,119819846695,18233869954,538111464]
    | 7 => ![2032392768174,116494077173,20113360168,430148594]
    | 9 => ![1866847953283,116404723998,23882056380,470798278]
    | 10 => ![2029779504400,116457584968,20087497368,431241629]
    | 12 => ![1706725617109,117738591227,23251600260,517045734]
    | 13 => ![2017632727974,116287875494,19967288136,446271315]
    | 15 => ![2507623933850,116078614894,19293566058,464805196]
    | 16 => ![3540948945772,138765045737,38204610926,332468804]
    | 17 => ![2048675080040,116078614894,19293566058,464805196]
    | 18 => ![2521721751383,121001746836,22920110585,373904028]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132018269885,16848420148,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 99609600, 99609600, 137460021, 165603660],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2697420, 5206122, 5206122, 5206122, 2697420, 5577972, 6319644, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,132018278772,16848420148,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3979267, 3979267, 2833689, 2312176]⟩,
⟨67524,132018278772,16848420148,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,119799602467,18229885773,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 166815619, 166815619, 128121259, 81493472, 81493472, 81493472, 153429163, 81493472, 81493472, 81493472, 153429163, 76243893, 78291719, 101144137, 101144137, 139207692, 166869968],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2291984, 2291984, 3042706, 4903325, 4903325, 4903325, 2515007, 4903325, 4903325, 4903325, 2515007, 5256048, 5114330, 3914369, 3914369, 2793024, 2291079]⟩,
⟨53724,116474373196,20109066495,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 179424623, 179424623, 137805494, 87653281, 87653281, 87653281, 165026333, 87653281, 87653281, 87653281, 165026333, 82006904, 82976148, 103231628, 103231628, 139772847, 167256610],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2122961, 2122961, 2823829, 4542960, 4542960, 4542960, 2321794, 4542960, 4542960, 4542960, 2321794, 4872775, 4815104, 3826086, 3826086, 2780607, 2284637]⟩,
⟨51492,116385034537,23877157653,0,0,0,0,[123944227, 123944227, 123944227, 123944227, 123944227, 123944227, 105082536, 105082536, 170456466, 170456466, 157224028, 96458466, 96458466, 96458466, 170456466, 96458466, 96458466, 96458466, 129133695, 93562718, 78892866, 103079900, 103079900, 139280218, 166919586],[3159710, 3159710, 3159710, 3159710, 3159710, 3159710, 3756407, 3756407, 2231326, 2231326, 2451783, 4112534, 4112534, 4112534, 2231326, 4112534, 4112534, 4112534, 3014346, 4244354, 5072727, 3832502, 3832502, 2791430, 2290252]⟩,
⟨54930,116437886920,20083210611,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 179251115, 179251115, 137672233, 87568518, 87568518, 87568518, 164866748, 87568518, 87568518, 87568518, 146945235, 81927601, 82911687, 103202903, 103202903, 139765070, 167251290],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2125057, 2125057, 2826757, 4547243, 4547243, 4547243, 2324453, 4547243, 4547243, 4547243, 2623032, 4877494, 4818939, 3827300, 3827300, 2780778, 2284726]⟩,
⟨51440,117718685086,23246796598,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 170456466, 146945235, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 104963364, 104963364, 138803726, 166593601],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 1868563, 2231326, 2623032, 4342036, 4342036, 4342036, 2261950, 4342036, 4342036, 4342036, 2261950, 4342036, 5346053, 3760553, 3760553, 2801899, 2295683]⟩,
⟨59598,116268205013,19962982327,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 178444665, 178444665, 137052846, 87174547, 87174547, 87174547, 164125014, 87174547, 87174547, 87174547, 164125014, 81559009, 82612079, 102808035, 102808035, 139728924, 167226561],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2134802, 2134802, 2840365, 4567150, 4567150, 4567150, 2336810, 4567150, 4567150, 4567150, 2336810, 4899425, 4836766, 3844000, 3844000, 2781572, 2285138]⟩,
⟨49350,116058978407,19289421667,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 173924841, 133581435, 84966502, 84966502, 84966502, 159967891, 84966502, 84966502, 84966502, 159967891, 79493200, 94698049, 102321108, 102321108, 141187041, 168224109],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2231326, 2189417, 2916631, 4696675, 4696675, 4696675, 2406070, 4696675, 4696675, 4696675, 2406070, 5031182, 4186985, 3864593, 3864593, 2749538, 2268518]⟩,
⟨29424,138741723971,38197480360,0,0,0,0,[170456466, 205923357, 205923357, 170456466, 202924353, 202924353, 146945235, 197989179, 202924353, 170456466, 231022226, 146945235, 146945235, 146945235, 202924353, 146945235, 146945235, 146945235, 170456466, 137479438, 120185727, 123325012, 123325012, 144262012, 170327802],[2231326, 1814298, 1814298, 2231326, 1839006, 1839006, 2623032, 1898639, 1839006, 2231326, 1607517, 2623032, 2623032, 2623032, 1839006, 2623032, 2623032, 2623032, 2231326, 2830993, 3264991, 3177056, 3177056, 2681982, 2233470]⟩,
⟨50208,116058978407,19289414344,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 173924841, 133581435, 84966502, 84966502, 84966502, 159967891, 84966502, 84966502, 84966502, 146945235, 79493200, 83377760, 102321108, 102321108, 139821300, 167289758],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2231326, 2189417, 2916631, 4696675, 4696675, 4696675, 2406070, 4696675, 4696675, 4696675, 2623032, 5031182, 4791207, 3864593, 3864593, 2779543, 2284085]⟩,
⟨47855,120981310615,22915379303,0,0,0,0,[153764882, 153764882, 153764882, 153764882, 153764882, 153764882, 141425706, 141425706, 170456466, 198254373, 152267519, 96852077, 96852077, 96852077, 182345053, 96852077, 96852077, 96852077, 182345053, 90613139, 95045785, 106348997, 106348997, 141228993, 168252810],[2509414, 2509414, 2509414, 2509414, 2509414, 2509414, 2744294, 2744294, 2231326, 1895435, 2534361, 4095888, 4095888, 4095888, 2087672, 4095888, 4095888, 4095888, 2087672, 4393397, 4172279, 3712353, 3712353, 2748616, 2268040]⟩,
⟨67749,119111252673,24487592193,0,0,0,0,[147323708, 147323708, 147323708, 147323708, 147323708, 147323708, 124625145, 124625145, 202924353, 170456466, 160370415, 102006050, 102006050, 102006050, 170456466, 102006050, 102006050, 102006050, 192048522, 95435108, 87578684, 106444390, 106444390, 140328122, 167636493],[2616726, 2616726, 2616726, 2616726, 2616726, 2616726, 3140637, 3140637, 1839006, 2231326, 2399363, 3877917, 3877917, 3877917, 2231326, 3877917, 3877917, 3877917, 1970422, 4155814, 4546729, 3709035, 3709035, 2768408, 2278308]⟩]  -- adjusted tangent
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg mn ≤ 116651970979444702 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 ![5000000000000,1490000000000,0,0] 116651970979444702 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_16_16_0_0_0 116651970979444702 ≤ 119128448625465389 := by decide +kernel
end p_16_16_0_0_0_v

namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![1304985387669,119202359392,6463707548,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793738434],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9193203994,0,209307858],
![0,0,0,0],
![0,396206001608,70649882585,1666574990],
![5965100034672,0,0,0],
![39117082418781,0,0,0],
![0,990575519609,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226058732,117022672971,20487773014,421925588]
  | some i => match i.val with
    | 1 => ![449053918085,131298626201,17020104065,402137066]
    | 3 => ![414342916038,131298635088,17020104065,437540770]
    | 4 => ![414342916038,131298635088,17020104065,437540770]
    | 5 => ![1842475964588,119077996255,18233870108,521458466]
    | 7 => ![2032392768174,116494077173,20113360063,430148001]
    | 9 => ![1821357896082,118106322993,24546908468,483403632]
    | 10 => ![2029779504400,116457573223,20087497131,430716066]
    | 12 => ![1706725617109,117988429121,23419468160,517045734]
    | 13 => ![2017632727974,116288012134,19967288192,433355907]
    | 15 => ![2507623914672,115336734069,19293566029,448151731]
    | 16 => ![3903718791476,146043309769,41710582910,274012940]
    | 17 => ![2497025787054,115336734069,19293566029,448151731]
    | 18 => ![2478231279293,116410769331,20054354611,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260574,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 146945235, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 104551248, 104551248, 141853527, 169960505],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 2446409, 2623032, 3242119, 5206122, 5206122, 5206122, 2697420, 5206122, 5206122, 5206122, 2697420, 5577972, 6319644, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,131276526197,17016260574,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3774888, 3774888, 2737165, 2239589]⟩,
⟨67524,131276526197,17016260574,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 104551248, 104551248, 141750234, 169960505],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,119057872536,18229885926,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 105899340, 105899340, 143601198, 171226813],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2310747, 2310747, 3066935, 4936061, 4936061, 4936061, 2532264, 4936061, 4936061, 4936061, 2532264, 5291670, 5114330, 3727994, 3727994, 2696499, 2222018]⟩,
⟨53724,116474373196,20109066390,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 170456466, 170456466, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 107986830, 107986830, 144166353, 171613455],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2231326, 2231326, 2842832, 4570760, 4570760, 4570760, 2339051, 4570760, 4570760, 4570760, 2339051, 4903402, 4815104, 3655380, 3655380, 2684083, 2217346]⟩,
⟨51492,118086357117,24541901740,0,0,0,0,[120924051, 120924051, 120924051, 120924051, 120924051, 120924051, 102558010, 102558010, 208041952, 170456466, 159784783, 95086603, 95086603, 95086603, 174980044, 95086603, 95086603, 95086603, 129133695, 95086603, 77770827, 111927313, 112911033, 143538355, 171183820],[3244310, 3244310, 3244310, 3244310, 3244310, 3244310, 3854574, 3854574, 1796843, 2231326, 2409120, 4170553, 4170553, 4170553, 2176666, 4170553, 4170553, 4170553, 3014346, 4170553, 5150378, 3518309, 3484090, 2697880, 2222537]⟩,
⟨54930,116437875177,20083210374,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 107958105, 107958105, 144158576, 171608135],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2138665, 2138665, 2845760, 4575043, 4575043, 4575043, 2341710, 4575043, 4575043, 4575043, 2341710, 4908121, 4818939, 3656380, 3656380, 2684254, 2217410]⟩,
⟨51440,117968482396,23414637229,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 170456466, 153975548, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 110520167, 111658821, 143197232, 170950446],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 1868563, 2231326, 2505904, 4342036, 4342036, 4342036, 2261950, 4342036, 4342036, 4342036, 2261950, 4342036, 5346053, 3567257, 3527649, 2705374, 2225357]⟩,
⟨59598,116268341632,19962982383,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 170456466, 177318485, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 163089206, 81044282, 82612079, 107824593, 107824593, 144122430, 171583406],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2231326, 2148410, 2859368, 4598029, 4598029, 4598029, 2354067, 4598029, 4598029, 4598029, 2354067, 4930052, 4836766, 3661024, 3661024, 2685048, 2217709]⟩,
⟨49350,115317218096,19289421638,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 170456466, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 94698049, 107076311, 107076311, 145580547, 172485568],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2231326, 2231326, 2935634, 4729411, 4729411, 4729411, 2423327, 4729411, 4729411, 4729411, 2423327, 5066803, 4186985, 3687053, 3687053, 2653014, 2206808]⟩,
⟨29424,146018805691,41702882819,0,0,0,0,[223369960, 202924353, 223369960, 202924353, 202924353, 223369960, 202924353, 218121612, 250671240, 250671240, 202924353, 146945235, 157885481, 157885481, 202924353, 157885481, 157885481, 157885481, 170456466, 147714943, 129133695, 131974188, 131974188, 149735049, 175423192],[1670561, 1839006, 1670561, 1839006, 1839006, 1670561, 1839006, 1713801, 1445636, 1445636, 1839006, 2623032, 2440763, 2440763, 1839006, 2440763, 2440763, 2440763, 2231326, 2610208, 3014346, 2951942, 2951942, 2576553, 2171312]⟩,
⟨50208,115317218096,19289414315,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 94436642, 107076311, 107076311, 145549009, 172485568],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2203025, 2203025, 2935634, 4729411, 4729411, 4729411, 2423327, 4729411, 4729411, 4729411, 2423327, 5066803, 4200194, 3687053, 3687053, 2653707, 2206808]⟩,
⟨47855,116391078887,20050088855,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 177902590, 177902590, 136636510, 86909730, 86909730, 86909730, 115173298, 86909730, 86909730, 86909730, 163626438, 81311251, 93973061, 107921295, 107921295, 145493080, 172521115],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2141352, 2141352, 2849512, 4581051, 4581051, 4581051, 3405396, 4581051, 4581051, 4581051, 2345117, 4914167, 4223619, 3657660, 3657660, 2654935, 2206378]⟩,
⟨60285,117002883127,20483356252,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 180810281, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 108402679, 108402679, 144278937, 171690478],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2106217, 2106217, 2800448, 4508754, 4508754, 4508754, 2300561, 4508754, 4508754, 4508754, 2300561, 4835092, 4759578, 3640915, 3640915, 2681610, 2216415]⟩]  -- adjusted tangent
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg mn ≤ 114680979306304712 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 ![5000000000000,1490000000000,0,0] 114680979306304712 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_0_0_0_0 114680979306304712 ≤ 117073895674522171 := by decide +kernel
end p_17_0_0_0_0_v

namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![1304985387669,119202359392,6463707548,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793738434],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9193203994,0,209307858],
![0,0,0,0],
![0,343101663910,66200614082,1833457831],
![4228028193261,0,0,0],
![39377743682600,0,0,0],
![0,1065058043130,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226058732,117022672971,20487773014,421925588]
  | some i => match i.val with
    | 1 => ![449053918085,131298626201,17020104065,402137066]
    | 3 => ![414342916038,131298635088,17020104065,437540770]
    | 4 => ![414342916038,131298635088,17020104065,437540770]
    | 5 => ![1842475964588,119077996255,18233870108,521458466]
    | 7 => ![2032392768174,116494077173,20113360063,430148001]
    | 9 => ![1873551299875,115650855932,23784082466,468940700]
    | 10 => ![2029779504400,116457573223,20087497131,430716066]
    | 12 => ![1706725617109,116996718140,23419467955,517045734]
    | 13 => ![2017632727974,116287857945,19967288192,433355907]
    | 15 => ![2882185864363,115336745636,19293566029,448152004]
    | 16 => ![4273352945487,157432692063,45111850537,332468804]
    | 17 => ![2194214675552,115336745636,19293566029,448152004]
    | 18 => ![2203092259978,116410769331,20054354611,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260574,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 99609600, 99609600, 137460021, 165603660],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2697420, 5206122, 5206122, 5206122, 2697420, 5577972, 6319644, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,131276526197,17016260574,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3979267, 3979267, 2833689, 2312176]⟩,
⟨67524,131276526197,17016260574,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 99609600, 99609600, 137356728, 165603660],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,119057872536,18229885926,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 100957692, 100957692, 139207692, 166869968],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2310747, 2310747, 3066935, 4936061, 4936061, 4936061, 2532264, 4936061, 4936061, 4936061, 2532264, 5291670, 5114330, 3922254, 3922254, 2793024, 2291079]⟩,
⟨53724,116474373196,20109066390,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 178298443, 146945235, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 103045182, 103045182, 139772847, 167256610],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2136569, 2623032, 2842832, 4570760, 4570760, 4570760, 2339051, 4570760, 4570760, 4570760, 2339051, 4903402, 4815104, 3833971, 3833971, 2780607, 2284637]⟩,
⟨51492,115631288932,23779199655,0,0,0,0,[124389286, 124389286, 124389286, 124389286, 124389286, 124389286, 105454555, 105454555, 170456466, 202924353, 155854256, 96660626, 96660626, 96660626, 170456466, 96660626, 96660626, 96660626, 170456466, 92747578, 79058212, 102865480, 102865480, 139300166, 166933233],[3147244, 3147244, 3147244, 3147244, 3147244, 3147244, 3743466, 3743466, 2231326, 1839006, 2474604, 4103984, 4103984, 4103984, 2231326, 4103984, 4103984, 4103984, 2231326, 4285543, 5061285, 3841571, 3841571, 2790992, 2290025]⟩,
⟨54930,116437875177,20083210374,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 103016457, 103016457, 139765070, 167251290],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2138665, 2138665, 2845760, 4575043, 4575043, 4575043, 2341710, 4575043, 4575043, 4575043, 2341710, 4908121, 4818939, 3835186, 3835186, 2780778, 2284726]⟩,
⟨51440,116976932512,23414637024,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 170456466, 153975548, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 104878164, 104878164, 138803726, 166593601],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 1868563, 2231326, 2505904, 4342036, 4342036, 4342036, 2261950, 4342036, 4342036, 4342036, 2261950, 4342036, 5346053, 3763516, 3763516, 2801899, 2295683]⟩,
⟨59598,116268187467,19962982383,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 170456466, 170456466, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 146945235, 81044282, 82612079, 102882945, 102882945, 139728924, 167226561],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2231326, 2231326, 2859368, 4598029, 4598029, 4598029, 2354067, 4598029, 4598029, 4598029, 2623032, 4930052, 4836766, 3840832, 3840832, 2781572, 2285138]⟩,
⟨49350,115317229662,19289421638,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 170456466, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 103936881, 102134663, 102134663, 142301663, 168128723],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2203025, 2231326, 2935634, 4729411, 4729411, 4729411, 2423327, 4729411, 4729411, 4729411, 2423327, 5066803, 3796259, 3872478, 3872478, 2725050, 2270107]⟩,
⟨29424,157406337845,45103597929,0,0,0,0,[202924353, 202924353, 250671240, 170456466, 250671240, 250671240, 170456466, 202924353, 202924353, 146945235, 202924353, 169032737, 169032737, 169032737, 202924353, 169032737, 146945235, 169032737, 170456466, 158144125, 138250977, 130810221, 130810221, 146441501, 171818866],[1839006, 1839006, 1445636, 2231326, 1445636, 1445636, 2231326, 1839006, 1839006, 2623032, 1839006, 2255046, 2255046, 2255046, 1839006, 2255046, 2623032, 2255046, 2231326, 2436454, 2814042, 2977514, 2977514, 2634099, 2214864]⟩,
⟨50208,115317229662,19289414315,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 86967597, 102134663, 102134663, 140254397, 167586055],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2203025, 2203025, 2935634, 4729411, 4729411, 4729411, 2423327, 4729411, 4729411, 4729411, 2423327, 5066803, 4577607, 3872478, 3872478, 2770028, 2279148]⟩,
⟨47855,116391078887,20050088855,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 177902590, 177902590, 136636510, 86909730, 86909730, 86909730, 163626438, 86909730, 86909730, 86909730, 163626438, 81311251, 87186565, 102979647, 102979647, 140280815, 167604128],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2141352, 2141352, 2849512, 4581051, 4581051, 4581051, 2345117, 4581051, 4581051, 4581051, 2345117, 4914167, 4566543, 3836742, 3836742, 2769447, 2278847]⟩,
⟨60285,117002883127,20483356252,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 180810281, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 103461031, 103461031, 139885431, 167333633],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2106217, 2106217, 2800448, 4508754, 4508754, 4508754, 2300561, 4508754, 4508754, 4508754, 2300561, 4835092, 4759578, 3816384, 3816384, 2778134, 2283354]⟩]  -- adjusted tangent
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg mn ≤ 112952215592390136 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 ![5000000000000,1490000000000,0,0] 112952215592390136 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_0_0_0 112952215592390136 ≤ 115345131960607595 := by decide +kernel
end p_17_16_0_0_0_v

namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![1304985387669,119202359392,6463707548,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793738434],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9193203994,0,209307858],
![0,0,0,0],
![0,296757813265,62537409594,1988319016],
![2897235929347,0,0,0],
![39008767789398,0,0,0],
![0,1136154360521,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226058732,117022672971,20487773207,421925588]
  | some i => match i.val with
    | 1 => ![449053918085,131298626201,17020104316,402137066]
    | 3 => ![414342916038,131298635088,17020104316,437540770]
    | 4 => ![414342916038,131298635088,17020104316,437540770]
    | 5 => ![1842475964588,119077996255,18233870108,521458466]
    | 7 => ![2032392768174,116494077173,20113360063,430148001]
    | 9 => ![1873551299875,115650806892,23784082466,468940700]
    | 10 => ![2029779504400,116457573223,20087497198,430716066]
    | 12 => ![1706725617109,116996807068,23605132388,517045734]
    | 13 => ![2017632727974,116287857945,19967288192,433355907]
    | 15 => ![2882185864363,115336734069,19293566417,448151731]
    | 16 => ![4273352945487,157432692063,45111850690,332468804]
    | 17 => ![2194214675552,115336734069,19293566417,448151731]
    | 18 => ![2203092259978,116410769331,20054354611,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260825,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 115173298, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 95541006, 95541011, 132401847, 160586905],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 2446409, 2446409, 3405396, 5206122, 5206122, 5206122, 2697420, 5206122, 5206122, 5206122, 2697420, 5577972, 6319644, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,131276526197,17016260825,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 95541006, 95541011, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 4151335, 4151335, 2944815, 2395757]⟩,
⟨67524,131276526197,17016260825,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 146945235, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 129133695, 72007441, 62949534, 95541006, 95541011, 132298554, 160586905],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2623032, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 3014346, 5577972, 6407580, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,119057872536,18229885926,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 96889098, 96889102, 134149518, 161853213],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2310747, 2310747, 3066935, 4936061, 4936061, 4936061, 2532264, 4936061, 4936061, 4936061, 2532264, 5291670, 5114330, 4094322, 4094322, 2904150, 2374660]⟩,
⟨53724,116474373196,20109066390,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 178298443, 146945235, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 98976588, 98976593, 134714673, 162239855],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2136569, 2623032, 2842832, 4570760, 4570760, 4570760, 2339051, 4570760, 4570760, 4570760, 2339051, 4903402, 4815104, 4006038, 4006038, 2891734, 2368218]⟩,
⟨51492,115631239899,23779199655,0,0,0,0,[124389286, 124389286, 124389286, 124389286, 124389286, 124389286, 105454555, 105454555, 170456466, 202924353, 155854256, 96660626, 96660626, 96660626, 170456466, 96660626, 96660626, 96660626, 170456466, 92747578, 79058212, 98416584, 103053549, 134241992, 161916478],[3147244, 3147244, 3147244, 3147244, 3147244, 3147244, 3743466, 3743466, 2231326, 1839006, 2474604, 4103984, 4103984, 4103984, 2231326, 4103984, 4103984, 4103984, 2231326, 4285543, 5061285, 4029722, 3833617, 2902119, 2373606]⟩,
⟨54930,116437875177,20083210441,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 98947863, 98947868, 134706896, 162234535],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2138665, 2138665, 2845760, 4575043, 4575043, 4575043, 2341710, 4575043, 4575043, 4575043, 2341710, 4908121, 4818939, 4007253, 4007253, 2891905, 2368307]⟩,
⟨51440,116977021426,23600271297,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 170456466, 201723822, 154932199, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 99918396, 102854795, 133745552, 161576846],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 2231326, 1853512, 2489966, 4342036, 4342036, 4342036, 2261950, 4342036, 4342036, 4342036, 2261950, 4342036, 5346053, 3966208, 3842023, 2913025, 2379264]⟩,
⟨59598,116268187467,19962982383,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 170456466, 170456466, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 146945235, 81044282, 82612079, 98814351, 98814355, 134670750, 162209806],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2231326, 2231326, 2859368, 4598029, 4598029, 4598029, 2354067, 4598029, 4598029, 4598029, 2623032, 4930052, 4836766, 4012900, 4012900, 2892699, 2368719]⟩,
⟨49350,115317218096,19289422027,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 170456466, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 103936881, 98066069, 98066074, 137243489, 163111968],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2203025, 2231326, 2935634, 4729411, 4729411, 4729411, 2423327, 4729411, 4729411, 4729411, 2423327, 5066803, 3796259, 4044546, 4044546, 2836176, 2353688]⟩,
⟨29424,157406337845,45103598082,0,0,0,0,[202924353, 202924353, 250671240, 170456466, 250671240, 250671240, 170456466, 202924353, 202924353, 146945235, 202924353, 169032737, 169032737, 169032737, 202924353, 169032737, 169032737, 169032737, 170456466, 158144125, 138250977, 126741627, 126741632, 141383327, 166802111],[1839006, 1839006, 1445636, 2231326, 1445636, 1445636, 2231326, 1839006, 1839006, 2623032, 1839006, 2255046, 2255046, 2255046, 1839006, 2255046, 2255046, 2255046, 2231326, 2436454, 2814042, 3081351, 3081351, 2745225, 2292209]⟩,
⟨50208,115317218096,19289414703,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 86967597, 98066069, 98066074, 135196223, 162569300],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2203025, 2203025, 2935634, 4729411, 4729411, 4729411, 2423327, 4729411, 4729411, 4729411, 2423327, 5066803, 4577607, 4044546, 4044546, 2881154, 2362729]⟩,
⟨47855,116391078887,20050088855,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 177902590, 177902590, 136636510, 86909730, 86909730, 86909730, 163626438, 86909730, 86909730, 86909730, 163626438, 81311251, 87186565, 98911053, 98911057, 135222641, 162587373],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2141352, 2141352, 2849512, 4581051, 4581051, 4581051, 2345117, 4581051, 4581051, 4581051, 2345117, 4914167, 4566543, 4008810, 4008810, 2880574, 2362428]⟩,
⟨60285,117002883127,20483356445,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 180810281, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 99392437, 99392442, 134827257, 162316878],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2106217, 2106217, 2800448, 4508754, 4508754, 4508754, 2300561, 4508754, 4508754, 4508754, 2300561, 4835092, 4759578, 3988452, 3988451, 2889260, 2366935]⟩]  -- adjusted tangent
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg mn ≤ 111014748849323651 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 ![5000000000000,1490000000000,0,0] 111014748849323651 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_17_16_16_0_0 111014748849323651 ≤ 113407665217541110 := by decide +kernel
end p_17_16_16_0_0_v

namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,27483900084,0,191741614],
![0,0,0,0],
![1383874241574,119282540056,6297587711,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845832757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182376],
![0,0,0,0],
![0,290172901428,61488195716,1999739457],
![2897235929347,0,0,0],
![39008767789398,0,0,0],
![0,1144961246544,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686827831752,113135174182,25661505057,424417265]
  | some i => match i.val with
    | 1 => ![449053918085,125927590563,18235438031,402136969]
    | 3 => ![414342916038,122971526356,18904326236,437540770]
    | 4 => ![414342916038,125927590563,18235438031,437540770]
    | 5 => ![1380180865694,105744364762,18235438031,524693522]
    | 7 => ![1510947868519,105763286668,18249948722,477101997]
    | 9 => ![1354109254038,105744257872,20655888718,535643274]
    | 10 => ![1509746511832,105744364762,18235438031,477715141]
    | 12 => ![1289632427342,106990933542,20346444328,562722740]
    | 13 => ![1520035165734,105907383863,19207942329,474028096]
    | 15 => ![1877488368186,105744364762,18235438031,477715141]
    | 16 => ![4003836360038,134013465583,45712380860,332468804]
    | 17 => ![2565459556996,105744364762,18235438031,477715141]
    | 18 => ![2565459556996,117617073105,24448008583,348458700]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231397116,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 95541006, 95541011, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2329138, 2329138, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,122950770156,18900176664,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 169072918, 169072918, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 96283924, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2254377, 2254377, 2998501, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 4151335, 4119916, 2944815, 2395757]⟩,
⟨67524,125906354167,18231397116,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 95541006, 95541011, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,105726407014,18231453594,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 95541006, 95541011, 133716334, 160586905],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5363443, 4151335, 4151335, 2913667, 2395757]⟩,
⟨53724,105745325847,18245957749,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 164682869, 164682869, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 151467542, 75269100, 77926619, 95557123, 95557127, 134105471, 160603022],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2327516, 2327516, 3088590, 4965320, 4965320, 4965320, 2547689, 4965320, 4965320, 4965320, 2547689, 5323509, 5139596, 4150653, 4150653, 2905118, 2395488]⟩,
⟨51492,105726300142,20651514064,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 180823689, 180823689, 138880020, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 166313111, 82646346, 74058090, 95541006, 98229329, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2106055, 2106055, 2800222, 4508424, 4508424, 4508424, 2300356, 4508424, 4508424, 4508424, 2300356, 4834727, 5414658, 4151335, 4037641, 2915372, 2380481]⟩,
⟨54930,105726407014,18231452130,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 77896986, 95541006, 95541011, 134101896, 160586905],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5141647, 4151335, 4151335, 2905196, 2395757]⟩,
⟨51440,106972773296,20342112592,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 170456466, 178747708, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 96932217, 97885639, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2231326, 2131140, 2835252, 4559670, 4559670, 4559670, 2354748, 4559670, 4559670, 4559670, 2354748, 4891185, 5541315, 4092498, 4052177, 2919587, 2382668]⟩,
⟨59598,105889399633,19203759871,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 171109796, 146945235, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 95723051, 96621141, 134132513, 161667035],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2223432, 2623032, 2964131, 4778503, 4778503, 4778503, 2449206, 4778503, 4778503, 4778503, 2449206, 5120223, 5124084, 4143636, 4105654, 2904524, 2377761]⟩,
⟨49350,105726407014,18231465527,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 95541006, 95541011, 135196223, 160586905],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4577607, 4151335, 4151335, 2881154, 2395757]⟩,
⟨29424,133990915683,45704030700,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 202924353, 202924353, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 170456466, 202924353, 159476141, 139415437, 118604318, 126058789, 141523814, 166898223],[2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 1839006, 1839006, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 2231326, 1839006, 2414262, 2788459, 3309289, 3100479, 2742139, 2290608]⟩,
⟨50208,105726407014,18231458203,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 146945235, 80404006, 80404006, 80404006, 151378006, 75224606, 103936881, 95541006, 95541011, 137243489, 160586905],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2623032, 4968150, 4968150, 4968150, 2549180, 5326588, 3796259, 4151335, 4151335, 2836176, 2395757]⟩,
⟨47855,117597186704,24443029103,0,0,0,0,[164015165, 164015165, 164015165, 164015165, 164015165, 164015165, 150853419, 150853419, 202924353, 206264022, 158419245, 100764978, 100764978, 100764978, 189711936, 100764978, 100764978, 100764978, 189711936, 94273983, 103936881, 102441113, 102441118, 137243489, 163969905],[2338641, 2338641, 2338641, 2338641, 2338641, 2338641, 2557920, 2557920, 1839006, 1811491, 2431871, 3930404, 3930404, 3930404, 1998656, 3930404, 3930404, 3930404, 1998656, 4208413, 3796259, 3859518, 3859518, 2836176, 2339395]⟩,
⟨67749,113116015839,25656208657,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 108291193, 108291193, 214405049, 202924353, 164671889, 100581188, 100581188, 100581188, 185091277, 100581188, 100581188, 100581188, 185091277, 97994881, 82264819, 103788906, 103788910, 134628855, 162181144],[2848429, 2848429, 2848429, 2848429, 2848429, 2848429, 3644793, 3644793, 1744420, 1839006, 2327699, 3938177, 3938177, 3938177, 2054489, 3938177, 3938177, 3938177, 2054489, 4047557, 4857429, 3802517, 3802517, 2893619, 2369196]⟩]  -- adjusted tangent
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg mn ≤ 110481977449269006 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 ![5000000000000,1490000000000,0,0] 110481977449269006 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_18_16_16_0_0 110481977449269006 ≤ 112958455095289693 := by decide +kernel
end p_18_16_16_0_0_v

namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,27483900084,0,191741614],
![0,0,0,0],
![1383874241574,119282540056,6297587711,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845941636],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182376],
![0,0,0,0],
![0,390685213946,69600668707,1660936876],
![5965100034672,0,0,0],
![39117082418781,0,0,0],
![0,998199969849,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,107434768028,21442002550,458841332]
  | some i => match i.val with
    | 1 => ![449053918085,125927590563,18235437689,402136969]
    | 3 => ![414342916038,122971526356,18904326236,437540770]
    | 4 => ![414342916038,125927590563,18235437689,437540770]
    | 5 => ![1380180865694,105744687523,18235437792,524693522]
    | 7 => ![1510947868519,105763286668,18249948722,477101516]
    | 9 => ![1354109254038,105744298500,20655888718,535643274]
    | 10 => ![1509746511832,105744687523,18235437792,477606617]
    | 12 => ![1289632427342,106990901855,20346444446,562722740]
    | 13 => ![1520035165734,105907420777,19207941940,474028096]
    | 15 => ![1877488368186,105744687523,18235437792,477606617]
    | 16 => ![3586992484109,132511820780,41876702746,332468804]
    | 17 => ![2165819664502,105744687523,18235437792,477606617]
    | 18 => ![1950866205089,108300189944,19924944285,434285740]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231396774,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 104551248, 104551248, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2329138, 2329138, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,122950770156,18900176664,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 169072918, 169072918, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 105294161, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2254377, 2254377, 2998501, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3774888, 3749046, 2737165, 2239589]⟩,
⟨67524,125906354167,18231396774,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 104551248, 104551248, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,105726729723,18231453355,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 104551248, 104551248, 143168014, 169960505],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5363443, 3774888, 3774888, 2706016, 2239589]⟩,
⟨53724,105745325847,18245957749,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 164682869, 164682869, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 129133695, 75269100, 77926619, 104567365, 104567365, 143557151, 169976622],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2327516, 2327516, 3088590, 4965320, 4965320, 4965320, 2547689, 4965320, 4965320, 4965320, 3014346, 5323509, 5139596, 3774328, 3774328, 2697467, 2239321]⟩,
⟨51492,105726340763,20651514064,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 180823689, 180823689, 138880020, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 146945235, 82646346, 74058090, 104551248, 104551248, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2106055, 2106055, 2800222, 4508424, 4508424, 4508424, 2300356, 4508424, 4508424, 4508424, 2623032, 4834727, 5414658, 3774888, 3774888, 2707721, 2226240]⟩,
⟨54930,105726729723,18231451891,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 129133695, 75224606, 77896986, 104551248, 104551248, 143553576, 169960505],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2623032, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 3014346, 5326588, 5141647, 3774888, 3774888, 2697546, 2239589]⟩,
⟨51440,106972741615,20342112710,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 178747708, 146945235, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 106895877, 106895877, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2131140, 2623032, 2835252, 4559670, 4559670, 4559670, 2354748, 4559670, 4559670, 4559670, 2354748, 4891185, 5541315, 3693330, 3693330, 2711936, 2227826]⟩,
⟨59598,105889436542,19203759483,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 171109796, 171109796, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 104894917, 104894917, 143584193, 171040635],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2223432, 2223432, 2964131, 4778503, 4778503, 4778503, 2449206, 4778503, 4778503, 4778503, 2449206, 5120223, 5124084, 3762934, 3762934, 2696873, 2224267]⟩,
⟨49350,105726729723,18231465288,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 104551248, 104551248, 144647903, 169960505],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4577607, 3774888, 3774888, 2673504, 2239589]⟩,
⟨29424,132489514813,41868975670,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 170456466, 170456466, 170456466, 202924353, 202924353, 248222097, 157885481, 157885481, 157885481, 170456466, 157885481, 157885481, 157885481, 170456466, 147714943, 129133695, 130808859, 130808859, 149735049, 175423192],[2231326, 2231326, 1839006, 2231326, 1839006, 2231326, 2231326, 2231326, 1839006, 1839006, 1465814, 2440763, 2440763, 2440763, 2231326, 2440763, 2440763, 2440763, 2231326, 2610208, 3014346, 2977543, 2977543, 2576553, 2171312]⟩,
⟨50208,105726729723,18231457964,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 94079483, 104551248, 104551248, 145505920, 169960505],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4218241, 3774888, 3774888, 2654653, 2239589]⟩,
⟨47855,108281817017,19920699550,0,0,0,0,[133671116, 133671116, 133671116, 133671116, 133671116, 133671116, 122944386, 122944386, 175919973, 175919973, 135113764, 85941164, 85941164, 85941164, 161802903, 85941164, 85941164, 85941164, 161802903, 80405077, 88777510, 106427730, 106427730, 144866261, 171836987],[2914660, 2914660, 2914660, 2914660, 2914660, 2914660, 3187717, 3187717, 2165309, 2165309, 2882966, 4638682, 4638682, 4638682, 2375498, 4638682, 4638682, 4638682, 2375498, 4968086, 4486152, 3709614, 3709614, 2668706, 2214645]⟩,
⟨60285,107416535684,21437430779,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 129133695, 170456466, 142930539, 90913145, 90913145, 90913145, 171163732, 90913145, 90913145, 90913145, 171163732, 85056777, 79258368, 108112679, 108112679, 143717820, 171306598],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 3014346, 2231326, 2711234, 4378238, 4378238, 4378238, 2222780, 4378238, 4378238, 4378238, 2222780, 4691304, 5047433, 3651003, 3651003, 2693937, 2221054]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg mn ≤ 110069579155132362 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 ![5000000000000,1490000000000,0,0] 110069579155132362 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_0_0_0_0 110069579155132362 ≤ 112462495523349821 := by decide +kernel
end p_19_0_0_0_0_v

namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,27483900084,0,191741614],
![0,0,0,0],
![1383874241574,119282540056,6297587711,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845832757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182376],
![0,0,0,0],
![0,337694211383,65151400204,1844878273],
![4228028193261,0,0,0],
![39377743682600,0,0,0],
![0,1072687469844,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,107288535643,21470584433,458841332]
  | some i => match i.val with
    | 1 => ![449053918085,125927590563,18235437689,402136969]
    | 3 => ![414342916038,122971526356,18904326236,437540770]
    | 4 => ![414342916038,125927590563,18235437689,437540770]
    | 5 => ![1380180865694,105744292876,18235437792,524693522]
    | 7 => ![1510947868519,105763286668,18249948722,477101508]
    | 9 => ![1354109254038,105744292876,20655888718,535643274]
    | 10 => ![1509746511832,105744292876,18235437792,477715553]
    | 12 => ![1289632427342,106990901855,20346444446,562722740]
    | 13 => ![1520035165734,105907410051,19207941940,474028096]
    | 15 => ![1763018078037,105744292876,18235437792,477715553]
    | 16 => ![3541824181754,132511820780,41461077301,332468804]
    | 17 => ![1877488368186,105744292876,18235437792,477715553]
    | 18 => ![1950593673544,108295744184,19922492609,434339550]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231396774,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 115173298, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 99609600, 99609600, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2329138, 3405396, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,122950770156,18900176664,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 146945235, 146945235, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 100352513, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2623032, 2623032, 2998501, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3979267, 3947848, 2833689, 2312176]⟩,
⟨67524,125906354167,18231396774,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 99609600, 99609600, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,105726335140,18231453355,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 99609600, 99609600, 138774508, 165603660],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5363443, 3979267, 3979267, 2802540, 2312176]⟩,
⟨53724,105745325847,18245957749,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 146945235, 146945235, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 151467542, 75269100, 77926619, 99625717, 99625717, 139163645, 165619777],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2623032, 2623032, 3088590, 4965320, 4965320, 4965320, 2547689, 4965320, 4965320, 4965320, 2547689, 5323509, 5139596, 3978586, 3978586, 2793991, 2311907]⟩,
⟨51492,105726335140,20651514064,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 170456466, 129133695, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 166313111, 82646346, 74058090, 99609600, 99609600, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2231326, 2231326, 3014346, 4508424, 4508424, 4508424, 2300356, 4508424, 4508424, 4508424, 2300356, 4834727, 5414658, 3979267, 3979267, 2804245, 2296900]⟩,
⟨54930,105726335140,18231451891,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 146945235, 80404006, 80404006, 80404006, 151378006, 75224606, 77896986, 99609600, 99609600, 139160070, 165603660],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2623032, 4968150, 4968150, 4968150, 2549180, 5326588, 5141647, 3979267, 3979267, 2794070, 2312176]⟩,
⟨51440,106972741615,20342112710,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 178747708, 170456466, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 101954229, 101954229, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2131140, 2231326, 2835252, 4559670, 4559670, 4559670, 2354748, 4559670, 4559670, 4559670, 2354748, 4891185, 5541315, 3880109, 3880109, 2808460, 2299087]⟩,
⟨59598,105889425817,19203759483,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 170456466, 146945235, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 99989159, 99989159, 139190687, 166683790],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2231326, 2623032, 2964131, 4778503, 4778503, 4778503, 2449206, 4778503, 4778503, 4778503, 2449206, 5120223, 5124084, 3963215, 3963215, 2793397, 2294180]⟩,
⟨49350,105726335140,18231465288,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 84144108, 99609600, 99609600, 139913756, 165603660],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4745609, 3979267, 3979267, 2777511, 2312176]⟩,
⟨29424,132489514813,41453417740,0,0,0,0,[170456466, 170456466, 202924353, 170456466, 202924353, 202924353, 211236883, 146945235, 202924353, 170456466, 170456466, 156523316, 156523316, 156523316, 170456466, 156523316, 156523316, 156523316, 202924353, 146440526, 128019588, 125405589, 125405589, 145207131, 170974391],[2231326, 2231326, 1839006, 2231326, 1839006, 1839006, 1770522, 2623032, 1839006, 2231326, 2231326, 2463458, 2463458, 2463458, 2231326, 2463458, 2463458, 2463458, 1839006, 2634120, 3045554, 3118776, 3118776, 2661218, 2225068]⟩,
⟨50208,105726335140,18231457964,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 99609600, 99609600, 140254397, 165603660],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4577607, 3979267, 3979267, 2770028, 2312176]⟩,
⟨47855,108277371979,19918248272,0,0,0,0,[133654670, 133654670, 133654670, 133654670, 133654670, 133654670, 122929260, 122929260, 175903527, 175903527, 135101133, 85933130, 85933130, 85933130, 161787777, 85933130, 85933130, 85933130, 161787777, 80397560, 88770787, 101483359, 101483359, 140471944, 167477419],[2915022, 2915022, 2915022, 2915022, 2915022, 2915022, 3188141, 3188141, 2165507, 2165507, 2883243, 4639160, 4639160, 4639160, 2375750, 4639160, 4639160, 4639160, 2375750, 4968596, 4486492, 3900023, 3900023, 2765248, 2280958]⟩,
⟨60285,107270327054,21466008019,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 186289267, 143077810, 91006819, 91006819, 91006819, 171340094, 91006819, 91006819, 91006819, 171340094, 85144417, 79258368, 103202776, 103202776, 139324314, 166949753],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2231326, 2040013, 2707998, 4373504, 4373504, 4373504, 2220649, 4373504, 4373504, 4373504, 2220649, 4686089, 5047433, 3827306, 3827306, 2790461, 2289749]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg mn ≤ 108349037579318786 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 ![5000000000000,1490000000000,0,0] 108349037579318786 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_0_0_0 108349037579318786 ≤ 110741953947536245 := by decide +kernel
end p_19_16_0_0_0_v

namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,27483900084,0,191741614],
![0,0,0,0],
![1383874241574,119282540056,6297587711,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,845832757],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182376],
![0,0,0,0],
![0,290172901428,61488195716,1999739457],
![2897235929347,0,0,0],
![39008767789398,0,0,0],
![0,1144961246544,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1564939694430,106619370910,21601405446,458841332]
  | some i => match i.val with
    | 1 => ![449053918085,125927590563,18235438031,402136969]
    | 3 => ![414342916038,122971526356,18904326236,437540770]
    | 4 => ![414342916038,125927590563,18235438031,437540770]
    | 5 => ![1380180865694,105744364762,18235438031,524693522]
    | 7 => ![1510947868519,105763286668,18249948722,477101997]
    | 9 => ![1354109254038,105744257872,20655888718,535643274]
    | 10 => ![1509746511832,105744364762,18235438031,477715141]
    | 12 => ![1289632427342,106990933542,20346444328,562722740]
    | 13 => ![1520035165734,105907383863,19207942329,474028096]
    | 15 => ![1763018078037,105744364762,18235438031,477715141]
    | 16 => ![3586992484109,139476596523,41876703011,332468804]
    | 17 => ![1877488368186,105744364762,18235438031,477715141]
    | 18 => ![1949346000907,108275414975,19911271828,434586094]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231397116,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 95541006, 95541011, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2329138, 2329138, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,122950770156,18900176664,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 169072918, 169072918, 129854944, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 96283924, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2254377, 2254377, 2998501, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 4151335, 4119916, 2944815, 2395757]⟩,
⟨67524,125906354167,18231397116,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 95541006, 95541011, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,105726407014,18231453594,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 95541006, 95541011, 133716334, 160586905],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5363443, 4151335, 4151335, 2913667, 2395757]⟩,
⟨53724,105745325847,18245957749,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 164682869, 164682869, 126483205, 80451562, 80451562, 80451562, 151467542, 80451562, 80451562, 80451562, 151467542, 75269100, 77926619, 95557123, 95557127, 134105471, 160603022],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2327516, 2327516, 3088590, 4965320, 4965320, 4965320, 2547689, 4965320, 4965320, 4965320, 2547689, 5323509, 5139596, 4150653, 4150653, 2905118, 2395488]⟩,
⟨51492,105726300142,20651514064,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 170456466, 138880020, 88336750, 88336750, 88336750, 166313111, 88336750, 88336750, 88336750, 166313111, 82646346, 74058090, 95541006, 98229329, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2231326, 2231326, 2800222, 4508424, 4508424, 4508424, 2300356, 4508424, 4508424, 4508424, 2300356, 4834727, 5414658, 4151335, 4037641, 2915372, 2380481]⟩,
⟨54930,105726407014,18231452130,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 77896986, 95541006, 95541011, 134101896, 160586905],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5141647, 4151335, 4151335, 2905196, 2395757]⟩,
⟨51440,106972773296,20342112592,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 178747708, 170456466, 137285582, 87322582, 87322582, 87322582, 163048358, 87322582, 87322582, 87322582, 163048358, 81697508, 72467724, 96932217, 97885639, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2131140, 2231326, 2835252, 4559670, 4559670, 4559670, 2354748, 4559670, 4559670, 4559670, 2354748, 4891185, 5541315, 4092498, 4052177, 2919587, 2382668]⟩,
⟨59598,105889399633,19203759871,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 170456466, 146945235, 131419350, 83591274, 83591274, 83591274, 157378728, 83591274, 83591274, 83591274, 157378728, 78206560, 78150765, 95723051, 96621141, 134132513, 161667035],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2231326, 2623032, 2964131, 4778503, 4778503, 4778503, 2449206, 4778503, 4778503, 4778503, 2449206, 5120223, 5124084, 4143636, 4105654, 2904524, 2377761]⟩,
⟨49350,105726407014,18231465527,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 84144108, 95541006, 95541011, 134855582, 160586905],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4745609, 4151335, 4151335, 2888638, 2395757]⟩,
⟨29424,139453159169,41868975934,0,0,0,0,[170456466, 202924353, 202924353, 170456466, 218768290, 202924353, 213743562, 146945235, 202924353, 170456466, 170456466, 157885481, 157885481, 157885481, 170456466, 157885481, 157885481, 157885481, 202924353, 147714943, 129133695, 121798617, 121798622, 140283369, 166049592],[2231326, 1839006, 1839006, 2231326, 1708473, 1839006, 1749870, 2623032, 1839006, 2231326, 2231326, 2440763, 2440763, 2440763, 2231326, 2440763, 2440763, 2440763, 1839006, 2610208, 3014346, 3219812, 3219812, 2769391, 2304746]⟩,
⟨50208,105726407014,18231458203,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 112519489, 112519489, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 95541006, 95541011, 135196223, 160586905],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3497710, 3497710, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4577607, 4151335, 4151335, 2881154, 2395757]⟩,
⟨47855,108257046072,19907029314,0,0,0,0,[133579393, 133579393, 133579393, 133579393, 133579393, 133579393, 122860024, 122860024, 175828251, 175828251, 135043318, 85896355, 85896355, 85896355, 161718541, 85896355, 85896355, 85896355, 161718541, 80363154, 88740015, 97402302, 97402307, 135410057, 162448201],[2916676, 2916676, 2916676, 2916676, 2916676, 2916676, 3190081, 3190081, 2166417, 2166417, 2884514, 4641348, 4641348, 4641348, 2376903, 4641348, 4641348, 4641348, 2376903, 4970977, 4488047, 4072618, 4072618, 2876456, 2364747]⟩,
⟨60285,106601271022,21596807781,0,0,0,0,[126809050, 126809050, 126809050, 126809050, 126809050, 126809050, 101526845, 101526845, 170456466, 187166912, 143751877, 91435570, 91435570, 91435570, 172147310, 91435570, 91435570, 91435570, 172147310, 85545549, 79258368, 96517573, 99279485, 134266140, 161932998],[3079463, 3079463, 3079463, 3079463, 3079463, 3079463, 3898184, 3898184, 2231326, 2029408, 2693189, 4351839, 4351839, 4351839, 2210895, 4351839, 4351839, 4351839, 2210895, 4662221, 5047433, 4110034, 3993228, 2901588, 2373330]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg mn ≤ 106400929475794066 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 ![5000000000000,1490000000000,0,0] 106400929475794066 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_16_16_0_0 106400929475794066 ≤ 108793845844011525 := by decide +kernel
end p_19_16_16_0_0_v

namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28460079591,0,191741614],
![0,0,0,0],
![1383874241574,119282540056,7041243977,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,825217315],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182377],
![0,0,0,0],
![0,337694211383,65151400204,1844878272],
![4228028193261,0,0,0],
![39377743682600,0,0,0],
![0,1072687469844,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828354258,105063777730,17717053961,492022691]
  | some i => match i.val with
    | 1 => ![449053918085,129214098833,17491781423,402136969]
    | 3 => ![414342916038,121995346849,19125211887,437540770]
    | 4 => ![414342916038,129214098833,17491781423,437540770]
    | 5 => ![1380180865694,104768113369,17491781526,524693522]
    | 7 => ![1510947868519,105763286668,18249948380,477101402]
    | 9 => ![1354109254038,104768113369,20655888596,535643274]
    | 10 => ![1509746511832,105744241752,18235437937,477507738]
    | 12 => ![1289632429170,106014740511,20346444384,562722740]
    | 13 => ![1520035165734,105907372244,19207942235,474028096]
    | 15 => ![1956093151690,104768113369,17491781526,498330995]
    | 16 => ![2860102680714,121771664996,34444414253,390832998]
    | 17 => ![1644777436443,104768113369,17491781526,498330995]
    | 18 => ![1612869289672,105673852309,18181817983,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129192328563,17487861311,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 99609600, 99609600, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2329138, 2329138, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,121974749223,19121026434,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175543775, 146945235, 134824828, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 101423800, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2169854, 2623032, 2889314, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3979267, 3902542, 2833689, 2312176]⟩,
⟨67524,129192328563,17487861311,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 99609600, 99609600, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,104750314207,17487917893,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 146945235, 75224606, 74701164, 99609600, 99609600, 138774508, 165603660],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2623032, 5326588, 5363443, 3979267, 3979267, 2802540, 2312176]⟩,
⟨53724,105745325847,18245957407,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 100451672, 100451672, 139163645, 166445732],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2244398, 2244398, 2988394, 4820301, 4820301, 4820301, 2471240, 4820301, 4820301, 4820301, 2471240, 5165705, 5139596, 3943655, 3943655, 2793991, 2298146]⟩,
⟨51492,104750314207,20651513942,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 99609600, 99609600, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2045772, 2045772, 2716040, 4396728, 4396728, 4396728, 2295133, 4396728, 4396728, 4396728, 2295133, 4699050, 5414658, 3979267, 3979267, 2804245, 2296900]⟩,
⟨54930,105726284024,18231452036,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 100435556, 100435556, 139160070, 166429616],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2246020, 2246020, 2990037, 4823130, 4823130, 4823130, 2472732, 4823130, 4823130, 4823130, 2472732, 5168784, 5141647, 3944336, 3944336, 2794070, 2298415]⟩,
⟨51440,105996738842,20342112648,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 102510246, 102510246, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2070857, 2070857, 2751069, 4494982, 4494982, 4494982, 2354748, 4494982, 4494982, 4494982, 2354748, 4755507, 5541315, 3856594, 3856594, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759777,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 170456466, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 101515686, 101515686, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2163148, 2231326, 2879949, 4633484, 4633484, 4633484, 2372758, 4633484, 4633484, 4633484, 2372758, 4963223, 5124084, 3898656, 3898656, 2793397, 2291272]⟩,
⟨49350,104750314207,17487929825,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 88906438, 99609600, 99609600, 140488309, 165603660],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4479637, 3979267, 3979267, 2764889, 2312176]⟩,
⟨29424,121751103706,34437894509,0,0,0,0,[146945235, 170456466, 146945235, 170456466, 175536736, 170456466, 173403768, 173403768, 250671240, 202924353, 170456466, 135964272, 135964272, 135964272, 250203852, 135964272, 135964272, 135964272, 170456466, 127205838, 111204456, 118438357, 118438357, 143178463, 169586509],[2623032, 2231326, 2623032, 2231326, 2169940, 2231326, 2195713, 2195713, 1445636, 1839006, 2231326, 2864281, 2864281, 2864281, 1449487, 2864281, 2864281, 2864281, 2231326, 3068348, 3543454, 3313938, 3313938, 2705787, 2245820]⟩,
⟨50208,104750314207,17487922502,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 99609600, 99609600, 139561895, 165603660],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3725969, 3725969, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4919143, 3979267, 3979267, 2785242, 2312176]⟩,
⟨47855,105655906016,18177856409,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 155635793, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 100376002, 100376002, 139466943, 166370062],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2252013, 2252013, 2996107, 4833587, 4833587, 4833587, 2478244, 4833587, 4833587, 4833587, 2478244, 5180162, 4965973, 3946855, 3946855, 2787328, 2299407]⟩,
⟨54277,105045930540,17713118835,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 99859803, 99859803, 139032354, 165853863],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2303960, 2303960, 3058171, 4924220, 4924220, 4924220, 2526022, 4924220, 4924220, 4924220, 2526022, 5278785, 5214907, 3968686, 3968686, 2796876, 2308007]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg mn ≤ 105748885938149295 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 ![5000000000000,1490000000000,0,0] 105748885938149295 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_0_0_0 105748885938149295 ≤ 108074541299260405 := by decide +kernel
end p_19_17_0_0_0_v

namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28460079591,0,191741614],
![0,0,0,0],
![1383874241574,119282540056,7041243977,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,825217315],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182377],
![0,0,0,0],
![0,290172901427,61488195716,1999739456],
![2897235929347,0,0,0],
![39008767789398,0,0,0],
![0,1144961246545,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828354258,105063777730,17717054180,492022691]
  | some i => match i.val with
    | 1 => ![449053918085,129214098833,17491781766,402136969]
    | 3 => ![414342916038,121995346849,19125211715,437540770]
    | 4 => ![414342916038,129214098833,17491781766,437540770]
    | 5 => ![1380180865694,104768185254,17491781766,524693522]
    | 7 => ![1510947868519,105763286668,18249948504,477101402]
    | 9 => ![1354109254038,104768078366,20655888596,535643274]
    | 10 => ![1509746511832,105744241752,18235437937,477507738]
    | 12 => ![1289632429170,106014754036,20346444384,562722740]
    | 13 => ![1520035165734,105907384596,19207942058,474028096]
    | 15 => ![1956093151690,104768185254,17491781766,498330584]
    | 16 => ![2860102680714,126105384713,34444414413,332468804]
    | 17 => ![1644777436443,104768185254,17491781766,498330584]
    | 18 => ![1612869289672,105673852309,18181817983,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129192328563,17487861653,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 95541006, 95541011, 132401847, 160586905],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2329138, 2329138, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,121974749223,19121026262,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175543775, 146945235, 134824828, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 97355210, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2169854, 2623032, 2889314, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 4151335, 4074609, 2944815, 2395757]⟩,
⟨67524,129192328563,17487861653,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 95541006, 95541011, 132298554, 160586905],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,104750386081,17487918132,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 146945235, 75224606, 74701164, 95541006, 95541011, 133716334, 160586905],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2623032, 5326588, 5363443, 4151335, 4151335, 2913667, 2395757]⟩,
⟨53724,105745325847,18245957531,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 96383078, 96383083, 134105471, 161428977],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2244398, 2244398, 2988394, 4820301, 4820301, 4820301, 2471240, 4820301, 4820301, 4820301, 2471240, 5165705, 5139596, 4115722, 4115722, 2905118, 2381727]⟩,
⟨51492,104750279210,20651513942,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 95541006, 99055285, 133638750, 161503779],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2045772, 2045772, 2716040, 4396728, 4396728, 4396728, 2295133, 4396728, 4396728, 4396728, 2295133, 4699050, 5414658, 4151335, 4002710, 2915372, 2380481]⟩,
⟨54930,105726284024,18231452036,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 146945235, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 96366962, 96366966, 134101896, 161412861],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2246020, 2246020, 2990037, 4823130, 4823130, 4823130, 2623032, 4823130, 4823130, 4823130, 2472732, 5168784, 5141647, 4116404, 4116404, 2905196, 2381996]⟩,
⟨51440,105996752365,20342112648,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 96932217, 98711595, 133446880, 161372514],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2070857, 2070857, 2751069, 4494982, 4494982, 4494982, 2354748, 4494982, 4494982, 4494982, 2354748, 4755507, 5541315, 4092498, 4017245, 2919587, 2382668]⟩,
⟨59598,105889400366,19203759601,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 170456466, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 96812421, 97447096, 134132513, 161841579],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2163148, 2231326, 2879949, 4633484, 4633484, 4633484, 2372758, 4633484, 4633484, 4633484, 2372758, 4963223, 5124084, 4097565, 4070723, 2904524, 2374853]⟩,
⟨49350,104750386081,17487930064,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 88906438, 95541006, 95541011, 135430135, 160586905],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4479637, 4151335, 4151335, 2876015, 2395757]⟩,
⟨29424,126084119435,34437894669,0,0,0,0,[170456466, 170456466, 170456466, 170456466, 170456466, 186587746, 173403768, 173403768, 250671240, 202924353, 213758342, 135964272, 135964272, 135964272, 250203852, 135964272, 135964272, 135964272, 170456466, 127205838, 111204456, 114369763, 114369768, 138120289, 164569754],[2231326, 2231326, 2231326, 2231326, 2231326, 2036406, 2195713, 2195713, 1445636, 1839006, 1749748, 2864281, 2864281, 2864281, 1449487, 2864281, 2864281, 2864281, 2231326, 3068348, 3543454, 3433348, 3433347, 2816913, 2329401]⟩,
⟨50208,104750386081,17487922741,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 95541006, 95541011, 134503721, 160586905],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3725969, 3725969, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4919143, 4151335, 4151335, 2896368, 2395757]⟩,
⟨47855,105655906016,18177856409,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 146945235, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 96307408, 96307412, 134408769, 161353307],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2252013, 2252013, 2996107, 4833587, 4833587, 4833587, 2623032, 4833587, 4833587, 4833587, 2478244, 5180162, 4965973, 4118923, 4118922, 2898454, 2382988]⟩,
⟨54277,105045930540,17713119054,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 95791209, 95791214, 133974180, 160837108],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2303960, 2303960, 3058171, 4924220, 4924220, 4924220, 2526022, 4924220, 4924220, 4924220, 2526022, 5278785, 5214907, 4140754, 4140753, 2908002, 2391588]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg mn ≤ 103800776895622105 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 ![5000000000000,1490000000000,0,0] 103800776895622105 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_17_16_0_0 103800776895622105 ≤ 106126432256733215 := by decide +kernel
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
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,43232149035,0,221980003],
![0,0,0,0],
![1451306575395,112425684190,7709559327,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,773899039],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380493,0,221182377],
![0,0,0,0],
![0,291727542638,61488419346,1999723987],
![2897235929347,0,0,0],
![39008767789398,0,0,0],
![0,1143405379844,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1136944216795,104887798839,17638002974,530344363]
  | some i => match i.val with
    | 1 => ![449053918085,132168634401,16823242785,402136946]
    | 3 => ![414342916038,122075257507,19107126537,437540839]
    | 4 => ![414342916038,132168634401,16823242785,437540839]
    | 5 => ![1066035406800,96853037464,16823466176,568276470]
    | 7 => ![1159061000360,96861310114,16829096917,519178342]
    | 9 => ![1046604164656,95298223576,17796694260,578671128]
    | 10 => ![1158657773978,96854197166,16823242785,519425941]
    | 12 => ![1003826273535,95298223576,17362629207,604603075]
    | 13 => ![1180055725625,97238140013,21040211901,509138471]
    | 15 => ![1661048925415,96853037464,16823466176,519416937]
    | 16 => ![2390466745852,128697717398,31414484314,274012940]
    | 17 => ![1380560305741,96853037464,16823466176,519416937]
    | 18 => ![1346610142630,97754989780,17446790612,499589988]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,132146384184,16819431273,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 164584035, 164584035, 126407285, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75223921, 63805705, 95541006, 95541011, 132401847, 160586905],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2329163, 2329163, 3090717, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326635, 6319644, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,122054646900,19102944021,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 170456466, 179906010, 138175194, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 98077649, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2231326, 2117144, 2815707, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 4151335, 4044056, 2944815, 2395757]⟩,
⟨67524,132146384184,16819431273,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 164584035, 164584035, 126407285, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75223921, 62949534, 95541006, 95541011, 132298554, 160586905],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2329163, 2329163, 3090717, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326635, 6407580, 4151335, 4151335, 2944815, 2395757]⟩,
⟨52162,96836524061,16819711106,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 95541254, 95541259, 133415305, 160587153],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5562158, 4151325, 4151324, 2920281, 2395753]⟩,
⟨53724,96844795367,16825336753,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 164623311, 164623311, 126437451, 80422460, 80422460, 80422460, 151412750, 80422460, 80422460, 80422460, 151412750, 75241872, 74500551, 95547508, 95547513, 133692131, 160593407],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2328509, 2328509, 3089872, 4967052, 4967052, 4967052, 2548601, 4967052, 4967052, 4967052, 2548601, 5325393, 5379420, 4151060, 4151060, 2914199, 2395648]⟩,
⟨51492,95281962743,17792784066,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 171114665, 171114665, 131423079, 83593646, 83593646, 83593646, 157383194, 83593646, 83593646, 83593646, 157383194, 78208779, 71726722, 95541006, 96622193, 133357481, 161311354],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2223373, 2223373, 2964049, 4778362, 4778362, 4778362, 2449132, 4778362, 4778362, 4778362, 2449132, 5120069, 5600328, 4151335, 4105610, 2921551, 2383687]⟩,
⟨54930,96837683574,16819486287,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 164584035, 164584035, 126407285, 80403273, 80403273, 80403273, 151376626, 80403273, 80403273, 80403273, 151376626, 75223921, 74490605, 95541006, 95541011, 133690931, 160586905],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2329163, 2329163, 3090717, 4968200, 4968200, 4968200, 2549203, 4968200, 4968200, 4968200, 2549203, 5326635, 5380212, 4151335, 4151335, 2914225, 2395757]⟩,
⟨51440,95281962743,17358782174,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 168202638, 168202638, 129186522, 82171049, 82171049, 82171049, 154704847, 82171049, 82171049, 82171049, 154704847, 76877822, 70671579, 95541006, 96140090, 133230183, 161185985],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2268876, 2268876, 3013186, 4863008, 4863008, 4863008, 2493754, 4863008, 4863008, 4863008, 2493754, 5212178, 5684360, 4151335, 4125999, 2924348, 2385776]⟩,
⟨59598,97221564052,21035731801,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 192874572, 192874572, 148135585, 91721345, 91721345, 91721345, 168787236, 91721345, 91721345, 91721345, 168787236, 88154258, 75018400, 97705843, 100224666, 133754607, 161583041],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 1960440, 1960440, 2603200, 4337399, 4337399, 4337399, 2259136, 4337399, 4337399, 4337399, 2259136, 4517645, 5340858, 4059780, 3953255, 2912826, 2379161]⟩,
⟨49350,96836524061,16819723039,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 103807086, 103807086, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86882427, 95541254, 95541259, 135185948, 160587153],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3801749, 3801749, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4582675, 4151325, 4151324, 2881380, 2395753]⟩,
⟨29424,128676031010,31408456765,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 202924353, 202924353, 155418386, 155418386, 202924353, 202924353, 201589919, 128224357, 128224357, 128224357, 202924353, 128224357, 128224357, 128224357, 202924353, 119964506, 104874020, 111747040, 111747045, 137356551, 164047255],[1839006, 1839006, 1839006, 1839006, 1839006, 1839006, 2481866, 2481866, 1839006, 1839006, 1855130, 3039818, 3039818, 3039818, 1839006, 3039818, 3039818, 3039818, 1839006, 3271188, 3763661, 3524580, 3524580, 2833693, 2338106]⟩,
⟨50208,96836524061,16819715716,0,0,0,0,[112855981, 112855981, 112855981, 112855981, 112855981, 112855981, 99372188, 99372188, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 79963984, 95541254, 95541259, 134351269, 160587153],[3486005, 3486005, 3486005, 3486005, 3486005, 3486005, 3989308, 3989308, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4998601, 4151325, 4151324, 2899718, 2395753]⟩,
⟨47855,97738329860,17442948439,0,0,0,0,[117045852, 117045852, 117045852, 117045852, 117045852, 117045852, 97488075, 97488075, 168767254, 168767254, 129620171, 82446878, 82446878, 82446878, 155224155, 82446878, 82446878, 82446878, 155224155, 77135883, 79126580, 96233561, 96233566, 134250240, 161279460],[3352944, 3352944, 3352944, 3352944, 3352944, 3352944, 4068990, 4068990, 2259469, 2259469, 3003659, 4846596, 4846596, 4846596, 2485102, 4846596, 4846596, 4846596, 2485102, 5194319, 5056553, 4122046, 4122046, 2901937, 2384218]⟩,
⟨54277,104869980236,17634080690,0,0,0,0,[110747550, 110747550, 110747550, 110747550, 110747550, 110747550, 85852361, 85852361, 146945235, 170050047, 130605408, 83073554, 83073554, 83073554, 156404008, 83073554, 83073554, 83073554, 156404008, 77722190, 73955024, 96445935, 96445939, 133626316, 161491834],[3559348, 3559348, 3559348, 3559348, 3559348, 3559348, 4643965, 4643965, 2623032, 2238097, 2982013, 4809308, 4809308, 4809308, 2465445, 4809308, 4809308, 4809308, 2465445, 5153744, 5422866, 4113064, 4113064, 2915645, 2380680]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg mn ≤ 100679623501482516 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 ![5000000000000,1490000000000,0,0] 100679623501482516 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_16_0_0 100679623501482516 ≤ 103005278862593626 := by decide +kernel
end p_19_19_16_0_0_v

namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![111396957248,0,0,477238333],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![502023821442,58293149760,0,932961899],
![0,0,0,0],
![1524345539819,108839470466,6597270170,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9923923264,0,221182376],
![0,0,0,0],
![0,289968374753,61969310250,1975338317],
![2897235929347,0,0,0],
![39008767789398,0,0,0],
![0,1143117063319,58565066490,0],
![34421471508156,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![817664795157,86318545385,21278693978,578080244]
  | some i => match i.val with
    | 1 => ![449053918085,129378238255,17454641037,402136946]
    | 3 => ![414342916526,119492133127,19691624211,437540859]
    | 4 => ![414342916526,126849806303,18026763084,437540859]
    | 5 => ![763266067198,87488351803,17454641037,620826079]
    | 7 => ![833490135562,86683114562,18426477781,565644491]
    | 9 => ![749996704535,87488351803,17454641037,632692844]
    | 10 => ![822792573627,86413381485,18526924872,574050239]
    | 12 => ![725767272399,88564388768,17454641037,655441390]
    | 13 => ![850368108176,87235355046,23154321512,554735543]
    | 15 => ![1558302752257,85972636973,17784761619,592773195]
    | 16 => ![2173778777445,124567304574,32051321632,332468804]
    | 17 => ![1273726388242,85972636973,17784761619,592773195]
    | 18 => ![1200955114633,89631274929,19276260505,529720184]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129356441321,17450726958,140361184,2767682,103142248,3829866,[69888680, 69888680, 69888680, 69888680, 69888680, 69888680, 58963554, 58963554, 161357879, 161357879, 123929454, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73749383, 63805705, 95541006, 95541011, 132401847, 160586905],[5746710, 5746710, 5746710, 5746710, 5746710, 5746710, 6852295, 6852295, 2382912, 2382912, 3160124, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5439243, 6319644, 4151335, 4151335, 2942546, 2395757]⟩,
⟨67524,119471942134,19687346747,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 176365211, 176365211, 135455703, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 95541006, 98025558, 132298554, 160586905],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2159929, 2159929, 2875454, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 4151335, 4046259, 2944815, 2395757]⟩,
⟨67524,126828420099,18022756067,129511539,3006045,95169554,4167044,[65560191, 65560191, 65560191, 65560191, 65560191, 65560191, 57037218, 57037218, 165196096, 165196096, 126877362, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75503660, 62949534, 95541006, 96176449, 132298554, 160586905],[6139443, 6139443, 6139443, 6139443, 6139443, 6139443, 7092366, 7092366, 2318966, 2318966, 3077549, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5307276, 6407580, 4151335, 4124461, 2944815, 2395757]⟩,
⟨52162,87473359639,17450783437,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 70219069, 70219069, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68808279, 95541006, 95541011, 133005385, 160586905],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 5720398, 5720398, 2382912, 2382912, 3160124, 5077271, 5077271, 5077271, 2598639, 5077271, 5077271, 5077271, 2598639, 5439243, 5844491, 4151335, 4151335, 2929286, 2395757]⟩,
⟨53724,86668253204,18422458132,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 74116251, 74116251, 167877677, 167877677, 128936927, 82012290, 82012290, 82012290, 154405949, 82012290, 82012290, 82012290, 154405949, 76729290, 70540403, 96620395, 96620399, 133214357, 161213438],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 5410026, 5410026, 2274290, 2274290, 3019858, 4872455, 4872455, 4872455, 2498734, 4872455, 4872455, 4872455, 2498734, 5222457, 5694807, 4105686, 4105686, 2924695, 2385318]⟩,
⟨51492,87473359639,17450786407,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 69482668, 69482668, 161357879, 161357879, 123929454, 78647616, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 68480982, 95541006, 95541011, 132965898, 160586905],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5783251, 5783251, 2382912, 2382912, 3160124, 5089700, 5077271, 5077271, 2598639, 5077271, 5077271, 5077271, 2598639, 5439243, 5874212, 4151335, 4151335, 2930154, 2395757]⟩,
⟨54930,86398563943,18522891621,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 73522583, 73522583, 146945235, 168551550, 129454489, 82341494, 82341494, 82341494, 155025747, 82341494, 82341494, 82341494, 155025747, 77037287, 70276544, 96399547, 96731963, 133182524, 161191659],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 5457306, 5457306, 2623032, 2263063, 3007299, 4852867, 4852867, 4852867, 2488408, 4852867, 4852867, 4852867, 2488408, 5201142, 5715821, 4115026, 4100967, 2925395, 2385681]⟩,
⟨51440,88549221807,17450779058,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 68138017, 68138017, 161357879, 161357879, 123929454, 78827209, 78827209, 78827209, 148409346, 78827209, 78827209, 78827209, 148409346, 73749383, 67883344, 95541006, 95541011, 132893796, 160586905],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5905356, 5905356, 2382912, 2382912, 3160124, 5077271, 5077271, 5077271, 2598639, 5077271, 5077271, 5077271, 2598639, 5439243, 5928482, 4151335, 4151335, 2931738, 2395757]⟩,
⟨59598,87220403980,23149497988,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 75052917, 75052917, 199595537, 199595537, 153297551, 86755313, 86755313, 86755313, 159648657, 86755313, 86755313, 86755313, 159648657, 86755313, 70956709, 97316812, 101871467, 133264583, 161247799],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 5338469, 5338469, 1879229, 1879229, 2517200, 4590239, 4590239, 4590239, 2411388, 4590239, 4590239, 4590239, 2411388, 4590239, 5661652, 4076233, 3883609, 2923592, 2384746]⟩,
⟨49350,85957891028,17780862325,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 109738645, 109738645, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 88418407, 95907661, 95907665, 135371257, 160953560],[3944865, 3944865, 3944865, 3944865, 3944865, 3944865, 3594443, 3594443, 2346014, 2346014, 3112478, 5002397, 5002397, 5002397, 2564703, 5002397, 5002397, 5002397, 2564703, 5358629, 4504298, 4135829, 4135828, 2877309, 2389648]⟩,
⟨29424,124546289149,32045190632,0,0,0,0,[202924353, 170456466, 202924353, 170456466, 202924353, 202924353, 148497487, 148497487, 202924353, 250671240, 199140112, 126666119, 126666119, 126666119, 202924353, 126666119, 126666119, 126666119, 202924353, 118506645, 103599546, 111753081, 111753086, 137202791, 163942063],[1839006, 2231326, 1839006, 2231326, 1839006, 1839006, 2597171, 2597171, 1839006, 1445636, 1884732, 3083467, 3083467, 3083467, 1839006, 3083467, 3083467, 3083467, 1839006, 3312025, 3810526, 3524370, 3524370, 2837071, 2339859]⟩,
⟨50208,85957891028,17780855001,0,0,0,0,[100423050, 100423050, 100423050, 100423050, 100423050, 100423050, 98547793, 98547793, 163572573, 163572573, 125630430, 79909141, 79909141, 79909141, 150446317, 79909141, 79909141, 79909141, 150446317, 74761620, 81399134, 95907661, 95907665, 134524414, 160953560],[3944865, 3944865, 3944865, 3944865, 3944865, 3944865, 4024173, 4024173, 2346014, 2346014, 3112478, 5002397, 5002397, 5002397, 2564703, 5002397, 5002397, 5002397, 2564703, 5358629, 4908938, 4135829, 4135828, 2895914, 2389648]⟩,
⟨47855,89615934660,19272121145,0,0,0,0,[115173298, 115173298, 115173298, 115173298, 115173298, 115173298, 94509255, 94509255, 173578645, 173578645, 133315506, 84797354, 84797354, 84797354, 159649433, 84797354, 84797354, 84797354, 159649433, 79334947, 79604184, 97564222, 97564226, 134307861, 161961541],[3405396, 3405396, 3405396, 3405396, 3405396, 3405396, 4196525, 4196525, 2193600, 2193600, 2922473, 4706740, 4706740, 4706740, 2411375, 4706740, 4706740, 4706740, 2411375, 5042133, 5023501, 4065770, 4065770, 2900671, 2372855]⟩,
⟨54277,86303743249,21274180285,0,0,0,0,[101963444, 101963444, 101963444, 101963444, 101963444, 101963444, 73238000, 73238000, 187012445, 187012445, 143633218, 85769061, 85769061, 85769061, 157833740, 85769061, 85769061, 85769061, 157833740, 85474936, 70150059, 96293681, 99788266, 133167264, 161181220],[3879719, 3879719, 3879719, 3879719, 3879719, 3879719, 5479970, 5479970, 2031275, 2031275, 2695796, 4648922, 4648922, 4648922, 2441625, 4648922, 4648922, 4648922, 2441625, 4666423, 5725894, 4119503, 3971711, 2925730, 2385855]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg mn ≤ 98140542468524876 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 ![5000000000000,1490000000000,0,0] 98140542468524876 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_18_0_0 98140542468524876 ≤ 100466197829635986 := by decide +kernel
end p_19_19_18_0_0_v

namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![410044666858,43534105393,0,221477884],
![0,0,0,0],
![1451306575395,112994327872,8415104732,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,749904467],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182376],
![0,0,0,0],
![0,338680208913,65545325696,1828225107],
![4228028193261,0,0,0],
![39377743682600,0,0,0],
![0,1069542762931,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1056850944619,98140992091,15723995199,573691929]
  | some i => match i.val with
    | 1 => ![449053918085,137026638567,15723995199,402136946]
    | 3 => ![414342916038,126572407139,18089531500,437540839]
    | 4 => ![414342916038,137026638567,15723995199,437540839]
    | 5 => ![1066035406800,95982462106,16117920911,568778589]
    | 7 => ![1159061000360,96861310114,16829097035,519178250]
    | 9 => ![1046604164656,94996302220,17796694154,579173247]
    | 10 => ![1158657773978,96854076810,16823242409,519381792]
    | 12 => ![1003826429521,94996499004,17362629204,605105194]
    | 13 => ![1180055710029,115720409798,17133931611,509640590]
    | 15 => ![1379470460158,95982462106,16117920911,543907707]
    | 16 => ![2028257794817,120659597009,27375995814,308699948]
    | 17 => ![1128956791031,95982462106,16117920911,543907707]
    | 18 => ![1091960717800,95657042436,16710507207,554910078]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137003599194,15720362253,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 63016956, 63016956, 161942793, 161942793, 124378703, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 74016727, 63805705, 99609600, 99609600, 137460021, 165603660],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 6400655, 6400655, 2373167, 2373167, 3147540, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5417952, 6319644, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,126551065996,18085514287,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 177812553, 170456466, 136567333, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 99609600, 102236927, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2142440, 2231326, 2851031, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3979267, 3868153, 2833689, 2312176]⟩,
⟨67524,137003599194,15720362253,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 61090620, 61090620, 161942793, 161942793, 124378703, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 74016727, 62949534, 99609600, 99609600, 137356728, 165603660],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 6606957, 6606957, 2373167, 2373167, 3147540, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5417952, 6407580, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,95966090123,16114280452,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81917178, 81917178, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 72206010, 100047121, 100047121, 138473479, 166041181],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4878114, 4878114, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5562158, 3960764, 3960764, 2809154, 2304886]⟩,
⟨53724,96844795367,16825336871,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87079766, 87079766, 169356629, 169356629, 130072835, 82734802, 82734802, 82734802, 155766234, 82734802, 82734802, 82734802, 155766234, 77405260, 74500551, 100837002, 100837002, 138750305, 166557054],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4571939, 4571939, 2249650, 2249650, 2993714, 4829464, 4829464, 4829464, 2476071, 4829464, 4829464, 4829464, 2476071, 5175677, 5379420, 3927358, 3927358, 2803072, 2296292]⟩,
⟨51492,94980090433,17792783960,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 80838806, 80838806, 175847984, 175847984, 135058463, 85905989, 85905989, 85905989, 161381144, 85905989, 85905989, 85905989, 161381144, 80372167, 71726722, 99609600, 99609600, 138415655, 166328109],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 4942278, 4942278, 2166179, 2166179, 2884181, 4640774, 4640774, 4640774, 2382524, 4640774, 4640774, 4640774, 2382524, 4970353, 5600328, 3979267, 3979267, 2810424, 2300106]⟩,
⟨54930,96837563238,16819485911,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87057389, 87057389, 169317353, 169317353, 130042669, 82715615, 82715615, 82715615, 155730110, 82715615, 82715615, 82715615, 155730110, 77387308, 74490605, 100830499, 100830499, 138749105, 166556233],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4573070, 4573070, 2250304, 2250304, 2994376, 4830606, 4830606, 4830606, 2476673, 4830606, 4830606, 4830606, 2476673, 5176919, 5380212, 3927633, 3927633, 2803099, 2296305]⟩,
⟨51440,94980287185,17358782171,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 78464793, 78464793, 172935956, 170456466, 132821906, 84483392, 84483392, 84483392, 159007131, 84483392, 84483392, 84483392, 159007131, 79041210, 70671579, 99609600, 99609600, 138288357, 166241020],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5102352, 5102352, 2201366, 2231326, 2933317, 4725421, 4725421, 4725421, 2422076, 4725421, 4725421, 4725421, 2422076, 5062461, 5684360, 3979267, 3979267, 2813221, 2301557]⟩,
⟨59598,115700831499,17130086064,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 88244898, 88244898, 171401685, 171401685, 131643522, 83733862, 83733862, 83733862, 157647181, 83733862, 83733862, 83733862, 157647181, 78339963, 75018400, 101175572, 101175572, 138812781, 166599796],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4513065, 4513065, 2219905, 2219905, 2959206, 4770019, 4770019, 4770019, 2444734, 4770019, 4770019, 4770019, 2444734, 5110991, 5340858, 3913040, 3913040, 2801700, 2295580]⟩,
⟨49350,95966090123,16114292385,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99311705, 99311705, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 79937102, 100047121, 100047121, 139406200, 166041181],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3991866, 3991866, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5000461, 3960764, 3960764, 2788662, 2304886]⟩,
⟨29424,120639216368,27370624294,0,0,0,0,[183658275, 183658275, 183658275, 183658275, 183658275, 183658275, 135317082, 135317082, 202924353, 170456466, 184416642, 117301027, 117301027, 117301027, 170456466, 117301027, 117301027, 117301027, 202924353, 109744826, 95939887, 112551111, 112551111, 141336863, 168326607],[2071804, 2071804, 2071804, 2071804, 2071804, 2071804, 2878499, 2878499, 1839006, 2231326, 2062641, 3345796, 3345796, 3345796, 2231326, 3345796, 3345796, 3345796, 1839006, 3594228, 4134466, 3496610, 3496610, 2746246, 2266810]⟩,
⟨50208,95966090123,16114285062,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85409088, 85409088, 164585535, 164585535, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 73758009, 100047121, 100047121, 138660721, 166041181],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4670341, 4670341, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5438556, 3960764, 3960764, 2805040, 2304886]⟩,
⟨47855,95640723315,16706784639,0,0,0,0,[106365784, 106365784, 106365784, 106365784, 106365784, 106365784, 83355931, 83355931, 168561041, 168561041, 129461790, 82346138, 82346138, 82346138, 155034489, 82346138, 82346138, 82346138, 155034489, 77041632, 72845472, 100705288, 100705288, 138550628, 166420448],[3711769, 3711769, 3711769, 3711769, 3711769, 3711769, 4792506, 4792506, 2262905, 2262905, 3007138, 4852590, 4852590, 4852590, 2488262, 4852590, 4852590, 4852590, 2488262, 5200841, 5511231, 3932929, 3932929, 2807459, 2298568]⟩,
⟨47901,98124269467,15720417316,0,0,0,0,[102945824, 102945824, 102945824, 102945824, 102945824, 102945824, 81407473, 81407473, 161942793, 161942793, 124378703, 79112961, 79112961, 79112961, 148947335, 79112961, 79112961, 79112961, 148947335, 74016727, 71979469, 99609600, 99609600, 138446148, 165603660],[3838173, 3838173, 3838173, 3838173, 3838173, 3838173, 4908442, 4908442, 2373167, 2373167, 3147540, 5057496, 5057496, 5057496, 2589676, 5057496, 5057496, 5057496, 2589676, 5417952, 5580200, 3979267, 3979267, 2809754, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg mn ≤ 101375586410428330 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 ![5000000000000,1490000000000,0,0] 101375586410428330 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_19_1_0_0 101375586410428330 ≤ 103655206941109794 := by decide +kernel
end p_19_19_1_0_0_v

namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28460079591,0,191741614],
![0,0,0,0],
![1383874241574,119282540056,7041243977,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,825217315],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221182377],
![0,0,0,0],
![0,390685213946,69600668707,1660936876],
![5965100034672,0,0,0],
![39117082418781,0,0,0],
![0,998199969849,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1466828354258,105063777730,17717053961,492022691]
  | some i => match i.val with
    | 1 => ![449053918085,129214098833,17491781423,402136969]
    | 3 => ![414342916038,121995346849,19125211887,437540770]
    | 4 => ![414342916038,129214098833,17491781423,437540770]
    | 5 => ![1380180865694,104768508016,17491781526,524693522]
    | 7 => ![1510947868519,105763286668,18249948380,477101402]
    | 9 => ![1354109254038,104768118993,20655888596,535643274]
    | 10 => ![1509746511832,105744241752,18235437937,477507738]
    | 12 => ![1289632429170,106014763620,20346444384,562722740]
    | 13 => ![1520035165734,105907372244,19207942235,474028096]
    | 15 => ![1877488368186,104768508016,17491781526,498330937]
    | 16 => ![2860102680714,144887886060,34444414253,274012940]
    | 17 => ![1644777436443,104768508016,17491781526,498330937]
    | 18 => ![1612869289672,105673852309,18181817983,479009064]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,129192328563,17487861311,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 164585521, 164585521, 126408438, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 75224606, 63805705, 104551248, 104551248, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2329138, 2329138, 3090685, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5326588, 6319644, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,121974749223,19121026434,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175543775, 170456466, 134824828, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 106365448, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2169854, 2231326, 2889314, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3774888, 3711781, 2737165, 2239589]⟩,
⟨67524,129192328563,17487861311,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 164585521, 164585521, 126408438, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 75224606, 62949534, 104551248, 104551248, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2329138, 2329138, 3090685, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5326588, 6407580, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,104750708790,17487917893,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 104551248, 104551248, 143168014, 169960505],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5363443, 3774888, 3774888, 2706016, 2239589]⟩,
⟨53724,105745325847,18245957407,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 105393320, 105393320, 143557151, 170802577],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2244398, 2244398, 2988394, 4820301, 4820301, 4820301, 2471240, 4820301, 4820301, 4820301, 2471240, 5165705, 5139596, 3745597, 3745597, 2697467, 2227144]⟩,
⟨51492,104750319831,20651513942,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 185812683, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 104551248, 104551248, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2045772, 2045772, 2716040, 4396728, 4396728, 4396728, 2295133, 4396728, 4396728, 4396728, 2295133, 4699050, 5414658, 3774888, 3774888, 2707721, 2226240]⟩,
⟨54930,105726284024,18231452036,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 146945235, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 105377204, 105377204, 143553576, 170786461],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2623032, 2246020, 2990037, 4823130, 4823130, 4823130, 2472732, 4823130, 4823130, 4823130, 2472732, 5168784, 5141647, 3746157, 3746157, 2697546, 2227339]⟩,
⟨51440,105996761948,20342112648,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 107177613, 107177613, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2070857, 2070857, 2751069, 4494982, 4494982, 4494982, 2354748, 4494982, 4494982, 4494982, 2354748, 4755507, 5541315, 3683529, 3683529, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759777,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 176098790, 176098790, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 106457334, 106457334, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2163148, 2163148, 2879949, 4633484, 4633484, 4633484, 2372758, 4633484, 4633484, 4633484, 2372758, 4963223, 5124084, 3708584, 3708584, 2696873, 2222158]⟩,
⟨49350,104750708790,17487929825,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 86967597, 104551248, 104551248, 144647903, 169960505],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4577607, 3774888, 3774888, 2673504, 2239589]⟩,
⟨29424,144863569674,34437894509,0,0,0,0,[202924353, 202924353, 202924353, 231078418, 231078418, 231078418, 173403768, 173403768, 170456466, 170456466, 213758342, 135964272, 135964272, 135964272, 202924353, 135964272, 135964272, 135964272, 202924353, 127205838, 111204456, 123380005, 123380005, 147571969, 173943354],[1839006, 1839006, 1839006, 1607054, 1607054, 1607054, 2195713, 2195713, 2231326, 2231326, 1749748, 2864281, 2864281, 2864281, 1839006, 2864281, 2864281, 2864281, 1839006, 3068348, 3543454, 3175515, 3175515, 2612590, 2189193]⟩,
⟨50208,104750708790,17487922502,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 105957555, 105957555, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 81227621, 104551248, 104551248, 143955401, 169960505],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3725969, 3725969, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4919143, 3774888, 3774888, 2688718, 2239589]⟩,
⟨47855,105655906016,18177856409,0,0,0,0,[121976942, 121976942, 121976942, 121976942, 121976942, 121976942, 104186761, 104186761, 169214793, 169214793, 129963910, 82665519, 82665519, 82665519, 155635793, 82665519, 82665519, 82665519, 155635793, 77340439, 80440582, 105317650, 105317650, 143860449, 170726907],[3214817, 3214817, 3214817, 3214817, 3214817, 3214817, 3787567, 3787567, 2252013, 2252013, 2996107, 4833587, 4833587, 4833587, 2478244, 4833587, 4833587, 4833587, 2478244, 5180162, 4965973, 3748229, 3748229, 2690804, 2228058]⟩,
⟨54277,105045930540,17713118835,0,0,0,0,[118858964, 118858964, 118858964, 118858964, 118858964, 118858964, 96082016, 96082016, 166096815, 166096815, 127569174, 81142310, 81142310, 81142310, 152768023, 81142310, 81142310, 81142310, 152768023, 75915351, 76838384, 104801451, 104801451, 143425860, 170210708],[3302156, 3302156, 3302156, 3302156, 3302156, 3302156, 4128455, 4128455, 2303960, 2303960, 3058171, 4924220, 4924220, 4924220, 2526022, 4924220, 4924220, 4924220, 2526022, 5278785, 5214907, 3766185, 3766185, 2700352, 2235421]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg mn ≤ 107469426391905084 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 ![5000000000000,1490000000000,0,0] 107469426391905084 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_0_0_0 107469426391905084 ≤ 109795081753016194 := by decide +kernel
end p_19_1_0_0_0_v

namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![264490429688,28695497428,0,191741614],
![0,0,0,0],
![1383874241574,119047122219,7041243977,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,825217315],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9985380492,0,221454221],
![0,0,0,0],
![0,390920631783,70047211335,1645138041],
![5965100034672,0,0,0],
![39117082418781,0,0,0],
![0,995517501037,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707552881,107215558991,17045238801,532032013]
  | some i => match i.val with
    | 1 => ![449053918085,131187545581,17045238750,402136969]
    | 3 => ![414342916038,121759929012,19178480958,437540770]
    | 4 => ![414342916038,131187545581,17045238750,437540770]
    | 5 => ![1380180865694,104768317828,17491781526,524693522]
    | 7 => ![1510947868519,105763286668,18249948380,477101402]
    | 9 => ![1354109254038,104532701156,20655888596,535643274]
    | 10 => ![1509746511832,105744241752,18235438044,477507738]
    | 12 => ![1289632429170,105779345784,20346444384,562722740]
    | 13 => ![1520035165734,105907372244,19207942342,474028096]
    | 15 => ![1741009573080,104768317828,17491781526,498330524]
    | 16 => ![2579816001335,135202685755,31865295075,274012940]
    | 17 => ![1448177612765,104768317828,17491781526,498330524]
    | 18 => ![1416602011170,105063509542,18052171061,509397051]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131165454736,17041391176,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 66759210, 66759210, 161589784, 161589784, 124107588, 78012128, 78012128, 78012128, 143559294, 78012128, 78012128, 78012128, 143559294, 73855389, 63805705, 104551248, 104551248, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6030563, 6030563, 2379048, 2379048, 3155135, 5133678, 5133678, 5133678, 2697420, 5133678, 5133678, 5133678, 2697420, 5430801, 6319644, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,121739369629,19174286851,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 175901144, 175901144, 135099303, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 76965330, 62949534, 104551248, 106920573, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2165536, 2165536, 2883284, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5206122, 6407580, 3774888, 3692470, 2737165, 2239589]⟩,
⟨67524,131165454736,17041391176,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 64832874, 64832874, 161589784, 161589784, 124107588, 76965330, 76965330, 76965330, 115173298, 76965330, 76965330, 76965330, 141632958, 73855389, 62949534, 104551248, 104551248, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6214145, 6214145, 2379048, 2379048, 3155135, 5206122, 5206122, 5206122, 3405396, 5206122, 5206122, 5206122, 2739741, 5430801, 6407580, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,104750518634,17487917893,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 91273389, 91273389, 146945235, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 74701164, 105047209, 105047209, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4360034, 4360034, 2623032, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 5363443, 3757636, 3757636, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957407,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 98530483, 98530483, 169671863, 169671863, 130314958, 82888809, 82888809, 82888809, 156056185, 82888809, 82888809, 82888809, 156056185, 77549345, 77926619, 105889281, 105889281, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 4024905, 4024905, 2244398, 2244398, 2988394, 4820301, 4820301, 4820301, 2471240, 4820301, 4820301, 4820301, 2471240, 5165705, 5139596, 3728344, 3728344, 2697467, 2222382]⟩,
⟨51492,104514940236,20651513942,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 89826508, 89826508, 170456466, 185812683, 142711773, 90547220, 90547220, 90547220, 166626592, 90547220, 90547220, 90547220, 166626592, 84926591, 74058090, 104551248, 104551248, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4433146, 4433146, 2231326, 2045772, 2716040, 4396728, 4396728, 4396728, 2295133, 4396728, 4396728, 4396728, 2295133, 4699050, 5414658, 3774888, 3774888, 2707721, 2226240]⟩,
⟨54930,105726284024,18231452143,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 98463812, 98463812, 169574515, 169574515, 130240191, 82841252, 82841252, 82841252, 155966649, 82841252, 82841252, 82841252, 155966649, 77504852, 77896986, 105873165, 105873165, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 4027725, 4027725, 2246020, 2246020, 2990037, 4823130, 4823130, 4823130, 2472732, 4823130, 4823130, 4823130, 2472732, 5168784, 5141647, 3728905, 3728905, 2697546, 2222411]⟩,
⟨51440,105761382353,20342112648,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 86248273, 86248273, 183736702, 183736702, 141117335, 88602758, 88602758, 88602758, 163048358, 88602758, 88602758, 88602758, 163048358, 83977754, 72467724, 107177613, 107177613, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4620408, 4620408, 2070857, 2070857, 2751069, 4494982, 4494982, 4494982, 2354748, 4494982, 4494982, 4494982, 2354748, 4755507, 5541315, 3683529, 3683529, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759884,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 99034800, 99034800, 170456466, 176098790, 135251103, 86028521, 86028521, 86028521, 161967371, 86028521, 86028521, 86028521, 161967371, 80486806, 78150765, 106953295, 106953295, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 4003577, 4003577, 2231326, 2163148, 2879949, 4633484, 4633484, 4633484, 2372758, 4633484, 4633484, 4633484, 2372758, 4963223, 5124084, 3691332, 3691332, 2696873, 2222158]⟩,
⟨49350,104750518634,17487929825,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930847, 107930847, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 151378006, 75224606, 83601253, 105047209, 105047209, 144241769, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657328, 3657328, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2549180, 5326588, 4777909, 3757636, 3757636, 2682426, 2231326]⟩,
⟨29424,135179942674,31859194294,0,0,0,0,[209045750, 209045750, 209045750, 202924353, 202924353, 202924353, 157848849, 157848849, 202924353, 170456466, 200469208, 127511512, 127511512, 127511512, 202924353, 127511512, 127511512, 127511512, 202924353, 119297580, 104290987, 121011419, 121011419, 146737891, 173372733],[1788574, 1788574, 1788574, 1839006, 1839006, 1839006, 2441374, 2441374, 1839006, 2231326, 1868672, 3059786, 3059786, 3059786, 1839006, 3059786, 3059786, 3059786, 1839006, 3289870, 3783942, 3241863, 3241863, 2627587, 2196088]⟩,
⟨50208,104750518634,17487922502,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 95046966, 95046966, 164585521, 164585521, 126408438, 80404006, 80404006, 80404006, 151378006, 80404006, 80404006, 80404006, 146945235, 75224606, 76378351, 105047209, 105047209, 143370359, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 4172229, 4172229, 2329138, 2329138, 3090685, 4968150, 4968150, 4968150, 2549180, 4968150, 4968150, 4968150, 2623032, 5326588, 5246743, 3757636, 3757636, 2701571, 2231326]⟩,
⟨47855,105045662395,18048230548,0,0,0,0,[114789058, 114789058, 114789058, 114789058, 114789058, 114789058, 93294632, 93294632, 168345027, 168345027, 129295894, 82240617, 82240617, 82240617, 154835823, 82240617, 82240617, 82240617, 154835823, 76942908, 75599517, 105669616, 105669616, 143276396, 171004605],[3418762, 3418762, 3418762, 3418762, 3418762, 3418762, 4257900, 4257900, 2266504, 2266504, 3010783, 4858869, 4858869, 4858869, 2491572, 4858869, 4858869, 4858869, 2491572, 5207673, 5300642, 3735985, 3735985, 2703635, 2224703]⟩,
⟨47901,107197362257,17041446290,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 90303682, 90303682, 161589784, 161589784, 124107588, 78940514, 78940514, 78940514, 148622668, 78940514, 78940514, 78940514, 148622668, 73855389, 74270173, 104551248, 104551248, 143116017, 169960505],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4409034, 4409034, 2379048, 2379048, 3155135, 5069430, 5069430, 5069430, 2595085, 5069430, 5069430, 5069430, 2595085, 5430801, 5397767, 3774888, 3774888, 2707159, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg mn ≤ 106170393405950867 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 ![5000000000000,1490000000000,0,0] 106170393405950867 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_19_1_1_0_0 106170393405950867 ≤ 108450013936632331 := by decide +kernel
end p_19_1_1_0_0_v

namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![806127954612,0,0,312139545],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![26652976227,14441576544,0,200583871],
![0,0,0,0],
![1304985387669,119202359392,6463707548,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,793738434],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9193203994,0,209307858],
![0,0,0,0],
![0,460999267648,77940092562,1413083532],
![8493376447025,0,0,0],
![38573923764408,0,0,0],
![0,910043027350,56876586672,0],
![36742034733967,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2070226058732,117022672971,20487773250,421925588]
  | some i => match i.val with
    | 1 => ![449053918085,131298626201,17020104359,402137066]
    | 3 => ![414342916038,131298635088,17020104359,437540770]
    | 4 => ![414342916038,131298635088,17020104359,437540770]
    | 5 => ![1842475964588,119077996255,18233869987,521458466]
    | 7 => ![2032392768174,116494077173,20113360063,430148001]
    | 9 => ![1821357896082,118399691789,24546908468,483403632]
    | 10 => ![2029779504400,116457573223,20087497241,430716066]
    | 12 => ![1706725617109,117988524342,23419467955,517045734]
    | 13 => ![2017632727974,116288107355,19967288192,433355907]
    | 15 => ![2507623914672,115336734069,19293566029,448151731]
    | 16 => ![4273352945487,155189022734,45111850733,332468804]
    | 17 => ![2191530221253,115337036698,19293566010,448151731]
    | 18 => ![2478231279293,116410769331,20054354508,431443774]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131276517311,17016260868,140361184,2767682,103142248,3829866,[83334350, 83334350, 83334350, 83334350, 83334350, 83334350, 71137260, 71137260, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 143559294, 76965330, 76965330, 76965330, 143559294, 72007441, 63805705, 111504922, 112648236, 147760845, 175818840],[4793790, 4793790, 4793790, 4793790, 4793790, 4793790, 5647273, 5647273, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2697420, 5206122, 5206122, 5206122, 2697420, 5577972, 6319644, 3533002, 3493232, 2609444, 2166531]⟩,
⟨67524,131276526197,17016260868,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 112648236, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3545153, 3493232, 2611164, 2166531]⟩,
⟨67524,131276526197,17016260868,129511539,3006045,95169554,4167044,[81029809, 81029809, 81029809, 81029809, 81029809, 81029809, 69210924, 69210924, 157546603, 157546603, 121002273, 76965330, 76965330, 76965330, 141632958, 76965330, 76965330, 76965330, 141632958, 72007441, 62949534, 111155610, 112648236, 147657552, 175818840],[4930914, 4930914, 4930914, 4930914, 4930914, 4930914, 5807927, 5807927, 2446409, 2446409, 3242119, 5206122, 5206122, 5206122, 2739741, 5206122, 5206122, 5206122, 2739741, 5577972, 6407580, 3545153, 3493232, 2611164, 2166531]⟩,
⟨52162,119057872536,18229885806,0,0,0,0,[122326128, 122326128, 122326128, 122326128, 122326128, 122326128, 103729988, 103729988, 165689439, 165689439, 127256307, 80943306, 80943306, 80943306, 152393355, 80943306, 80943306, 80943306, 152393355, 75729166, 78291719, 113996327, 113996327, 149508516, 177085148],[3205036, 3205036, 3205036, 3205036, 3205036, 3205036, 3805009, 3805009, 2310747, 2310747, 3066935, 4936061, 4936061, 4936061, 2532264, 4936061, 4936061, 4936061, 2532264, 5291670, 5114330, 3446338, 3446338, 2580327, 2151230]⟩,
⟨53724,116474373196,20109066390,0,0,0,0,[134935132, 134935132, 134935132, 134935132, 134935132, 134935132, 114269693, 114269693, 178298443, 170456466, 136940542, 87103114, 87103114, 87103114, 163990525, 87103114, 87103114, 87103114, 163990525, 81492177, 82976148, 116083818, 116083818, 150073671, 177471790],[2886890, 2886890, 2886890, 2886890, 2886890, 2886890, 3436829, 3436829, 2136569, 2231326, 2842832, 4570760, 4570760, 4570760, 2339051, 4570760, 4570760, 4570760, 2339051, 4903402, 4815104, 3379891, 3379891, 2570911, 2146558]⟩,
⟨51492,118379678256,24541901740,0,0,0,0,[120924051, 120924051, 120924051, 120924051, 120924051, 120924051, 102558010, 102558010, 208041952, 170456466, 159784783, 95086603, 95086603, 95086603, 170456466, 95086603, 95086603, 95086603, 174980044, 95086603, 77770827, 117202602, 121008021, 149445673, 177042155],[3244310, 3244310, 3244310, 3244310, 3244310, 3244310, 3854574, 3854574, 1796843, 2231326, 2409120, 4170553, 4170553, 4170553, 2231326, 4170553, 4170553, 4170553, 2176666, 4170553, 5150378, 3348553, 3241958, 2581374, 2151749]⟩,
⟨54930,116437875177,20083210484,0,0,0,0,[134761624, 134761624, 134761624, 134761624, 134761624, 134761624, 114124660, 114124660, 178124935, 178124935, 136807280, 87018351, 87018351, 87018351, 163830941, 87018351, 87018351, 87018351, 163830941, 81412875, 82911687, 116055093, 116055093, 150065894, 177466470],[2890702, 2890702, 2890702, 2890702, 2890702, 2890702, 3441874, 3441874, 2138665, 2138665, 2845760, 4575043, 4575043, 4575043, 2341710, 4575043, 4575043, 4575043, 2341710, 4908121, 4818939, 3380696, 3380696, 2571041, 2146622]⟩,
⟨51440,117968577601,23414637024,0,0,0,0,[113313352, 113313352, 113313352, 113313352, 113313352, 113313352, 96196324, 96196324, 200478250, 200478250, 146945235, 91629574, 91629574, 91629574, 168618358, 91629574, 91629574, 91629574, 168618358, 91629574, 74943341, 116049006, 119755808, 149104550, 176808781],[3470095, 3470095, 3470095, 3470095, 3470095, 3470095, 4123621, 4123621, 1868563, 1868563, 2623032, 4342036, 4342036, 4342036, 2261950, 4342036, 4342036, 4342036, 2261950, 4342036, 5346053, 3380867, 3277034, 2587057, 2154569]⟩,
⟨59598,116268436837,19962982383,0,0,0,0,[133955174, 133955174, 133955174, 133955174, 133955174, 133955174, 113450558, 113450558, 177318485, 170456466, 136187893, 86624381, 86624381, 86624381, 163089206, 86624381, 86624381, 86624381, 163089206, 81044282, 82612079, 115921580, 115921580, 150029748, 177441741],[2908420, 2908420, 2908420, 2908420, 2908420, 2908420, 3465322, 3465322, 2148410, 2231326, 2859368, 4598029, 4598029, 4598029, 2354067, 4598029, 4598029, 4598029, 2354067, 4930052, 4836766, 3384436, 3384436, 2571643, 2146921]⟩,
⟨49350,115317218096,19289421638,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 170456466, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 94698049, 115173298, 115173298, 151487865, 178343903],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2231326, 2203025, 2935634, 4729411, 4729411, 4729411, 2423327, 4729411, 4729411, 4729411, 2423327, 5066803, 4186985, 3405396, 3405396, 2547350, 2136020]⟩,
⟨29424,155163032988,45103598125,0,0,0,0,[202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 238634989, 238634989, 202924353, 170456466, 202924353, 169032737, 169032737, 169032737, 170456466, 169032737, 169032737, 169032737, 202924353, 158144125, 138250977, 141878113, 143848857, 156742325, 182034046],[1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 1544798, 1544798, 1839006, 2231326, 1839006, 2255046, 2255046, 2255046, 2231326, 2255046, 2255046, 2255046, 1839006, 2436454, 2814042, 2734355, 2691058, 2459809, 2091430]⟩,
⟨50208,115317520676,19289414296,0,0,0,0,[129435350, 129435350, 129435350, 129435350, 129435350, 129435350, 115173298, 115173298, 172798661, 172798661, 132716482, 84416335, 84416335, 84416335, 158932084, 84416335, 84416335, 84416335, 158932084, 78978473, 86901379, 115173298, 115173298, 150547232, 177795770],[3007719, 3007719, 3007719, 3007719, 3007719, 3007719, 3405396, 3405396, 2203025, 2203025, 2935634, 4729411, 4729411, 4729411, 2423327, 4729411, 4729411, 4729411, 2423327, 5066803, 4581547, 3405396, 3405396, 2563021, 2142643]⟩,
⟨47855,116391078887,20050088752,0,0,0,0,[134539279, 134539279, 134539279, 134539279, 134539279, 134539279, 123742899, 123742899, 170456466, 170456466, 136636510, 86909730, 86909730, 86909730, 146945235, 86909730, 86909730, 86909730, 163626438, 81311251, 93973061, 116018282, 116018282, 151400398, 178379450],[2895587, 2895587, 2895587, 2895587, 2895587, 2895587, 3165350, 3165350, 2231326, 2231326, 2849512, 4581051, 4581051, 4581051, 2623032, 4581051, 4581051, 4581051, 2345117, 4914167, 4223619, 3381727, 3381727, 2548807, 2135590]⟩,
⟨60285,117002883127,20483356488,0,0,0,0,[137446970, 137446970, 137446970, 137446970, 137446970, 137446970, 116369306, 116369306, 146945235, 180810281, 138869737, 88330209, 88330209, 88330209, 166300796, 88330209, 88330209, 88330209, 166300796, 82640226, 83909332, 116499667, 116499667, 150186255, 177548813],[2831706, 2831706, 2831706, 2831706, 2831706, 2831706, 3371895, 3371895, 2623032, 2106217, 2800448, 4508754, 4508754, 4508754, 2300561, 4508754, 4508754, 4508754, 2300561, 4835092, 4759578, 3368243, 3368243, 2569035, 2145627]⟩]  -- adjusted tangent
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg mn ≤ 116941727757671325 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 ![5000000000000,1490000000000,0,0] 116941727757671325 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_1_0_0_0_0 116941727757671325 ≤ 119334644125888784 := by decide +kernel
end p_1_0_0_0_0_v

namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,11457764239,0,228611133],
![0,0,0,0],
![1457413539475,135903217361,6146593995,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,819615684],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9923923264,0,221182376],
![0,0,0,0],
![0,337161127151,65302393920,1834432961],
![4418979325048,0,0,0],
![39377743682600,0,0,0],
![0,1072687469844,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1686827831752,111603380174,25960086704,424417265]
  | some i => match i.val with
    | 1 => ![449053909188,125927590563,18235437706,402136946]
    | 3 => ![414342925536,119500344553,19689767026,437540780]
    | 4 => ![414342925536,125927590563,18235437706,437540780]
    | 5 => ![1380180869825,105744292876,18235437706,524693522]
    | 7 => ![1510947868519,105763286668,18249948722,477101402]
    | 9 => ![1354109269946,105744292876,20655888629,535643274]
    | 10 => ![1509746511832,105744292876,18235437706,477508419]
    | 12 => ![1289632429170,106360764935,20346444243,562722740]
    | 13 => ![1520035165734,105907410051,19207941987,474028096]
    | 15 => ![2381848612186,105744292876,18235437706,477508419]
    | 16 => ![4194787618084,139841481735,45863374437,332468804]
    | 17 => ![2381848612186,105744292876,18235437706,477508419]
    | 18 => ![2211862709690,115841878425,24701637359,361586060]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,125906354167,18231396791,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 163572544, 163572544, 125630448, 72253512, 72253512, 72253512, 150446339, 72253512, 72253512, 72253512, 150446339, 72253512, 59095763, 99609600, 99609600, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2346015, 2346015, 3112477, 5558375, 5558375, 5558375, 2564702, 5558375, 5558375, 5558375, 2564702, 5558375, 6837045, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,119480152226,19685489864,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 170456466, 173329254, 133124003, 71206714, 71206714, 71206714, 159420103, 71206714, 71206714, 71206714, 159420103, 71206714, 58239593, 99609600, 101224878, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2231326, 2196613, 2926680, 5641742, 5641742, 5641742, 2415196, 5641742, 5641742, 5641742, 2415196, 5641742, 6937613, 3979267, 3910955, 2833689, 2312176]⟩,
⟨67524,125906354167,18231396791,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 163572544, 163572544, 125630448, 71206714, 71206714, 71206714, 150446339, 71206714, 71206714, 71206714, 150446339, 71206714, 58239593, 99609600, 99609600, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2346015, 2346015, 3112477, 5641742, 5641742, 5641742, 2564702, 5641742, 5641742, 5641742, 2564702, 5641742, 6937613, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,105726335140,18231453269,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69991223, 99609600, 99609600, 138774508, 165603660],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5738544, 3979267, 3979267, 2802540, 2312176]⟩,
⟨53724,105745325847,18245957749,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 163669892, 163669892, 125705215, 79956698, 79956698, 79956698, 150535875, 79956698, 79956698, 79956698, 150535875, 74806113, 73216677, 99625717, 99625717, 139163645, 165619777],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2344393, 2344393, 3110383, 4999105, 4999105, 4999105, 2563211, 4999105, 4999105, 4999105, 2563211, 5355549, 5481668, 3978586, 3978586, 2793991, 2311907]⟩,
⟨51492,105726335140,20651513975,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 146945235, 170456466, 138102030, 84788604, 84788604, 84788604, 165381444, 84788604, 84788604, 84788604, 165381444, 82183359, 69348149, 99609600, 99609600, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2623032, 2231326, 2817315, 4707260, 4707260, 4707260, 2315878, 4707260, 4707260, 4707260, 2315878, 4862276, 5795466, 3979267, 3979267, 2804245, 2296900]⟩,
⟨54930,105726335140,18231451805,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 146945235, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 73187045, 99609600, 99609600, 139160070, 165603660],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2623032, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5484028, 3979267, 3979267, 2794070, 2312176]⟩,
⟨51440,106342707056,20342112507,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 177734731, 177734731, 136507591, 82844142, 82844142, 82844142, 163472054, 82844142, 82844142, 82844142, 163472054, 81234521, 67757783, 101044055, 101044055, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2143380, 2143380, 2852344, 4822958, 4822958, 4822958, 2347689, 4822958, 4822958, 4822958, 2347689, 4918733, 5939884, 3918602, 3918602, 2808460, 2299087]⟩,
⟨59598,105889425817,19203759530,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 170096819, 170096819, 130641360, 83096410, 83096410, 83096410, 156447061, 83096410, 83096410, 83096410, 156447061, 77743574, 73440824, 99989159, 99989159, 139190687, 166683790],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2237318, 2237318, 2981223, 4807948, 4807948, 4807948, 2464728, 4807948, 4807948, 4807948, 2464728, 5152264, 5463817, 3963215, 3963215, 2793397, 2294180]⟩,
⟨49350,105726335140,18231465202,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 94698049, 99609600, 99609600, 141755273, 165603660],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3652568, 3652568, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 4186985, 3979267, 3979267, 2737054, 2312176]⟩,
⟨29424,139817985108,45854999749,0,0,0,0,[202924353, 170456466, 170456466, 202924353, 202924353, 202924353, 202924353, 211429232, 250671240, 202924353, 250671240, 170456466, 170456466, 170456466, 250671240, 170456466, 170456466, 170456466, 170456466, 159476141, 139415437, 130295082, 130295082, 147150221, 172303726],[1839006, 2231326, 2231326, 1839006, 1839006, 1839006, 1839006, 1768937, 1445636, 1839006, 1445636, 2231326, 2231326, 2231326, 1445636, 2231326, 2231326, 2231326, 2231326, 2414262, 2788459, 2988831, 2988831, 2619617, 2209005]⟩,
⟨50208,105726335140,18231457878,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 108067689, 108067689, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 94698049, 99609600, 99609600, 141755273, 165603660],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3652568, 3652568, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 4186985, 3979267, 3979267, 2737054, 2312176]⟩,
⟨47855,115822280395,24696616678,0,0,0,0,[158727005, 158727005, 158727005, 158727005, 158727005, 158727005, 152418427, 152418427, 206952574, 202924353, 158948099, 101101353, 101101353, 101101353, 190345255, 101101353, 101101353, 101101353, 170456466, 94588689, 90505226, 106791405, 106791405, 141249429, 168266790],[2426743, 2426743, 2426743, 2426743, 2426743, 2426743, 2531847, 2531847, 1805818, 1839006, 2423060, 3916179, 3916179, 3916179, 1991003, 3916179, 3916179, 3916179, 2231326, 4192511, 4398850, 3696964, 3696964, 2748167, 2267807]⟩,
⟨67749,111584470663,25954741801,0,0,0,0,[136685788, 136685788, 136685788, 136685788, 136685788, 136685788, 116238514, 116238514, 170456466, 202924353, 165432369, 94822572, 94822572, 94822572, 170456466, 94822572, 94822572, 94822572, 170456466, 94822572, 77554878, 108189125, 108189125, 139687029, 167197899],[2848429, 2848429, 2848429, 2848429, 2848429, 2848429, 3375558, 3375558, 2231326, 1839006, 2315029, 4181719, 4181719, 4181719, 2231326, 4181719, 4181719, 4181719, 2231326, 4181719, 5165322, 3648343, 3648343, 2782493, 2285615]⟩]  -- adjusted tangent
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg mn ≤ 111558477504793420 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 ![5000000000000,1490000000000,0,0] 111558477504793420 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_22_16_0_0_0 111558477504793420 ≤ 114034955150814107 := by decide +kernel
end p_22_16_0_0_0_v

namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12727251674,0,228611133],
![0,0,0,0],
![1457413539475,135609909431,6890250261,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798793108],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9923923265,0,227591998],
![0,0,0,0],
![0,337454435081,65916844486,1802047495],
![4418979325048,0,0,0],
![39377743682600,0,0,0],
![0,1069026976426,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707537285,108135281815,16877330936,540836482]
  | some i => match i.val with
    | 1 => ![449053909188,131929596515,16877330883,402136946]
    | 3 => ![414342925536,121853975453,19157197163,437540780]
    | 4 => ![414342925536,131929596515,16877330883,437540780]
    | 5 => ![1380180869825,104768279409,17491781440,524693522]
    | 7 => ![1510947868519,105763286668,18249948351,477101402]
    | 9 => ![1354109269946,104474805440,20655888629,535643274]
    | 10 => ![1509746511832,105744241752,18235437975,477507738]
    | 12 => ![1289632429170,105091277498,20346444321,562722740]
    | 13 => ![1520035165734,105907372244,19207942273,474028096]
    | 15 => ![1741009575845,104768279409,17491781440,498330594]
    | 16 => ![2648393295086,132511820780,30890240056,332468804]
    | 17 => ![1448177603409,104768279409,17491781440,498330594]
    | 18 => ![1416405633801,105037994488,18057214777,509479630]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131907385128,16873510585,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 159450357, 159450357, 122464438, 72253512, 72253512, 72253512, 146654945, 72253512, 72253512, 72253512, 146654945, 72253512, 59095763, 99609600, 99609600, 137460021, 165603660],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2414692, 2414692, 3201161, 5558375, 5558375, 5558375, 2629409, 5558375, 5558375, 5558375, 2629409, 5558375, 6837045, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,121833400792,19153006514,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 146945235, 174745378, 134211645, 71206714, 71206714, 71206714, 160722587, 71206714, 71206714, 71206714, 160722587, 71206714, 58239593, 99609600, 102141776, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2623032, 2179502, 2902785, 5641742, 5641742, 5641742, 2393496, 5641742, 5641742, 5641742, 2393496, 5641742, 6937613, 3979267, 3872177, 2833689, 2312176]⟩,
⟨67524,131907385128,16873510585,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 159450357, 159450357, 122464438, 71206714, 71206714, 71206714, 146654945, 71206714, 71206714, 71206714, 146654945, 71206714, 58239593, 99609600, 99609600, 137356728, 165603660],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2414692, 2414692, 3201161, 5641742, 5641742, 5641742, 2629409, 5641742, 5641742, 5641742, 2629409, 5641742, 6937613, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,104750480220,17487917807,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69991223, 100292051, 100292051, 138774508, 166286111],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5738544, 3950405, 3950405, 2802540, 2300806]⟩,
⟨53724,105745325847,18245957378,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 168658886, 168658886, 129536968, 82393944, 82393944, 82393944, 155124518, 82393944, 82393944, 82393944, 155124518, 77086359, 73216677, 101134123, 101134123, 139163645, 166839834],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2261275, 2261275, 3005487, 4849746, 4849746, 4849746, 2486762, 4849746, 4849746, 4849746, 2486762, 5197746, 5481668, 3914793, 3914793, 2793991, 2291581]⟩,
⟨51492,104457053924,20651513975,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 170456466, 184799706, 141933783, 84788604, 84788604, 84788604, 169970086, 84788604, 84788604, 84788604, 169970086, 84463605, 69348149, 99609600, 99609600, 138696924, 166520534],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2231326, 2058012, 2733132, 4707260, 4707260, 4707260, 2239429, 4707260, 4707260, 4707260, 2239429, 4726598, 5795466, 3979267, 3979267, 2804245, 2296900]⟩,
⟨54930,105726284024,18231452074,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 168561538, 168561538, 129462201, 82346388, 82346388, 82346388, 155034981, 82346388, 82346388, 82346388, 146945235, 77041866, 73187045, 101118007, 101118007, 139160070, 166837388],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2262896, 2262896, 3007129, 4852575, 4852575, 4852575, 2488254, 4852575, 4852575, 4852575, 2623032, 5200825, 5484028, 3915474, 3915474, 2794070, 2291621]⟩,
⟨51440,105073425841,20342112585,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 182723725, 182723725, 140339345, 82844142, 82844142, 82844142, 168060697, 82844142, 82844142, 82844142, 168060697, 82844142, 67757783, 101044055, 101044055, 138505054, 166389269],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2083097, 2083097, 2768161, 4822958, 4822958, 4822958, 2271241, 4822958, 4822958, 4822958, 2271241, 4822958, 5939884, 3918602, 3918602, 2808460, 2299087]⟩,
⟨59598,105889388017,19203759815,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 170456466, 175085813, 134473113, 85533656, 85533656, 85533656, 161035704, 85533656, 85533656, 85533656, 161035704, 80023820, 73440824, 102198137, 102198137, 139190687, 166858334],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2231326, 2175388, 2897041, 4662929, 4662929, 4662929, 2388280, 4662929, 4662929, 4662929, 2388280, 4994460, 5463817, 3869794, 3869794, 2793397, 2291272]⟩,
⟨49350,104750480220,17487929739,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 146945235, 74761620, 78891312, 100292051, 100292051, 139848263, 166286111],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657327, 3657327, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2623032, 5358629, 5072835, 3950405, 3950405, 2778950, 2300806]⟩,
⟨29424,132489514813,30884297667,0,0,0,0,[202924353, 170456466, 170456466, 170456466, 202924353, 170456466, 170456466, 182499545, 202924353, 170456466, 194667163, 123821019, 123821019, 123821019, 170456466, 123821019, 123821019, 123821019, 202924353, 115844818, 101272553, 115173298, 115173298, 142548457, 169155501],[1839006, 2231326, 2231326, 2231326, 1839006, 2231326, 2231326, 2085806, 1839006, 2231326, 1938780, 3163162, 3163162, 3163162, 2231326, 3163162, 3163162, 3163162, 1839006, 3386586, 3908938, 3405396, 3405396, 2719628, 2253001]⟩,
⟨50208,104750480220,17487922416,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 146945235, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 71668409, 100292051, 100292051, 138976853, 166286111],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3971501, 3971501, 2623032, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5604972, 3950405, 3950405, 2798095, 2300806]⟩,
⟨47855,105020151486,18053273444,0,0,0,0,[114773135, 114773135, 114773135, 114773135, 114773135, 114773135, 97603846, 97603846, 167365887, 167365887, 128543892, 81762283, 81762283, 81762283, 153935278, 81762283, 81762283, 81762283, 146945235, 76495387, 70884728, 100920060, 100920060, 138882306, 166647360],[3419316, 3419316, 3419316, 3419316, 3419316, 3419316, 4064094, 4064094, 2282816, 2282816, 3030868, 4887330, 4887330, 4887330, 2506575, 4887330, 4887330, 4887330, 2623032, 5238644, 5667385, 3923846, 3923846, 2800172, 2294787]⟩,
⟨47901,108116935676,16873565701,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 146945235, 159450357, 122464438, 77895352, 77895352, 77895352, 146654945, 77895352, 77895352, 77895352, 146654945, 72877553, 69560231, 99609600, 99609600, 138722511, 165603660],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4227132, 4227132, 2623032, 2414692, 3201161, 5141760, 5141760, 5141760, 2629409, 5141760, 5141760, 5141760, 2629409, 5508676, 5776207, 3979267, 3979267, 2803683, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg mn ≤ 103573194859477385 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 ![5000000000000,1490000000000,0,0] 103573194859477385 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_17_1_0_0 103573194859477385 ≤ 105852815390158849 := by decide +kernel
end p_23_17_1_0_0_v

namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![489401647246,0,0,383074784],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,12669361584,0,228611133],
![0,0,0,0],
![1457413539475,135667799522,6890250261,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,798793108],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9923923265,0,223029306],
![0,0,0,0],
![0,390387547551,70198205051,1633117644],
![6156051166459,0,0,0],
![39117082418781,0,0,0],
![0,995517501037,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1362707537285,107215558991,17045238844,532032089]
  | some i => match i.val with
    | 1 => ![449053909188,131187545581,17045238824,402136946]
    | 3 => ![414342925536,121167044365,19312632632,437540780]
    | 4 => ![414342925536,131187545581,17045238824,437540780]
    | 5 => ![1380180869825,104768317828,17491781484,524693522]
    | 7 => ![1510947868519,105763286668,18249948351,477101402]
    | 9 => ![1354109269946,104532701156,20655888629,535643274]
    | 10 => ![1509746511832,105744241752,18235438044,477507738]
    | 12 => ![1289632429170,105149197080,20346444321,562722740]
    | 13 => ![1520035165734,105907372244,19207942342,474028096]
    | 15 => ![1741009575845,104768317828,17491781484,498330437]
    | 16 => ![2653266696026,132511820780,30935084749,332468804]
    | 17 => ![1448177603409,104768317828,17491781484,498330437]
    | 18 => ![1416601993861,105063509542,18052171118,509397051]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,131165454736,17041391250,140361184,2767682,103142248,3829866,[76044245, 76044245, 76044245, 76044245, 76044245, 76044245, 64668537, 64668537, 160576807, 160576807, 123329598, 72253512, 72253512, 72253512, 147691001, 72253512, 72253512, 72253512, 147691001, 72253512, 59095763, 104551248, 104551248, 141853527, 169960505],[5269865, 5269865, 5269865, 5269865, 5269865, 5269865, 6231024, 6231024, 2395925, 2395925, 3176927, 5558375, 5558375, 5558375, 2610607, 5558375, 5558375, 5558375, 2610607, 5558375, 6837045, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,121146581292,19308416733,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 170456466, 170456466, 135012541, 71206714, 71206714, 71206714, 161681685, 71206714, 71206714, 71206714, 161681685, 71206714, 58239593, 104551248, 107069571, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2231326, 2231326, 2885190, 5641742, 5641742, 5641742, 2377517, 5641742, 5641742, 5641742, 2377517, 5641742, 6937613, 3774888, 3687288, 2737165, 2239589]⟩,
⟨67524,131165454736,17041391250,129511539,3006045,95169554,4167044,[73231569, 73231569, 73231569, 73231569, 73231569, 73231569, 62276619, 62276619, 160576807, 160576807, 123329598, 71206714, 71206714, 71206714, 147691001, 71206714, 71206714, 71206714, 147691001, 71206714, 58239593, 104551248, 104551248, 141750234, 169960505],[5480482, 5480482, 5480482, 5480482, 5480482, 5480482, 6476694, 6476694, 2395925, 2395925, 3176927, 5641742, 5641742, 5641742, 2610607, 5641742, 5641742, 5641742, 2610607, 5641742, 6937613, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,104750518634,17487917851,0,0,0,0,[111837808, 111837808, 111837808, 111837808, 111837808, 111837808, 95107624, 95107624, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69991223, 105047209, 105047209, 143168014, 170456466],[3521423, 3521423, 3521423, 3521423, 3521423, 3521423, 4169664, 4169664, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5738544, 3757636, 3757636, 2706016, 2231326]⟩,
⟨53724,105745325847,18245957378,0,0,0,0,[122434012, 122434012, 122434012, 122434012, 122434012, 122434012, 104118707, 104118707, 168658886, 168658886, 129536968, 82393944, 82393944, 82393944, 155124518, 82393944, 82393944, 82393944, 155124518, 77086359, 73216677, 105889281, 105889281, 143557151, 171196679],[3202014, 3202014, 3202014, 3202014, 3202014, 3202014, 3789934, 3789934, 2261275, 2261275, 3005487, 4849746, 4849746, 4849746, 2486762, 4849746, 4849746, 4849746, 2486762, 5197746, 5481668, 3728344, 3728344, 2697467, 2222382]⟩,
⟨51492,104514940236,20651513975,0,0,0,0,[109725192, 109725192, 109725192, 109725192, 109725192, 109725192, 93311041, 93311041, 184799706, 184799706, 141933783, 84788604, 84788604, 84788604, 169970086, 84788604, 84788604, 84788604, 169970086, 84463605, 69348149, 104551248, 104551248, 143090430, 170877379],[3594911, 3594911, 3594911, 3594911, 3594911, 3594911, 4257071, 4257071, 2058012, 2058012, 2733132, 4707260, 4707260, 4707260, 2239429, 4707260, 4707260, 4707260, 2239429, 4726598, 5795466, 3774888, 3774888, 2707721, 2226240]⟩,
⟨54930,105726284024,18231452143,0,0,0,0,[122336664, 122336664, 122336664, 122336664, 122336664, 122336664, 104035922, 104035922, 168561538, 168561538, 129462201, 82346388, 82346388, 82346388, 155034981, 82346388, 82346388, 82346388, 155034981, 77041866, 73187045, 105873165, 105873165, 143553576, 171194233],[3204741, 3204741, 3204741, 3204741, 3204741, 3204741, 3792814, 3792814, 2262896, 2262896, 3007129, 4852575, 4852575, 4852575, 2488254, 4852575, 4852575, 4852575, 2488254, 5200825, 5484028, 3728905, 3728905, 2697546, 2222411]⟩,
⟨51440,105131336014,20342112585,0,0,0,0,[104500552, 104500552, 104500552, 104500552, 104500552, 104500552, 88867972, 88867972, 182723725, 182723725, 140339345, 82844142, 82844142, 82844142, 168060697, 82844142, 82844142, 82844142, 146945235, 82844142, 67757783, 105850063, 105850063, 142898560, 170746114],[3776652, 3776652, 3776652, 3776652, 3776652, 3776652, 4481581, 4481581, 2083097, 2083097, 2768161, 4822958, 4822958, 4822958, 2271241, 4822958, 4822958, 4822958, 2623032, 4822958, 5939884, 3729709, 3729709, 2711936, 2227826]⟩,
⟨59598,105889388017,19203759884,0,0,0,0,[123170374, 123170374, 123170374, 123170374, 123170374, 123170374, 104744915, 104744915, 175085813, 170456466, 134473113, 85533656, 85533656, 85533656, 161035704, 85533656, 85533656, 85533656, 161035704, 80023820, 73440824, 106953295, 106953295, 143584193, 171215179],[3181387, 3181387, 3181387, 3181387, 3181387, 3181387, 3768152, 3768152, 2175388, 2231326, 2897041, 4662929, 4662929, 4662929, 2388280, 4662929, 4662929, 4662929, 2388280, 4994460, 5463817, 3691332, 3691332, 2696873, 2222158]⟩,
⟨49350,104750518634,17487929783,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 107930868, 107930868, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 78891312, 105047209, 105047209, 144241769, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3657327, 3657327, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5072835, 3757636, 3757636, 2682426, 2231326]⟩,
⟨29424,132489514813,30929135075,0,0,0,0,[202924353, 202924353, 202924353, 202924353, 170456466, 202924353, 170456466, 182835375, 202924353, 250671240, 194898228, 123967992, 123967992, 123967992, 202924353, 123967992, 123967992, 123967992, 202924353, 115982324, 101392762, 119978264, 119978264, 146956466, 173522267],[1839006, 1839006, 1839006, 1839006, 2231326, 1839006, 2231326, 2081748, 1839006, 1445636, 1935988, 3159045, 3159045, 3159045, 1839006, 3159045, 3159045, 3159045, 1839006, 3382734, 3903854, 3270803, 3270803, 2622845, 2194281]⟩,
⟨50208,104750518634,17487922460,0,0,0,0,[117347670, 117347670, 117347670, 117347670, 117347670, 117347670, 99793248, 99793248, 163572544, 163572544, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 71668409, 105047209, 105047209, 143370359, 170456466],[3344489, 3344489, 3344489, 3344489, 3344489, 3344489, 3971501, 3971501, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5604972, 3757636, 3757636, 2701571, 2231326]⟩,
⟨47855,105045662395,18048230605,0,0,0,0,[114789058, 114789058, 114789058, 114789058, 114789058, 114789058, 97617387, 97617387, 167332050, 167332050, 128517904, 81745753, 81745753, 81745753, 153904156, 81745753, 81745753, 81745753, 153904156, 76479922, 70889575, 105669616, 105669616, 143276396, 171004605],[3418762, 3418762, 3418762, 3418762, 3418762, 3418762, 4063521, 4063521, 2283380, 2283380, 3031595, 4888314, 4888314, 4888314, 2507094, 4888314, 4888314, 4888314, 2507094, 5239714, 5666999, 3735985, 3735985, 2703635, 2224703]⟩,
⟨47901,107197362257,17041446333,0,0,0,0,[110421922, 110421922, 110421922, 110421922, 110421922, 110421922, 93903545, 93903545, 160576807, 160576807, 123329598, 78445650, 78445650, 78445650, 147691001, 78445650, 78445650, 78445650, 147691001, 73392403, 69560231, 104551248, 104551248, 143116017, 169960505],[3570675, 3570675, 3570675, 3570675, 3570675, 3570675, 4227132, 4227132, 2395925, 2395925, 3176927, 5103677, 5103677, 5103677, 2610607, 5103677, 5103677, 5103677, 2610607, 5467673, 5776207, 3774888, 3774888, 2707159, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg mn ≤ 105293811162685277 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 ![5000000000000,1490000000000,0,0] 105293811162685277 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_1_1_0_0 105293811162685277 ≤ 107573431693366741 := by decide +kernel
end p_23_1_1_0_0_v

namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![73593983356,0,0,551099703],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,4452844837,0,277326057],
![0,0,0,0],
![1594889430428,183918170850,5390573596,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,2729741929],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,322085409898,68917043287,0],
![4697311097985,0,0,0],
![39377743682600,0,0,0],
![0,1069030921258,59418740338,0],
![35185911421261,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![822497765102,94283873859,15376808778,574282586]
  | some i => match i.val with
    | 1 => ![449053905874,138560991475,15376808739,402136946]
    | 3 => ![414342934615,127992787685,17768134221,437540870]
    | 4 => ![414342934615,138560991475,15376808739,437540870]
    | 5 => ![763266007770,97126111417,15376808778,620826079]
    | 7 => ![833490094782,99718613723,15581131735,565644546]
    | 9 => ![749996645641,95028845642,15376808778,632692844]
    | 10 => ![822792561734,90026933519,17711493534,574050208]
    | 12 => ![725767212971,95143110127,16080822689,655441390]
    | 13 => ![850368040205,118737659996,16496228586,554735543]
    | 15 => ![944649360785,91177927200,17558983549,496448562]
    | 16 => ![1612558735904,108357949847,24123477434,353863295]
    | 17 => ![860272227845,90026933519,15990597145,548334252]
    | 18 => ![833490094782,90454775684,15928897822,565644154]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,138537702856,15373232192,140361184,2767682,103142248,3829866,[65174618, 65174618, 65174618, 65174618, 65174618, 65174618, 55578695, 55578695, 139322843, 139322843, 107005681, 63859711, 63859711, 63859711, 128142606, 63859711, 63859711, 63859711, 128142606, 63678154, 52230518, 99609600, 99609600, 137460021, 165603660],[6179045, 6179045, 6179045, 6179045, 6179045, 6179045, 7280087, 7280087, 2790494, 2790494, 3689510, 6314097, 6314097, 6314097, 3042108, 6314097, 6314097, 6314097, 3042108, 6332744, 7760522, 3979267, 3979267, 2831419, 2312176]⟩,
⟨67524,127971215810,17764169217,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 155365615, 155365615, 119327192, 62812913, 62812913, 62812913, 142897996, 62812913, 62812913, 62812913, 142897996, 62812913, 51374348, 99609600, 102265570, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 2482745, 2482745, 3289040, 6421612, 6421612, 6421612, 2711949, 6421612, 6421612, 6421612, 2711949, 6421612, 7895483, 3979267, 3866942, 2833689, 2312176]⟩,
⟨67524,138537702856,15373232192,129511539,3006045,95169554,4167044,[60846129, 60846129, 60846129, 60846129, 60846129, 60846129, 51887507, 51887507, 139322843, 139322843, 107005681, 62812913, 62812913, 62812913, 128142606, 62812913, 62812913, 62812913, 128142606, 62812913, 51374348, 99609600, 99609600, 137356728, 165603660],[6635157, 6635157, 6635157, 6635157, 6635157, 6635157, 7814592, 7814592, 2790494, 2790494, 3689510, 6421612, 6421612, 6421612, 3042108, 6421612, 6421612, 6421612, 3042108, 6421612, 7895483, 3979267, 3979267, 2833689, 2312176]⟩,
⟨52162,97109553655,15373288710,0,0,0,0,[95179888, 95179888, 95179888, 95179888, 95179888, 95179888, 81166168, 81166168, 139322843, 139322843, 107005681, 68062552, 68062552, 68062552, 128142606, 68062552, 68062552, 68062552, 128142606, 63678154, 58165529, 99609600, 99609600, 138176053, 165603660],[4166607, 4166607, 4166607, 4166607, 4166607, 4166607, 4922800, 4922800, 2790494, 2790494, 3689510, 5912209, 5912209, 5912209, 3042108, 5912209, 5912209, 5912209, 3042108, 6332744, 6947146, 3979267, 3979267, 2815688, 2312176]⟩,
⟨53724,99701634824,15577574296,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 140693592, 140693592, 108058473, 68732196, 68732196, 68732196, 129403357, 68732196, 68732196, 68732196, 129403357, 64304662, 59897653, 99836535, 99836535, 138385026, 165830595],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 4493412, 4493412, 2760379, 2760379, 3652888, 5851400, 5851400, 5851400, 3008422, 5851400, 5851400, 5851400, 3008422, 6268397, 6744555, 3969670, 3969670, 2811097, 2308395]⟩,
⟨51492,95012628568,15373291680,0,0,0,0,[93525192, 93525192, 93525192, 93525192, 93525192, 93525192, 79755100, 79755100, 139322843, 139322843, 107005681, 68062552, 68062552, 68062552, 128142606, 68062552, 68062552, 68062552, 128142606, 63678154, 57838232, 99609600, 99609600, 138136566, 165603660],[4246250, 4246250, 4246250, 4246250, 4246250, 4246250, 5013057, 5013057, 2790494, 2790494, 3689510, 5912209, 5912209, 5912209, 3042108, 5912209, 5912209, 5912209, 3042108, 6332744, 6989271, 3979267, 3979267, 2816556, 2312176]⟩,
⟨54930,90011528977,17707592745,0,0,0,0,[102602904, 102602904, 102602904, 102602904, 102602904, 102602904, 80404006, 80404006, 154985628, 154985628, 119035346, 72911335, 72911335, 72911335, 142548501, 72911335, 72911335, 72911335, 142548501, 70836912, 59633793, 100291315, 100291315, 138353192, 166285375],[3852675, 3852675, 3852675, 3852675, 3852675, 3852675, 4968150, 4968150, 2489076, 2489076, 3297215, 5505986, 5505986, 5505986, 2719627, 5505986, 5505986, 5505986, 2719627, 5671193, 6774989, 3950436, 3950436, 2811797, 2300818]⟩,
⟨51440,95126874492,16077183879,0,0,0,0,[90503752, 90503752, 90503752, 90503752, 90503752, 90503752, 77178519, 77178519, 144045887, 144045887, 110633174, 69985287, 69985287, 69985287, 132486640, 69985287, 69985287, 69985287, 132486640, 65836846, 57240594, 100391526, 100391526, 138064464, 166087846],[4398924, 4398924, 4398924, 4398924, 4398924, 4398924, 5191368, 5191368, 2686730, 2686730, 3563326, 5739017, 5739017, 5739017, 2940683, 5739017, 5739017, 5739017, 2940683, 6114321, 7066190, 3946198, 3946198, 2818140, 2304109]⟩,
⟨59598,118717591562,16492486630,0,0,0,0,[106041574, 106041574, 106041574, 106041574, 106041574, 106041574, 90428644, 90428644, 146832735, 146832735, 112773588, 71731319, 71731319, 71731319, 135049853, 71731319, 71731319, 71731319, 135049853, 67110590, 60313959, 100852904, 100852904, 138435251, 166341515],[3723047, 3723047, 3723047, 3723047, 3723047, 3723047, 4402720, 4402720, 2625504, 2625504, 3488871, 5599962, 5599962, 5599962, 2884370, 5599962, 5599962, 5599962, 2884370, 5998655, 6696538, 3926686, 3926686, 2809994, 2299883]⟩,
⟨49350,91162335686,17555120932,0,0,0,0,[117798540, 117798540, 117798540, 117798540, 117798540, 117798540, 94698049, 94698049, 153962479, 153962479, 118249525, 75214374, 75214374, 75214374, 141607456, 75214374, 75214374, 75214374, 141607456, 70369276, 62639474, 102033273, 102033273, 138715814, 166533457],[3331860, 3331860, 3331860, 3331860, 3331860, 3331860, 4186985, 4186985, 2506122, 2506122, 3319227, 5327296, 5327296, 5327296, 2740301, 5327296, 5327296, 5327296, 2740301, 5708436, 6439425, 3876766, 3876766, 2803830, 2296685]⟩,
⟨29424,108339567537,24118634267,0,0,0,0,[161838001, 161838001, 161838001, 161838001, 161838001, 161838001, 148850992, 148850992, 198001939, 170456466, 152073647, 96728733, 96728733, 96728733, 182112886, 96728733, 96728733, 96728733, 146945235, 90497741, 79113917, 109324250, 109324250, 140703380, 167893220],[2374913, 2374913, 2374913, 2374913, 2374913, 2374913, 2591281, 2591281, 1898485, 2231326, 2537591, 4101104, 4101104, 4101104, 2090478, 4101104, 4101104, 4101104, 2623032, 4399228, 5057430, 3608858, 3608858, 2760164, 2274031]⟩,
⟨50208,90011528977,15986981979,0,0,0,0,[107276649, 107276649, 107276649, 107276649, 107276649, 107276649, 80404006, 80404006, 143440587, 143440587, 110168279, 70074171, 70074171, 70074171, 131929914, 70074171, 70074171, 70074171, 131929914, 65560191, 60558255, 100291315, 100291315, 138464724, 166285375],[3680084, 3680084, 3680084, 3680084, 3680084, 3680084, 4968150, 4968150, 2700028, 2700028, 3579498, 5731938, 5731938, 5731938, 2952914, 5731938, 5731938, 5731938, 2952914, 6139443, 6668360, 3950436, 3950436, 2809346, 2300818]⟩,
⟨47855,90439301641,15925302221,0,0,0,0,[103936881, 103936881, 103936881, 103936881, 103936881, 103936881, 88633834, 88633834, 143026663, 143026663, 109850368, 69871959, 69871959, 69871959, 131549206, 69871959, 69871959, 69871959, 131549206, 65371004, 59897653, 100222788, 100222788, 138385026, 166216848],[3796259, 3796259, 3796259, 3796259, 3796259, 3796259, 4493412, 4493412, 2709122, 2709122, 3590556, 5748042, 5748042, 5748042, 2961278, 5748042, 5748042, 5748042, 2961278, 6158874, 6744555, 3953335, 3953335, 2811097, 2301960]⟩,
⟨47901,94267777802,15373287294,0,0,0,0,[102566132, 102566132, 102566132, 102566132, 102566132, 102566132, 87464905, 87464905, 139322843, 139322843, 107005681, 68062552, 68062552, 68062552, 128142606, 68062552, 68062552, 68062552, 128142606, 63678154, 59626520, 99609600, 99609600, 138352315, 165603660],[3854231, 3854231, 3854231, 3854231, 3854231, 3854231, 4552478, 4552478, 2790494, 2790494, 3689510, 5912209, 5912209, 5912209, 3042108, 5912209, 5912209, 5912209, 3042108, 6332744, 6775827, 3979267, 3979267, 2811816, 2312176]⟩]  -- adjusted tangent
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg mn ≤ 96690258204405700 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 ![5000000000000,1490000000000,0,0] 96690258204405700 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_23_7_0_0 96690258204405700 ≤ 98969878735087164 := by decide +kernel
end p_23_23_7_0_0_v

namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨![5000000000000,1490000000000,0,0],![276415076256,0,0,453895358],fun i => ([![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![111724668904,24339541350,0,293879437],
![0,0,0,0],
![1558675441562,132783433375,8264111016,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,687948225],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,0,0,0],
![0,9923923264,0,224745188],
![0,0,0,0],
![0,390387547552,70198205051,1631401763],
![6156051166459,0,0,0],
![39117082418781,0,0,0],
![0,995517501036,58892194550,0],
![35849564013926,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1050328739084,98429745373,15671378089,575892786]
  | some i => match i.val with
    | 1 => ![449053904558,137259174293,15671378069,402136946]
    | 3 => ![414342925536,126787670016,18040822821,437540901]
    | 4 => ![414342925536,137259174293,15671378069,437540901]
    | 5 => ![1066035403761,95982504210,16117920730,566251720]
    | 7 => ![1159060988087,96861310114,16829096928,519178574]
    | 9 => ![1046604164656,95746887537,17796694119,578179003]
    | 10 => ![1158657785154,96854076810,16823242722,519382055]
    | 12 => ![1003826429521,96954390524,17362629079,604436555]
    | 13 => ![1180055727006,115720409798,17133931672,508578653]
    | 15 => ![1379470460719,95982504210,16117920730,543907016]
    | 16 => ![2101708574672,118055948910,26445785514,319935595]
    | 17 => ![1128956791031,95982504210,16117920730,543907016]
    | 18 => ![1095813124012,96242601806,16611627847,551110121]
    | _ => fun _ => 0
private def tickets : List Ticket := [
⟨67524,137236097147,15667753671,140361184,2767682,103142248,3829866,[70666542, 70666542, 70666542, 70666542, 70666542, 70666542, 57690626, 57690626, 160576821, 160576821, 123329598, 72253512, 72253512, 72253512, 147691001, 72253512, 72253512, 72253512, 147691001, 72253512, 59095763, 104551248, 104551248, 141853527, 169960505],[5684761, 5684761, 5684761, 5684761, 5684761, 5684761, 7008269, 7008269, 2395925, 2395925, 3176927, 5558375, 5558375, 5558375, 2610607, 5558375, 5558375, 5558375, 2610607, 5558375, 6837045, 3774888, 3774888, 2734895, 2239589]⟩,
⟨67524,126766293905,18036813520,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 176472802, 176472802, 135538367, 71206714, 71206714, 71206714, 162311378, 71206714, 71206714, 71206714, 162311378, 71206714, 58239593, 104551248, 107182916, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2158629, 2158629, 2873638, 5641742, 5641742, 5641742, 2367026, 5641742, 5641742, 5641742, 2367026, 5641742, 6937613, 3774888, 3683345, 2737165, 2239589]⟩,
⟨67524,137236097147,15667753671,129511539,3006045,95169554,4167044,[67285411, 67285411, 67285411, 67285411, 67285411, 67285411, 55298708, 55298708, 160576821, 160576821, 123329598, 71206714, 71206714, 71206714, 147691001, 71206714, 71206714, 71206714, 147691001, 71206714, 58239593, 104551248, 104551248, 141750234, 169960505],[5982779, 5982779, 5982779, 5982779, 5982779, 5982779, 7316747, 7316747, 2395925, 2395925, 3176927, 5641742, 5641742, 5641742, 2610607, 5641742, 5641742, 5641742, 2610607, 5641742, 6937613, 3774888, 3774888, 2737165, 2239589]⟩,
⟨52162,95966132220,16114280271,0,0,0,0,[103840464, 103840464, 103840464, 103840464, 103840464, 103840464, 81158901, 81158901, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 67496069, 105047209, 105047209, 142866985, 170456466],[3800337, 3800337, 3800337, 3800337, 3800337, 3800337, 4923232, 4923232, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5963650, 3757636, 3757636, 2712630, 2231326]⟩,
⟨53724,96844795367,16825336764,0,0,0,0,[112901908, 112901908, 112901908, 112901908, 112901908, 112901908, 87569251, 87569251, 168343652, 168343652, 129294845, 82239938, 82239938, 82239938, 154834567, 82239938, 82239938, 82239938, 154834567, 76942273, 69790609, 105837090, 105837090, 143143811, 170913899],[3484407, 3484407, 3484407, 3484407, 3484407, 3484407, 4547206, 4547206, 2266526, 2266526, 3010806, 4858909, 4858909, 4858909, 2491593, 4858909, 4858909, 4858909, 2491593, 5207717, 5755287, 3730160, 3730160, 2706548, 2225799]⟩,
⟨51492,95730553822,17792783925,0,0,0,0,[101947692, 101947692, 101947692, 101947692, 101947692, 101947692, 79819894, 79819894, 174835007, 174835007, 134280473, 81938155, 81938155, 81938155, 160805011, 81938155, 81938155, 81938155, 160805011, 79909181, 67016781, 104551248, 104551248, 142809161, 170684954],[3880385, 3880385, 3880385, 3880385, 3880385, 3880385, 5008573, 5008573, 2178419, 2178419, 2901273, 4876866, 4876866, 4876866, 2392123, 4876866, 4876866, 4876866, 2392123, 5002394, 6007173, 3774888, 3774888, 2713900, 2228565]⟩,
⟨54930,96837563238,16819486224,0,0,0,0,[112862632, 112862632, 112862632, 112862632, 112862632, 112862632, 87541466, 87541466, 168304376, 168304376, 129264679, 82220751, 82220751, 82220751, 154798443, 82220751, 82220751, 82220751, 154798443, 76924322, 69780664, 105830588, 105830588, 143142611, 170913078],[3485774, 3485774, 3485774, 3485774, 3485774, 3485774, 4548610, 4548610, 2267181, 2267181, 3011469, 4860051, 4860051, 4860051, 2492195, 4860051, 4860051, 4860051, 2492195, 5208960, 5756190, 3730386, 3730386, 2706574, 2225809]⟩,
⟨51440,96937860656,17358782046,0,0,0,0,[97780792, 97780792, 97780792, 97780792, 97780792, 97780792, 76872098, 76872098, 171922979, 171922979, 132043915, 80648082, 80648082, 80648082, 158126664, 80648082, 80648082, 80648082, 158126664, 78578223, 65961638, 106429667, 106429667, 142681863, 170597865],[4056611, 4056611, 4056611, 4056611, 4056611, 4056611, 5212574, 5212574, 2213606, 2213606, 2950410, 4953627, 4953627, 4953627, 2436745, 4953627, 4953627, 4953627, 2436745, 5094502, 6102989, 3709547, 3709547, 2716697, 2229618]⟩,
⟨59598,115700831499,17130086125,0,0,0,0,[114946964, 114946964, 114946964, 114946964, 114946964, 114946964, 89015988, 89015988, 170388708, 170388708, 130865532, 83238998, 83238998, 83238998, 156715514, 83238998, 83238998, 83238998, 156715514, 77876977, 70308459, 106175660, 106175660, 143206287, 170956641],[3413269, 3413269, 3413269, 3413269, 3413269, 3413269, 4474102, 4474102, 2232455, 2232455, 2976298, 4799464, 4799464, 4799464, 2460255, 4799464, 4799464, 4799464, 2460255, 5143032, 5713279, 3718383, 3718383, 2705176, 2225282]⟩,
⟨49350,95966132220,16114292204,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 99453624, 99453624, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 75227161, 105047209, 105047209, 143799706, 170456466],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 3985864, 3985864, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5326411, 3757636, 3757636, 2692138, 2231326]⟩,
⟨29424,118035991216,26440565101,0,0,0,0,[177417739, 177417739, 177417739, 177417739, 177417739, 177417739, 152526656, 152526656, 202924353, 202924353, 178845663, 113757508, 113757508, 113757508, 214173202, 113757508, 113757508, 113757508, 202924353, 106429570, 93041661, 116518044, 116518044, 145948944, 172832987],[2147211, 2147211, 2147211, 2147211, 2147211, 2147211, 2530043, 2530043, 1839006, 1839006, 2129957, 3454645, 3454645, 3454645, 1746330, 3454645, 3454645, 3454645, 1839006, 3709550, 4270683, 3367728, 3367728, 2644920, 2202610]⟩,
⟨50208,95966132220,16114284880,0,0,0,0,[108130814, 108130814, 108130814, 108130814, 108130814, 108130814, 85494781, 85494781, 163572558, 163572558, 125630448, 79909141, 79909141, 79909141, 150446339, 79909141, 79909141, 79909141, 150446339, 74761620, 69048067, 105047209, 105047209, 143054227, 170456466],[3650372, 3650372, 3650372, 3650372, 3650372, 3650372, 4665242, 4665242, 2346015, 2346015, 3112477, 5002397, 5002397, 5002397, 2564702, 5002397, 5002397, 5002397, 2564702, 5358629, 5822716, 3757636, 3757636, 2708516, 2231326]⟩,
⟨47855,96226187565,16607921342,0,0,0,0,[106741033, 106741033, 106741033, 106741033, 106741033, 106741033, 83210854, 83210854, 166884708, 166884708, 128174315, 81527208, 81527208, 81527208, 153492699, 81527208, 81527208, 81527208, 153492699, 76275455, 68230551, 105595554, 105595554, 142955597, 170785136],[3698716, 3698716, 3698716, 3698716, 3698716, 3698716, 4801139, 4801139, 2290833, 2290833, 3041220, 4901318, 4901318, 4901318, 2513949, 4901318, 4901318, 4901318, 2513949, 5253864, 5896953, 3738562, 3738562, 2710683, 2227355]⟩,
⟨47901,98412975843,15667808754,0,0,0,0,[102310508, 102310508, 102310508, 102310508, 102310508, 102310508, 80076562, 80076562, 160576821, 160576821, 123329598, 78445650, 78445650, 78445650, 147691001, 78445650, 78445650, 78445650, 147691001, 73392403, 67108653, 104551248, 104551248, 142820245, 169960505],[3865041, 3865041, 3865041, 3865041, 3865041, 3865041, 4990810, 4990810, 2395925, 2395925, 3176927, 5103677, 5103677, 5103677, 2610607, 5103677, 5103677, 5103677, 2610607, 5467673, 5998830, 3774888, 3774888, 2713657, 2239589]⟩]  -- adjusted tangent
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg mn ≤ 102241273001011466 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 ![5000000000000,1490000000000,0,0] 102241273001011466 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_23_3_1_0_0 102241273001011466 ≤ 104520893531692930 := by decide +kernel
end p_23_3_1_0_0_v
end
end Band78A1.Early80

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

section Prof_p_31_25_0_0_0
def p_31_25_0_0_0 : Profile := ⟨HS132, ML254, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_25_0_0_0_seedTab (i : ℕ) : Mass := ML251.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 0) i k = p_31_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_seedLimit_eq : p_31_25_0_0_0.seedLimit = 1342456460 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 0) p_31_25_0_0_0.history p_31_25_0_0_0_seedTab p_31_25_0_0_0_seedRun]; decide +kernel
private def p_31_25_0_0_0_pointTab (i : ℕ) : Mass := ML252.getD i (fun _ => 0)
private theorem p_31_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_0_0_0.cutWeight 2) i k = p_31_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_0_0_0.cutWeight 2) p_31_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_0_0_0_pointLimit_eq : p_31_25_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_0_0_0.cutWeight 2) (fun _ => p_31_25_0_0_0.initialMass) p_31_25_0_0_0_pointTab p_31_25_0_0_0_pointRun]; decide +kernel
theorem p_31_25_0_0_0_valid : p_31_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_0_0_0

section Prof_p_31_25_25_0_0
def p_31_25_25_0_0 : Profile := ⟨HS133, ML255, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_25_25_0_0_seedTab (i : ℕ) : Mass := ML201.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 0) i k = p_31_25_25_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_seedLimit_eq : p_31_25_25_0_0.seedLimit = 1318643196 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 0) p_31_25_25_0_0.history p_31_25_25_0_0_seedTab p_31_25_25_0_0_seedRun]; decide +kernel
private def p_31_25_25_0_0_pointTab (i : ℕ) : Mass := ML202.getD i (fun _ => 0)
private theorem p_31_25_25_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_25_0_0.cutWeight 2) i k = p_31_25_25_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_25_0_0.cutWeight 2) p_31_25_25_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_25_0_0_pointLimit_eq : p_31_25_25_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_25_0_0.cutWeight 2) (fun _ => p_31_25_25_0_0.initialMass) p_31_25_25_0_0_pointTab p_31_25_25_0_0_pointRun]; decide +kernel
theorem p_31_25_25_0_0_valid : p_31_25_25_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_25_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_25_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_25_0_0

section Prof_p_31_25_8_0_0
def p_31_25_8_0_0 : Profile := ⟨HS134, ML256, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_25_8_0_0_seedTab (i : ℕ) : Mass := ML204.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 0) i k = p_31_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_seedLimit_eq : p_31_25_8_0_0.seedLimit = 1327012656 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 0) p_31_25_8_0_0.history p_31_25_8_0_0_seedTab p_31_25_8_0_0_seedRun]; decide +kernel
private def p_31_25_8_0_0_pointTab (i : ℕ) : Mass := ML205.getD i (fun _ => 0)
private theorem p_31_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_25_8_0_0.cutWeight 2) i k = p_31_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_25_8_0_0.cutWeight 2) p_31_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_25_8_0_0_pointLimit_eq : p_31_25_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_25_8_0_0.cutWeight 2) (fun _ => p_31_25_8_0_0.initialMass) p_31_25_8_0_0_pointTab p_31_25_8_0_0_pointRun]; decide +kernel
theorem p_31_25_8_0_0_valid : p_31_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_25_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_25_8_0_0

section Prof_p_31_27_24_0_0
def p_31_27_24_0_0 : Profile := ⟨HS135, ML257, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_27_24_0_0_seedTab (i : ℕ) : Mass := ML258.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 0) i k = p_31_27_24_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_seedLimit_eq : p_31_27_24_0_0.seedLimit = 1228662575 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 0) p_31_27_24_0_0.history p_31_27_24_0_0_seedTab p_31_27_24_0_0_seedRun]; decide +kernel
private def p_31_27_24_0_0_pointTab (i : ℕ) : Mass := ML259.getD i (fun _ => 0)
private theorem p_31_27_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_24_0_0.cutWeight 2) i k = p_31_27_24_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_24_0_0.cutWeight 2) p_31_27_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_24_0_0_pointLimit_eq : p_31_27_24_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_24_0_0.cutWeight 2) (fun _ => p_31_27_24_0_0.initialMass) p_31_27_24_0_0_pointTab p_31_27_24_0_0_pointRun]; decide +kernel
theorem p_31_27_24_0_0_valid : p_31_27_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_24_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_24_0_0

section Prof_p_31_27_3_0_0
def p_31_27_3_0_0 : Profile := ⟨HS136, ML260, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_27_3_0_0_seedTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 0) i k = p_31_27_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_seedLimit_eq : p_31_27_3_0_0.seedLimit = 1123770645 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 0) p_31_27_3_0_0.history p_31_27_3_0_0_seedTab p_31_27_3_0_0_seedRun]; decide +kernel
private def p_31_27_3_0_0_pointTab (i : ℕ) : Mass := ML262.getD i (fun _ => 0)
private theorem p_31_27_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_3_0_0.cutWeight 2) i k = p_31_27_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_3_0_0.cutWeight 2) p_31_27_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_3_0_0_pointLimit_eq : p_31_27_3_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_3_0_0.cutWeight 2) (fun _ => p_31_27_3_0_0.initialMass) p_31_27_3_0_0_pointTab p_31_27_3_0_0_pointRun]; decide +kernel
theorem p_31_27_3_0_0_valid : p_31_27_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_3_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_3_0_0

section Prof_p_31_27_9_0_0
def p_31_27_9_0_0 : Profile := ⟨HS137, ML263, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_27_9_0_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 0) i k = p_31_27_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_seedLimit_eq : p_31_27_9_0_0.seedLimit = 1219982935 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0.history p_31_27_9_0_0_seedTab p_31_27_9_0_0_seedRun]; decide +kernel
private def p_31_27_9_0_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 2) i k = p_31_27_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 2) p_31_27_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_pointLimit_eq : p_31_27_9_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 2) (fun _ => p_31_27_9_0_0.initialMass) p_31_27_9_0_0_pointTab p_31_27_9_0_0_pointRun]; decide +kernel
theorem p_31_27_9_0_0_valid : p_31_27_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_9_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_9_0_0

section Prof_p_31_31_0_0_0
def p_31_31_0_0_0 : Profile := ⟨HS138, ML266, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_31_0_0_0_seedTab (i : ℕ) : Mass := ML267.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 0) i k = p_31_31_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_seedLimit_eq : p_31_31_0_0_0.seedLimit = 1231617197 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 0) p_31_31_0_0_0.history p_31_31_0_0_0_seedTab p_31_31_0_0_0_seedRun]; decide +kernel
private def p_31_31_0_0_0_pointTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem p_31_31_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_0_0_0.cutWeight 2) i k = p_31_31_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_0_0_0.cutWeight 2) p_31_31_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_0_0_0_pointLimit_eq : p_31_31_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_0_0_0.cutWeight 2) (fun _ => p_31_31_0_0_0.initialMass) p_31_31_0_0_0_pointTab p_31_31_0_0_0_pointRun]; decide +kernel
theorem p_31_31_0_0_0_valid : p_31_31_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_0_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_0_0_0

section Prof_p_31_31_11_0_0
def p_31_31_11_0_0 : Profile := ⟨HS139, ML269, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_31_11_0_0_seedTab (i : ℕ) : Mass := ML270.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 0) i k = p_31_31_11_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_seedLimit_eq : p_31_31_11_0_0.seedLimit = 1090806913 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 0) p_31_31_11_0_0.history p_31_31_11_0_0_seedTab p_31_31_11_0_0_seedRun]; decide +kernel
private def p_31_31_11_0_0_pointTab (i : ℕ) : Mass := ML271.getD i (fun _ => 0)
private theorem p_31_31_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_11_0_0.cutWeight 2) i k = p_31_31_11_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_11_0_0.cutWeight 2) p_31_31_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_11_0_0_pointLimit_eq : p_31_31_11_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_11_0_0.cutWeight 2) (fun _ => p_31_31_11_0_0.initialMass) p_31_31_11_0_0_pointTab p_31_31_11_0_0_pointRun]; decide +kernel
theorem p_31_31_11_0_0_valid : p_31_31_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_11_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_11_0_0

section Prof_p_31_31_15_0_0
def p_31_31_15_0_0 : Profile := ⟨HS140, ML272, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_31_15_0_0_seedTab (i : ℕ) : Mass := ML273.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 0) i k = p_31_31_15_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_seedLimit_eq : p_31_31_15_0_0.seedLimit = 1075440625 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 0) p_31_31_15_0_0.history p_31_31_15_0_0_seedTab p_31_31_15_0_0_seedRun]; decide +kernel
private def p_31_31_15_0_0_pointTab (i : ℕ) : Mass := ML274.getD i (fun _ => 0)
private theorem p_31_31_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_15_0_0.cutWeight 2) i k = p_31_31_15_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_15_0_0.cutWeight 2) p_31_31_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_15_0_0_pointLimit_eq : p_31_31_15_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_15_0_0.cutWeight 2) (fun _ => p_31_31_15_0_0.initialMass) p_31_31_15_0_0_pointTab p_31_31_15_0_0_pointRun]; decide +kernel
theorem p_31_31_15_0_0_valid : p_31_31_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_15_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_15_0_0

section Prof_p_31_31_16_0_0
def p_31_31_16_0_0 : Profile := ⟨HS141, ML275, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_31_16_0_0_seedTab (i : ℕ) : Mass := ML276.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 0) i k = p_31_31_16_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_seedLimit_eq : p_31_31_16_0_0.seedLimit = 1231772287 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 0) p_31_31_16_0_0.history p_31_31_16_0_0_seedTab p_31_31_16_0_0_seedRun]; decide +kernel
private def p_31_31_16_0_0_pointTab (i : ℕ) : Mass := ML277.getD i (fun _ => 0)
private theorem p_31_31_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_16_0_0.cutWeight 2) i k = p_31_31_16_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_16_0_0.cutWeight 2) p_31_31_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_16_0_0_pointLimit_eq : p_31_31_16_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_16_0_0.cutWeight 2) (fun _ => p_31_31_16_0_0.initialMass) p_31_31_16_0_0_pointTab p_31_31_16_0_0_pointRun]; decide +kernel
theorem p_31_31_16_0_0_valid : p_31_31_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_16_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_16_0_0

section Prof_p_31_31_17_0_0
def p_31_31_17_0_0 : Profile := ⟨HS142, ML278, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_31_17_0_0_seedTab (i : ℕ) : Mass := ML276.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 0) i k = p_31_31_17_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_seedLimit_eq : p_31_31_17_0_0.seedLimit = 1223247737 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 0) p_31_31_17_0_0.history p_31_31_17_0_0_seedTab p_31_31_17_0_0_seedRun]; decide +kernel
private def p_31_31_17_0_0_pointTab (i : ℕ) : Mass := ML277.getD i (fun _ => 0)
private theorem p_31_31_17_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_17_0_0.cutWeight 2) i k = p_31_31_17_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_17_0_0.cutWeight 2) p_31_31_17_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_17_0_0_pointLimit_eq : p_31_31_17_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_17_0_0.cutWeight 2) (fun _ => p_31_31_17_0_0.initialMass) p_31_31_17_0_0_pointTab p_31_31_17_0_0_pointRun]; decide +kernel
theorem p_31_31_17_0_0_valid : p_31_31_17_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_17_0_0 W37 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_17_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_17_0_0

section Prof_p_31_31_23_0_0
def p_31_31_23_0_0 : Profile := ⟨HS143, ML279, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_31_23_0_0_seedTab (i : ℕ) : Mass := ML280.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 0) i k = p_31_31_23_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_seedLimit_eq : p_31_31_23_0_0.seedLimit = 1094915687 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 0) p_31_31_23_0_0.history p_31_31_23_0_0_seedTab p_31_31_23_0_0_seedRun]; decide +kernel
private def p_31_31_23_0_0_pointTab (i : ℕ) : Mass := ML281.getD i (fun _ => 0)
private theorem p_31_31_23_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_23_0_0.cutWeight 2) i k = p_31_31_23_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_23_0_0.cutWeight 2) p_31_31_23_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_23_0_0_pointLimit_eq : p_31_31_23_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_23_0_0.cutWeight 2) (fun _ => p_31_31_23_0_0.initialMass) p_31_31_23_0_0_pointTab p_31_31_23_0_0_pointRun]; decide +kernel
theorem p_31_31_23_0_0_valid : p_31_31_23_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_23_0_0 W38 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_23_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_23_0_0

section Prof_p_31_31_27_0_0
def p_31_31_27_0_0 : Profile := ⟨HS144, ML282, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_31_27_0_0_seedTab (i : ℕ) : Mass := ML283.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 0) i k = p_31_31_27_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_seedLimit_eq : p_31_31_27_0_0.seedLimit = 1090962003 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 0) p_31_31_27_0_0.history p_31_31_27_0_0_seedTab p_31_31_27_0_0_seedRun]; decide +kernel
private def p_31_31_27_0_0_pointTab (i : ℕ) : Mass := ML284.getD i (fun _ => 0)
private theorem p_31_31_27_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_27_0_0.cutWeight 2) i k = p_31_31_27_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_27_0_0.cutWeight 2) p_31_31_27_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_27_0_0_pointLimit_eq : p_31_31_27_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_27_0_0.cutWeight 2) (fun _ => p_31_31_27_0_0.initialMass) p_31_31_27_0_0_pointTab p_31_31_27_0_0_pointRun]; decide +kernel
theorem p_31_31_27_0_0_valid : p_31_31_27_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_27_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_27_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_27_0_0

section Prof_p_31_31_30_0_0
def p_31_31_30_0_0 : Profile := ⟨HS145, ML285, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_31_30_0_0_seedTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 0) i k = p_31_31_30_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_seedLimit_eq : p_31_31_30_0_0.seedLimit = 1084120265 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 0) p_31_31_30_0_0.history p_31_31_30_0_0_seedTab p_31_31_30_0_0_seedRun]; decide +kernel
private def p_31_31_30_0_0_pointTab (i : ℕ) : Mass := ML287.getD i (fun _ => 0)
private theorem p_31_31_30_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_30_0_0.cutWeight 2) i k = p_31_31_30_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_30_0_0.cutWeight 2) p_31_31_30_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_30_0_0_pointLimit_eq : p_31_31_30_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_30_0_0.cutWeight 2) (fun _ => p_31_31_30_0_0.initialMass) p_31_31_30_0_0_pointTab p_31_31_30_0_0_pointRun]; decide +kernel
theorem p_31_31_30_0_0_valid : p_31_31_30_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_30_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_30_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_30_0_0

section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS146, ML288, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML286.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = 1075595715 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML287.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0

section Prof_p_31_31_7_0_0
def p_31_31_7_0_0 : Profile := ⟨HS147, ML289, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def p_31_31_7_0_0_seedTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 0) i k = p_31_31_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_seedLimit_eq : p_31_31_7_0_0.seedLimit = 1094760597 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0.history p_31_31_7_0_0_seedTab p_31_31_7_0_0_seedRun]; decide +kernel
private def p_31_31_7_0_0_pointTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 2) i k = p_31_31_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 2) p_31_31_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_pointLimit_eq : p_31_31_7_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 2) (fun _ => p_31_31_7_0_0.initialMass) p_31_31_7_0_0_pointTab p_31_31_7_0_0_pointRun]; decide +kernel
theorem p_31_31_7_0_0_valid : p_31_31_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_7_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_7_0_0

section Prof_p_31_3_0_0_0
def p_31_3_0_0_0 : Profile := ⟨HS148, ML292, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_3_0_0_0_seedTab (i : ℕ) : Mass := ML293.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 0) i k = p_31_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_seedLimit_eq : p_31_3_0_0_0.seedLimit = 1261280869 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0.history p_31_3_0_0_0_seedTab p_31_3_0_0_0_seedRun]; decide +kernel
private def p_31_3_0_0_0_pointTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 2) i k = p_31_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 2) p_31_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_pointLimit_eq : p_31_3_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 2) (fun _ => p_31_3_0_0_0.initialMass) p_31_3_0_0_0_pointTab p_31_3_0_0_0_pointRun]; decide +kernel
theorem p_31_3_0_0_0_valid : p_31_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_0_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_0_0_0

section Prof_p_31_3_1_0_0
def p_31_3_1_0_0 : Profile := ⟨HS149, ML295, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_3_1_0_0_seedTab (i : ℕ) : Mass := ML293.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 0) i k = p_31_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_seedLimit_eq : p_31_3_1_0_0.seedLimit = 1252756319 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0.history p_31_3_1_0_0_seedTab p_31_3_1_0_0_seedRun]; decide +kernel
private def p_31_3_1_0_0_pointTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 2) i k = p_31_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 2) p_31_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_pointLimit_eq : p_31_3_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 2) (fun _ => p_31_3_1_0_0.initialMass) p_31_3_1_0_0_pointTab p_31_3_1_0_0_pointRun]; decide +kernel
theorem p_31_3_1_0_0_valid : p_31_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_1_0_0 W35 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_1_0_0

section Prof_p_31_3_3_0_0
def p_31_3_3_0_0 : Profile := ⟨HS150, ML296, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_3_3_0_0_seedTab (i : ℕ) : Mass := ML297.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 0) i k = p_31_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_seedLimit_eq : p_31_3_3_0_0.seedLimit = 1140634529 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0.history p_31_3_3_0_0_seedTab p_31_3_3_0_0_seedRun]; decide +kernel
private def p_31_3_3_0_0_pointTab (i : ℕ) : Mass := ML298.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 2) i k = p_31_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 2) p_31_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_pointLimit_eq : p_31_3_3_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 2) (fun _ => p_31_3_3_0_0.initialMass) p_31_3_3_0_0_pointTab p_31_3_3_0_0_pointRun]; decide +kernel
theorem p_31_3_3_0_0_valid : p_31_3_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_3_0_0 W36 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_3_0_0

section Prof_p_31_8_0_0_0
def p_31_8_0_0_0 : Profile := ⟨HS151, ML299, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_8_0_0_0_seedTab (i : ℕ) : Mass := ML300.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 0) i k = p_31_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_seedLimit_eq : p_31_8_0_0_0.seedLimit = 1354793490 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0.history p_31_8_0_0_0_seedTab p_31_8_0_0_0_seedRun]; decide +kernel
private def p_31_8_0_0_0_pointTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 2) i k = p_31_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 2) p_31_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_pointLimit_eq : p_31_8_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 2) (fun _ => p_31_8_0_0_0.initialMass) p_31_8_0_0_0_pointTab p_31_8_0_0_0_pointRun]; decide +kernel
theorem p_31_8_0_0_0_valid : p_31_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_8_0_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_0_0_0

section Prof_p_31_8_8_0_0
def p_31_8_8_0_0 : Profile := ⟨HS152, ML302, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_8_8_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 0) i k = p_31_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_seedLimit_eq : p_31_8_8_0_0.seedLimit = 1339349686 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0.history p_31_8_8_0_0_seedTab p_31_8_8_0_0_seedRun]; decide +kernel
private def p_31_8_8_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 2) i k = p_31_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 2) p_31_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_pointLimit_eq : p_31_8_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 2) (fun _ => p_31_8_8_0_0.initialMass) p_31_8_8_0_0_pointTab p_31_8_8_0_0_pointRun]; decide +kernel
theorem p_31_8_8_0_0_valid : p_31_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_8_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_8_0_0

section Prof_p_31_9_1_0_0
def p_31_9_1_0_0 : Profile := ⟨HS153, ML303, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_9_1_0_0_seedTab (i : ℕ) : Mass := ML300.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 0) i k = p_31_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_seedLimit_eq : p_31_9_1_0_0.seedLimit = 1333617332 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0.history p_31_9_1_0_0_seedTab p_31_9_1_0_0_seedRun]; decide +kernel
private def p_31_9_1_0_0_pointTab (i : ℕ) : Mass := ML301.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 2) i k = p_31_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 2) p_31_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_pointLimit_eq : p_31_9_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 2) (fun _ => p_31_9_1_0_0.initialMass) p_31_9_1_0_0_pointTab p_31_9_1_0_0_pointRun]; decide +kernel
theorem p_31_9_1_0_0_valid : p_31_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_1_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_1_0_0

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

section Prof_p_31_9_8_0_0
def p_31_9_8_0_0 : Profile := ⟨HS154, ML304, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_9_8_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 0) i k = p_31_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_seedLimit_eq : p_31_9_8_0_0.seedLimit = 1326698078 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0.history p_31_9_8_0_0_seedTab p_31_9_8_0_0_seedRun]; decide +kernel
private def p_31_9_8_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 2) i k = p_31_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 2) p_31_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_pointLimit_eq : p_31_9_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 2) (fun _ => p_31_9_8_0_0.initialMass) p_31_9_8_0_0_pointTab p_31_9_8_0_0_pointRun]; decide +kernel
theorem p_31_9_8_0_0_valid : p_31_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_8_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_8_0_0

section Prof_p_31_9_9_0_0
def p_31_9_9_0_0 : Profile := ⟨HS155, ML305, [], [], ![0, 0, 0, 0], 0, 0, 213, 4054⟩
private def p_31_9_9_0_0_seedTab (i : ℕ) : Mass := ML207.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 0) i k = p_31_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_seedLimit_eq : p_31_9_9_0_0.seedLimit = 1318173528 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0.history p_31_9_9_0_0_seedTab p_31_9_9_0_0_seedRun]; decide +kernel
private def p_31_9_9_0_0_pointTab (i : ℕ) : Mass := ML208.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 2) i k = p_31_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 2) p_31_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_pointLimit_eq : p_31_9_9_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 2) (fun _ => p_31_9_9_0_0.initialMass) p_31_9_9_0_0_pointTab p_31_9_9_0_0_pointRun]; decide +kernel
theorem p_31_9_9_0_0_valid : p_31_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_9_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_9_0_0

section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile := ⟨HS156, ML306, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ML307.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = 1491005611 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ML308.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_3_1_0_0_0 W39 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0

section Prof_p_9_0_0_0_0
def p_9_0_0_0_0 : Profile := ⟨HS157, ML309, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_9_0_0_0_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 0) i k = p_9_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_seedLimit_eq : p_9_0_0_0_0.seedLimit = 1695958412 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0.history p_9_0_0_0_0_seedTab p_9_0_0_0_0_seedRun]; decide +kernel
private def p_9_0_0_0_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 2) i k = p_9_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 2) p_9_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_pointLimit_eq : p_9_0_0_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 2) (fun _ => p_9_0_0_0_0.initialMass) p_9_0_0_0_0_pointTab p_9_0_0_0_0_pointRun]; decide +kernel
theorem p_9_0_0_0_0_valid : p_9_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_0_0_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_0_0_0_0

section Prof_p_9_1_1_0_0
def p_9_1_1_0_0 : Profile := ⟨HS158, ML312, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_9_1_1_0_0_seedTab (i : ℕ) : Mass := ML310.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 0) i k = p_9_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_seedLimit_eq : p_9_1_1_0_0.seedLimit = 1674782254 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0.history p_9_1_1_0_0_seedTab p_9_1_1_0_0_seedRun]; decide +kernel
private def p_9_1_1_0_0_pointTab (i : ℕ) : Mass := ML311.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 2) i k = p_9_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 2) p_9_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_pointLimit_eq : p_9_1_1_0_0.pointLimit = 733733283520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 2) (fun _ => p_9_1_1_0_0.initialMass) p_9_1_1_0_0_pointTab p_9_1_1_0_0_pointRun]; decide +kernel
theorem p_9_1_1_0_0_valid : p_9_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_1_1_0_0 W40 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_1_1_0_0

section Prof_p_9_8_8_0_0
def p_9_8_8_0_0 : Profile := ⟨HS159, ML313, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_9_8_8_0_0_seedTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 0) i k = p_9_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_seedLimit_eq : p_9_8_8_0_0.seedLimit = 1663135716 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0.history p_9_8_8_0_0_seedTab p_9_8_8_0_0_seedRun]; decide +kernel
private def p_9_8_8_0_0_pointTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 2) i k = p_9_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 2) p_9_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_pointLimit_eq : p_9_8_8_0_0.pointLimit = 785558643400 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 2) (fun _ => p_9_8_8_0_0.initialMass) p_9_8_8_0_0_pointTab p_9_8_8_0_0_pointRun]; decide +kernel
theorem p_9_8_8_0_0_valid : p_9_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_8_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_8_8_0_0

section Prof_p_9_9_0_0_0
def p_9_9_0_0_0 : Profile := ⟨HS160, ML316, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_9_9_0_0_0_seedTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 0) i k = p_9_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_seedLimit_eq : p_9_9_0_0_0.seedLimit = (104942905582 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0.history p_9_9_0_0_0_seedTab p_9_9_0_0_0_seedRun]; decide +kernel
private def p_9_9_0_0_0_pointTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 2) i k = p_9_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 2) p_9_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_pointLimit_eq : p_9_9_0_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 2) (fun _ => p_9_9_0_0_0.initialMass) p_9_9_0_0_0_pointTab p_9_9_0_0_0_pointRun]; decide +kernel
theorem p_9_9_0_0_0_valid : p_9_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_0_0_0 W41 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_0_0_0

section Prof_p_9_9_8_0_0
def p_9_9_8_0_0 : Profile := ⟨HS161, ML317, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def p_9_9_8_0_0_seedTab (i : ℕ) : Mass := ML314.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 0) i k = p_9_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_seedLimit_eq : p_9_9_8_0_0.seedLimit = 1650484108 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0.history p_9_9_8_0_0_seedTab p_9_9_8_0_0_seedRun]; decide +kernel
private def p_9_9_8_0_0_pointTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 2) i k = p_9_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 2) p_9_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_pointLimit_eq : p_9_9_8_0_0.pointLimit = 754595796520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 2) (fun _ => p_9_9_8_0_0.initialMass) p_9_9_8_0_0_pointTab p_9_9_8_0_0_pointRun]; decide +kernel
theorem p_9_9_8_0_0_valid : p_9_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_8_0_0

section Prof_pk1_10_10_0_0
def pk1_10_10_0_0 : Profile := ⟨HS162, ML318, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_10_10_0_0_seedTab (i : ℕ) : Mass := ML319.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 0) i k = pk1_10_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_seedLimit_eq : pk1_10_10_0_0.seedLimit = (82692170257 / 63 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0.history pk1_10_10_0_0_seedTab pk1_10_10_0_0_seedRun]; decide +kernel
private def pk1_10_10_0_0_pointTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 2) i k = pk1_10_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 2) pk1_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_pointLimit_eq : pk1_10_10_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 2) (fun _ => pk1_10_10_0_0.initialMass) pk1_10_10_0_0_pointTab pk1_10_10_0_0_pointRun]; decide +kernel
theorem pk1_10_10_0_0_valid : pk1_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_0_0 W42 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_0_0

section Prof_pk1_10_10_2_0
def pk1_10_10_2_0 : Profile := ⟨HS163, ML321, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_10_10_2_0_seedTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 0) i k = pk1_10_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_seedLimit_eq : pk1_10_10_2_0.seedLimit = 1179520067 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0.history pk1_10_10_2_0_seedTab pk1_10_10_2_0_seedRun]; decide +kernel
private def pk1_10_10_2_0_pointTab (i : ℕ) : Mass := ML9.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 2) i k = pk1_10_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 2) pk1_10_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_pointLimit_eq : pk1_10_10_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 2) (fun _ => pk1_10_10_2_0.initialMass) pk1_10_10_2_0_pointTab pk1_10_10_2_0_pointRun]; decide +kernel
theorem pk1_10_10_2_0_valid : pk1_10_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_2_0 W43 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_2_0

section Prof_pk1_10_10_8_0
def pk1_10_10_8_0 : Profile := ⟨HS164, ML322, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_10_10_8_0_seedTab (i : ℕ) : Mass := ML319.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 0) i k = pk1_10_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_seedLimit_eq : pk1_10_10_8_0.seedLimit = 1297300653 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0.history pk1_10_10_8_0_seedTab pk1_10_10_8_0_seedRun]; decide +kernel
private def pk1_10_10_8_0_pointTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 2) i k = pk1_10_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 2) pk1_10_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_pointLimit_eq : pk1_10_10_8_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 2) (fun _ => pk1_10_10_8_0.initialMass) pk1_10_10_8_0_pointTab pk1_10_10_8_0_pointRun]; decide +kernel
theorem pk1_10_10_8_0_valid : pk1_10_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_8_0 W28 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_8_0

section Prof_pk1_10_2_0_0
def pk1_10_2_0_0 : Profile := ⟨HS165, ML323, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_10_2_0_0_seedTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 0) i k = pk1_10_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_seedLimit_eq : pk1_10_2_0_0.seedLimit = 1330363049 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0.history pk1_10_2_0_0_seedTab pk1_10_2_0_0_seedRun]; decide +kernel
private def pk1_10_2_0_0_pointTab (i : ℕ) : Mass := ML14.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 2) i k = pk1_10_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 2) pk1_10_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_pointLimit_eq : pk1_10_2_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 2) (fun _ => pk1_10_2_0_0.initialMass) pk1_10_2_0_0_pointTab pk1_10_2_0_0_pointRun]; decide +kernel
theorem pk1_10_2_0_0_valid : pk1_10_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_2_0_0 W3 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_2_0_0

section Prof_pk1_14_10_0_0
def pk1_14_10_0_0 : Profile := ⟨HS166, ML324, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_14_10_0_0_seedTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 0) i k = pk1_14_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_seedLimit_eq : pk1_14_10_0_0.seedLimit = 1274679895 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0.history pk1_14_10_0_0_seedTab pk1_14_10_0_0_seedRun]; decide +kernel
private def pk1_14_10_0_0_pointTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 2) i k = pk1_14_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 2) pk1_14_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_pointLimit_eq : pk1_14_10_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 2) (fun _ => pk1_14_10_0_0.initialMass) pk1_14_10_0_0_pointTab pk1_14_10_0_0_pointRun]; decide +kernel
theorem pk1_14_10_0_0_valid : pk1_14_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_0_0

section Prof_pk1_14_10_10_0
def pk1_14_10_10_0 : Profile := ⟨HS167, ML325, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_14_10_10_0_seedTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 0) i k = pk1_14_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_seedLimit_eq : pk1_14_10_10_0.seedLimit = 1131543955 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0.history pk1_14_10_10_0_seedTab pk1_14_10_10_0_seedRun]; decide +kernel
private def pk1_14_10_10_0_pointTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 2) i k = pk1_14_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 2) pk1_14_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_pointLimit_eq : pk1_14_10_10_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 2) (fun _ => pk1_14_10_10_0.initialMass) pk1_14_10_10_0_pointTab pk1_14_10_10_0_pointRun]; decide +kernel
theorem pk1_14_10_10_0_valid : pk1_14_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_10_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_10_0

section Prof_pk1_14_14_0_0
def pk1_14_14_0_0 : Profile := ⟨HS168, ML326, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_14_14_0_0_seedTab (i : ℕ) : Mass := ML327.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 0) i k = pk1_14_14_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_seedLimit_eq : pk1_14_14_0_0.seedLimit = 1261880107 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0.history pk1_14_14_0_0_seedTab pk1_14_14_0_0_seedRun]; decide +kernel
private def pk1_14_14_0_0_pointTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 2) i k = pk1_14_14_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 2) pk1_14_14_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_pointLimit_eq : pk1_14_14_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 2) (fun _ => pk1_14_14_0_0.initialMass) pk1_14_14_0_0_pointTab pk1_14_14_0_0_pointRun]; decide +kernel
theorem pk1_14_14_0_0_valid : pk1_14_14_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_0_0

section Prof_pk1_14_14_10_0
def pk1_14_14_10_0 : Profile := ⟨HS169, ML329, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_14_14_10_0_seedTab (i : ℕ) : Mass := ML330.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 0) i k = pk1_14_14_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_seedLimit_eq : pk1_14_14_10_0.seedLimit = 1114489723 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0.history pk1_14_14_10_0_seedTab pk1_14_14_10_0_seedRun]; decide +kernel
private def pk1_14_14_10_0_pointTab (i : ℕ) : Mass := ML331.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 2) i k = pk1_14_14_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 2) pk1_14_14_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_pointLimit_eq : pk1_14_14_10_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 2) (fun _ => pk1_14_14_10_0.initialMass) pk1_14_14_10_0_pointTab pk1_14_14_10_0_pointRun]; decide +kernel
theorem pk1_14_14_10_0_valid : pk1_14_14_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_10_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_10_0

section Prof_pk1_14_14_12_0
def pk1_14_14_12_0 : Profile := ⟨HS170, ML332, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_14_14_12_0_seedTab (i : ℕ) : Mass := ML333.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 0) i k = pk1_14_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_seedLimit_eq : pk1_14_14_12_0.seedLimit = 1239033155 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0.history pk1_14_14_12_0_seedTab pk1_14_14_12_0_seedRun]; decide +kernel
private def pk1_14_14_12_0_pointTab (i : ℕ) : Mass := ML334.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 2) i k = pk1_14_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 2) pk1_14_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_pointLimit_eq : pk1_14_14_12_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 2) (fun _ => pk1_14_14_12_0.initialMass) pk1_14_14_12_0_pointTab pk1_14_14_12_0_pointRun]; decide +kernel
theorem pk1_14_14_12_0_valid : pk1_14_14_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_12_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_12_0

section Prof_pk1_14_14_8_0
def pk1_14_14_8_0 : Profile := ⟨HS171, ML335, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_14_14_8_0_seedTab (i : ℕ) : Mass := ML333.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 0) i k = pk1_14_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_seedLimit_eq : pk1_14_14_8_0.seedLimit = 1243393015 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0.history pk1_14_14_8_0_seedTab pk1_14_14_8_0_seedRun]; decide +kernel
private def pk1_14_14_8_0_pointTab (i : ℕ) : Mass := ML334.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 2) i k = pk1_14_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 2) pk1_14_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_pointLimit_eq : pk1_14_14_8_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 2) (fun _ => pk1_14_14_8_0.initialMass) pk1_14_14_8_0_pointTab pk1_14_14_8_0_pointRun]; decide +kernel
theorem pk1_14_14_8_0_valid : pk1_14_14_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_8_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_8_0

section Prof_pk1_14_2_2_0
def pk1_14_2_2_0 : Profile := ⟨HS172, ML336, [], [], ![0, 0, 0, 0], 0, 0, 274, 7170⟩
private def pk1_14_2_2_0_seedTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 0) i k = pk1_14_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_seedLimit_eq : pk1_14_2_2_0.seedLimit = 1163920765 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0.history pk1_14_2_2_0_seedTab pk1_14_2_2_0_seedRun]; decide +kernel
private def pk1_14_2_2_0_pointTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 2) i k = pk1_14_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 2) pk1_14_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_pointLimit_eq : pk1_14_2_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 2) (fun _ => pk1_14_2_2_0.initialMass) pk1_14_2_2_0_pointTab pk1_14_2_2_0_pointRun]; decide +kernel
theorem pk1_14_2_2_0_valid : pk1_14_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_2_2_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_2_2_0

section Prof_pk1_18_18_0_0
def pk1_18_18_0_0 : Profile := ⟨HS173, ML337, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_18_18_0_0_seedTab (i : ℕ) : Mass := ML80.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 0) i k = pk1_18_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_seedLimit_eq : pk1_18_18_0_0.seedLimit = 1387695882 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0.history pk1_18_18_0_0_seedTab pk1_18_18_0_0_seedRun]; decide +kernel
private def pk1_18_18_0_0_pointTab (i : ℕ) : Mass := ML81.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 2) i k = pk1_18_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 2) pk1_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_pointLimit_eq : pk1_18_18_0_0.pointLimit = 776635303800 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 2) (fun _ => pk1_18_18_0_0.initialMass) pk1_18_18_0_0_pointTab pk1_18_18_0_0_pointRun]; decide +kernel
theorem pk1_18_18_0_0_valid : pk1_18_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_0_0

section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS174, ML338, [], [], ![0, 0, 0, 0], 0, 0, 215, 2966⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML77.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = 1254276940 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML78.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0

section Prof_pk1_18_18_2_0
def pk1_18_18_2_0 : Profile := ⟨HS175, ML339, [], [], ![0, 0, 0, 0], 0, 0, 214, 3472⟩
private def pk1_18_18_2_0_seedTab (i : ℕ) : Mass := ML340.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 0) i k = pk1_18_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_seedLimit_eq : pk1_18_18_2_0.seedLimit = 1254121850 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0.history pk1_18_18_2_0_seedTab pk1_18_18_2_0_seedRun]; decide +kernel
private def pk1_18_18_2_0_pointTab (i : ℕ) : Mass := ML341.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 2) i k = pk1_18_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 2) pk1_18_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_pointLimit_eq : pk1_18_18_2_0.pointLimit = 741212195520 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 2) (fun _ => pk1_18_18_2_0.initialMass) pk1_18_18_2_0_pointTab pk1_18_18_2_0_pointRun]; decide +kernel
theorem pk1_18_18_2_0_valid : pk1_18_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_2_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_2_0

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
private def vx2:Vec:=![1032521344331,87647904617,15551151904,488401234]
private def vx3:Vec:=![25641829913,23328747909,1141339892,379893564]
private def vx4:Vec:=![1338519965037,95737736321,16617081488,456014154]
private def vx5:Vec:=![308363763001,33952894410,2414065640,317616893]
private def vx6:Vec:=![1338519965037,95737736321,16617081489,456014154]
private def vx7:Vec:=![1338519965038,95737736321,16617081675,456013698]
private def vx8:Vec:=![718212127114,77543387789,14326504375,532028191]
private def vx9:Vec:=![0,23967624814,0,263923013]
private def vx10:Vec:=![588141858073,42300503528,3521843132,272713145]
private def vx11:Vec:=![1338519965038,95737736321,16617081510,456013817]
private def vx12:Vec:=![1338519965038,95737736321,16617081509,456013510]
private def vx13:Vec:=![1032521267967,87647904617,15551151520,488400659]
private def vx14:Vec:=![585363812853,51513487354,11046669256,249721276]
private def vx15:Vec:=![1032521267966,87647904617,15551151741,488401182]
private def vx16:Vec:=![1032521267967,87647904617,15551151742,488401182]
private def vx17:Vec:=![1032521267966,87647904617,15551151621,488401361]
private def vx18:Vec:=![1032521267965,87647904617,15551151621,488401361]
private def vx19:Vec:=![1032521225875,87647904617,15551151903,488401154]
private def vx20:Vec:=![1032521234471,87647904617,15551151903,488400647]
private def vx21:Vec:=![1032521238893,87647904617,15551151904,488401154]
private def vx22:Vec:=![1032521231060,87647904617,15551151904,488401154]
private def vx23:Vec:=![1032521344331,87647904617,15551151903,488401234]
private def vx24:Vec:=![1032521267966,87647904617,15551151904,488401239]
private def vx25:Vec:=![0,0,0,1504443913]
private def vx26:Vec:=![133681522815,37361075810,0,333890205]
private def vx27:Vec:=![1032521267966,87647904617,15551151520,488400352]
private def vx28:Vec:=![1416134715,21031497789,0,283057177]
private def vx29:Vec:=![718212132174,77543387789,14326504858,532028408]
private def vx30:Vec:=![0,15915512977,0,297389453]
private def vx31:Vec:=![718212127114,77543387789,14326504858,532028409]
private def vx32:Vec:=![718212132174,77543387789,14326504401,532028191]
private def vx33:Vec:=![718212139531,77543387789,14326504495,532028672]
private def vx34:Vec:=![136230175122,26071585324,0,174097107]
private def vx35:Vec:=![1807852646607,105928267619,18080706584,417307301]
private def vx36:Vec:=![1807852646607,105928267619,18080706582,417306539]
private def vx37:Vec:=![1807852646606,105928267619,18080706583,417306554]
private def vx38:Vec:=![1807852646607,105928267619,18080706583,417307429]
private def vx39:Vec:=![1807852646606,105928267619,18080706583,417306922]
private def vx40:Vec:=![718212128782,77543387789,14326504489,532028409]
private def vx41:Vec:=![718212132174,77543387789,14326504429,532028776]
private def vx42:Vec:=![718212193436,77543387789,14326504607,532028974]
private def vx43:Vec:=![718212128718,77543387789,14326504650,532028568]
private def vx44:Vec:=![0,361068772691,0,0]
private def vx45:Vec:=![24319682783795,223613574594,0,0]
private def vx46:Vec:=![585363813137,51513487353,11046669220,249721464]
private def vx47:Vec:=![1582229779037,95737736321,16617081490,456014154]
private def vx48:Vec:=![1963380459038,95737736321,16617081490,456014154]
private def vx49:Vec:=![195455276147,63064012932,0,525739630]
private def vx50:Vec:=![718212133858,77543387789,14326504433,532028453]
private def vx51:Vec:=![52830326375,0,0,0]
private def vx52:Vec:=![718212133859,77543387789,14326504506,532028819]
private def vx53:Vec:=![718212133858,77543387789,14326504446,532028454]
private def vx54:Vec:=![585363813137,51513487353,11046669221,249721464]
private def vx55:Vec:=![1338519965038,95737744307,16617081460,456013298]
private def vx56:Vec:=![0,0,0,3328]
private def vx57:Vec:=![0,0,0,1388343873]
private def vx58:Vec:=![15021219562310,0,0,0]
private def vx59:Vec:=![635935335964,51513251478,12004901499,249721277]
private def vx60:Vec:=![24282261553196,0,0,0]
private def vx61:Vec:=![1240277826965,87647904617,15551151904,488401234]
private def vx62:Vec:=![1211761180967,87647904617,15551151904,488401234]
private def vx63:Vec:=![575806903350,0,8297567832,0]
private def vx64:Vec:=![151524193602,37121422081,0,373270624]
private def vx65:Vec:=![24237805783349,0,0,0]
private def vx66:Vec:=![635935335964,51513247379,12004901819,249721244]
private def vx67:Vec:=![308363763000,33952894410,2414065640,317616893]
private def vx68:Vec:=![24615451164691,188342189533,0,0]
private def vx69:Vec:=![17700784218660,0,0,0]
private def vx70:Vec:=![2931087252771,475619925920,117644120958,0]
private def vx71:Vec:=![1023401594641,52743908790,5042928470,238468906]
private def vx72:Vec:=![718212176877,77543387789,14326504396,532029230]
private def rt0:Nat×Nat:=(170456489,1529432)
private def rt1:Nat×Nat:=(146945252,1797921)
private def rt2:Nat×Nat:=(202924386,1260521)
private def rt3:Nat×Nat:=(129133709,2066143)
private def rt4:Nat×Nat:=(93120600,2924548)
private def rt5:Nat×Nat:=(85787400,3185793)
private def rt6:Nat×Nat:=(250671290,990891)
private def rt7:Nat×Nat:=(99503400,2730614)
private def rt8:Nat×Nat:=(57330238,4835516)
private def rt9:Nat×Nat:=(108267600,2498837)
private def rt10:Nat×Nat:=(80603135,3397230)
private def rt11:Nat×Nat:=(72982039,3770144)
private def rt12:Nat×Nat:=(115173309,2334183)
private def rt13:Nat×Nat:=(54700749,5073695)
private def rt14:Nat×Nat:=(60063227,4609874)
private def rt15:Nat×Nat:=(87236519,3128345)
private def rt16:Nat×Nat:=(103936890,2602094)
private def rt17:Nat×Nat:=(55343022,5010828)
private def rt18:Nat×Nat:=(52610033,5278340)
private def rt19:Nat×Nat:=(76052258,3611778)
private def rt20:Nat×Nat:=(57426661,4827010)
private def rt21:Nat×Nat:=(50134267,5545839)
private def rt22:Nat×Nat:=(54950895,5049210)
private def rt23:Nat×Nat:=(83849937,3264811)
private def rt24:Nat×Nat:=(73947473,3717442)
private def rt25:Nat×Nat:=(87689786,3112646)
private def rt26:Nat×Nat:=(77487858,3543679)
private def rt27:Nat×Nat:=(54839195,5060144)
private def rt28:Nat×Nat:=(46897133,5941121)
private def rt29:Nat×Nat:=(107666592,2513166)
private def rt30:Nat×Nat:=(59109266,4685293)
private def rt31:Nat×Nat:=(96344795,2822176)
private def rt32:Nat×Nat:=(94698056,2869912)
private def rt33:Nat×Nat:=(106514685,2540632)
private def rt34:Nat×Nat:=(55061675,5038367)
private def rt35:Nat×Nat:=(47119614,5912224)
private def rt36:Nat×Nat:=(98126691,2770522)
private def rt37:Nat×Nat:=(113565841,2372510)
private def rt38:Nat×Nat:=(114707781,2345282)
private def rt39:Nat×Nat:=(113815575,2366555)
private def rt40:Nat×Nat:=(120343851,2234908)
private def rt41:Nat×Nat:=(327800896,719879)
private def rt42:Nat×Nat:=(113599186,2371715)
private def rt43:Nat×Nat:=(113637495,2370801)
private def rt44:Nat×Nat:=(66261519,4164546)
private def rt45:Nat×Nat:=(71335542,3860023)
private def rt46:Nat×Nat:=(58252131,4754187)
private def rt47:Nat×Nat:=(81180681,3373675)
private def rt48:Nat×Nat:=(101381676,2676166)
private def rt49:Nat×Nat:=(125561559,2134728)
private def rt50:Nat×Nat:=(60270430,4593493)
private def rt51:Nat×Nat:=(104949426,2577952)
private def rt52:Nat×Nat:=(86967603,3137659)
private def rt53:Nat×Nat:=(201781705,1269985)
private def rt54:Nat×Nat:=(119124712,2258316)
private def rt55:Nat×Nat:=(107760627,2510924)
private def rt56:Nat×Nat:=(54817941,5062224)
private def rt57:Nat×Nat:=(111933515,2411429)
private def rt58:Nat×Nat:=(126889145,2109238)
private def rt59:Nat×Nat:=(127225223,2102786)
private def rt60:Nat×Nat:=(113835247,2366086)
private def rt61:Nat×Nat:=(127171820,2103811)
private def rt62:Nat×Nat:=(142806635,1860244)
private def rt63:Nat×Nat:=(42192205,6615745)
private def rt64:Nat×Nat:=(79303505,3457554)
private def rt65:Nat×Nat:=(53838460,5158098)
private def rt66:Nat×Nat:=(73088256,3764346)
private def rt67:Nat×Nat:=(47008833,5926613)
private def rt68:Nat×Nat:=(122454652,2194381)
private def rt69:Nat×Nat:=(113566017,2372505)
private def rt70:Nat×Nat:=(178748801,1460752)
private def rt71:Nat×Nat:=(66810429,4130380)
private def rt72:Nat×Nat:=(123791723,2168709)
private def rt73:Nat×Nat:=(143094502,1855909)
private def rt74:Nat×Nat:=(89626866,3045554)
private def rt75:Nat×Nat:=(78194142,3510177)
private def rt76:Nat×Nat:=(81940337,3342693)
private def rt77:Nat×Nat:=(59909504,4622027)
private def rt78:Nat×Nat:=(87975409,3102753)
private def rt79:Nat×Nat:=(68112058,4049362)
private def rt80:Nat×Nat:=(121548886,2211771)
private def rt81:Nat×Nat:=(121549024,2211769)
private def rt82:Nat×Nat:=(113599324,2371711)
private def rt83:Nat×Nat:=(65477182,4214042)
private def rt84:Nat×Nat:=(86212632,3168450)
private def rt85:Nat×Nat:=(99404472,2733481)
private def rt86:Nat×Nat:=(123856055,2167474)
private def rt87:Nat×Nat:=(75998061,3614348)
private def rt88:Nat×Nat:=(45247868,6162028)
private def rt89:Nat×Nat:=(60159650,4602251)
private def rt90:Nat×Nat:=(69359666,3971707)
private def rt91:Nat×Nat:=(132917560,2009162)
private def rt92:Nat×Nat:=(126945615,2108154)
private def rt93:Nat×Nat:=(51912919,5353661)
private def rt94:Nat×Nat:=(127107488,2105046)
private def rt95:Nat×Nat:=(123766744,2169188)
private def rt96:Nat×Nat:=(123840401,2167774)
private def rt97:Nat×Nat:=(113520056,2373601)
private def rt98:Nat×Nat:=(137311173,1942999)
private def rt99:Nat×Nat:=(42575870,6556766)
private def rt100:Nat×Nat:=(84830077,3224837)
private def rt101:Nat×Nat:=(123573380,2172901)
private def rt102:Nat×Nat:=(144404925,1836176)
private def rt103:Nat×Nat:=(113637688,2370797)
private def rt104:Nat×Nat:=(140733199,1891468)
private def rt105:Nat×Nat:=(113637633,2370798)
private def rt106:Nat×Nat:=(57006880,4864043)
private def rt107:Nat×Nat:=(44277046,6299450)
private def rt108:Nat×Nat:=(85495456,3197699)
private def rt109:Nat×Nat:=(59851940,4626578)
private def rt110:Nat×Nat:=(161410423,1632735)
private def rt111:Nat×Nat:=(44006732,6337714)
private def rt112:Nat×Nat:=(85389729,3202011)
private def rt113:Nat×Nat:=(58870247,4704189)
private def rt114:Nat×Nat:=(161512265,1631572)
private def rt115:Nat×Nat:=(43681091,6386865)
private def rt116:Nat×Nat:=(85262361,3207206)
private def rt117:Nat×Nat:=(41238842,6774385)
private def rt118:Nat×Nat:=(43089250,6477846)
private def rt119:Nat×Nat:=(71038897,3876217)
private def rt120:Nat×Nat:=(57314961,4836864)
private def rt121:Nat×Nat:=(66676457,4138719)
private def rt122:Nat×Nat:=(87458230,3120666)
private def rt123:Nat×Nat:=(114007340,2361983)
private def rt124:Nat×Nat:=(107347440,2520776)
private def rt125:Nat×Nat:=(107838685,2509063)
private def rt126:Nat×Nat:=(220407716,1161792)
private def rt127:Nat×Nat:=(62759741,4405350)
private def rt128:Nat×Nat:=(87786368,3109301)
private def rt129:Nat×Nat:=(78709768,3485718)
private def rt130:Nat×Nat:=(128325126,2081667)
private def rt131:Nat×Nat:=(128325264,2081665)
private def rt132:Nat×Nat:=(113520194,2373598)
private def rt133:Nat×Nat:=(161457816,1632193)
private def rt134:Nat×Nat:=(95573626,2844531)
private def rt135:Nat×Nat:=(94205547,2886970)
private def rt136:Nat×Nat:=(199284291,1290670)
private def rt137:Nat×Nat:=(187507789,1388207)
private def rt138:Nat×Nat:=(106819167,2533372)
private def rt139:Nat×Nat:=(128249983,2083110)
private def rt140:Nat×Nat:=(88226231,3094066)
private def rt141:Nat×Nat:=(121677108,2209309)
private def rt142:Nat×Nat:=(113929282,2363844)
private def rt143:Nat×Nat:=(189118390,1374867)
private def rt144:Nat×Nat:=(60006644,4614347)
private def rt145:Nat×Nat:=(48869693,5695962)
private def rt146:Nat×Nat:=(156343198,1690600)
private def rt147:Nat×Nat:=(43817006,6365971)
private def rt148:Nat×Nat:=(108001094,2505191)
private def rt149:Nat×Nat:=(112697047,2393224)
private def rt150:Nat×Nat:=(126992142,2107261)
private def rt151:Nat×Nat:=(159090413,1659228)
private def rt152:Nat×Nat:=(51798125,5366064)
private def rt153:Nat×Nat:=(128314315,2081875)
private def rt154:Nat×Nat:=(91890137,2967165)
private def rt155:Nat×Nat:=(52342175,5307281)
private def rt156:Nat×Nat:=(44400114,6282030)
private def rt157:Nat×Nat:=(42639026,6547057)
private def rt158:Nat×Nat:=(44489433,6269386)
private def rt159:Nat×Nat:=(56715303,4889766)
private def rt160:Nat×Nat:=(118711525,2266249)
private def rt161:Nat×Nat:=(132069125,2021939)
private def rt162:Nat×Nat:=(119030677,2260121)
private def rt163:Nat×Nat:=(121972019,2203647)
private def rt164:Nat×Nat:=(132122528,2021134)
private def rt165:Nat×Nat:=(79262130,3459516)
private def rt166:Nat×Nat:=(111933653,2411426)
private def rt167:Nat×Nat:=(127294618,2101453)
private def rt168:Nat×Nat:=(116426073,2310129)
private def rt169:Nat×Nat:=(72439080,3799783)
private def rt170:Nat×Nat:=(57537441,4817237)
private def rt171:Nat×Nat:=(78877048,3477783)
private def rt172:Nat×Nat:=(83804456,3266666)
private def rt173:Nat×Nat:=(68598562,4019081)
private def rt174:Nat×Nat:=(62886244,4396445)
private def rt175:Nat×Nat:=(179513002,1454423)
private def rt176:Nat×Nat:=(53815573,5160339)
private def rt177:Nat×Nat:=(97396616,2791686)
private def rt178:Nat×Nat:=(101623336,2669160)
private def rt179:Nat×Nat:=(120631843,2229379)
private def rt180:Nat×Nat:=(180163399,1449036)
private def rt181:Nat×Nat:=(121922369,2204600)
private def rt182:Nat×Nat:=(170409859,1529964)
private def rt183:Nat×Nat:=(97530162,2787814)
private def rt184:Nat×Nat:=(153025573,1728486)
private def rt185:Nat×Nat:=(156631110,1687313)
private def rt186:Nat×Nat:=(128031640,2087302)
private def rt187:Nat×Nat:=(139838443,1904942)
private def rt188:Nat×Nat:=(191000869,1359276)
private def rt189:Nat×Nat:=(70985427,3879135)
private def rt190:Nat×Nat:=(158101821,1670518)
private def rt191:Nat×Nat:=(171662053,1519447)
private def rt192:Nat×Nat:=(105131842,2573603)
private def rt193:Nat×Nat:=(125519498,2135536)
private def rt194:Nat×Nat:=(78816021,3480678)
private def rt195:Nat×Nat:=(89431776,3052311)
private def rt196:Nat×Nat:=(104336375,2592569)
private def rt197:Nat×Nat:=(115880741,2320600)
private def rt198:Nat×Nat:=(93996495,2894211)
private def rt199:Nat×Nat:=(137995298,1932697)
private def rt200:Nat×Nat:=(132997272,2007962)
private def rt201:Nat×Nat:=(181062026,1441593)
private def rt202:Nat×Nat:=(92196762,2956545)
private def rt203:Nat×Nat:=(75402597,3642595)
private def rt204:Nat×Nat:=(45518182,6123764)
private def rt205:Nat×Nat:=(87384708,3123212)
private def rt206:Nat×Nat:=(60772188,4553824)
private def rt207:Nat×Nat:=(103083422,2626835)
private def rt208:Nat×Nat:=(154721023,1709125)
private def rt209:Nat×Nat:=(87278981,3126874)
private def rt210:Nat×Nat:=(107631182,2514011)
private def rt211:Nat×Nat:=(48670605,5719596)
private def rt212:Nat×Nat:=(83184534,3291949)
private def rt213:Nat×Nat:=(46736360,5962002)
private def rt214:Nat×Nat:=(123017123,2183581)
private def rt215:Nat×Nat:=(60767639,4554184)
private def rt216:Nat×Nat:=(90801279,3004878)
private def rt217:Nat×Nat:=(107200395,2524282)
private def rt218:Nat×Nat:=(68271628,4039430)
private def rt219:Nat×Nat:=(76429002,3593907)
private def rt220:Nat×Nat:=(88391960,3088326)
private def rt221:Nat×Nat:=(145267610,1823185)
private def rt222:Nat×Nat:=(89114795,3063290)
private def rt223:Nat×Nat:=(180299578,1447908)
private def rt224:Nat×Nat:=(58375516,4743302)
private def rt225:Nat×Nat:=(244206889,1027396)
private def rt226:Nat×Nat:=(44922227,6208123)
private def rt227:Nat×Nat:=(164798855,1594040)
private def rt228:Nat×Nat:=(61759603,4475760)
private def rt229:Nat×Nat:=(81848088,3346455)
private def rt230:Nat×Nat:=(56837733,4878965)
private def rt231:Nat×Nat:=(131786450,2026195)
private def rt232:Nat×Nat:=(145534522,1819165)
private def rt233:Nat×Nat:=(95161493,2856478)
private def rt234:Nat×Nat:=(119883215,2243752)
private def rt235:Nat×Nat:=(132634885,2013419)
private def rt236:Nat×Nat:=(119883353,2243750)
private def rt237:Nat×Nat:=(172756653,1510381)
private def rt238:Nat×Nat:=(136205021,1959657)
private def rt239:Nat×Nat:=(103459629,2615929)
private def rt240:Nat×Nat:=(102342814,2648304)
private def rt241:Nat×Nat:=(43097224,6476620)
private def rt242:Nat×Nat:=(85033994,3216520)
private def rt243:Nat×Nat:=(148187903,1783731)
private def rt244:Nat×Nat:=(162085644,1625024)
private def rt245:Nat×Nat:=(99784279,2722471)
private def rt246:Nat×Nat:=(86719329,3147785)
private def rt247:Nat×Nat:=(195103137,1325300)
private def rt248:Nat×Nat:=(123676377,2170923)
private def rt249:Nat×Nat:=(113566033,2372505)
private def rt250:Nat×Nat:=(234250528,1083620)
private def rt251:Nat×Nat:=(110810535,2438205)
private def rt252:Nat×Nat:=(115619379,2325618)
private def rt253:Nat×Nat:=(68835227,4004350)
private def rt254:Nat×Nat:=(87749088,3110592)
private def rt255:Nat×Nat:=(109504687,2469340)
private def rt256:Nat×Nat:=(111411634,2423873)
private def rt257:Nat×Nat:=(94526221,2875864)
private def rt258:Nat×Nat:=(121587195,2211036)
private def rt259:Nat×Nat:=(121587333,2211033)
private def rt260:Nat×Nat:=(128442565,2079413)
private def rt261:Nat×Nat:=(128442703,2079410)
private def rt262:Nat×Nat:=(121021840,2221891)
private def rt263:Nat×Nat:=(95713588,2840474)
private def rt264:Nat×Nat:=(112340537,2401725)
private def rt265:Nat×Nat:=(112340748,2401720)
private def rt266:Nat×Nat:=(121060150,2221155)
private def rt267:Nat×Nat:=(121060342,2221151)
private def rt268:Nat×Nat:=(161793055,1628365)
private def rt269:Nat×Nat:=(171043698,1524569)
private def rt270:Nat×Nat:=(186852020,1393638)
private def rt271:Nat×Nat:=(69549827,3959871)
private def rt272:Nat×Nat:=(113516095,2373696)
private def rt273:Nat×Nat:=(83641544,3273310)
private def rt274:Nat×Nat:=(107497990,2517186)
private def rt275:Nat×Nat:=(116493732,2308830)
private def rt276:Nat×Nat:=(60086210,4608057)
private def rt277:Nat×Nat:=(111933707,2411425)
private def rt278:Nat×Nat:=(65587307,4206511)
private def rt279:Nat×Nat:=(45821642,6080808)
private def rt280:Nat×Nat:=(143365669,1851826)
private def rt281:Nat×Nat:=(113599378,2371710)
private def rt282:Nat×Nat:=(172816771,1509883)
private def rt283:Nat×Nat:=(124769989,2149926)
private def rt284:Nat×Nat:=(68708705,4012225)
private def rt285:Nat×Nat:=(169310946,1542514)
private def rt286:Nat×Nat:=(177730849,1469183)
private def rt287:Nat×Nat:=(80990837,3381417)
private def rt288:Nat×Nat:=(126738585,2112129)
private def rt289:Nat×Nat:=(137589825,1938803)
private def rt290:Nat×Nat:=(126738723,2112126)
private def rt291:Nat×Nat:=(95765507,2838969)
private def rt292:Nat×Nat:=(90339788,3020862)
private def rt293:Nat×Nat:=(84455813,3240101)
private def rt294:Nat×Nat:=(161345349,1633478)
private def rt295:Nat×Nat:=(121469756,2213291)
private def rt296:Nat×Nat:=(121469894,2213288)
private def rt297:Nat×Nat:=(47578034,5852684)
private def rt298:Nat×Nat:=(128404256,2080148)
private def rt299:Nat×Nat:=(128404394,2080145)
private def rt300:Nat×Nat:=(81848108,3346454)
private def rt301:Nat×Nat:=(121022033,2221887)
private def rt302:Nat×Nat:=(98446995,2761237)
private def rt303:Nat×Nat:=(167454098,1563718)
private def rt304:Nat×Nat:=(91335014,2986392)
private def rt305:Nat×Nat:=(112991302,2386209)
private def rt306:Nat×Nat:=(85077144,3214760)
private def rt307:Nat×Nat:=(127159123,2104055)
private def rt308:Nat×Nat:=(115660304,2324832)
private def rt309:Nat×Nat:=(155262284,1702944)
private def rt310:Nat×Nat:=(87151613,3131286)
private def rt311:Nat×Nat:=(101664903,2667955)
private def rt312:Nat×Nat:=(242822054,1035216)
private def rt313:Nat×Nat:=(97390900,2791851)
private def rt314:Nat×Nat:=(74203335,3703475)
private def rt315:Nat×Nat:=(184672963,1411686)
private def rt316:Nat×Nat:=(44338360,6290771)
private def rt317:Nat×Nat:=(141502302,1879886)
private def rt318:Nat×Nat:=(128367718,2080850)
private def rt319:Nat×Nat:=(138971971,1917990)
private def rt320:Nat×Nat:=(123909458,2166448)
private def rt321:Nat×Nat:=(160175614,1646836)
private def rt322:Nat×Nat:=(58339512,4746479)
private def rt323:Nat×Nat:=(58033105,4773510)
private def rt324:Nat×Nat:=(101057510,2685563)
private def rt325:Nat×Nat:=(202249824,1266108)
private def rt326:Nat×Nat:=(83479463,3279920)
private def rt327:Nat×Nat:=(55557339,4991921)
private def rt328:Nat×Nat:=(56542007,4905054)
private def rt329:Nat×Nat:=(91126596,2993611)
private def rt330:Nat×Nat:=(55553777,4992235)
private def rt331:Nat×Nat:=(37711617,7418105)
private def rt332:Nat×Nat:=(39562025,7066885)
private def rt333:Nat×Nat:=(45305498,6153870)
private def rt334:Nat×Nat:=(119250878,2255893)
private def rt335:Nat×Nat:=(89977411,3033413)
private def rt336:Nat×Nat:=(92717050,2938525)
private def rt337:Nat×Nat:=(59411482,4661400)
private def rt338:Nat×Nat:=(61777549,4474497)
private def rt339:Nat×Nat:=(86965896,3137729)
private def rt340:Nat×Nat:=(86081074,3173815)
private def rt341:Nat×Nat:=(147953500,1786408)
private def rt342:Nat×Nat:=(152879578,1730154)
private def rt343:Nat×Nat:=(60375270,4585204)
private def rt344:Nat×Nat:=(188139609,1382974)
private def rt345:Nat×Nat:=(80634411,3395954)
private def rt346:Nat×Nat:=(182387662,1430614)
private def rt347:Nat×Nat:=(84399589,3242394)
private def rt348:Nat×Nat:=(85225005,3208730)
private def rt349:Nat×Nat:=(129879513,2054912)
private def rt350:Nat×Nat:=(112697185,2393221)
private def rt351:Nat×Nat:=(44628313,6249728)
private def rt352:Nat×Nat:=(85632847,3192096)
private def rt353:Nat×Nat:=(74497125,3687438)
private def rt354:Nat×Nat:=(78057938,3516638)
private def rt355:Nat×Nat:=(138440770,1925989)
private def rt356:Nat×Nat:=(74715698,3675506)
private def rt357:Nat×Nat:=(73627660,3734900)
private def rt358:Nat×Nat:=(78444288,3498311)
private def rt359:Nat×Nat:=(67511672,4086732)
private def rt360:Nat×Nat:=(78174092,3511128)
private def rt361:Nat×Nat:=(82990720,3299853)
private def rt362:Nat×Nat:=(137872500,1934547)
private def rt363:Nat×Nat:=(156343159,1690601)
private def rt364:Nat×Nat:=(149528529,1768421)
private def rt365:Nat×Nat:=(99223056,2738740)
private def rt366:Nat×Nat:=(115544108,2327063)
private def rt367:Nat×Nat:=(84993036,3218190)
private def rt368:Nat×Nat:=(89809664,3039223)
private def rt369:Nat×Nat:=(79963715,3426236)
private def rt370:Nat×Nat:=(82098736,3336232)
private def rt371:Nat×Nat:=(106199550,2548145)
private def rt372:Nat×Nat:=(83687513,3271435)
private def rt373:Nat×Nat:=(207088185,1237008)
private def rt374:Nat×Nat:=(133030864,2007456)
private def rt375:Nat×Nat:=(130289170,2048743)
private def rt376:Nat×Nat:=(123881067,2166993)
private def rt377:Nat×Nat:=(133210813,2004746)
private def rt378:Nat×Nat:=(263155332,947026)
private def rt379:Nat×Nat:=(128134637,2085325)
private def rt380:Nat×Nat:=(125044292,2144659)
private def rt381:Nat×Nat:=(244740579,1024382)
private def rt382:Nat×Nat:=(210691599,1216659)
private def rt383:Nat×Nat:=(189587768,1370980)
private def rt384:Nat×Nat:=(108620962,2490411)
private def rt385:Nat×Nat:=(82305141,3327814)
private def rt386:Nat×Nat:=(130289141,2048743)
private def rt387:Nat×Nat:=(144860410,1829317)
private def rt388:Nat×Nat:=(94136084,2889376)
private def rt389:Nat×Nat:=(109649291,2465893)
private def rt390:Nat×Nat:=(174436514,1496468)
private def rt391:Nat×Nat:=(94687371,2870282)
private def rt392:Nat×Nat:=(105962612,2553795)
private def rt393:Nat×Nat:=(118754111,2265431)
private def rt394:Nat×Nat:=(133456112,2001052)
private def rt395:Nat×Nat:=(111933691,2411425)
private def rt396:Nat×Nat:=(131753181,2026696)
private def rt397:Nat×Nat:=(47357941,5881270)
private def rt398:Nat×Nat:=(124653217,2152168)
private def rt399:Nat×Nat:=(208055886,1231543)
private def rt400:Nat×Nat:=(163740922,1606121)
private def rt401:Nat×Nat:=(180757050,1444119)
private def rt402:Nat×Nat:=(133040358,2007313)
private def rt403:Nat×Nat:=(44034038,6333849)
private def rt404:Nat×Nat:=(152816647,1730872)
private def rt405:Nat×Nat:=(165574203,1585186)
private def rt406:Nat×Nat:=(139824599,1905150)
private def rt407:Nat×Nat:=(98759997,2752163)
private def rt408:Nat×Nat:=(155062124,1705230)
private def rt409:Nat×Nat:=(109228229,2475932)
private def rt410:Nat×Nat:=(185158283,1407666)
private def rt411:Nat×Nat:=(164465451,1597847)
private def rt412:Nat×Nat:=(212934959,1203991)
private def rt413:Nat×Nat:=(185950406,1401106)
private def rt414:Nat×Nat:=(143987822,1842457)
private def rt415:Nat×Nat:=(122545389,2192638)
private def rt416:Nat×Nat:=(63207591,4373822)
private def rt417:Nat×Nat:=(92874184,2933083)
private def rt418:Nat×Nat:=(165454874,1586549)
private def rt419:Nat×Nat:=(119498681,2251135)
private def rt420:Nat×Nat:=(111311161,2426268)
private def rt421:Nat×Nat:=(61248885,4516137)
private def rt422:Nat×Nat:=(78065862,3516262)
private def rt423:Nat×Nat:=(76445605,3593119)
private def rt424:Nat×Nat:=(65248723,4230126)
private def rt425:Nat×Nat:=(61542040,4492960)
private def rt426:Nat×Nat:=(82971976,3300618)
private def rt427:Nat×Nat:=(70784794,3890088)
private def rt428:Nat×Nat:=(124137728,2162066)
private def rt429:Nat×Nat:=(123878738,2167038)
private def rt430:Nat×Nat:=(124244942,2160007)
private def rt431:Nat×Nat:=(131889447,2024644)
private def rt432:Nat×Nat:=(46410719,6004297)
private def rt433:Nat×Nat:=(132004793,2022907)
private def rt434:Nat×Nat:=(122159987,2200038)
private def rt435:Nat×Nat:=(155163640,1704071)
private def rt436:Nat×Nat:=(184937837,1409492)
private def rt437:Nat×Nat:=(110202672,2452698)
private def rt438:Nat×Nat:=(142287388,1868063)
private def rt439:Nat×Nat:=(120646747,2229092)
private def rt440:Nat×Nat:=(132737882,2011868)
private def rt441:Nat×Nat:=(120646885,2229090)
private def rt442:Nat×Nat:=(170389250,1530200)
private def rt443:Nat×Nat:=(147921663,1786771)
private def rt444:Nat×Nat:=(132853228,2010131)
private def rt445:Nat×Nat:=(137808168,1935515)
private def rt446:Nat×Nat:=(61421885,4502460)
private def rt447:Nat×Nat:=(123517444,2173975)
private def rt448:Nat×Nat:=(128022754,2087473)
private def rt449:Nat×Nat:=(106347514,2544617)
private def rt450:Nat×Nat:=(86923246,3139468)
private def rt451:Nat×Nat:=(224130916,1140766)
private def rt452:Nat×Nat:=(188894684,1376720)
private def rt453:Nat×Nat:=(162037648,1625572)
private def rt454:Nat×Nat:=(118796582,2264616)
private def rt455:Nat×Nat:=(121522427,2212279)
private def rt456:Nat×Nat:=(137197124,1944717)
private def rt457:Nat×Nat:=(112538712,2397000)
private def rt458:Nat×Nat:=(153270167,1725693)
private def rt459:Nat×Nat:=(188487385,1380094)
private def rt460:Nat×Nat:=(187336659,1389624)
private def rt461:Nat×Nat:=(68835210,4004351)
private def rt462:Nat×Nat:=(156631071,1687313)
private def rt463:Nat×Nat:=(165087215,1590747)
private def rt464:Nat×Nat:=(192739923,1344873)
private def rt465:Nat×Nat:=(215778519,1187933)
private def rt466:Nat×Nat:=(173165112,1506998)
private def rt467:Nat×Nat:=(97933907,2776110)
private def rt468:Nat×Nat:=(101565900,2670825)
private def rt469:Nat×Nat:=(103378838,2618271)
private def rt470:Nat×Nat:=(111173973,2429539)
private def rt471:Nat×Nat:=(94415112,2879712)
private def rt472:Nat×Nat:=(48698290,5716310)
private def rt473:Nat×Nat:=(123606285,2172269)
private def rt474:Nat×Nat:=(98512443,2759340)
private def rt475:Nat×Nat:=(139916231,1903770)
private def rt476:Nat×Nat:=(50811651,5472650)
private def rt477:Nat×Nat:=(189546370,1371323)
private def rt478:Nat×Nat:=(169177296,1544040)
private def rt479:Nat×Nat:=(103704696,2608825)
private def rt480:Nat×Nat:=(82733090,3310361)
private def rt481:Nat×Nat:=(65713830,4198636)
private def rt482:Nat×Nat:=(182554578,1429231)
private def rt483:Nat×Nat:=(159668909,1652622)
private def rt484:Nat×Nat:=(217791452,1176566)
private def rt485:Nat×Nat:=(172062018,1516134)
private def rt486:Nat×Nat:=(113666645,2370106)
private def rt487:Nat×Nat:=(121382672,2214963)
private def rt488:Nat×Nat:=(144834631,1829705)
private def rt489:Nat×Nat:=(62607874,4416042)
private def rt490:Nat×Nat:=(138388999,1926769)
private def rt491:Nat×Nat:=(112697239,2393220)
private def rt492:Nat×Nat:=(127721577,2093256)
private def rt493:Nat×Nat:=(128497851,2078351)
private def rt494:Nat×Nat:=(127497262,2097562)
private def rt495:Nat×Nat:=(108114378,2502490)
private def rt496:Nat×Nat:=(181245478,1440074)
private def rt497:Nat×Nat:=(48695011,5716699)
private def rt498:Nat×Nat:=(112131267,2406714)
private def rt499:Nat×Nat:=(61565655,4491094)
private def rt500:Nat×Nat:=(54340444,5108963)
private def rt501:Nat×Nat:=(64556684,4278845)
private def rt502:Nat×Nat:=(127594950,2095687)
private def rt503:Nat×Nat:=(116472368,2309241)
private def rt504:Nat×Nat:=(129137463,2066086)
private def rt505:Nat×Nat:=(127536871,2096802)
private def rt506:Nat×Nat:=(136027088,1962336)
private def rt507:Nat×Nat:=(111011717,2433408)
private def rt508:Nat×Nat:=(194270525,1332196)
private def rt509:Nat×Nat:=(57258645,4841832)
private def rt510:Nat×Nat:=(161926705,1626839)
private def rt511:Nat×Nat:=(145178955,1824520)
private def rt512:Nat×Nat:=(149321899,1770781)
private def rt513:Nat×Nat:=(111011679,2433409)
private def rt514:Nat×Nat:=(194270457,1332196)
private def rt515:Nat×Nat:=(57258625,4841834)
private def rt516:Nat×Nat:=(127453493,2098403)
private def rt517:Nat×Nat:=(213364165,1201567)
private def rt518:Nat×Nat:=(127194503,2103375)
private def rt519:Nat×Nat:=(89160364,3061712)
private def rt520:Nat×Nat:=(116099002,2316409)
private def rt521:Nat×Nat:=(128791490,2072713)
private def rt522:Nat×Nat:=(127560707,2096344)
private def rt523:Nat×Nat:=(93425685,2913981)
private def rt524:Nat×Nat:=(156936272,1683828)
private def rt525:Nat×Nat:=(132691560,2012565)
private def rt526:Nat×Nat:=(111452771,2422892)
private def rt527:Nat×Nat:=(48187954,5776893)
private def rt528:Nat×Nat:=(78945388,3474541)
private def rt529:Nat×Nat:=(71070024,3874517)
private def rt530:Nat×Nat:=(86120698,3172199)
private def rt531:Nat×Nat:=(134096833,1991404)
private def rt532:Nat×Nat:=(107793783,2510134)
private def rt533:Nat×Nat:=(124906178,2147311)
private def rt534:Nat×Nat:=(108329062,2497371)
private def rt535:Nat×Nat:=(122545421,2192638)
private def rt536:Nat×Nat:=(63207608,4373821)
private def rt537:Nat×Nat:=(143825733,1844898)
private def rt538:Nat×Nat:=(117459041,2290296)
private def rt539:Nat×Nat:=(189197974,1374208)
private def rt540:Nat×Nat:=(119475057,2251589)
private def rt541:Nat×Nat:=(60316664,4589837)
private def rt542:Nat×Nat:=(123085160,2182275)
private def rt543:Nat×Nat:=(125719121,2131703)
private def rt544:Nat×Nat:=(127502117,2097469)
private def rt545:Nat×Nat:=(137692822,1937252)
private def rt546:Nat×Nat:=(127502255,2097467)
private def rt547:Nat×Nat:=(180132726,1449290)
private def rt548:Nat×Nat:=(174929215,1492387)
private def rt549:Nat×Nat:=(273208433,911702)
private def rt550:Nat×Nat:=(104503268,2588590)
private def rt551:Nat×Nat:=(262595681,948992)
private def rt552:Nat×Nat:=(90572986,3012785)
private def rt553:Nat×Nat:=(49859103,5578505)
private def rt554:Nat×Nat:=(143238054,1853748)
private def rt555:Nat×Nat:=(89591669,3046773)
private def rt556:Nat×Nat:=(63209522,4373686)
private def rt557:Nat×Nat:=(61923256,4464239)
private def rt558:Nat×Nat:=(147126714,1795849)
private def rt559:Nat×Nat:=(188254989,1382018)
private def rt560:Nat×Nat:=(83474497,3280123)
private def rt561:Nat×Nat:=(94784190,2867415)
private def rt562:Nat×Nat:=(68708688,4012226)
private def rt563:Nat×Nat:=(53689051,5172723)
private def rt564:Nat×Nat:=(62759721,4405352)
private def rt565:Nat×Nat:=(119356170,2253872)
private def rt566:Nat×Nat:=(119356362,2253868)
private def rt567:Nat×Nat:=(102572168,2641655)
private def rt568:Nat×Nat:=(172007568,1516585)
private def rt569:Nat×Nat:=(182940302,1426037)
private def rt570:Nat×Nat:=(180602821,1445396)
private def rt571:Nat×Nat:=(153159224,1726960)
private def rt572:Nat×Nat:=(90042697,3031152)
private def rt573:Nat×Nat:=(133456079,2001053)
private def rt574:Nat×Nat:=(61750762,4476459)
private def rt575:Nat×Nat:=(90673455,3009305)
private def rt576:Nat×Nat:=(247253394,1010192)
private def rt577:Nat×Nat:=(132432114,2016472)
private def rt578:Nat×Nat:=(45432516,6135890)
private def rt579:Nat×Nat:=(85947394,3179267)
private def rt580:Nat×Nat:=(44121549,6321462)
private def rt581:Nat×Nat:=(85434637,3200180)
private def rt582:Nat×Nat:=(45975218,6060861)
private def rt583:Nat×Nat:=(86159661,3170610)
private def rt584:Nat×Nat:=(286398559,865355)
private def rt585:Nat×Nat:=(39375475,7100385)
private def rt586:Nat×Nat:=(44190017,6311770)
private def rt587:Nat×Nat:=(73042051,3766868)
private def rt588:Nat×Nat:=(56612667,4898820)
private def rt589:Nat×Nat:=(88963057,3068546)
private def rt590:Nat×Nat:=(41225883,6776541)
private def rt591:Nat×Nat:=(45969765,6061570)
private def rt592:Nat×Nat:=(74892458,3666793)
private def rt593:Nat×Nat:=(45826852,6080131)
private def rt594:Nat×Nat:=(120623159,2229545)
private def rt595:Nat×Nat:=(143825749,1844898)
private def rt596:Nat×Nat:=(59494686,4654822)
private def rt597:Nat×Nat:=(87167741,3130727)
private def rt598:Nat×Nat:=(62017840,4457580)
private def rt599:Nat×Nat:=(123750539,2169500)
private def rt600:Nat×Nat:=(129264913,2064167)
private def rt601:Nat×Nat:=(123000723,2183896)
private def rt602:Nat×Nat:=(272405663,914522)
private def rt603:Nat×Nat:=(74816299,3670406)
private def rt604:Nat×Nat:=(172644186,1511313)
private def rt605:Nat×Nat:=(79853157,3431481)
private def rt606:Nat×Nat:=(81945542,3342480)
private def rt607:Nat×Nat:=(131267613,2034008)
private def rt608:Nat×Nat:=(75291518,3647864)
private def rt609:Nat×Nat:=(78985161,3472654)
private def rt610:Nat×Nat:=(115383530,2330146)
private def rt611:Nat×Nat:=(69175530,3983168)
private def rt612:Nat×Nat:=(172811102,1509930)
private def rt613:Nat×Nat:=(73946199,3717512)
private def rt614:Nat×Nat:=(102842106,2633830)
private def rt615:Nat×Nat:=(74001107,3714515)
private def rt616:Nat×Nat:=(73646398,3733878)
private def rt617:Nat×Nat:=(116719105,2304503)
private def rt618:Nat×Nat:=(79546373,3446033)
private def rt619:Nat×Nat:=(215676638,1188508)
private def rt620:Nat×Nat:=(83531593,3277794)
private def rt621:Nat×Nat:=(115548120,2326986)
private def rt622:Nat×Nat:=(97098892,2800316)
private def rt623:Nat×Nat:=(127404422,2099345)
private def rt624:Nat×Nat:=(59017774,4692526)
private def rt625:Nat×Nat:=(93602362,2907862)
private def rt626:Nat×Nat:=(55558885,4991785)
private def rt627:Nat×Nat:=(104091076,2598418)
private def rt628:Nat×Nat:=(127542923,2096686)
private def rt629:Nat×Nat:=(47921684,5808503)
private def rt630:Nat×Nat:=(47615277,5847846)
private def rt631:Nat×Nat:=(90639682,3010475)
private def rt632:Nat×Nat:=(121677070,2209310)
private def rt633:Nat×Nat:=(55863746,4964890)
private def rt634:Nat×Nat:=(98581744,2757331)
private def rt635:Nat×Nat:=(86079703,3173871)
private def rt636:Nat×Nat:=(61747526,4476715)
private def rt637:Nat×Nat:=(123644812,2171530)
private def rt638:Nat×Nat:=(128701494,2074441)
private def rt639:Nat×Nat:=(90350537,3020490)
private def rt640:Nat×Nat:=(116073291,2316903)
private def rt641:Nat×Nat:=(85104646,3213638)
private def rt642:Nat×Nat:=(85068454,3215114)
private def rt643:Nat×Nat:=(128803681,2072479)
private def rt644:Nat×Nat:=(174049980,1499669)
private def rt645:Nat×Nat:=(149120874,1773077)
private def rt646:Nat×Nat:=(147240658,1794548)
private def rt647:Nat×Nat:=(116831974,2302336)
private def rt648:Nat×Nat:=(129459696,2061234)
private def rt649:Nat×Nat:=(108379115,2496178)
private def rt650:Nat×Nat:=(124279185,2159350)
private def rt651:Nat×Nat:=(87802404,3108745)
private def rt652:Nat×Nat:=(109614117,2466731)
private def rt653:Nat×Nat:=(108294222,2498202)
private def rt654:Nat×Nat:=(124221106,2160465)
private def rt655:Nat×Nat:=(86182147,3169693)
private def rt656:Nat×Nat:=(128595988,2076467)
private def rt657:Nat×Nat:=(128336998,2081439)
private def rt658:Nat×Nat:=(128703202,2074408)
private def rt659:Nat×Nat:=(113808904,2366714)
private def rt660:Nat×Nat:=(128376795,2080675)
private def rt661:Nat×Nat:=(47389687,5877147)
private def rt662:Nat×Nat:=(56900799,4873401)
private def rt663:Nat×Nat:=(47095703,5915330)
private def rt664:Nat×Nat:=(56099153,4944122)
private def rt665:Nat×Nat:=(157668769,1675463)
private def rt666:Nat×Nat:=(71727918,3838604)
private def rt667:Nat×Nat:=(62954376,4391648)
private def rt668:Nat×Nat:=(114149419,2358595)
private def rt669:Nat×Nat:=(128224045,2083608)
private def rt670:Nat×Nat:=(124037224,2163995)
private def rt671:Nat×Nat:=(52205264,5322074)
private def rt672:Nat×Nat:=(88596413,3081245)
private def rt673:Nat×Nat:=(75359912,3644619)
private def rt674:Nat×Nat:=(89371915,3054385)
private def rt675:Nat×Nat:=(115387209,2330076)
private def rt676:Nat×Nat:=(163494967,1608930)
private def rt677:Nat×Nat:=(194761231,1328131)
private def rt678:Nat×Nat:=(126485373,2116991)
private def rt679:Nat×Nat:=(143726218,1846396)
private def rt680:Nat×Nat:=(202474555,1264247)
private def rt681:Nat×Nat:=(103664067,2610003)
private def rt682:Nat×Nat:=(236125880,1073030)
private def rt683:Nat×Nat:=(126896607,2109095)
private def rt684:Nat×Nat:=(86141377,3171356)
private def rt685:Nat×Nat:=(176241540,1481518)
private def rt686:Nat×Nat:=(108172347,2501108)
private def rt687:Nat×Nat:=(107802911,2509916)
private def rt688:Nat×Nat:=(123884983,2166918)
private def rt689:Nat×Nat:=(106726144,2535590)
private def rt690:Nat×Nat:=(150603721,1756143)
private def rt691:Nat×Nat:=(107935225,2506761)
private def rt692:Nat×Nat:=(90368098,3019882)
private def rt693:Nat×Nat:=(118862075,2263358)
private def rt694:Nat×Nat:=(89417759,3052797)
private def rt695:Nat×Nat:=(135571088,1969203)
private def rt696:Nat×Nat:=(83236848,3289815)
private def rt697:Nat×Nat:=(138806184,1920486)
private def rt698:Nat×Nat:=(194136860,1333303)
private def rt699:Nat×Nat:=(133950831,1993602)
private def rt700:Nat×Nat:=(131624755,2028630)
private def rt701:Nat×Nat:=(124399543,2157039)
private def rt702:Nat×Nat:=(141113030,1885748)
private def rt703:Nat×Nat:=(134615784,1983589)
private def rt704:Nat×Nat:=(112697223,2393220)
private def rt705:Nat×Nat:=(114462591,2351128)
private def rt706:Nat×Nat:=(188520983,1379815)
private def rt707:Nat×Nat:=(180696484,1444621)
private def rt708:Nat×Nat:=(183183390,1424023)
private def rt709:Nat×Nat:=(134034250,1992346)
private def rt710:Nat×Nat:=(88621535,3080374)
private def rt711:Nat×Nat:=(141664948,1877437)
private def rt712:Nat×Nat:=(170268402,1531580)
private def rt713:Nat×Nat:=(101114057,2683923)
private def rt714:Nat×Nat:=(117224989,2294790)
private def rt715:Nat×Nat:=(102431616,2645730)
private def rt716:Nat×Nat:=(45869449,6074599)
private def rt717:Nat×Nat:=(146388651,1806303)
private def rt718:Nat×Nat:=(199281608,1290692)
private def rt719:Nat×Nat:=(100939969,2688970)
private def rt720:Nat×Nat:=(133340690,2002790)
private def rt721:Nat×Nat:=(121864565,2205710)
private def rt722:Nat×Nat:=(121864703,2205708)
private def rt723:Nat×Nat:=(80568298,3398650)
private def rt724:Nat×Nat:=(134323094,1987996)
private def rt725:Nat×Nat:=(135219667,1974495)
private def rt726:Nat×Nat:=(134323232,1987994)
private def rt727:Nat×Nat:=(133282611,2003665)
private def rt728:Nat×Nat:=(46315107,6016716)
private def rt729:Nat×Nat:=(92555244,2944129)
private def rt730:Nat×Nat:=(56532668,4905878)
private def rt731:Nat×Nat:=(50796821,5474252)
private def rt732:Nat×Nat:=(58907143,4701273)
private def rt733:Nat×Nat:=(54131893,5129376)
private def rt734:Nat×Nat:=(70168575,3923726)
private def rt735:Nat×Nat:=(113915003,2364185)
private def rt736:Nat×Nat:=(94571100,2874309)
private def rt737:Nat×Nat:=(128687601,2074708)
private def rt738:Nat×Nat:=(129944594,2053932)
private def rt739:Nat×Nat:=(182500129,1429682)
private def rt740:Nat×Nat:=(133210780,2004747)
private def rt741:Nat×Nat:=(70845915,3886751)
private def rt742:Nat×Nat:=(107378136,2520044)
private def rt743:Nat×Nat:=(178412536,1463537)
private def rt744:Nat×Nat:=(167855272,1559137)
private def rt745:Nat×Nat:=(204986091,1248879)
private def rt746:Nat×Nat:=(172336987,1513857)
private def rt747:Nat×Nat:=(89166336,3061505)
private def rt748:Nat×Nat:=(89072280,3064763)
private def rt749:Nat×Nat:=(127434329,2098771)
private def rt750:Nat×Nat:=(65729255,4197675)
private def rt751:Nat×Nat:=(232745245,1092121)
private def rt752:Nat×Nat:=(155428178,1701050)
private def rt753:Nat×Nat:=(234043354,1084790)
private def rt754:Nat×Nat:=(195685966,1320472)
private def rt755:Nat×Nat:=(46789520,5955098)
private def rt756:Nat×Nat:=(86478158,3157621)
private def rt757:Nat×Nat:=(68438236,4029060)
private def rt758:Nat×Nat:=(50718908,5482670)
private def rt759:Nat×Nat:=(88015056,3101380)
private def rt760:Nat×Nat:=(147832807,1787786)
private def rt761:Nat×Nat:=(45654071,6104528)
private def rt762:Nat×Nat:=(86034051,3175733)
private def rt763:Nat×Nat:=(46148551,6038348)
private def rt764:Nat×Nat:=(86227456,3167845)
private def rt765:Nat×Nat:=(136797060,1950741)
private def rt766:Nat×Nat:=(108317402,2497649)
private def rt767:Nat×Nat:=(53956532,5146541)
private def rt768:Nat×Nat:=(89281384,3057520)
private def rt769:Nat×Nat:=(130835024,2040523)
private def rt770:Nat×Nat:=(45854567,6076532)
private def rt771:Nat×Nat:=(86112470,3172535)
private def rt772:Nat×Nat:=(189546323,1371323)
private def rt773:Nat×Nat:=(102527130,2642961)
private def rt774:Nat×Nat:=(176649771,1478137)
private def rt775:Nat×Nat:=(136027059,1962337)
private def rt776:Nat×Nat:=(247253307,1010193)
private def rt777:Nat×Nat:=(143260013,1853417)
private def rt778:Nat×Nat:=(89839345,3038195)
private def rt779:Nat×Nat:=(102737172,2636872)
private def rt780:Nat×Nat:=(157668824,1675462)
private def rt781:Nat×Nat:=(173890393,1500991)
private def rt782:Nat×Nat:=(89850043,3037825)
private def rt783:Nat×Nat:=(235974782,1073883)
private def rt784:Nat×Nat:=(116765907,2303605)
private def rt785:Nat×Nat:=(125474297,2136403)
private def rt786:Nat×Nat:=(262799597,948276)
private def rt787:Nat×Nat:=(171474451,1521001)
private def rt788:Nat×Nat:=(263398451,946171)
private def rt789:Nat×Nat:=(132568528,2014418)
private def rt790:Nat×Nat:=(147839507,1787709)
private def rt791:Nat×Nat:=(179592761,1453762)
private def rt792:Nat×Nat:=(185567220,1404279)
private def rt793:Nat×Nat:=(112375014,2400903)
private def rt794:Nat×Nat:=(178018043,1466804)
private def rt795:Nat×Nat:=(255492803,973950)
private def rt796:Nat×Nat:=(106206359,2547983)
private def rt797:Nat×Nat:=(222154846,1151925)
private def rt798:Nat×Nat:=(123348633,2177216)
private def rt799:Nat×Nat:=(55587630,4989249)
private def rt800:Nat×Nat:=(89919354,3035424)
private def rt801:Nat×Nat:=(246349913,1015294)
private def rt802:Nat×Nat:=(199182985,1291509)
private def rt803:Nat×Nat:=(112675282,2393743)
private def rt804:Nat×Nat:=(305925739,796742)
private def rt805:Nat×Nat:=(106094956,2550639)
private def rt806:Nat×Nat:=(285073717,870010)
private def rt807:Nat×Nat:=(50106141,5549178)
private def rt808:Nat×Nat:=(87775384,3109681)
private def rt809:Nat×Nat:=(83233318,3289959)
private def rt810:Nat×Nat:=(121098482,2220419)
private def rt811:Nat×Nat:=(112894799,2388509)
private def rt812:Nat×Nat:=(159371203,1656022)
private def rt813:Nat×Nat:=(46673652,5970147)
private def rt814:Nat×Nat:=(114341002,2354027)
private def rt815:Nat×Nat:=(45362685,6145775)
private def rt816:Nat×Nat:=(113962438,2363054)
private def rt817:Nat×Nat:=(115467320,2328538)
private def rt818:Nat×Nat:=(129366540,2062636)
private def rt819:Nat×Nat:=(78783951,3482199)
private def rt820:Nat×Nat:=(114347171,2353880)
private def rt821:Nat×Nat:=(54887451,5055420)
private def rt822:Nat×Nat:=(116712883,2304623)
private def rt823:Nat×Nat:=(130218673,2049804)
private def rt824:Nat×Nat:=(124349122,2158007)
private def rt825:Nat×Nat:=(47216354,5899660)
private def rt826:Nat×Nat:=(114497717,2350291)
private def rt827:Nat×Nat:=(113971566,2362836)
private def rt828:Nat×Nat:=(128343243,2081320)
private def rt829:Nat×Nat:=(54514661,5091910)
private def rt830:Nat×Nat:=(182902650,1426348)
private def rt831:Nat×Nat:=(115900658,2320217)
private def rt832:Nat×Nat:=(202826170,1261335)
private def rt833:Nat×Nat:=(59780309,4632241)
private def rt834:Nat×Nat:=(112263611,2403559)
private def rt835:Nat×Nat:=(128737445,2073751)
private def rt836:Nat×Nat:=(151240368,1748873)
private def rt837:Nat×Nat:=(63802314,4331953)
private def rt838:Nat×Nat:=(83233334,3289959)
private def rt839:Nat×Nat:=(104948244,2577980)
private def rt840:Nat×Nat:=(128679366,2074866)
private def rt841:Nat×Nat:=(115900619,2320218)
private def rt842:Nat×Nat:=(202826102,1261335)
private def rt843:Nat×Nat:=(138294774,1928188)
private def rt844:Nat×Nat:=(59780289,4632243)
private def rt845:Nat×Nat:=(183464881,1421692)
private def rt846:Nat×Nat:=(78783967,3482198)
private def rt847:Nat×Nat:=(146941592,1797977)
private def rt848:Nat×Nat:=(179238398,1456697)
private def rt849:Nat×Nat:=(117054024,2298073)
private def rt850:Nat×Nat:=(126109541,2124207)
private def rt851:Nat×Nat:=(44153160,6316987)
private def rt852:Nat×Nat:=(85447001,3199676)
private def rt853:Nat×Nat:=(127200748,2103255)
private def rt854:Nat×Nat:=(63165927,4376755)
private def rt855:Nat×Nat:=(98314625,2765074)
private def rt856:Nat×Nat:=(165191463,1589557)
private def rt857:Nat×Nat:=(172050613,1516229)
private def rt858:Nat×Nat:=(117315430,2293054)
private def rt859:Nat×Nat:=(50709618,5483674)
private def rt860:Nat×Nat:=(199663319,1287530)
private def rt861:Nat×Nat:=(49322302,5642231)
private def rt862:Nat×Nat:=(87468802,3120300)
private def rt863:Nat×Nat:=(86884229,3141059)
private def rt864:Nat×Nat:=(122402586,2195380)
private def rt865:Nat×Nat:=(88102047,3098367)
private def rt866:Nat×Nat:=(109221597,2476090)
private def rt867:Nat×Nat:=(125061136,2144336)
private def rt868:Nat×Nat:=(83225198,3290290)
private def rt869:Nat×Nat:=(144373406,1836650)
private def rt870:Nat×Nat:=(87994855,3102080)
private def rt871:Nat×Nat:=(111125618,2430692)
private def rt872:Nat×Nat:=(126158162,2123273)
private def rt873:Nat×Nat:=(100560576,2699968)
private def rt874:Nat×Nat:=(98005174,2774044)
private def rt875:Nat×Nat:=(85263623,3207155)
private def rt876:Nat×Nat:=(165226465,1589157)
private def rt877:Nat×Nat:=(109295592,2474326)
private def rt878:Nat×Nat:=(144849507,1829481)
private def rt879:Nat×Nat:=(108202951,2500378)
private def rt880:Nat×Nat:=(110128099,2454476)
private def rt881:Nat×Nat:=(125475725,2136376)
private def rt882:Nat×Nat:=(120138445,2238852)
private def rt883:Nat×Nat:=(102814018,2634644)
private def rt884:Nat×Nat:=(183889892,1418172)
private def rt885:Nat×Nat:=(127434362,2098770)
private def rt886:Nat×Nat:=(65729272,4197674)
private def rt887:Nat×Nat:=(149563651,1768020)
private def rt888:Nat×Nat:=(118222573,2275637)
private def rt889:Nat×Nat:=(166943544,1569548)
private def rt890:Nat×Nat:=(119743200,2246441)
private def rt891:Nat×Nat:=(132492255,2015567)
private def rt892:Nat×Nat:=(119440391,2252255)
private def rt893:Nat×Nat:=(108321996,2497540)
private def rt894:Nat×Nat:=(120587449,2230231)
private def rt895:Nat×Nat:=(133274054,2003794)
private def rt896:Nat×Nat:=(119334965,2254279)
private def rt897:Nat×Nat:=(122811753,2187524)
private def rt898:Nat×Nat:=(134591557,1983954)
private def rt899:Nat×Nat:=(136631634,1953233)
private def rt900:Nat×Nat:=(130383606,2047321)
private def rt901:Nat×Nat:=(119658307,2248071)
private def rt902:Nat×Nat:=(132434176,2016441)
private def rt903:Nat×Nat:=(117326697,2292837)
private def rt904:Nat×Nat:=(78845138,3479296)
private def rt905:Nat×Nat:=(112035628,2408995)
private def rt906:Nat×Nat:=(168723687,1549220)
private def rt907:Nat×Nat:=(132618882,2013660)
private def rt908:Nat×Nat:=(121240425,2217694)
private def rt909:Nat×Nat:=(133395156,2001970)
private def rt910:Nat×Nat:=(124172280,2161402)
private def rt911:Nat×Nat:=(134741688,1981693)
private def rt912:Nat×Nat:=(135220954,1974476)
private def rt913:Nat×Nat:=(132394567,2017038)
private def rt914:Nat×Nat:=(131088847,2036700)
private def rt915:Nat×Nat:=(60838018,4548620)
private def rt916:Nat×Nat:=(123289077,2178360)
private def rt917:Nat×Nat:=(126805788,2110839)
private def rt918:Nat×Nat:=(147462255,1792017)
private def rt919:Nat×Nat:=(152543500,1733992)
private def rt920:Nat×Nat:=(52932145,5246811)
private def rt921:Nat×Nat:=(143902196,1843746)
private def rt922:Nat×Nat:=(201060185,1275961)
private def rt923:Nat×Nat:=(181217927,1440302)
private def rt924:Nat×Nat:=(90525748,3014421)
private def rt925:Nat×Nat:=(138601440,1923570)
private def rt926:Nat×Nat:=(154157471,1715561)
private def rt927:Nat×Nat:=(128515204,2078018)
private def rt928:Nat×Nat:=(128515342,2078015)
private def rt929:Nat×Nat:=(129876627,2054955)
private def rt930:Nat×Nat:=(138037369,1932064)
private def rt931:Nat×Nat:=(129876765,2054953)
private def rt932:Nat×Nat:=(139328893,1912615)
private def rt933:Nat×Nat:=(144242923,1838615)
private def rt934:Nat×Nat:=(141388912,1881593)
private def rt935:Nat×Nat:=(162848325,1616314)
private def rt936:Nat×Nat:=(215891738,1187294)
private def rt937:Nat×Nat:=(144243061,1838613)
private def rt938:Nat×Nat:=(185667878,1403446)
private def rt939:Nat×Nat:=(138114952,1930895)
private def rt940:Nat×Nat:=(143383201,1851562)
private def rt941:Nat×Nat:=(107531852,2516379)
private def rt942:Nat×Nat:=(153582205,1722130)
private def rt943:Nat×Nat:=(79216054,3461702)
private def rt944:Nat×Nat:=(127900760,2089815)
private def rt945:Nat×Nat:=(113710272,2369066)
private def rt946:Nat×Nat:=(115331289,2331149)
private def rt947:Nat×Nat:=(128628213,2075848)
private def rt948:Nat×Nat:=(117123488,2296739)
private def rt949:Nat×Nat:=(129759849,2056714)
private def rt950:Nat×Nat:=(135823055,1965409)
private def rt951:Nat×Nat:=(127414272,2099156)
private def rt952:Nat×Nat:=(119944491,2242576)
private def rt953:Nat×Nat:=(135998858,1962761)
private def rt954:Nat×Nat:=(150105423,1761833)
private def rt955:Nat×Nat:=(191343856,1356435)
private def rt956:Nat×Nat:=(175449628,1488077)
private def rt957:Nat×Nat:=(160400948,1644262)
private def rt958:Nat×Nat:=(263027965,947473)
private def rt959:Nat×Nat:=(140299182,1898004)
private def rt960:Nat×Nat:=(272965314,912556)
private def rt961:Nat×Nat:=(143825694,1844898)
private def rt962:Nat×Nat:=(121759139,2207734)
private def rt963:Nat×Nat:=(134122489,1991017)
private def rt964:Nat×Nat:=(121759277,2207732)
private def rt965:Nat×Nat:=(136723168,1951854)
private def rt966:Nat×Nat:=(287055203,863048)
private def rt967:Nat×Nat:=(114149557,2358592)
private def rt968:Nat×Nat:=(126109486,2124208)
private def rt969:Nat×Nat:=(127345091,2100484)
private def rt970:Nat×Nat:=(58541496,4730180)
private def rt971:Nat×Nat:=(86705591,3148345)
private def rt972:Nat×Nat:=(113809042,2366711)
private def rt973:Nat×Nat:=(103026643,2628481)
private def rt974:Nat×Nat:=(120119701,2239212)
private def rt975:Nat×Nat:=(120119894,2239208)
private def rt976:Nat×Nat:=(169640166,1538754)
private def rt977:Nat×Nat:=(90085969,3029653)
private def rt978:Nat×Nat:=(110636556,2442353)
private def rt979:Nat×Nat:=(110636768,2442348)
private def rt980:Nat×Nat:=(101387876,2675986)
private def rt981:Nat×Nat:=(180447309,1446684)

namespace p_31_25_0_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![508590161004,119801322290,9450389899,0],
vx0,
vx0,
vx57,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,694219552902,45901170698,856013672],
![17256144161001,0,71110665450,0],
![16624797967360,0,0,0],
![0,371259946359,1432298053,0],
![24732343923640,229238311992,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901908,249721230]
    | 3 => ![585363821985,51513481147,11046669345,249721316]
    | 4 => ![585363821985,51513481147,11046669345,249721316]
    | 5 => ![1582229779038,95737736321,16617081510,456013817]
    | 7 => vx11
    | 9 => vx11
    | 10 => vx11
    | 12 => ![1338519965038,95737736321,17742281973,456013817]
    | 13 => vx11
    | 15 => ![1963380459038,95737736321,16617081510,456013817]
    | 16 => ![2624527525038,133524096434,35287846191,356969217]
    | 17 => ![1472091219038,95737736321,16617081510,456013817]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt1,rt2,rt0,rt0,rt449,rt6,rt1,rt749,rt6,rt1,rt6,rt2,rt1,rt0,rt0,rt0,rt750,rt316,rt450,(160802839,1639673),rt486,rt379] [rt15,rt15,rt15,rt15,rt15,rt15,rt271,rt271,rt643,rt643,rt302,rt106,rt106,rt106,rt302,rt106,rt106,rt106,rt302,rt106,rt317,(113138546,2382698),(113138546,2382698),rt486,rt379],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt2,rt451,rt303,rt2,rt245,rt6,rt0,rt415,rt6,rt3,rt2,rt2,rt1,rt644,rt0,rt0,rt416,rt147,rt246,(159717638,1652066),rt272,rt186] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt380,rt380,rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt3,rt793,rt793,rt272,rt186],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt6,rt0,rt0,rt303,rt3,rt245,rt41,rt2,rt415,rt2,rt0,(324579705,731197),rt1,rt2,rt1,rt1,rt0,rt416,rt147,rt246,(159717638,1652066),rt272,rt186] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt380,rt380,rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt187,rt793,rt793,rt272,rt186],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt3,rt2,rt0,rt3,rt1,rt188,rt1,rt39,rt2,rt0,rt200,rt2,rt0,rt6,rt751,rt0,rt452,rt1,rt2,rt173,(48030656,5795567),(88367410,3089176),rt453,(114732861,2344684),(128864072,2071320)] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt752,rt752,rt454,rt14,rt14,rt14,rt454,rt14,rt14,rt14,rt454,rt14,(153285967,1725513),rt123,rt123,(114732861,2344684),(128864072,2071320)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt0,rt0,rt3,rt39,rt0,rt0,rt200,rt3,rt1,rt2,rt1,rt0,rt452,rt0,rt0,rt173,rt204,rt205,rt453,rt123,rt318] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt123,rt123,rt123,rt318],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt1,rt1,rt1,rt0,rt0,rt3,rt39,rt2,rt6,rt200,rt6,rt3,rt6,rt0,rt0,rt1,rt1,rt0,rt173,rt204,rt205,rt453,rt123,rt318] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt123,rt123,rt123,rt318],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt3,rt0,rt753,rt39,rt6,rt2,rt200,rt2,rt3,rt2,rt751,rt0,rt1,rt0,rt0,rt173,rt204,rt205,rt453,rt123,rt318] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt123,rt123,rt123,rt318],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt1,rt0,rt3,rt0,rt0,rt1,rt1,rt455,rt6,rt2,(138738091,1921512),rt6,rt3,rt6,rt0,rt2,(197048311,1309189),rt3,rt0,(71559616,3847791),rt204,rt205,(163311941,1611020),rt123,rt318] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt206,rt206,rt206,rt51,rt206,rt206,rt206,rt51,rt206,rt221,(114903914,2340606),(114903914,2340606),rt123,rt318],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt1,rt3,rt16,rt39,rt3,rt16,rt200,rt32,rt1,rt0,rt3,rt2,rt16,rt0,rt1,rt173,rt204,rt205,rt453,rt123,rt318] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt12,rt3,rt32,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt123,rt123,rt123,rt318],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt2,rt0,rt0,rt0,rt0,rt1,rt39,rt1,rt6,rt200,rt6,rt0,rt0,rt2,rt0,rt452,rt0,rt3,rt173,(51960044,5348569),(89904308,3035945),rt453,(115148421,2334776),(129640346,2058513)] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,(156092561,1693463),(156092561,1693463),rt456,rt14,rt14,rt14,rt456,rt14,rt14,rt14,rt456,rt14,(165826293,1582307),rt123,rt123,(115148421,2334776),(129640346,2058513)],
quote90 0 133523302147 0 202924386 1260521 0 0 [rt0,rt2,rt12,rt0,rt2,rt0,rt2,(241697525,1041567),rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt0,rt1,(117732154,2285053),(58775993,4711641),(92570223,2943610),(183182342,1424032),(117835769,2283063),(130986878,2038236)] [rt247,rt247,rt247,rt247,rt247,rt247,rt645,rt645,rt2,rt0,rt0,rt207,rt207,rt207,rt794,rt207,rt207,rt207,rt794,rt207,rt1,(128884443,2070929),(128884443,2070929),(117835769,2283063),(130986878,2038236)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt6,rt3,rt0,rt3,rt1,rt1,rt753,rt39,rt41,rt0,rt200,rt2,rt2,rt6,rt751,rt2,rt1,rt2,rt1,rt173,(46895207,5941371),(87923303,3104558),rt453,(114404980,2352502),(128639757,2075626)] [rt7,rt7,rt7,rt7,rt7,rt7,rt273,rt273,rt646,rt646,rt457,rt14,rt14,rt14,rt457,rt14,rt14,rt14,rt457,rt14,(149662274,1766894),rt123,rt123,(114404980,2352502),(128639757,2075626)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt39,rt6,rt0,rt200,rt41,rt0,rt6,rt0,rt0,rt3,rt3,rt0,rt173,rt204,rt205,rt453,rt123,rt318] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt123,rt123,rt123,rt318],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt12,rt12,rt1,rt3,rt1,rt3,rt0,rt32,rt0,rt0,rt12,rt2,rt1,rt2,rt2,rt2,rt0,rt0,rt0,rt173,rt204,rt205,rt453,rt123,rt318] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt123,rt123,rt123,rt318]]
private theorem success : checkAll p_31_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_0_0_0 lg mn ≤ 89226801911486471 := by decide +kernel
theorem cert : Cert p_31_25_0_0_0 vx1 89226801911486471 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_0_0_0 89226801911486471 ≤ 92121849159239287 := by decide +kernel
end p_31_25_0_0_0_v

namespace p_31_25_25_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![25266567190,0,7922789345,0],
![0,0,341475897,0],
![0,83562929966,0,0],
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,475619925920,50187129720,0],
![16907999857001,270653930373,60269144907,924499339],
vx58,
![0,377368402134,1432322207,0],
![24615451164690,207313945152,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901907,249721230]
    | 3 => ![585363813137,51513487353,11046669503,249721464]
    | 4 => ![585363813137,51513487353,11046669503,249721464]
    | 5 => ![1582229779038,95737736321,16617081509,456013510]
    | 7 => vx12
    | 9 => vx12
    | 10 => vx12
    | 12 => ![1338519965038,95737736321,17742282008,456013510]
    | 13 => vx12
    | 15 => ![1963380459038,95737736321,16617081509,456013510]
    | 16 => ![2435646511018,126762091047,38608233159,358280385]
    | 17 => ![1472091219038,95737736321,16617081509,456013510]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt1,rt0,rt2,rt0,rt0,rt449,rt6,rt2,rt487,(266271000,936078),rt1,rt6,rt1,rt1,rt0,rt488,rt0,rt489,rt241,rt242,(152035357,1739794),rt274,rt248] [rt15,rt15,rt15,rt15,rt15,rt15,rt271,rt271,rt417,rt417,rt189,rt56,rt56,rt56,rt189,rt56,rt56,rt56,rt189,rt56,rt0,(106969891,2529778),(106969891,2529778),rt274,rt248],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,(264881988,940959),rt6,rt0,rt451,rt303,rt0,rt245,rt6,rt0,rt275,rt795,rt0,rt6,rt0,rt0,rt3,rt3,rt0,rt276,rt99,rt100,(150950157,1752187),rt124,rt101] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt1,rt796,rt796,rt124,rt101],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt6,rt2,rt0,rt303,rt3,rt245,rt6,rt0,rt275,rt795,rt754,rt6,rt2,rt0,rt418,rt319,rt2,rt276,rt99,rt100,(150950157,1752187),rt124,rt101] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt3,rt796,rt796,rt124,rt101],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt2,rt1,rt0,rt188,rt0,rt39,rt1,rt3,rt92,rt2,rt1,rt3,rt2,rt0,rt223,(186354772,1397757),rt2,rt83,rt755,rt756,rt458,(108564206,2491764),(124405812,2156918)] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt419,rt419,rt304,rt8,rt8,rt8,rt304,rt8,rt8,rt8,rt304,rt8,rt0,rt125,rt125,(108564206,2491764),(124405812,2156918)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt1,rt188,rt2,rt39,rt3,rt1,rt92,rt2,rt1,rt2,rt0,rt2,rt223,rt190,rt1,rt83,rt107,rt108,rt458,rt125,rt320] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt125,rt125,rt125,rt320],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt3,rt1,rt0,rt0,rt0,rt1,rt39,rt0,rt2,rt92,rt6,rt1,rt6,rt1,rt2,rt1,rt190,rt2,rt83,rt107,rt108,rt458,rt125,rt320] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt125,rt125,rt125,rt320],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt0,rt1,rt0,rt39,rt0,rt2,rt92,(290662044,850374),rt2,rt6,rt797,rt2,rt1,rt190,rt0,rt83,rt107,rt108,rt458,rt125,rt320] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt125,rt125,rt125,rt320],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt3,rt3,rt32,rt0,rt3,rt16,rt2,rt455,rt0,rt0,rt3,rt2,rt3,rt6,rt12,rt0,rt3,rt12,rt16,rt757,rt107,rt108,rt1,rt125,rt320] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt109,rt109,rt109,rt26,rt109,rt109,rt109,rt26,rt109,rt0,(108735259,2487686),(108735259,2487686),rt125,rt320],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt1,rt1,rt2,rt2,rt0,rt2,rt39,rt6,rt1,rt92,rt6,rt0,rt2,rt1,rt0,rt3,rt190,rt1,rt83,rt107,rt108,rt458,rt125,rt320] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt1,rt125,rt125,rt125,rt320],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt2,rt1,rt0,rt3,rt0,rt2,rt39,rt2,(282742531,878201),rt92,rt0,rt2,rt0,rt0,rt1,rt12,rt2,rt0,rt83,rt758,rt759,rt458,(108979766,2481856),(125182086,2142014)] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt1,rt760,rt305,rt8,rt8,rt8,rt305,rt8,rt8,rt8,rt305,rt8,rt0,rt125,rt125,(108979766,2481856),(125182086,2142014)],
quote90 0 126761304877 0 202924386 1260521 0 0 [rt3,rt0,rt2,rt2,rt0,rt0,rt3,rt6,rt2,rt0,rt1,rt2,rt2,rt2,rt2,rt2,rt1,rt1,rt3,rt798,rt799,rt800,(178175208,1465503),(111104818,2431188),(126143931,2123546)] [rt201,rt201,rt201,rt201,rt201,rt201,rt490,rt490,rt569,rt569,rt406,rt148,rt148,rt148,rt406,rt148,rt148,rt148,rt406,rt148,rt0,(125361515,2138569),(125361515,2138569),(111104818,2431188),(126143931,2123546)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt3,rt1,rt0,rt3,rt0,rt188,rt2,rt39,rt0,rt6,rt92,rt1,rt3,rt0,rt2,rt0,rt223,(173586569,1503508),rt1,rt83,rt761,rt762,rt458,(108236325,2499582),(124181497,2161225)] [rt7,rt7,rt7,rt7,rt7,rt7,rt273,rt273,rt420,rt420,rt306,rt8,rt8,rt8,rt306,rt8,rt8,rt8,rt306,rt8,rt0,rt125,rt125,(108236325,2499582),(124181497,2161225)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt6,rt0,rt0,rt3,rt0,rt0,rt39,rt6,rt0,rt92,rt6,rt0,rt6,rt2,rt1,rt1,rt190,rt1,rt83,rt107,rt108,rt458,rt125,rt320] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt3,rt125,rt125,rt125,rt320],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt12,rt12,rt32,rt16,rt3,rt16,rt2,rt39,rt0,rt1,rt32,rt6,rt16,rt2,rt0,rt0,rt0,rt1,rt2,rt83,rt107,rt108,rt458,rt125,rt320] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt125,rt125,rt125,rt320]]
private theorem success : checkAll p_31_25_25_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_25_0_0 lg mn ≤ 84942331259941008 := by decide +kernel
theorem cert : Cert p_31_25_25_0_0 vx1 84942331259941008 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_25_0_0 84942331259941008 ≤ 87772477633920424 := by decide +kernel
end p_31_25_25_0_0_v

namespace p_31_25_8_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![25266567190,0,8071011014,0],
![0,83562929966,0,0],
![0,0,193254228,0],
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,61564092079,753118926],
![16907999857001,0,56080028879,0],
![16945028558206,0,0,5754],
vx44,
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901818,249721230]
    | 3 => vx46
    | 4 => vx46
    | 5 => vx47
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![1338519965037,95737736321,17742282008,456014154]
    | 13 => vx4
    | 15 => vx48
    | 16 => ![2435646487082,126762091047,38608233268,367945784]
    | 17 => ![1472091219038,95737736321,16617081488,456014154]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt449,rt6,rt2,rt487,rt6,rt2,rt6,rt0,rt2,rt1,rt488,rt0,rt489,rt241,rt242,rt321,rt149,rt150] [rt15,rt15,rt15,rt15,rt15,rt15,rt271,rt271,rt417,rt417,rt189,rt56,rt56,rt56,rt189,rt56,rt56,rt56,rt189,rt56,rt1,rt491,rt491,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt2,rt451,rt303,(205190268,1247726),rt245,rt6,rt2,rt275,rt6,rt754,rt2,rt3,rt1,rt3,rt319,rt0,rt276,rt99,rt100,rt151,rt57,rt58] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt0,rt277,rt277,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt6,rt0,rt2,rt3,rt2,rt245,rt6,rt2,rt275,rt2,rt0,rt2,rt2,rt0,rt1,rt319,rt0,rt276,rt99,rt100,rt151,rt57,rt58] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt1,rt277,rt277,rt57,rt58],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt2,rt2,rt0,rt2,rt188,rt0,rt39,rt3,rt3,rt92,rt1,rt2,rt2,rt0,rt0,rt223,rt3,rt801,rt83,rt755,rt756,rt110,rt37,rt492] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt419,rt419,rt304,rt8,rt8,rt8,rt304,rt8,rt8,rt8,rt304,rt8,rt802,rt249,rt249,rt37,rt492],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt3,rt188,rt3,rt39,rt1,rt0,rt92,rt0,rt0,rt0,rt0,rt1,rt223,rt190,rt2,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt459,rt249,rt249,rt37,rt59],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt1,rt1,rt0,rt0,rt0,rt1,rt39,rt41,rt0,rt92,rt6,rt1,rt0,rt1,rt0,rt0,rt190,rt0,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt249,rt249,rt37,rt59],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt2,rt2,rt1,rt0,rt0,rt753,rt39,rt41,rt6,rt92,rt6,rt2,rt2,rt797,rt1,rt0,rt1,rt1,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt249,rt249,rt37,rt59],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt1,rt1,rt0,rt1,rt1,rt1,rt2,rt455,rt6,rt2,rt3,(290662044,850374),rt0,rt2,rt0,rt0,rt1,rt190,rt1,rt757,rt107,rt108,(162684716,1618183),rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt109,rt109,rt109,rt26,rt109,rt109,rt109,rt26,rt109,rt3,(114462607,2351128),(114462607,2351128),rt37,rt59],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt2,rt0,rt0,rt2,rt16,rt3,rt39,rt12,rt32,rt92,rt12,rt0,rt32,rt3,rt0,rt12,rt190,rt1,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt32,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt459,rt249,rt249,rt37,rt59],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt1,rt0,rt0,rt2,rt1,rt1,rt39,rt1,rt6,rt92,rt6,rt0,rt0,rt0,rt2,rt223,rt0,rt0,rt83,rt758,rt759,rt110,rt37,rt493] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt760,rt760,rt305,rt8,rt8,rt8,rt305,rt8,rt8,rt8,rt305,rt8,rt0,rt249,rt249,rt37,rt493],
quote90 0 126761304877 0 250671290 990891 0 0 [rt0,rt2,rt16,rt1,rt3,rt0,rt2,rt2,rt2,rt2,rt1,rt3,rt0,rt2,rt3,rt3,rt1,rt0,rt3,rt798,rt799,rt800,(186315465,1398082),rt647,rt648] [rt201,rt201,rt201,rt201,rt0,rt201,rt490,rt490,rt569,rt1,rt406,rt148,rt148,rt148,rt406,rt148,rt148,rt148,rt3,rt148,(236636540,1070146),(131088863,2036700),(131088863,2036700),rt647,rt648],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt2,rt2,rt3,rt1,rt0,rt39,rt41,rt0,rt92,rt6,rt3,rt41,rt2,rt3,rt223,(173586569,1503508),rt0,rt83,rt761,rt762,rt110,rt37,rt494] [rt7,rt7,rt7,rt7,rt7,rt7,rt273,rt273,rt420,rt420,rt306,rt8,rt8,rt8,rt306,rt8,rt8,rt8,rt306,rt8,rt1,rt249,rt249,rt37,rt494],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt2,rt0,rt2,rt0,rt188,rt0,rt39,rt6,rt0,rt92,rt6,rt1,rt2,rt0,rt0,rt223,rt190,rt1,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt3,rt249,rt249,rt37,rt59],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt12,rt52,rt16,rt12,rt1,rt0,rt16,rt1,rt3,rt12,rt0,rt12,rt0,rt2,rt1,rt223,rt190,rt1,rt83,rt107,rt108,rt1,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt3,rt249,rt249,rt37,rt59]]
private theorem success : checkAll p_31_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_25_8_0_0 lg mn ≤ 87738233876854294 := by decide +kernel
theorem cert : Cert p_31_25_8_0_0 vx1 87738233876854294 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_25_8_0_0 87738233876854294 ≤ 90633281124607110 := by decide +kernel
end p_31_25_8_0_0_v

namespace p_31_27_24_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx26,
vx0,
![171363139447,0,7293968752,0],
![0,0,1431551449,0],
![0,78517088088,646522533,0],
![0,0,0,1389572973],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2931087252771,746273856293,56380939118,0],
![16907999857001,0,53935525308,939351800],
vx58,
![0,377368402134,1572132407,0],
![24615451164691,198966336033,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1032521267966,87647904617,15551151496,488400352]
  | some i => match i.val with
    | 1 => vx59
    | 3 => ![585363813384,51513487353,11046669168,249721464]
    | 4 => ![585363813384,51513487353,11046669168,249721464]
    | 5 => ![1240277826965,87647904617,15551151523,488400352]
    | 7 => vx27
    | 9 => vx27
    | 10 => vx27
    | 12 => ![1032521267966,87647904617,15947328954,488400352]
    | 13 => vx27
    | 15 => ![1624163858967,87874613324,15814348773,482125352]
    | 16 => ![1997651785967,122903807368,34486940318,402426577]
    | 17 => ![1211761180967,87647904617,15551151523,488400352]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt3,rt2,rt3,rt0,rt1,rt0,rt407,rt6,rt0,rt487,rt2,rt2,rt2,rt2,rt1,rt1,rt488,rt2,rt489,rt241,rt242,(151877022,1741602),rt274,rt248] [rt10,rt10,rt10,rt10,rt10,rt10,rt421,rt421,rt803,rt803,rt189,rt56,rt56,rt56,rt189,rt56,rt56,rt56,rt189,rt56,rt1,(106858488,2532434),(106858488,2532434),rt274,rt248],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt804,rt381,rt2,rt3,rt373,rt208,rt0,rt202,rt2,rt0,rt275,rt6,rt0,rt6,rt0,rt0,rt3,rt3,rt2,rt276,rt99,rt100,(150791821,1753995),rt124,rt101] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt495,rt495,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt3,rt805,rt805,rt124,rt101],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt6,rt3,rt2,rt208,rt3,rt202,rt6,rt0,rt275,rt0,rt754,rt6,rt0,rt2,rt418,rt319,rt2,rt276,rt99,rt100,(150791821,1753995),rt124,rt101] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt495,rt495,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt496,rt805,rt805,rt124,rt101],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt0,rt0,rt0,rt3,rt70,rt0,rt33,rt1,rt0,rt307,rt3,rt0,rt2,rt0,rt1,rt570,(179147034,1457454),(246764245,1012955),rt278,rt763,rt764,rt571,rt649,rt650] [rt4,rt4,rt4,rt4,rt4,rt4,rt422,rt422,rt765,(139368896,1912013),rt651,rt20,rt20,rt20,rt651,rt20,rt20,rt20,rt651,rt20,rt3,rt55,rt55,rt649,rt650],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt0,rt2,rt0,rt1,rt70,rt1,rt33,rt0,rt1,rt307,rt3,rt0,rt2,rt2,rt1,rt570,rt408,rt1,rt278,rt111,rt112,rt571,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt0,rt55,rt55,rt55,rt86],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt3,rt1,rt6,rt1,rt2,rt70,rt0,rt33,rt2,rt6,rt307,rt806,rt0,rt6,rt0,rt1,rt570,rt408,rt1,rt278,rt111,rt112,rt571,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt460,rt55,rt55,rt55,rt86],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt1,rt12,rt0,rt0,(219030256,1169570),rt33,rt6,rt2,rt307,rt806,rt0,rt6,(222528485,1149815),rt3,rt1,rt408,rt1,rt278,rt111,rt112,rt571,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt460,rt55,rt55,rt55,rt86],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt12,rt3,rt3,rt2,rt2,rt1,rt2,rt409,rt2,rt16,(129180437,2065439),rt0,rt16,rt3,rt3,rt3,rt16,rt12,rt16,(66629879,4141618),rt111,rt112,(153607896,1721837),rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt322,rt322,rt322,rt87,rt322,rt322,rt322,rt87,rt322,rt1,(108076306,2503398),(108076306,2503398),rt55,rt86],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt2,rt2,rt1,rt1,rt1,rt1,rt33,rt6,rt2,rt307,rt6,rt3,rt6,rt2,rt0,rt0,rt408,rt1,rt278,rt111,rt112,rt571,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt0,rt55,rt55,rt55,rt86],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt1,rt1,rt0,rt0,rt2,rt3,rt0,rt766,rt0,rt6,(128501964,2078272),rt2,rt3,rt0,(224878456,1136545),rt2,rt0,rt2,rt1,(66279930,4163400),rt807,rt808,(153457295,1723556),(109222829,2476061),(125061030,2144338)] [rt135,rt135,rt135,rt135,rt135,rt135,rt809,rt809,rt3,rt1,rt652,rt323,rt323,rt323,rt652,rt323,rt323,rt323,rt652,rt323,rt0,(107970346,2505924),(107970346,2505924),(109222829,2476061),(125061030,2144338)],
quote90 0 122903019346 0 250671290 990891 0 0 [rt0,rt1,rt41,rt3,rt2,rt0,rt0,rt2,rt2,rt0,rt0,rt6,rt2,rt2,rt0,rt0,rt1,rt2,rt1,(115418329,2329478),rt767,rt768,(174604058,1495080),(110633809,2442419),(125821698,2129733)] [rt180,rt180,rt180,rt180,rt180,rt180,rt810,rt810,(207674642,1233696),(207674642,1233696),rt769,rt324,rt324,rt324,rt769,rt324,rt324,rt324,rt769,rt324,rt2,(122848905,2186811),(122848905,2186811),(110633809,2442419),(125821698,2129733)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt0,rt0,rt1,rt0,rt70,rt2,rt33,rt1,rt0,rt307,rt1,rt2,rt2,rt0,rt0,rt0,rt0,rt1,rt278,rt770,rt771,rt571,rt653,rt654] [rt4,rt4,rt4,rt4,rt4,rt4,rt423,rt423,rt765,rt765,rt655,rt20,rt20,rt20,rt655,rt20,rt20,rt20,rt655,rt20,rt3,rt55,rt55,rt653,rt654],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt6,rt2,rt0,rt0,rt1,rt33,rt41,rt1,rt307,rt6,rt0,rt6,rt3,rt1,rt570,rt408,rt2,rt278,rt111,rt112,rt571,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt0,rt55,rt55,rt55,rt86],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt12,rt3,rt12,rt12,rt32,rt1,rt3,rt16,rt3,rt2,rt307,rt1,rt52,rt0,rt0,rt0,rt1,rt408,rt0,rt278,rt111,rt112,rt1,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt0,rt55,rt55,rt55,rt86]]
private theorem success : checkAll p_31_27_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_24_0_0 lg mn ≤ 81835828951157105 := by decide +kernel
theorem cert : Cert p_31_27_24_0_0 vx1 81835828951157105 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_24_0_0 81835828951157105 ≤ 84730876198909921 := by decide +kernel
end p_31_27_24_0_0_v

namespace p_31_27_3_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx0,
![483107811968,0,11830893139,0],
![392527101050,0,0,0],
vx0,
![0,99676689791,0,1019346837],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,694219552902,43249113709,892328720],
![17256144161001,0,73456820157,0],
![16624797967360,0,0,0],
![0,371259946359,1738200335,0],
![24732343923641,210266556374,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902487,77543387789,14326504396,532028453]
  | some i => match i.val with
    | 1 => ![635935335963,51513247379,12004901708,249721244]
    | 3 => ![585363821984,51513481147,11046669345,249721296]
    | 4 => ![585363821984,51513481147,11046669345,249721296]
    | 5 => ![888100506876,77543387789,14326504433,532028453]
    | 7 => vx50
    | 9 => vx50
    | 10 => vx50
    | 12 => ![718212128547,77543387789,14326504433,532028453]
    | 13 => ![760936716007,77543387789,14326504433,532028453]
    | 15 => ![1266441862877,78221676128,14968968512,516709923]
    | 16 => ![1684838942877,111071024488,27521417324,454892388]
    | 17 => ![940742580876,77543387789,14326504433,532028453]
    | 18 => vx50
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt6,rt2,rt325,rt308,rt410,rt572,rt2,rt3,rt749,rt2,rt0,rt2,rt2,rt0,rt3,rt1,rt0,rt750,rt316,rt450,(160456404,1643629),rt486,rt379] [rt11,rt11,rt11,rt11,rt11,rt11,rt497,rt497,rt1,rt3,rt302,rt106,rt106,rt106,rt302,rt106,rt106,rt106,rt302,rt106,rt317,rt811,rt811,rt486,rt379],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [(274485910,907213),rt382,rt2,rt136,rt137,rt138,rt191,rt326,rt41,rt1,rt415,rt2,rt0,(324579705,731197),rt0,rt1,rt1,rt3,rt0,rt416,rt147,rt246,rt812,rt272,rt186] [rt11,rt11,rt11,rt11,rt11,rt11,rt279,rt279,rt3,(143825710,1844898),rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt187,rt498,rt498,rt272,rt186],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt225,rt136,rt137,rt138,rt191,rt326,rt41,rt2,rt415,rt6,rt1,(324579705,731197),rt2,rt3,rt1,(195002993,1326129),rt2,rt416,rt147,rt246,rt812,rt272,rt186] [rt11,rt11,rt11,rt11,rt11,rt11,rt279,rt279,(143825710,1844898),(143825710,1844898),rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt187,rt498,rt498,rt272,rt186],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt6,rt1,rt3,rt12,rt2,rt309,rt0,rt36,rt0,rt1,rt573,rt0,rt1,rt2,rt2,rt1,rt772,rt0,rt2,rt461,rt813,(87836646,3107559),rt268,rt814,rt656] [rt5,rt5,rt5,rt5,rt5,rt5,rt499,rt499,rt462,rt462,(111317639,2426114),rt50,rt50,rt50,(111317639,2426114),rt50,rt50,rt50,(111317639,2426114),rt50,(148955198,1774969),rt60,rt60,rt814,rt656],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt1,rt0,rt2,rt0,rt49,rt0,rt36,rt1,rt2,rt573,rt0,rt0,rt3,rt0,rt2,rt772,rt0,rt0,rt461,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt462,rt3,rt311,rt113,rt113,rt113,rt311,rt113,rt113,rt113,rt311,rt113,rt280,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt1,rt2,rt0,rt1,rt49,rt0,rt36,rt1,rt6,rt573,rt6,rt2,rt6,rt2,rt1,rt772,rt1,rt2,rt461,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt462,rt1,rt311,rt113,rt113,rt113,rt311,rt113,rt113,rt113,rt311,rt113,rt280,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt2,rt250,rt0,rt49,rt53,rt36,rt6,rt0,rt573,rt41,rt3,rt6,rt2,rt0,rt772,rt1,rt1,rt461,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt462,rt3,rt311,rt113,rt113,rt113,rt311,rt113,rt113,rt113,rt311,rt113,rt280,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt12,rt2,rt16,rt1,rt3,rt12,rt53,rt36,rt0,rt3,rt16,rt1,rt32,rt3,rt12,rt0,rt16,rt12,rt12,rt461,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt3,rt462,rt311,rt113,rt113,rt113,rt311,rt113,rt113,rt113,rt311,rt113,rt3,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt1,rt0,rt6,rt312,rt126,rt374,rt53,rt36,rt2,rt2,rt573,rt6,rt2,rt6,rt2,rt2,rt0,rt1,rt0,rt461,rt815,(87323889,3125319),rt268,rt816,rt657] [rt5,rt5,rt5,rt5,rt5,rt5,rt500,rt500,rt462,rt462,(104092427,2598386),rt50,rt50,rt50,(104092427,2598386),rt50,rt50,rt50,(104092427,2598386),rt50,(144771355,1830658),rt60,rt60,rt816,rt657],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt1,rt0,rt3,rt0,rt1,(172057042,1516176),rt2,rt773,rt0,(304543837,801598),(136733957,1951692),rt6,rt3,rt1,rt0,rt1,rt0,rt1,rt0,(70525905,3904220),(50574079,5498319),(89362217,3054721),(162520647,1620056),rt817,rt818] [rt140,rt140,rt140,rt140,rt140,rt140,rt819,rt819,(160478162,1643381),rt1,(132814314,2010717),rt574,rt574,rt574,(132814314,2010717),rt574,rt574,rt574,(132814314,2010717),rt574,(161403098,1632818),rt820,rt820,rt817,rt818],
quote90 12055 111070239516 537426023 226152863 1129348 0 0 [rt0,rt1,rt3,rt2,rt3,rt1,rt3,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt2,rt0,rt1,rt0,(103558665,2613058),rt821,(91049302,2996288),(176736331,1477420),rt822,rt823] [rt227,rt227,rt227,rt227,rt227,rt3,(106834892,2532997),(106834892,2532997),rt0,rt2,(156586876,1687818),rt575,rt575,rt575,(156586876,1687818),rt575,rt575,rt575,rt1,rt575,(175168877,1490402),rt824,rt824,rt822,rt823],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt3,rt0,(304819187,800630),rt312,rt2,rt411,rt53,rt36,rt41,rt0,rt573,rt2,rt0,rt6,rt0,rt2,rt772,rt0,rt0,rt461,rt825,(88048913,3100207),rt268,rt826,rt658] [rt5,rt5,rt5,rt5,rt5,rt5,rt501,rt501,rt1,rt3,(114308668,2354798),rt50,rt50,rt50,(114308668,2354798),rt50,rt50,rt50,(114308668,2354798),rt50,(150687188,1755190),rt60,rt60,rt826,rt658],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt2,rt6,rt2,rt126,rt49,rt53,rt36,rt6,rt0,rt573,rt41,rt2,rt6,rt0,rt0,rt0,rt0,rt0,rt461,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt1,rt1,rt311,rt113,rt113,rt113,rt311,rt113,rt113,rt113,rt311,rt113,rt280,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt16,rt1,rt12,rt16,rt3,rt12,rt53,rt36,rt2,rt12,rt3,rt3,rt12,rt2,rt1,rt0,rt0,rt2,rt1,rt461,(45394296,6141300),(87336253,3124891),rt1,rt827,rt828] [rt5,rt5,rt5,rt5,rt5,rt5,rt829,rt829,rt1,rt462,(104266644,2594232),rt50,rt50,rt50,(104266644,2594232),rt50,rt50,rt50,(104266644,2594232),rt50,(144872237,1829139),rt60,rt60,rt827,rt828]]
private theorem success : checkAll p_31_27_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_3_0_0 lg mn ≤ 76792410615489138 := by decide +kernel
theorem cert : Cert p_31_27_3_0_0 vx1 76792410615489138 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_3_0_0 76792410615489138 ≤ 79622556989468554 := by decide +kernel
end p_31_27_3_0_0_v

namespace p_31_27_9_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx26,
vx0,
![171363139447,0,9372042733,0],
vx0,
![0,78517088088,0,0],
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
![16907999857001,270653930373,61263181840,764637869],
![16982449788805,0,0,0],
![0,576334738167,0,5754],
vx60] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901819,249721277]
    | 3 => ![585363813384,51513487353,11046669221,249721464]
    | 4 => ![585363813384,51513487353,11046669221,249721464]
    | 5 => vx61
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => ![1032521344331,87647904617,15947329086,488401234]
    | 13 => vx2
    | 15 => ![1624163858967,87874613324,15814348403,482125713]
    | 16 => ![1997651909951,122903807368,34486940132,409996364]
    | 17 => vx62
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,(306786480,793718),rt1,rt0,rt463,rt0,rt407,rt6,rt0,rt487,rt0,rt0,rt6,rt0,rt2,rt1,rt488,rt1,rt489,rt241,rt242,rt321,rt149,rt150] [rt10,rt10,rt10,rt10,rt10,rt10,rt421,rt421,rt803,rt803,rt189,rt56,rt56,rt56,rt189,rt56,rt56,rt56,rt189,rt56,rt0,rt491,rt491,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt1,rt2,rt208,rt383,rt202,rt6,rt0,rt275,rt6,rt3,rt6,rt2,rt0,rt418,rt319,rt1,rt276,rt99,rt100,rt151,rt57,rt58] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt495,rt495,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt0,rt277,rt277,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt0,rt0,rt1,rt1,rt202,rt6,rt2,rt275,rt6,rt0,rt2,rt0,rt6,rt418,rt319,rt0,rt276,rt99,rt100,rt151,rt57,rt58] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt495,rt495,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt0,rt277,rt277,rt57,rt58],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt2,rt0,rt1,rt1,rt70,rt2,rt33,rt1,rt2,rt307,rt0,rt0,rt0,rt1,rt0,rt570,(179147034,1457454),(246764245,1012955),rt278,rt763,rt764,rt133,rt42,rt502] [rt4,rt4,rt4,rt4,rt4,rt4,rt422,rt422,(139368896,1912013),(139368896,1912013),rt651,rt20,rt20,rt20,rt651,rt20,rt20,rt20,rt651,rt20,rt1,rt281,rt281,rt42,rt502],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt2,rt0,rt2,rt70,rt0,rt33,rt0,rt0,rt307,rt3,rt0,rt1,rt1,rt2,rt570,rt408,rt0,rt278,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt460,rt281,rt281,rt42,rt61],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt0,rt0,rt2,rt0,rt1,rt2,rt33,rt2,rt6,rt307,rt806,rt1,rt2,rt0,rt1,rt570,rt3,rt0,rt278,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt0,rt281,rt281,rt42,rt61],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt1,rt41,rt2,rt3,rt1,rt2,rt33,rt6,rt2,rt307,rt2,rt0,rt6,(222528485,1149815),rt1,rt3,rt12,rt2,rt278,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt460,rt281,rt281,rt42,rt61],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt0,rt2,rt2,rt0,(245343478,1020978),rt3,rt1,rt409,rt2,rt12,(129180437,2065439),rt6,rt0,rt6,rt0,rt1,rt0,rt408,rt0,(66629879,4141618),rt111,rt112,(161906488,1627070),rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt322,rt322,rt322,rt87,rt322,rt322,rt322,rt87,rt322,rt0,(113915057,2364183),(113915057,2364183),rt42,rt61],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt3,rt0,rt2,rt16,rt12,rt33,rt16,rt16,rt307,rt16,rt1,rt16,rt12,rt0,rt16,rt408,rt2,rt278,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt52,rt12,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt0,rt281,rt281,rt42,rt61],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt1,rt2,rt1,rt3,rt2,rt1,rt2,rt766,rt6,rt6,(128501964,2078272),rt6,rt0,rt2,rt2,rt1,(182510044,1429600),rt0,rt0,(66279930,4163400),rt807,rt808,(161755887,1628790),rt659,rt660] [rt135,rt135,rt135,rt135,rt135,rt135,rt809,rt809,(150816645,1753712),(150816645,1753712),rt652,rt323,rt323,rt323,rt652,rt323,rt323,rt323,rt652,rt323,rt3,(113809096,2366710),(113809096,2366710),rt659,rt660],
quote90 0 122903019346 0 202924386 1260521 0 0 [rt3,rt6,rt16,rt0,rt0,rt1,rt2,rt3,rt0,rt6,rt3,rt0,rt2,rt2,rt2,rt2,rt0,rt0,rt2,(115418329,2329478),rt767,rt768,rt830,rt503,rt504] [rt180,rt180,rt180,rt0,rt1,rt3,rt810,rt810,rt1,rt1,rt3,rt324,rt324,rt324,rt769,rt324,rt324,rt324,rt769,rt324,(229692955,1109357),(128687655,2074707),(128687655,2074707),rt503,rt504],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt2,rt6,rt0,rt1,rt0,rt0,rt33,rt6,rt0,rt307,rt6,rt0,rt6,rt1,rt0,rt0,rt3,rt0,rt278,rt770,rt771,rt133,rt42,rt505] [rt4,rt4,rt4,rt4,rt4,rt4,rt423,rt423,rt765,rt765,rt655,rt20,rt20,rt20,rt655,rt20,rt20,rt20,rt655,rt20,rt1,rt281,rt281,rt42,rt505],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt6,rt0,rt1,rt0,rt2,rt33,rt6,rt0,rt307,rt806,rt1,rt6,rt1,rt2,rt3,rt408,rt1,rt278,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt1,rt281,rt281,rt42,rt61],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt3,rt3,rt32,rt12,rt32,rt32,rt0,rt33,rt0,rt2,rt12,rt0,rt16,rt1,(222528485,1149815),rt1,rt1,rt408,rt0,rt278,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt179,rt179,rt87,rt20,rt20,rt20,rt87,rt20,rt20,rt20,rt87,rt20,rt3,rt281,rt281,rt42,rt61]]
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg mn ≤ 80604766993331346 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 vx1 80604766993331346 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_27_9_0_0 80604766993331346 ≤ 83434913367310762 := by decide +kernel
end p_31_27_9_0_0_v

namespace p_31_31_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx28,
vx0,
vx63,
vx51,
![0,139319495317,0,0],
![0,0,0,1556500787],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,47007996220,638671307],
![17256144161000,272151105213,72124629286,0],
vx0,
![16624797967360,371259946359,1572108253,0],
![24732343923641,220890702874,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901532,249721277]
    | 3 => ![585363814151,51513481146,11046669444,249721277]
    | 4 => ![585363814151,51513481146,11046669444,249721277]
    | 5 => ![1240277826966,87647904617,15551151520,488400659]
    | 7 => vx13
    | 9 => vx13
    | 10 => vx13
    | 12 => ![1032521267967,87647904617,15947329309,488400659]
    | 13 => vx13
    | 15 => ![1624163858967,87874613324,15814348774,482125659]
    | 16 => ![2162855533966,190425717753,31582782494,400068739]
    | 17 => ![1211761180967,87647904617,15551151520,488400659]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt3,rt1,(306786480,793718),rt3,rt2,rt1,rt3,rt407,rt2,rt2,rt831,rt2,rt0,rt1,rt832,rt3,(164612536,1596168),rt0,rt0,rt833,rt316,rt450,(160644503,1641481),rt486,rt379] [rt10,rt10,rt10,rt10,rt10,rt10,rt424,rt424,rt506,rt506,rt384,rt152,rt152,rt152,rt384,rt152,rt152,rt152,rt384,rt152,rt317,(113027143,2385354),(113027143,2385354),rt486,rt379],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt2,rt0,rt373,rt208,rt383,rt202,rt1,rt576,rt507,rt0,rt2,rt2,rt508,rt1,rt1,rt774,rt0,rt509,rt147,rt246,(159559303,1653874),rt272,rt186] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt375,rt3,rt192,rt21,rt21,rt21,rt192,rt21,rt21,rt21,rt192,rt21,rt187,rt834,rt834,rt272,rt186],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt1,rt2,rt0,rt2,rt1,rt383,rt202,rt1,rt0,rt507,rt2,rt3,rt3,rt508,rt0,rt3,rt774,rt0,rt509,rt147,rt246,(159559303,1653874),rt272,rt186] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt375,rt3,rt192,rt21,rt21,rt21,rt192,rt21,rt21,rt21,rt192,rt21,rt187,rt834,rt834,rt272,rt186],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt0,rt0,rt0,rt70,rt0,rt33,rt0,rt2,rt141,rt0,rt2,rt2,rt3,rt2,rt282,rt0,rt2,rt127,rt661,(88116708,3097859),rt510,(114547770,2349097),rt835] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,rt62,rt3,rt193,rt22,rt22,rt22,rt193,rt22,rt22,rt22,rt193,rt22,rt836,rt142,rt142,(114547770,2349097),rt835],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt2,rt0,rt1,rt3,rt70,rt0,rt33,rt0,rt0,rt141,rt3,rt2,rt0,rt3,rt1,rt282,rt0,rt2,rt127,rt88,rt209,rt510,rt142,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt142,rt142,rt142,rt153],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt2,rt0,rt2,rt0,rt70,(219030256,1169570),rt33,rt0,rt2,rt141,rt0,rt0,rt0,rt0,rt0,rt282,rt0,rt0,rt127,rt88,rt209,rt510,rt142,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt142,rt142,rt142,rt153],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt0,rt33,rt0,rt6,rt141,rt1,rt2,rt1,rt412,rt3,rt1,rt0,rt2,rt127,rt88,rt209,rt510,rt142,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt142,rt142,rt142,rt153],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt2,rt0,rt2,rt2,rt2,rt1,rt2,rt409,rt1,rt2,(123698422,2170500),rt0,rt1,rt2,rt2,rt1,(175687622,1486106),rt1,rt0,rt837,rt88,rt209,(162375378,1621715),rt142,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt511,rt511,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt3,(114244961,2356317),(114244961,2356317),rt142,rt153],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt2,rt2,rt0,rt0,rt16,rt1,rt33,rt0,rt1,rt141,rt1,rt0,rt3,rt3,rt3,rt12,rt464,rt1,rt127,rt88,rt209,rt510,rt142,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt3,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt16,rt13,rt102,rt142,rt142,rt142,rt153],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt0,rt0,rt1,rt6,rt2,rt1,rt0,rt766,rt1,rt2,(123019949,2183527),rt1,rt1,rt0,(215284930,1190720),rt2,rt0,rt1,rt0,(63452364,4356590),(51347277,5414777),(89664636,3044246),(162224777,1623435),(115391484,2329994),(129519290,2060336)] [rt135,rt135,rt135,rt135,rt135,rt135,rt838,rt838,(144382663,1836511),(144382663,1836511),(126904744,2108939),rt327,rt327,rt327,(126904744,2108939),rt327,rt327,rt327,(126904744,2108939),rt327,(163870695,1604639),(114139001,2358844),(114139001,2358844),(115391484,2329994),(129519290,2060336)],
quote90 0 190424936934 0 170456489 1529432 0 0 [rt1,rt2,rt32,rt0,rt2,rt0,rt2,rt1,rt1,rt0,rt0,rt2,rt3,rt0,rt0,rt0,rt2,rt1,rt1,rt839,rt662,(91836780,2969013),(180082573,1449705),(117294273,2293460),(130616422,2043815)] [rt143,rt143,rt143,rt143,rt143,rt143,rt512,rt512,rt0,rt1,(192694138,1345252),rt154,rt154,rt154,rt3,rt154,rt154,rt154,rt1,rt154,rt3,(126703490,2112803),(126703490,2112803),(117294273,2293460),(130616422,2043815)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt6,rt0,rt1,rt70,rt2,rt33,rt1,(271008129,919433),rt141,rt2,rt0,rt0,rt2,rt1,rt0,rt0,rt2,rt127,rt663,(88001722,3101842),rt510,(114462877,2351122),rt840] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,rt62,rt62,rt193,rt22,rt22,rt22,rt193,rt22,rt22,rt22,rt193,rt22,rt1,rt142,rt142,(114462877,2351122),rt840],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt6,rt2,rt3,rt70,rt2,rt33,rt0,rt6,rt141,rt0,rt1,rt2,rt412,rt1,rt0,rt0,rt1,rt127,rt88,rt209,rt510,rt142,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt142,rt142,rt142,rt153],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt16,rt16,rt32,rt0,rt12,rt1,rt2,rt33,rt1,rt1,rt16,rt1,rt16,rt2,rt2,rt1,rt282,rt0,rt1,rt127,rt88,rt209,rt510,rt142,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt142,rt142,rt142,rt153]]
private theorem success : checkAll p_31_31_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_0_0_0 lg mn ≤ 83534802986555173 := by decide +kernel
theorem cert : Cert p_31_31_0_0_0 vx1 83534802986555173 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_0_0_0 83534802986555173 ≤ 86429850234307989 := by decide +kernel
end p_31_31_0_0_0_v

namespace p_31_31_11_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx64,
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
![2987500060239,743993768161,118718603467,0],
![16907999857001,0,0,666051264],
vx0,
![17026905558652,565710591666,0,0],
vx65] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002790878,77543387789,14326504858,532028408]
  | some i => match i.val with
    | 1 => vx66
    | 3 => vx14
    | 4 => vx14
    | 5 => ![888100506877,77543387789,14326504858,532028408]
    | 7 => vx29
    | 9 => vx29
    | 10 => vx29
    | 12 => vx29
    | 13 => ![760936559361,77543387789,14326504858,532028408]
    | 15 => ![1266441862878,78221676128,14968968571,516709878]
    | 16 => ![1545057033877,171161543271,29978680373,463766448]
    | 17 => ![940742580877,77543387789,14326504858,532028408]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt6,rt0,rt6,rt465,rt325,rt308,rt0,rt572,rt2,rt6,rt841,rt0,rt0,rt0,rt842,rt3,(164612481,1596168),rt843,rt1,rt844,rt241,rt242,rt321,rt149,rt150] [rt11,rt11,rt11,rt11,rt11,rt11,rt664,rt664,rt3,rt775,rt385,rt155,rt155,rt155,rt385,rt155,rt155,rt155,rt385,rt155,rt845,rt491,rt491,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt225,rt136,rt137,rt138,rt191,rt326,rt1,rt776,rt513,rt0,rt3,rt1,rt514,rt0,rt665,rt577,rt0,rt515,rt99,rt100,rt151,rt57,rt58] [rt11,rt11,rt11,rt11,rt11,rt11,rt18,rt18,rt386,rt386,rt194,rt21,rt21,rt21,rt194,rt21,rt21,rt21,rt194,rt21,rt496,rt277,rt277,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt1,rt225,rt136,rt137,rt138,rt191,rt326,rt2,rt776,rt513,rt0,rt0,rt3,rt514,rt3,rt665,rt577,rt1,rt515,rt99,rt100,rt151,rt57,rt58] [rt11,rt11,rt11,rt11,rt11,rt11,rt18,rt18,rt386,rt386,rt194,rt21,rt21,rt21,rt194,rt21,rt21,rt21,rt194,rt21,rt3,rt277,rt277,rt57,rt58],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt2,rt2,rt2,rt2,rt309,rt0,rt36,rt0,rt0,rt181,rt0,rt1,rt0,rt3,rt0,rt466,rt1,(236601830,1070342),rt174,rt578,rt579,rt114,rt43,rt516] [rt5,rt5,rt5,rt5,rt5,rt5,rt666,rt666,rt73,rt73,rt467,rt34,rt34,rt34,rt467,rt34,rt34,rt34,rt467,rt34,rt0,rt103,rt103,rt43,rt516],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt0,rt1,rt0,rt2,rt49,rt0,rt36,rt0,rt1,rt181,rt0,rt3,rt0,rt0,rt0,rt466,rt387,(233476439,1087992),rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt0,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt3,rt2,rt0,rt1,rt3,rt49,rt0,rt36,rt0,rt6,rt181,rt0,rt0,rt3,rt1,rt3,rt0,rt387,rt0,rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt0,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt6,rt2,rt126,rt49,rt53,rt36,rt0,rt6,rt181,rt2,rt0,rt2,rt517,rt6,rt466,rt387,rt0,rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt1,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt1,rt0,rt6,rt2,rt126,rt49,rt53,rt36,rt2,rt6,rt181,rt2,rt0,rt3,rt517,rt0,rt0,rt387,rt1,rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt3,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt1,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt0,rt1,rt0,rt1,rt12,rt3,rt36,rt12,rt3,rt181,rt3,rt2,rt12,rt32,rt2,rt12,(149813393,1765168),rt0,rt174,rt580,rt581,rt114,rt43,rt518] [rt5,rt5,rt5,rt5,rt5,rt5,rt667,rt667,rt73,rt73,rt519,rt34,rt34,rt34,rt52,rt34,rt34,rt34,rt519,rt34,(187825436,1385576),rt103,rt103,rt43,rt518],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt0,rt1,rt2,rt0,rt0,rt0,rt1,rt773,rt0,rt6,(125200247,2141665),rt0,rt1,rt0,rt2,rt3,(177820649,1468439),rt0,rt0,(64576939,4277420),(49332943,5640967),(87472965,3120156),(162239857,1623263),rt668,rt669] [rt140,rt140,rt140,rt140,rt140,rt140,rt846,rt846,rt847,rt847,rt670,rt328,rt328,rt328,rt670,rt328,rt328,rt328,rt670,rt328,rt1,(114149611,2358591),(114149611,2358591),rt668,rt669],
quote90 0 171160762452 0 202924386 1260521 0 0 [rt1,rt2,rt3,rt0,rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt1,rt2,rt1,rt0,rt0,rt0,rt0,rt6,(104076180,2598773),rt671,rt672,rt848,rt520,rt521] [rt175,rt175,rt1,rt0,rt175,rt1,rt849,rt849,rt3,rt0,rt777,rt329,rt329,rt329,rt3,rt329,rt329,rt329,rt777,rt329,(222237807,1151457),rt850,rt850,rt520,rt521],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt3,rt0,rt6,rt2,rt2,rt411,rt53,rt36,rt0,rt6,rt181,rt0,rt0,rt3,rt2,rt0,rt466,rt1,rt2,rt174,rt582,rt583,rt114,rt43,rt522] [rt5,rt5,rt5,rt5,rt5,rt5,rt673,rt673,rt73,rt73,rt468,rt34,rt34,rt34,rt468,rt34,rt34,rt34,rt468,rt34,(195716502,1320219),rt103,rt103,rt43,rt522],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt0,rt2,rt2,rt126,rt49,rt53,rt36,rt0,rt2,rt181,rt0,(203977457,1254574),rt0,rt517,rt6,rt0,rt387,rt1,rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt413,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt1,rt12,rt3,rt12,rt1,rt3,rt3,rt36,rt1,rt3,rt181,rt0,rt3,rt1,rt1,rt6,rt1,rt3,rt1,rt174,rt851,rt852,rt114,rt43,rt853] [rt5,rt5,rt5,rt5,rt5,rt5,rt854,rt854,rt73,rt73,rt674,rt34,rt34,rt34,rt674,rt34,rt34,rt34,rt674,rt34,rt0,rt103,rt103,rt43,rt853]]
private theorem success : checkAll p_31_31_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_11_0_0 lg mn ≤ 74904152023725909 := by decide +kernel
theorem cert : Cert p_31_31_11_0_0 vx1 74904152023725909 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_11_0_0 74904152023725909 ≤ 77734298397705325 := by decide +kernel
end p_31_31_11_0_0_v

namespace p_31_31_15_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx30,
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
![3168467879911,731853613047,122165458278,201712170],
![16907999857000,0,0,0],
![17026905558652,0,0,0],
vx44,
![24237805783349,204641818975,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002790879,77543387789,14326504858,532028409]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901819,249721244]
    | 3 => ![585363813149,51513487355,11046669243,249721355]
    | 4 => ![585363813149,51513487355,11046669243,249721355]
    | 5 => ![888100506878,77543387789,14326504858,532028409]
    | 7 => vx31
    | 9 => vx31
    | 10 => vx31
    | 12 => vx31
    | 13 => ![760936551040,77543387789,14326504858,532028409]
    | 15 => ![1265409542879,77840270320,14999634755,523990134]
    | 16 => ![1545057033878,118627640135,29978680373,463766449]
    | 17 => ![940742580878,77543387789,14326504858,532028409]
    | 18 => vx31
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt465,rt325,rt308,rt410,rt778,rt0,rt2,rt855,rt2,rt856,rt0,rt857,rt3,rt3,rt858,(189081260,1375175),rt859,rt241,rt242,rt321,rt149,rt150] [rt11,rt11,rt11,rt11,rt11,rt11,rt425,rt425,rt675,rt675,rt388,rt156,rt156,rt156,rt388,rt156,rt156,rt156,rt388,rt156,rt0,rt491,rt491,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt382,rt2,rt136,rt137,rt138,rt191,rt426,(244380174,1026418),rt1,rt523,rt0,rt524,rt1,rt676,rt2,rt525,rt526,(179632213,1453435),rt527,rt99,rt100,rt151,rt57,rt58] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt389,rt389,rt195,rt63,rt63,rt63,rt195,rt63,rt63,rt63,rt195,rt63,rt496,rt277,rt277,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt1,rt225,rt136,rt137,rt138,rt191,rt426,rt2,rt2,rt523,rt1,rt524,rt0,rt676,rt0,rt525,rt526,rt1,rt527,rt99,rt100,rt151,rt57,rt58] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt389,rt389,rt195,rt63,rt63,rt63,rt195,rt63,rt63,rt63,rt195,rt63,rt496,rt277,rt277,rt57,rt58],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt1,rt0,rt0,rt2,rt309,rt1,rt36,rt3,rt1,rt196,rt0,rt677,rt0,rt1,rt0,rt243,(143575960,1848659),rt3,rt176,rt578,rt579,rt114,rt43,rt516] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt68,rt68,rt210,rt35,rt35,rt35,rt210,rt35,rt35,rt35,rt210,rt35,rt0,rt103,rt103,rt43,rt516],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt3,rt0,rt0,rt0,rt0,rt49,rt1,rt183,rt1,rt0,rt196,rt1,rt390,rt2,rt1,rt0,rt243,rt376,rt1,rt176,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt413,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt6,rt0,rt2,rt3,rt0,rt49,rt0,rt183,rt2,rt1,rt196,rt1,rt390,rt1,rt0,rt3,rt243,rt376,rt860,rt176,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt0,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt0,rt2,rt250,rt126,rt49,rt53,rt183,rt0,rt3,rt196,rt2,rt390,rt1,rt0,rt2,rt243,rt376,rt860,rt176,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt1,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt16,rt2,rt3,rt1,rt1,rt49,rt0,rt183,rt2,rt3,rt196,rt2,rt12,rt0,rt16,rt0,rt1,rt376,rt32,rt176,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt3,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt1,rt2,rt312,rt2,rt374,rt53,rt36,rt2,rt1,rt196,rt2,(181410792,1438704),rt1,rt0,rt3,rt243,(128834049,2071896),rt0,rt176,rt580,rt581,rt114,rt43,rt518] [rt5,rt5,rt5,rt5,rt5,rt5,rt427,rt427,rt68,rt68,rt469,rt35,rt35,rt35,rt469,rt35,rt35,rt35,rt469,rt35,rt1,rt103,rt103,rt43,rt518],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt779,rt0,rt1,(107770713,2510684),rt0,(201171996,1275035),rt1,rt0,rt0,(153065658,1728029),rt1,(209139211,1225426),(55586969,4989307),rt861,rt862,(162274587,1622866),(113906128,2364396),(128221943,2083649)] [rt52,rt52,rt52,rt52,rt52,rt52,rt528,rt528,rt678,rt678,rt470,rt211,rt211,rt211,rt470,rt211,rt211,rt211,rt470,rt211,rt3,(114174046,2358008),(114174046,2358008),(113906128,2364396),(128221943,2083649)],
quote90 5328 118626852359 70490037 202924386 1260521 0 0 [rt2,rt0,rt3,rt2,rt2,rt6,rt1,rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt1,(95005509,2861000),rt671,rt672,rt848,rt520,rt521] [rt175,rt175,rt175,rt1,rt175,rt175,rt679,rt679,rt0,rt0,rt0,rt212,rt212,rt212,(176320261,1480866),rt212,rt212,rt212,rt0,rt212,(222237807,1151457),rt850,rt850,rt520,rt521],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt1,(304819187,800630),rt312,rt126,rt1,rt53,rt36,rt2,rt1,rt196,rt0,rt677,rt2,rt1,rt2,rt1,(149678686,1766707),rt680,rt176,rt582,rt583,rt114,rt43,rt522] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt68,rt68,rt210,rt35,rt35,rt35,rt210,rt35,rt35,rt35,rt210,rt35,rt0,rt103,rt103,rt43,rt522],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt2,rt0,rt6,rt2,rt2,rt49,rt53,rt183,rt0,rt2,rt196,(227748952,1120335),rt390,rt0,rt0,rt0,rt243,rt376,rt0,rt176,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt413,rt103,rt103,rt43,rt94],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt16,rt1,rt3,rt16,rt3,rt12,rt0,rt36,rt1,rt0,rt16,rt0,rt16,rt0,rt0,rt1,rt243,(129189512,2065302),rt680,rt176,rt851,rt852,rt114,rt43,rt853] [rt5,rt5,rt5,rt5,rt5,rt5,rt529,rt529,rt68,rt68,rt681,rt35,rt35,rt35,rt681,rt35,rt35,rt35,rt681,rt35,(187960001,1384462),rt103,rt103,rt43,rt853]]
private theorem success : checkAll p_31_31_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_15_0_0 lg mn ≤ 74346850196702728 := by decide +kernel
theorem cert : Cert p_31_31_15_0_0 vx1 74346850196702728 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_15_0_0 74346850196702728 ≤ 77176996570682144 := by decide +kernel
end p_31_31_15_0_0_v

namespace p_31_31_16_0_0_v
private def lg : Ledger := ⟨vx1,vx67,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx28,
vx0,
vx63,
vx51,
![0,7090736881,0,0],
![0,132228758436,0,1556500787],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,685985116019,41789631174,1574219319],
![17256144161001,0,44533613413,0],
![14552685066310,0,0,0],
![0,393184313199,26639827148,0],
![24615451164691,198966336033,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901735,249721277]
    | 3 => ![585363814152,51513468655,11046669634,249721279]
    | 4 => ![585363814152,51513468655,11046669634,249721279]
    | 5 => ![1240277826965,87647904617,15551151741,488401182]
    | 7 => vx15
    | 9 => vx15
    | 10 => vx15
    | 12 => ![1032521267966,87647904617,15947329117,488400276]
    | 13 => vx15
    | 15 => ![1624215850967,87975302052,15812802309,479338827]
    | 16 => ![2162855533965,127391731159,31582782458,255415904]
    | 17 => ![1211761180967,87647904617,15551151741,488401182]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt6,(244389220,1026366),rt2,rt3,rt3,rt407,rt2,(258142397,964640),rt831,rt1,rt1,rt0,rt832,rt0,(164612536,1596168),(182512431,1429580),rt0,rt833,rt316,rt450,(123487787,2174544),rt274,rt248] [rt10,rt10,rt10,rt10,rt10,rt10,rt424,rt424,rt506,rt506,rt384,rt152,rt152,rt152,rt384,rt152,rt152,rt152,rt384,rt152,rt317,rt863,rt863,rt274,rt248],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt1,rt373,rt1,rt383,rt202,rt1,rt576,rt507,rt2,rt1,rt0,rt508,rt0,rt780,rt1,rt2,rt509,rt147,rt246,rt864,rt124,rt101] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt375,rt375,rt192,rt21,rt21,rt21,rt192,rt21,rt21,rt21,rt192,rt21,rt3,rt530,rt530,rt124,rt101],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt3,rt2,rt2,rt0,rt208,rt0,rt202,rt0,rt576,rt507,rt3,rt0,rt2,rt508,rt0,rt780,rt774,rt3,rt509,rt147,rt246,rt864,rt124,rt101] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt375,rt375,rt192,rt21,rt21,rt21,rt192,rt21,rt21,rt21,rt192,rt21,rt187,rt530,rt530,rt124,rt101],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt2,rt2,rt0,rt2,rt70,rt2,rt33,rt1,rt2,rt141,rt2,rt0,rt1,rt3,rt0,rt282,rt2,rt682,rt127,rt661,(88116708,3097859),rt283,rt649,rt650] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,rt62,rt62,rt193,rt22,rt22,rt22,rt193,rt22,rt22,rt22,rt193,rt22,rt836,rt128,rt128,rt649,rt650],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt3,rt2,rt1,rt0,rt0,rt70,rt3,rt33,rt0,rt2,rt141,rt0,rt0,rt2,rt1,rt3,rt282,rt464,rt682,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt2,rt1,rt1,rt2,rt0,rt1,rt33,rt0,rt6,rt141,rt1,rt0,rt0,rt1,rt1,rt282,rt1,rt0,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt2,rt6,rt1,rt0,rt0,rt2,rt33,rt3,rt2,rt141,rt2,rt0,rt2,rt412,rt0,rt282,rt1,rt0,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt3,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt12,rt0,rt1,rt3,rt0,rt32,rt2,rt409,rt0,rt12,rt12,rt0,rt32,rt3,rt12,rt1,rt12,rt32,rt32,rt837,rt88,rt209,(125218661,2141312),rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt511,rt511,rt38,rt13,rt13,rt13,rt16,rt13,rt13,rt13,rt38,rt13,rt102,rt865,rt865,rt55,rt86],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt3,rt41,rt1,rt0,rt0,rt1,rt33,rt2,rt2,rt141,rt0,rt1,rt1,rt412,rt1,rt1,rt0,rt0,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt3,rt128,rt128,rt55,rt86],
quote90 12055 87974514089 4958559494 145071511 1826138 0 0 [rt2,rt0,rt0,rt3,(243273838,1032665),rt3,rt0,(108306813,2497902),rt2,(273981433,908986),(123012061,2183678),rt6,rt0,rt1,(215271127,1190798),rt2,rt3,rt0,rt3,(63448296,4356876),(51347813,5414719),(89664846,3044239),(125066309,2144237),rt866,rt867] [rt391,rt391,rt391,rt391,rt391,rt391,rt868,rt868,rt869,rt869,rt683,rt330,rt330,rt330,rt683,rt330,rt330,rt330,rt683,rt330,rt1,rt870,rt870,rt866,rt867],
quote90 0 127390948846 0 202924386 1260521 0 0 [rt2,rt2,rt3,rt2,rt1,rt1,rt3,rt3,rt1,rt0,rt1,rt1,rt0,rt1,rt2,rt0,rt0,rt2,rt0,rt839,rt662,(91836780,2969013),(142925856,1858449),rt871,rt872] [rt143,rt143,rt143,rt143,rt0,rt143,rt512,rt512,rt1,rt0,rt0,rt154,rt154,rt154,rt3,rt154,rt154,rt154,rt1,rt154,rt0,rt873,rt873,rt871,rt872],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt2,rt2,rt1,rt0,rt0,rt3,rt33,rt0,rt2,rt141,rt0,rt3,rt0,rt2,rt1,rt1,rt0,rt2,rt127,rt663,(88001722,3101842),rt283,rt653,rt654] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,rt62,rt62,rt193,rt22,rt22,rt22,rt193,rt22,rt22,rt22,rt193,rt22,rt3,rt128,rt128,rt653,rt654],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt2,rt1,rt1,rt1,rt3,rt33,rt0,rt6,rt141,rt1,rt1,rt1,rt2,rt1,rt1,rt464,rt2,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt3,rt3,rt3,rt16,rt32,rt0,rt33,rt2,rt3,rt141,rt2,rt12,rt1,rt2,rt0,rt0,rt0,rt1,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86]]
private theorem success : checkAll p_31_31_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_16_0_0 lg mn ≤ 82518146663308738 := by decide +kernel
theorem cert : Cert p_31_31_16_0_0 vx1 82518146663308738 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_16_0_0 82518146663308738 ≤ 85413193911061554 := by decide +kernel
end p_31_31_16_0_0_v

namespace p_31_31_17_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx28,
vx0,
![575806903350,139319495317,8297567832,0],
vx51,
vx0,
![0,0,0,1556500787],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,413834010806,47010285224,1574219319],
![17256144161000,272151105213,39312959362,0],
![14552685066310,0,0,0],
![0,592150649232,26639827148,0],
![24615451164691,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901736,249721277]
    | 3 => ![585363814151,51513468655,11046669635,249721279]
    | 4 => ![585363814151,51513468655,11046669635,249721279]
    | 5 => ![1240277826966,87647904617,15551151742,488401182]
    | 7 => vx16
    | 9 => vx16
    | 10 => vx16
    | 12 => ![1032521267967,87647904617,15947329118,488400276]
    | 13 => vx16
    | 15 => ![1624215861719,87975298412,15812802410,479338827]
    | 16 => ![2162855533966,127391731159,31582782458,300253567]
    | 17 => ![1211761180967,87647904617,15551151742,488401182]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt2,rt1,rt0,rt463,rt2,rt407,rt1,rt6,rt831,rt2,rt0,rt0,rt832,rt0,rt3,(182512431,1429580),rt2,rt833,rt316,rt450,(123487787,2174544),rt274,rt248] [rt10,rt10,rt10,rt10,rt10,rt10,rt424,rt424,rt506,rt506,rt384,rt152,rt152,rt152,rt384,rt152,rt152,rt152,rt384,rt152,rt317,rt863,rt863,rt274,rt248],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt381,rt584,rt1,rt373,rt208,rt383,rt202,rt3,rt576,rt507,rt2,rt0,rt2,rt508,rt1,rt780,rt0,rt0,rt509,rt147,rt246,rt864,rt124,rt101] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt375,rt375,rt192,rt21,rt21,rt21,rt192,rt21,rt21,rt21,rt192,rt21,rt187,rt530,rt530,rt124,rt101],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt804,rt0,rt0,rt1,rt0,rt208,rt0,rt202,rt1,rt576,rt507,rt0,rt1,rt2,rt508,rt0,rt780,rt0,rt1,rt509,rt147,rt246,rt864,rt124,rt101] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt3,rt375,rt192,rt21,rt21,rt21,rt192,rt21,rt21,rt21,rt192,rt21,rt187,rt530,rt530,rt124,rt101],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt3,rt1,rt1,rt0,rt70,rt2,rt33,rt3,rt1,rt141,rt3,rt0,rt2,rt2,rt0,rt282,(216824834,1182024),rt682,rt127,rt661,(88116708,3097859),rt283,rt649,rt650] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,rt62,rt62,rt193,rt22,rt22,rt22,rt193,rt22,rt22,rt22,rt193,rt22,rt836,rt128,rt128,rt649,rt650],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt1,rt3,rt1,rt0,rt70,rt0,rt33,rt1,rt3,rt141,rt0,rt0,rt0,rt2,rt1,rt282,rt0,rt2,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt3,rt128,rt128,rt55,rt86],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt2,rt2,rt1,rt0,rt1,rt2,rt33,rt3,rt2,rt141,rt2,rt0,rt2,rt0,rt1,rt0,rt464,rt682,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt2,rt2,rt0,rt1,rt2,rt33,rt1,rt6,rt141,rt1,rt1,rt6,rt412,rt1,rt282,rt1,rt1,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt0,rt12,rt0,rt2,rt3,rt0,rt409,rt1,rt1,rt12,rt6,rt1,rt2,rt1,rt0,rt3,rt3,rt32,rt837,rt88,rt209,(125218661,2141312),rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt511,rt511,rt32,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt16,rt13,rt102,rt865,rt865,rt55,rt86],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt6,rt1,rt2,rt1,rt1,rt70,rt1,rt33,rt2,rt2,rt141,rt1,(227130601,1123827),rt0,rt412,rt0,rt0,rt464,rt1,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86],
quote90 12055 87974514089 4958559494 145071511 1826138 0 0 [rt0,rt0,rt2,rt3,rt0,rt0,rt0,(108306813,2497902),rt1,rt2,(123012061,2183678),rt2,rt1,rt1,rt0,rt2,rt0,rt2,rt0,(63448296,4356876),(51347813,5414719),(89664846,3044239),(125066309,2144237),rt866,rt867] [rt391,rt391,rt391,rt391,rt391,rt391,rt868,rt868,rt869,rt869,rt683,rt330,rt330,rt330,rt683,rt330,rt330,rt330,rt683,rt330,(163872407,1604620),rt870,rt870,rt866,rt867],
quote90 0 127390948846 0 250671290 990891 0 0 [rt0,rt2,rt3,rt2,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt1,rt2,rt3,rt2,rt0,rt0,rt1,rt1,rt839,rt662,(91836780,2969013),(142925856,1858449),rt871,rt872] [rt143,rt143,rt143,rt143,rt1,rt143,rt512,rt512,rt0,rt2,rt1,rt154,rt154,rt154,rt1,rt154,rt154,rt154,(192694138,1345252),rt154,rt0,rt873,rt873,rt871,rt872],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt6,rt2,rt0,rt0,rt2,rt33,rt2,rt6,rt141,rt0,rt0,rt1,rt412,rt1,rt282,rt0,rt1,rt127,rt663,(88001722,3101842),rt283,rt653,rt654] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,rt62,rt62,rt193,rt22,rt22,rt22,rt193,rt22,rt22,rt22,rt193,rt22,rt3,rt128,rt128,rt653,rt654],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt2,rt2,rt2,rt70,rt3,rt33,rt3,rt2,rt141,rt1,rt0,rt2,rt412,rt0,rt1,rt1,rt682,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt16,rt3,rt12,rt3,rt1,rt3,rt1,rt32,rt0,rt1,rt12,rt0,rt16,rt0,rt2,rt1,rt0,rt464,rt2,rt127,rt88,rt209,rt283,rt55,rt86] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt128,rt128,rt55,rt86]]
private theorem success : checkAll p_31_31_17_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_17_0_0 lg mn ≤ 80564782849535164 := by decide +kernel
theorem cert : Cert p_31_31_17_0_0 vx1 80564782849535164 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_17_0_0 80564782849535164 ≤ 83394929223514580 := by decide +kernel
end p_31_31_17_0_0_v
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

namespace p_31_31_23_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx30,
vx0,
![209493687819,0,4178863577,0],
![325707592397,3183978560,0,0],
vx0,
![0,189637985327,0,2292455108],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3104042759905,648222778762,46141218747,0],
![17256144161001,0,44497826698,815894375],
vx0,
![14552685066310,393184313199,27715456293,0],
vx68] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902488,77543387789,14326504535,532028819]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901781,249721244]
    | 3 => ![585363811771,51513468655,11046669654,249721420]
    | 4 => ![585363811771,51513468655,11046669654,249721420]
    | 5 => ![888100506877,77543387789,14326504535,532028819]
    | 7 => vx52
    | 9 => vx52
    | 10 => vx52
    | 12 => vx52
    | 13 => ![760936716008,77543387789,14326504535,532028819]
    | 15 => ![1265409542879,77840270320,14999634991,523990544]
    | 16 => ![1684838942878,111071024488,27521417571,266205440]
    | 17 => ![940742580877,77543387789,14326504535,532028819]
    | 18 => ![718212124400,77543387789,14326504506,532028819]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,rt6,rt2,rt325,rt308,rt410,rt778,rt1,rt0,(88393362,3088277),rt1,(165000940,1591732),rt0,(154688402,1709498),rt1,(125544203,2135061),(138740808,1921471),rt0,(45592335,6113267),rt316,rt450,(122269634,2197933),rt274,rt248] [rt11,rt11,rt11,rt11,rt11,rt11,rt425,rt425,(103743092,2607712),(103743092,2607712),(91184705,2991598),rt585,rt585,rt585,(91184705,2991598),rt585,rt585,rt585,(91184705,2991598),rt585,rt317,(86027154,3176014),(86027154,3176014),rt274,rt248],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt382,rt225,rt136,rt137,rt138,rt191,rt426,rt1,rt1,(83504421,3278903),rt0,rt3,rt2,(146132757,1810157),rt0,(118600491,2268381),(132878149,2009756),rt3,(43070671,6480702),rt147,rt246,(121184433,2218769),rt124,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt874,rt874,rt684,rt331,rt331,rt331,rt684,rt331,rt331,rt331,rt684,rt331,rt187,rt875,rt875,rt124,rt101],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt3,rt225,rt136,rt137,rt138,rt191,rt426,rt0,rt0,(83504421,3278903),rt0,rt1,rt0,(146132757,1810157),rt2,(118600491,2268381),(132878149,2009756),rt3,(43070671,6480702),rt147,rt246,(121184433,2218769),rt124,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt874,rt874,rt684,rt331,rt331,rt331,rt684,rt331,rt331,rt331,rt684,rt331,rt187,rt875,rt875,rt124,rt101],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt1,rt6,rt1,rt2,rt309,rt0,rt36,rt1,rt0,rt471,rt3,rt685,rt1,rt876,rt0,rt531,rt1,rt0,rt472,rt813,(87836646,3107559),rt473,rt686,rt428] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt251,rt251,rt177,rt157,rt157,rt157,rt177,rt157,rt157,rt157,rt177,rt157,(148955198,1774969),rt52,rt52,rt686,rt428],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt0,rt1,rt3,rt2,rt49,rt0,rt183,rt0,rt0,rt471,rt3,rt685,rt1,rt3,rt2,rt531,(145306445,1822600),rt0,rt472,rt226,rt310,rt473,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt251,rt251,rt177,rt117,rt117,rt117,rt177,rt117,rt117,rt117,rt177,rt117,rt280,rt52,rt52,rt29,rt72],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt1,rt0,rt0,rt0,rt49,rt53,rt183,rt1,rt2,rt471,rt2,rt685,rt1,rt876,rt0,rt531,(145306445,1822600),rt0,rt472,rt226,rt310,rt473,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt251,rt251,rt177,rt117,rt117,rt117,rt177,rt117,rt117,rt117,rt177,rt117,rt280,rt52,rt52,rt29,rt72],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt0,rt6,rt2,rt126,rt49,rt53,rt183,rt2,rt0,rt471,rt0,rt0,rt0,rt3,rt1,rt531,rt3,rt0,rt472,rt226,rt310,rt473,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt251,rt251,rt177,rt117,rt117,rt117,rt177,rt117,rt117,rt117,rt177,rt117,rt280,rt52,rt52,rt29,rt72],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt3,rt0,rt0,rt0,rt0,rt12,rt1,rt183,rt0,rt12,rt471,rt0,rt16,rt1,rt16,rt1,rt12,rt12,rt1,rt472,rt226,rt310,rt473,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt251,rt251,rt177,rt117,rt117,rt117,rt177,rt117,rt117,rt117,rt177,rt117,rt280,rt52,rt52,rt29,rt72],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt1,rt1,(304131313,803047),rt2,rt2,rt374,rt53,rt36,rt1,rt0,rt471,rt0,rt685,rt0,rt1,rt0,rt531,(150259427,1760075),(183221411,1423708),rt472,rt815,(87323889,3125319),rt473,rt532,rt429] [rt5,rt5,rt5,rt5,rt5,rt5,rt427,rt427,rt251,rt251,rt177,rt157,rt157,rt157,rt177,rt157,rt157,rt157,rt177,rt157,rt3,rt52,rt52,rt532,rt429],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt779,rt1,rt0,(97849450,2778559),rt1,rt0,rt0,rt3,rt3,(138974589,1917950),rt0,rt0,(50469686,5509598),(50563438,5499469),(89358054,3054865),(124368607,2157633),rt877,rt533] [rt52,rt52,rt52,rt52,rt52,rt52,rt528,rt528,(114841255,2342100),(114841255,2342100),(100939407,2688986),rt586,rt586,rt586,(100939407,2688986),rt586,rt586,rt586,(100939407,2688986),rt586,rt1,(87503962,3119082),(87152531,3131254),rt877,rt533],
quote90 12055 111070239516 537426023 202924386 1260521 0 0 [rt1,rt2,rt1,rt0,rt2,rt2,rt0,rt1,rt2,rt1,(161736096,1629016),rt0,rt0,rt1,rt2,rt2,rt0,rt0,rt0,(83421745,3282274),rt821,(91049302,2996288),(138549561,1924351),(110544228,2444554),(125760413,2130910)] [rt227,rt227,rt227,rt227,rt227,rt227,rt878,rt878,rt1,rt0,(166843526,1570691),rt587,rt587,rt587,(166843526,1570691),rt587,rt587,rt587,rt1,rt587,rt0,(97481478,2789226),(97481478,2789226),(110544228,2444554),(125760413,2130910)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt1,rt2,rt0,rt312,rt126,rt3,rt53,rt36,rt0,rt0,rt471,rt1,rt685,rt0,rt876,rt0,rt531,rt1,(183221411,1423708),rt472,rt825,(88048913,3100207),rt473,rt534,rt430] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt251,rt251,rt177,rt157,rt157,rt157,rt177,rt157,rt157,rt157,rt177,rt157,rt1,rt52,rt52,rt534,rt430],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt2,rt2,rt250,rt126,rt49,rt53,rt183,rt3,rt1,rt471,rt2,rt685,rt1,rt876,rt0,rt531,(145306445,1822600),rt1,rt472,rt226,rt310,rt473,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt251,rt251,rt177,rt117,rt117,rt117,rt177,rt117,rt117,rt117,rt177,rt117,rt3,rt52,rt52,rt29,rt72],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt3,rt3,rt12,rt1,rt12,(133566916,1999384),rt0,rt36,rt0,rt2,rt471,rt0,rt3,rt1,rt1,rt3,rt531,rt1,(183221411,1423708),rt472,(45394296,6141300),(87336253,3124891),rt473,rt687,rt688] [rt5,rt5,rt5,rt5,rt5,rt5,rt529,rt529,rt251,rt251,rt177,rt157,rt157,rt157,rt177,rt157,rt157,rt157,rt177,rt157,(144872237,1829139),rt52,rt52,rt687,rt688]]
private theorem success : checkAll p_31_31_23_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_23_0_0 lg mn ≤ 74688996559597875 := by decide +kernel
theorem cert : Cert p_31_31_23_0_0 vx1 74688996559597875 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_23_0_0 74688996559597875 ≤ 77519142933577291 := by decide +kernel
end p_31_31_23_0_0_v

namespace p_31_31_27_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx64,
vx0,
![328250861233,0,9570285972,0],
![51578733047,0,0,0],
vx0,
![0,91660976449,0,1404010669],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2987500060239,743993768161,63499286211,0],
![16907999857001,0,47725568643,844719601],
![15021219562311,0,0,0],
![0,377368402134,1738224489,0],
vx68] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902487,77543387789,14326504401,532028191]
  | some i => match i.val with
    | 1 => ![635935335963,51513247379,12004901705,249721244]
    | 3 => vx14
    | 4 => vx14
    | 5 => ![888100506876,77543387789,14326504401,532028191]
    | 7 => vx32
    | 9 => vx32
    | 10 => vx32
    | 12 => vx32
    | 13 => ![760936716007,77543387789,14326504401,532028191]
    | 15 => ![1265409542879,77840270320,14999634798,523989871]
    | 16 => ![1598470860397,115683300294,29039704667,453614491]
    | 17 => ![940742580876,77543387789,14326504401,532028191]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,rt6,rt465,rt325,rt308,rt410,rt572,rt2,rt6,rt841,rt2,rt1,rt0,rt842,rt0,(164612481,1596168),rt843,rt0,rt844,rt241,rt242,(151688922,1743750),rt274,rt248] [rt11,rt11,rt11,rt11,rt11,rt11,rt664,rt664,rt775,rt775,rt385,rt155,rt155,rt155,rt385,rt155,rt155,rt155,rt385,rt155,rt0,rt689,rt689,rt274,rt248],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [(274485910,907213),rt2,rt225,rt136,rt137,rt138,rt191,rt326,rt0,rt2,rt513,rt0,rt1,rt0,rt514,rt0,rt665,rt577,rt1,rt515,rt99,rt100,rt690,rt124,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt18,rt18,rt386,rt386,rt194,rt21,rt21,rt21,rt194,rt21,rt21,rt21,rt194,rt21,rt0,rt392,rt392,rt124,rt101],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt2,rt136,rt137,rt138,rt191,rt326,rt3,rt776,rt513,rt0,rt3,rt2,rt514,rt3,rt665,rt577,rt0,rt515,rt99,rt100,rt690,rt124,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt18,rt18,rt386,rt386,rt194,rt21,rt21,rt21,rt194,rt21,rt21,rt21,rt194,rt21,rt0,rt392,rt392,rt124,rt101],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt1,rt0,rt2,rt0,rt1,rt309,rt1,rt36,rt0,rt1,rt181,rt1,rt1,rt0,rt0,rt0,rt0,(164555304,1596821),rt2,rt174,rt578,rt579,rt184,rt686,rt428] [rt5,rt5,rt5,rt5,rt5,rt5,rt666,rt666,rt73,rt73,rt467,rt34,rt34,rt34,rt467,rt34,rt34,rt34,rt467,rt34,rt0,rt29,rt29,rt686,rt428],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt1,rt2,rt0,rt2,rt49,rt53,rt36,rt1,rt0,rt181,rt1,rt2,rt1,rt0,rt1,rt466,rt387,(233476439,1087992),rt174,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt3,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt0,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt2,rt2,rt250,rt126,rt12,rt53,rt36,rt0,(271554390,917514),rt181,rt1,rt3,rt1,rt2,rt0,rt0,rt3,rt2,rt174,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt413,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt2,rt3,rt2,rt49,rt53,rt36,rt0,rt2,rt181,rt2,rt1,rt2,rt2,rt0,rt0,rt3,rt1,rt174,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt413,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt3,(247659351,1007900),rt3,rt1,rt2,rt16,rt0,rt36,rt0,rt12,rt32,rt0,rt16,rt0,rt16,rt0,rt1,rt12,rt12,rt174,rt115,rt116,rt1,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt0,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt1,rt6,rt2,rt126,rt374,rt53,rt36,rt2,rt6,rt181,rt1,rt1,rt2,rt2,rt1,rt1,rt1,rt2,rt174,rt580,rt581,rt184,rt532,rt429] [rt5,rt5,rt5,rt5,rt5,rt5,rt667,rt667,rt3,rt73,rt519,rt34,rt34,rt34,rt519,rt34,rt34,rt34,rt519,rt34,(187825436,1385576),rt29,rt29,rt532,rt429],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt2,rt1,rt2,rt2,rt0,rt1,rt0,rt779,rt2,rt2,(125356707,2138661),rt3,rt1,rt2,rt0,rt0,rt1,rt2,rt0,(64657640,4271738),rt861,rt862,(153787895,1719781),rt877,rt533] [rt52,rt52,rt52,rt52,rt52,rt52,(78945368,3474542),(78945368,3474542),(147125222,1795866),(147125222,1795866),(123966005,2165363),rt588,rt588,rt588,(123966005,2165363),rt588,rt588,rt588,(123966005,2165363),rt588,rt2,rt879,rt691,rt877,rt533],
quote90 9099 115682516565 205546975 202924386 1260521 0 0 [rt0,rt2,rt16,rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt0,rt3,rt1,rt1,rt1,rt1,rt2,rt2,(101605191,2669686),(52755922,5264060),(88811791,3073785),(169688314,1538204),(110287112,2450685),(125584510,2134287)] [rt781,rt781,rt0,rt781,rt781,rt781,(120739264,2227316),(120739264,2227316),rt2,rt1,rt1,rt589,rt589,rt589,rt1,rt589,rt589,rt589,rt1,rt589,(224581960,1138219),(119390258,2253217),(119390258,2253217),(110287112,2450685),(125584510,2134287)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt6,rt312,rt126,rt3,rt53,rt36,rt3,rt2,rt181,rt1,rt2,rt0,rt517,rt2,rt0,(170658030,1527763),rt0,rt174,rt582,rt583,rt184,rt534,rt430] [rt5,rt5,rt5,rt5,rt5,rt5,rt673,rt673,rt73,rt3,rt468,rt34,rt34,rt34,rt468,rt34,rt34,rt34,rt468,rt34,rt0,rt29,rt29,rt534,rt430],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt2,rt250,rt126,rt49,rt53,rt36,rt6,rt2,rt181,rt1,rt2,rt2,rt2,rt0,rt466,rt387,rt2,rt174,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt0,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt16,rt16,rt32,rt3,rt32,rt12,rt0,rt36,rt1,rt0,rt181,rt1,rt32,rt0,rt3,rt0,rt0,(150168855,1761109),rt0,rt174,rt851,rt852,rt1,rt687,rt688] [rt5,rt5,rt5,rt5,rt5,rt5,rt854,rt854,rt73,rt73,rt674,rt34,rt34,rt34,rt674,rt34,rt34,rt34,rt674,rt34,rt3,rt29,rt29,rt687,rt688]]
private theorem success : checkAll p_31_31_27_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_27_0_0 lg mn ≤ 74187505334040738 := by decide +kernel
theorem cert : Cert p_31_31_27_0_0 vx1 74187505334040738 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_27_0_0 74187505334040738 ≤ 77017651708020154 := by decide +kernel
end p_31_31_27_0_0_v

namespace p_31_31_30_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx30,
vx0,
![306978237572,0,6123431161,0],
![0,125007040666,0,0],
![43407730638,0,0,0],
![0,0,0,1944230933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,60354108867,380380508],
![16907999857001,270653930373,54317600798,0],
vx0,
![15021219562310,565710591666,1738224489,0],
![24615451164691,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834087208879,77543387789,14326504535,532028191]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901705,249721244]
    | 3 => ![585363813149,51513487354,11046669243,249721355]
    | 4 => ![585363813149,51513487354,11046669243,249721355]
    | 5 => ![888100506877,77543387789,14326504535,532028191]
    | 7 => vx8
    | 9 => vx8
    | 10 => vx8
    | 12 => vx8
    | 13 => ![760936716008,77543387789,14326504535,532028191]
    | 15 => ![1265409542879,77840270320,14999634669,523989871]
    | 16 => ![1545057033877,118627640135,29978679873,458372196]
    | 17 => ![940742580877,77543387789,14326504535,532028191]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt465,rt325,rt308,rt410,rt778,rt1,rt1,rt855,rt3,rt856,rt0,rt857,rt3,(139635272,1908001),rt858,rt0,rt859,rt241,rt242,(151688922,1743750),rt274,rt248] [rt11,rt11,rt11,rt11,rt11,rt11,rt425,rt425,rt675,rt675,rt388,rt156,rt156,rt156,rt388,rt156,rt156,rt156,rt388,rt156,rt845,rt689,rt689,rt274,rt248],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt382,rt2,rt136,rt137,rt138,rt191,rt426,rt0,rt3,rt523,rt0,rt524,rt2,rt1,rt3,rt525,rt526,rt1,rt527,rt99,rt100,rt690,rt124,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt389,rt389,rt195,rt63,rt63,rt63,rt195,rt63,rt63,rt63,rt195,rt63,rt0,rt392,rt392,rt124,rt101],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt225,rt136,rt137,rt138,rt191,rt426,rt0,rt0,rt523,rt0,rt524,rt1,rt676,rt3,rt525,rt526,rt0,rt527,rt99,rt100,rt690,rt124,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt389,rt389,rt195,rt63,rt63,rt63,rt195,rt63,rt63,rt63,rt195,rt63,rt0,rt392,rt392,rt124,rt101],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt1,rt2,rt0,rt1,rt309,rt53,rt36,rt0,rt1,rt196,rt0,rt677,rt2,rt0,rt3,rt243,(143575960,1848659),rt680,rt176,rt578,rt579,rt184,rt686,rt428] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt68,rt68,rt210,rt35,rt35,rt35,rt210,rt35,rt35,rt35,rt210,rt35,rt1,rt29,rt29,rt686,rt428],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt2,rt1,rt0,rt3,rt49,rt3,rt183,rt0,rt2,rt196,rt0,rt390,rt0,rt0,rt0,rt243,rt376,rt860,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt0,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt0,rt0,rt0,rt49,rt53,rt183,rt0,rt1,rt196,rt2,rt390,rt0,rt0,rt2,rt243,rt376,rt0,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt3,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt6,rt2,rt126,rt49,rt53,rt183,rt2,rt0,rt196,rt0,rt390,rt1,rt1,rt2,rt243,rt376,rt860,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt413,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt3,rt2,rt1,rt1,rt0,rt49,rt3,rt183,rt0,rt32,rt196,rt1,rt3,rt1,rt12,rt2,rt12,rt12,rt3,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt0,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt1,rt2,rt2,rt2,rt374,rt53,rt36,rt0,rt1,rt196,rt2,(181410792,1438704),rt0,rt1,rt2,rt1,(128834049,2071896),rt680,rt176,rt580,rt581,rt184,rt532,rt429] [rt5,rt5,rt5,rt5,rt5,rt5,rt427,rt427,rt68,rt68,rt469,rt35,rt35,rt35,rt469,rt35,rt35,rt35,rt469,rt35,rt0,rt29,rt29,rt532,rt429],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt2,rt0,rt0,rt0,rt1,rt0,rt2,rt779,rt0,rt2,(107770713,2510684),rt1,(201171996,1275035),rt0,rt0,rt0,(153065658,1728029),rt1,rt3,(55586969,4989307),rt861,rt862,(153787895,1719781),rt691,rt533] [rt52,rt52,rt52,rt52,rt52,rt52,rt528,rt528,rt678,rt678,rt470,rt211,rt211,rt211,rt470,rt211,rt211,rt211,rt470,rt211,rt0,rt879,rt879,rt691,rt533],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt2,rt3,rt6,rt6,rt41,rt0,rt6,rt1,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt0,rt0,rt2,rt2,(95005509,2861000),rt671,rt672,(170751706,1526987),rt880,rt881] [rt175,rt175,rt175,rt175,rt0,rt3,rt679,rt679,rt0,rt2,rt0,rt212,rt212,rt212,(176320261,1480866),rt212,rt212,rt212,rt1,rt212,(222237807,1151457),rt882,rt882,rt880,rt881],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt1,rt0,rt1,rt2,rt411,rt1,rt36,rt0,rt0,rt196,rt0,rt677,rt0,rt0,rt0,rt243,(149678686,1766707),rt0,rt176,rt582,rt583,rt184,rt534,rt430] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt68,rt68,rt210,rt35,rt35,rt35,rt210,rt35,rt35,rt35,rt210,rt35,rt0,rt29,rt29,rt534,rt430],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt2,rt6,rt250,rt126,rt49,rt53,rt183,rt1,rt2,rt196,rt0,rt390,rt0,rt1,rt1,rt243,rt376,rt0,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt413,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 6087537359 111958008 2410846 0 0 [rt3,rt12,rt12,rt32,rt32,rt12,rt1,rt36,rt2,rt0,rt16,rt2,rt16,rt1,rt0,rt1,rt243,(137314297,1942952),rt0,rt176,(44875680,6214712),(85729599,3188150),rt184,rt29,(124027721,2164178)] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt68,rt68,rt210,rt35,rt35,rt35,rt210,rt35,rt35,rt35,rt210,rt35,rt0,rt29,rt29,rt29,(124027721,2164178)]]
private theorem success : checkAll p_31_31_30_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_30_0_0 lg mn ≤ 75825180661730590 := by decide +kernel
theorem cert : Cert p_31_31_30_0_0 vx1 75825180661730590 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_30_0_0 75825180661730590 ≤ 78720227909483406 := by decide +kernel
end p_31_31_30_0_0_v

namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨vx1,![25641829912,23328747909,1141339892,379893564],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx30,
vx0,
![350385968210,0,6123431161,0],
![0,7293023247,0,0],
vx0,
![0,117714017420,0,1944230933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,461199682675,63488386589,0],
![16907999857001,270653930373,51183323077,380380508],
vx58,
![0,377368402134,1738224489,0],
vx68] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902488,77543387789,14326504535,532028191]
  | some i => match i.val with
    | 1 => ![635935335965,51513247379,12004901704,249721244]
    | 3 => ![585363813150,51513487353,11046669243,249721355]
    | 4 => ![585363813150,51513487353,11046669243,249721355]
    | 5 => ![888100506877,77543387789,14326504535,532028191]
    | 7 => vx8
    | 9 => vx8
    | 10 => vx8
    | 12 => vx8
    | 13 => ![760936716008,77543387789,14326504535,532028191]
    | 15 => ![1265409542879,77840270320,14999634669,523989871]
    | 16 => ![1545057033877,118627640135,29978679873,458372196]
    | 17 => ![940742580877,77543387789,14326504535,532028191]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt2,rt2,rt325,rt308,rt410,rt778,rt0,rt1,rt855,rt0,rt856,rt2,rt857,rt2,(139635272,1908001),rt858,(189081260,1375175),rt859,rt241,rt242,(151688922,1743750),rt274,rt248] [rt11,rt11,rt11,rt11,rt11,rt11,rt425,rt425,rt675,rt675,rt388,rt156,rt156,rt156,rt388,rt156,rt156,rt156,rt388,rt156,rt0,rt689,rt689,rt274,rt248],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt382,rt225,rt136,rt137,rt138,rt191,rt426,rt2,rt0,rt523,rt0,rt524,rt2,rt676,rt2,rt525,rt526,rt1,rt527,rt99,rt100,rt690,rt124,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt389,rt389,rt195,rt63,rt63,rt63,rt195,rt63,rt63,rt63,rt195,rt63,rt1,rt392,rt392,rt124,rt101],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [(274485910,907213),rt3,rt225,rt136,rt137,rt138,rt191,rt426,rt1,rt1,rt523,rt3,rt524,rt3,rt676,rt2,rt525,rt526,rt0,rt527,rt99,rt100,rt690,rt124,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt389,rt389,rt195,rt63,rt63,rt63,rt195,rt63,rt63,rt63,rt195,rt63,rt0,rt392,rt392,rt124,rt101],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt3,rt0,rt0,rt1,rt309,rt0,rt36,rt0,rt1,rt196,rt1,rt677,rt1,(182588675,1428949),rt0,rt243,(143575960,1848659),rt680,rt176,rt578,rt579,rt184,rt29,rt428] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt68,rt68,rt210,rt35,rt35,rt35,rt210,rt35,rt35,rt35,rt210,rt35,(193406219,1339354),rt29,rt29,rt29,rt428],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt2,rt1,rt2,rt1,rt49,rt1,rt183,rt3,rt2,rt196,rt2,rt390,rt0,rt0,rt1,rt243,rt376,rt1,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt413,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt0,rt2,rt3,rt49,rt3,rt183,rt0,rt0,rt196,rt1,rt390,rt2,rt1,rt0,rt243,rt376,rt0,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt0,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt1,rt6,rt250,rt126,rt49,rt53,rt183,rt2,rt0,rt196,rt1,rt390,rt2,rt3,rt1,rt243,rt376,rt0,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt0,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt12,rt0,rt12,rt0,rt0,rt49,rt53,rt183,rt0,rt3,rt196,rt3,rt16,rt1,rt12,rt0,rt12,rt12,rt12,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt0,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt2,(304131313,803047),rt312,rt2,rt374,rt0,rt36,rt0,rt1,rt196,rt0,(181410792,1438704),rt1,rt3,rt0,rt1,(128834049,2071896),rt680,rt176,rt580,rt581,rt184,rt532,rt429] [rt5,rt5,rt5,rt5,rt5,rt5,rt427,rt427,rt68,rt68,rt469,rt35,rt35,rt35,rt469,rt35,rt35,rt35,rt469,rt35,(187825436,1385576),rt29,rt29,rt532,rt429],
quote90 12055 77839484370 5445641824 137611257 1938481 0 0 [rt0,rt1,rt2,rt0,rt1,rt0,rt1,rt779,rt1,rt0,(107770713,2510684),rt1,(201171996,1275035),rt0,rt3,rt2,(153065658,1728029),(187316887,1389788),rt3,(55586969,4989307),rt861,rt862,(153787895,1719781),rt691,rt533] [rt52,rt52,rt52,rt52,rt52,rt52,rt528,rt528,rt678,rt678,rt470,rt211,rt211,rt211,rt470,rt211,rt211,rt211,rt470,rt211,rt0,rt879,rt691,rt691,rt533],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt2,rt2,rt2,rt2,rt6,rt2,rt6,rt1,rt2,rt1,rt0,rt2,rt6,rt0,rt1,rt2,rt0,rt1,rt2,(95005509,2861000),rt671,rt672,(170751706,1526987),rt880,rt881] [rt175,rt175,rt175,rt175,rt175,rt0,rt679,rt679,rt1,rt0,rt0,rt212,rt212,rt212,rt1,rt212,rt212,rt212,rt1,rt212,rt2,rt882,rt882,rt880,rt881],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt2,rt3,rt0,rt411,rt0,rt36,rt0,rt0,rt196,rt0,rt677,rt0,(182588675,1428949),rt0,rt243,(149678686,1766707),rt1,rt176,rt582,rt583,rt184,rt534,rt430] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt68,rt68,rt210,rt35,rt35,rt35,rt210,rt35,rt35,rt35,rt210,rt35,rt0,rt29,rt29,rt534,rt430],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt1,rt6,rt2,rt126,rt49,rt53,rt183,rt1,rt2,rt196,rt2,rt390,rt1,rt1,rt2,rt1,rt376,rt0,rt176,rt115,rt116,rt184,rt29,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt68,rt68,rt85,rt28,rt28,rt28,rt85,rt28,rt28,rt28,rt85,rt28,rt413,rt29,rt29,rt29,rt72],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt1,rt16,rt3,rt0,rt32,(133566916,1999384),rt53,rt36,rt0,rt2,rt52,rt1,rt1,rt0,rt0,rt0,rt3,(129189512,2065302),rt0,rt176,rt851,rt852,rt184,rt687,rt688] [rt5,rt5,rt5,rt5,rt5,rt5,rt529,rt529,rt68,rt68,rt681,rt35,rt35,rt35,rt681,rt35,rt35,rt35,rt681,rt35,rt1,rt29,rt29,rt687,rt688]]
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg mn ≤ 73630203569881647 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 vx1 73630203569881647 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_31_0_0 73630203569881647 ≤ 76460349943861063 := by decide +kernel
end p_31_31_31_0_0_v

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨vx1,![25641829912,23328747909,1141339892,379893564],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx30,
vx0,
![374238755131,184998468757,4981940504,0],
vx0,
vx0,
![217203815675,0,0,2140025733],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3047801469316,383895168678,50098066344,0],
![17256144161000,272151105213,73456820157,0],
vx0,
![16624797967360,581526502732,1738200335,0],
![24732343923640,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902488,77543387789,14326504446,532028454]
  | some i => match i.val with
    | 1 => ![635935335966,51513247379,12004901708,249721244]
    | 3 => ![585363817526,51513468656,11046669334,249721315]
    | 4 => ![585363817526,51513468656,11046669334,249721315]
    | 5 => ![888100506878,77543387789,14326504446,532028454]
    | 7 => vx53
    | 9 => vx53
    | 10 => vx53
    | 12 => ![718212124400,77543387789,14326504446,532028454]
    | 13 => ![760936716008,77543387789,14326504446,532028454]
    | 15 => ![1266441862878,78221676128,14968968566,516709924]
    | 16 => ![1684838942878,111071024488,27521417346,454892389]
    | 17 => ![940742580878,77543387789,14326504446,532028454]
    | 18 => vx53
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt2,rt325,rt308,rt410,rt778,rt2,rt0,(92490693,2946365),rt3,rt0,rt0,(161858732,1627615),rt0,(131363601,2032563),(145260782,1823288),(179486895,1454639),(47705695,5836103),rt316,rt450,(160456404,1643629),rt486,rt379] [rt11,rt11,rt11,rt11,rt11,rt11,rt425,rt425,(108551936,2492057),(108551936,2492057),(95411426,2849233),rt590,rt590,rt590,(95411426,2849233),rt590,rt590,rt590,(95411426,2849233),rt590,rt317,rt811,rt811,rt486,rt379],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt382,rt2,rt136,rt137,rt138,rt191,rt426,rt2,rt0,(87601753,3115695),rt1,(163523270,1608607),rt0,(153303086,1725317),rt2,(124419889,2156648),(139398122,1911572),rt1,(45184032,6171064),rt147,rt246,rt812,rt272,rt186] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt883,rt883,rt692,rt332,rt332,rt332,rt692,rt332,rt332,rt332,rt692,rt332,rt187,rt498,rt498,rt272,rt186],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt225,rt136,rt137,rt138,rt191,rt426,rt0,rt1,(87601753,3115695),rt2,rt3,rt2,(153303086,1725317),rt3,(124419889,2156648),(139398122,1911572),(169999447,1534651),(45184032,6171064),rt147,rt246,rt812,rt272,rt186] [rt11,rt11,rt11,rt11,rt11,rt11,rt230,rt230,rt883,rt883,rt692,rt332,rt332,rt332,rt692,rt332,rt332,rt332,rt692,rt332,rt187,rt498,rt498,rt272,rt186],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt0,rt1,rt0,rt0,rt309,rt53,rt36,rt1,rt0,rt474,rt2,rt884,rt2,rt3,rt0,rt475,rt1,rt1,rt476,rt813,(87836646,3107559),rt268,rt814,rt656] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt252,rt252,rt178,rt158,rt158,rt158,rt178,rt158,rt158,rt158,rt178,rt158,rt1,rt60,rt60,rt814,rt656],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt0,rt0,rt2,rt1,rt49,rt53,rt183,rt0,rt1,rt474,rt0,rt884,rt1,rt0,rt0,rt475,rt1,(191172667,1357853),rt476,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt252,rt252,rt178,rt118,rt118,rt118,rt178,rt118,rt118,rt118,rt178,rt118,rt280,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt3,rt0,rt6,rt2,rt126,rt49,rt53,rt183,rt0,rt1,rt474,rt0,rt0,rt0,(172396794,1513362),rt1,rt475,(151826418,1742180),rt0,rt476,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt252,rt252,rt178,rt118,rt118,rt118,rt178,rt118,rt118,rt118,rt178,rt118,rt280,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt0,rt6,rt2,rt1,rt49,rt53,rt183,rt0,rt1,rt474,rt0,rt884,rt0,rt0,rt2,rt475,(151826418,1742180),rt0,rt476,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt252,rt252,rt178,rt118,rt118,rt118,rt178,rt118,rt118,rt118,rt178,rt118,rt280,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt12,rt0,rt12,rt2,rt3,rt12,rt0,rt183,rt3,rt3,rt474,rt2,rt12,rt2,rt12,rt1,rt475,rt3,rt3,rt476,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt252,rt252,rt178,rt118,rt118,rt118,rt178,rt118,rt118,rt118,rt178,rt118,rt3,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt3,rt1,rt6,rt312,rt126,rt374,rt53,rt36,rt2,rt1,rt474,rt0,rt884,rt0,rt3,rt0,rt475,rt3,(191172667,1357853),rt476,rt815,(87323889,3125319),rt268,rt816,rt657] [rt5,rt5,rt5,rt5,rt5,rt5,rt427,rt427,rt252,rt252,rt178,rt158,rt158,rt158,rt178,rt158,rt158,rt158,rt178,rt158,(144771355,1830658),rt60,rt60,rt816,rt657],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt1,rt1,rt2,rt2,rt1,rt0,(210830496,1215875),rt773,rt2,rt0,(101790321,2664320),rt0,rt1,rt0,(178133081,1465852),rt1,(144571769,1833663),rt3,rt0,(52502346,5289975),(50574079,5498319),(89362217,3054721),(162520647,1620056),rt817,rt818] [rt140,rt140,rt140,rt140,rt140,rt140,(78783987,3482197),(78783987,3482197),(119466470,2251754),(119466470,2251754),(105004727,2576634),rt591,rt591,rt591,(105004727,2576634),rt591,rt591,rt591,(105004727,2576634),rt591,(161403098,1632818),rt820,rt820,rt817,rt818],
quote90 12055 111070239516 537426023 226152863 1129348 0 0 [rt2,rt1,rt3,rt0,rt1,rt0,rt2,rt1,rt0,rt0,rt3,rt3,rt2,rt0,rt0,rt0,rt1,rt2,rt2,(85535106,3196082),rt821,(91049302,2996288),(176736331,1477420),rt822,rt823] [rt227,rt227,rt227,rt3,rt227,rt227,rt878,rt878,rt0,rt0,rt0,rt592,rt592,rt592,rt0,rt592,rt592,rt592,rt0,rt592,rt1,rt824,rt824,rt822,rt823],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt2,rt0,rt6,rt312,rt0,rt1,rt53,rt36,rt0,rt0,rt474,rt0,rt0,rt2,rt0,rt1,rt475,rt0,rt1,rt476,rt825,(88048913,3100207),rt268,rt826,rt658] [rt5,rt5,rt5,rt5,rt5,rt5,rt203,rt203,rt252,rt252,rt178,rt158,rt158,rt158,rt178,rt158,rt158,rt158,rt178,rt158,rt1,rt60,rt60,rt826,rt658],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt1,rt0,rt6,rt2,rt126,rt49,rt53,rt183,rt2,rt0,rt474,rt0,rt3,rt0,rt0,rt1,rt475,rt1,rt1,rt476,rt226,rt310,rt268,rt60,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt71,rt71,rt252,rt252,rt178,rt118,rt118,rt118,rt178,rt118,rt118,rt118,rt178,rt118,rt280,rt60,rt60,rt60,rt139],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt3,rt3,rt52,rt3,rt16,rt16,rt1,rt36,rt1,rt0,rt474,rt0,rt3,rt1,rt0,rt0,rt475,rt3,rt1,rt476,(45394296,6141300),(87336253,3124891),rt268,rt827,rt828] [rt5,rt5,rt5,rt5,rt5,rt5,rt529,rt529,rt252,rt252,rt178,rt158,rt158,rt158,rt178,rt158,rt158,rt158,rt178,rt158,(144872237,1829139),rt60,rt60,rt827,rt828]]
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg mn ≤ 75699812941582454 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 vx1 75699812941582454 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_31_7_0_0 75699812941582454 ≤ 78529959315561870 := by decide +kernel
end p_31_31_7_0_0_v

namespace p_31_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx26,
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
![2355132335189,370566608360,33983688363,0],
![17780971077001,272439444732,89408615868,738427791],
vx69,
![0,611004224314,1572088163,0],
![24830758742341,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => vx59
    | 3 => ![585363824751,51513383226,11046669505,249721296]
    | 4 => ![585363824751,51513383226,11046669505,249721296]
    | 5 => ![1240277826965,87647904617,15551151621,488401361]
    | 7 => vx17
    | 9 => vx17
    | 10 => vx17
    | 12 => ![1032521267966,87647904617,15947328981,488401361]
    | 13 => vx17
    | 15 => ![1624141257967,87830933696,15815019417,483334926]
    | 16 => ![2271035267608,121684695154,29681063397,399557401]
    | 17 => ![1211761180967,87647904617,15551151621,488401361]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt6,rt3,rt2,rt463,rt0,rt407,rt6,rt0,rt885,rt6,rt0,rt41,rt0,rt1,(180993739,1442159),rt2,rt0,rt886,rt593,(89621676,3045734),(168028744,1557156),rt693,rt431] [rt10,rt10,rt10,rt10,rt10,rt10,rt421,rt421,rt887,rt887,rt393,rt159,rt159,rt159,rt393,rt159,rt159,rt159,rt393,rt159,rt594,rt888,rt888,rt693,rt431],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt804,rt381,rt6,rt2,rt373,rt1,rt383,rt202,rt2,rt2,rt535,rt6,rt1,rt2,rt3,rt2,(174050027,1499669),rt2,rt0,rt536,rt333,rt694,rt889,rt160,rt231] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt537,rt537,rt197,rt17,rt17,rt17,rt197,rt17,rt17,rt17,rt197,rt17,rt334,rt538,rt538,rt160,rt231],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt1,rt6,rt3,rt0,rt1,rt0,rt202,rt2,rt2,rt535,rt6,rt3,rt2,rt1,rt1,rt0,rt0,rt2,rt536,rt333,rt694,rt889,rt160,rt231] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt537,rt537,rt197,rt17,rt17,rt17,rt197,rt17,rt17,rt17,rt197,rt17,rt334,rt538,rt538,rt160,rt231],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt2,rt0,rt0,rt1,rt70,rt3,rt33,rt0,rt3,rt377,rt2,rt0,rt2,rt2,rt0,rt539,rt6,rt6,rt284,(48878179,5694954),(90815138,3004398),rt285,rt890,rt891] [rt4,rt4,rt4,rt4,rt4,rt4,rt422,rt422,rt146,rt146,rt695,rt89,rt89,rt89,rt695,rt89,rt89,rt89,rt695,rt89,(128654712,2075339),rt54,rt54,rt890,rt891],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt3,rt0,rt1,rt1,rt70,rt0,rt33,rt1,rt1,rt377,rt2,(248660182,1002248),rt1,rt0,rt0,rt539,rt0,rt0,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt1,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt33,rt0,rt6,rt377,rt2,rt0,rt2,rt3,rt1,rt3,rt0,rt0,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt1,rt41,rt3,rt3,rt0,rt0,rt33,rt6,rt2,rt3,rt2,rt2,rt41,rt0,rt0,rt0,rt2,rt1,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt16,rt2,rt1,rt0,rt3,rt1,rt0,rt409,rt1,rt16,rt16,rt0,rt3,rt0,rt16,rt2,rt3,rt0,rt0,(69751277,3947332),rt213,rt335,rt1,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt1,(158715518,1663509),rt32,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt892,rt892,rt54,rt161],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt6,rt0,rt1,rt70,rt0,rt33,rt2,rt2,rt377,rt2,rt0,rt6,rt3,rt2,rt0,rt1,rt0,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt2,rt3,rt3,rt0,rt0,(181781760,1435632),rt2,rt893,rt2,rt6,(134557075,1984473),rt6,rt0,rt1,rt2,rt0,(191110057,1358372),rt2,rt1,(69403093,3969004),(52835536,5256267),(92362975,2950788),(169609777,1539101),rt894,rt895] [rt198,rt198,rt198,rt198,rt198,rt198,rt696,rt696,(157923243,1672557),(157923243,1672557),rt697,rt215,rt215,rt215,rt697,rt215,rt215,rt215,rt697,rt215,(139071069,1916497),rt896,rt896,rt894,rt895],
quote90 1413 121683910002 4958077 202924386 1260521 0 0 [rt0,rt1,rt41,rt3,rt1,rt0,rt0,(203294901,1258429),rt0,rt0,rt2,rt6,rt2,rt2,rt1,rt3,rt3,rt1,rt0,(105892682,2555462),(59504546,4654043),(94971419,2861988),(185313111,1406384),rt897,rt898] [rt286,rt286,rt286,rt286,rt286,rt0,rt899,rt899,rt2,rt0,rt698,rt336,rt336,rt336,rt698,rt336,rt336,rt336,rt698,rt336,rt3,rt900,rt900,rt897,rt898],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt1,rt1,rt3,rt12,rt70,rt2,rt33,rt2,rt0,rt377,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt284,(48584195,5729854),(90700152,3008381),rt285,rt901,rt902] [rt4,rt4,rt4,rt4,rt4,rt4,rt423,rt423,rt146,rt1,rt699,rt89,rt89,rt89,rt699,rt89,rt89,rt89,rt699,rt89,(127880900,2090197),rt54,rt54,rt901,rt902],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt3,rt0,rt6,rt0,rt1,rt3,rt0,rt33,rt6,rt0,rt377,rt2,rt1,rt6,rt2,rt3,rt539,rt2,rt2,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt3,rt1,rt32,rt12,rt3,rt1,rt2,rt33,rt0,rt0,rt3,rt1,rt3,rt1,rt0,rt2,rt0,rt0,rt0,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt1,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161]]
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg mn ≤ 85959241002155878 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 vx1 85959241002155878 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_0_0_0 85959241002155878 ≤ 88854288249908694 := by decide +kernel
end p_31_3_0_0_0_v

namespace p_31_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx26,
vx0,
![580381372845,0,10558173849,0],
![431710600185,0,0,0],
![0,2163916806,0,0],
![0,144951488337,0,1273472933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,33983688363,738427791],
![17780971077001,272439444732,89408615868,0],
vx69,
![0,377166625382,1572088163,0],
![24830758742340,233837598933,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => vx59
    | 3 => ![585363824750,51513496083,11046669505,249721296]
    | 4 => ![585363824750,51513496083,11046669505,249721296]
    | 5 => ![1240277826965,87647904617,15551151621,488401361]
    | 7 => vx18
    | 9 => vx18
    | 10 => vx18
    | 12 => ![1032521267965,87647904617,15947328981,488401361]
    | 13 => vx18
    | 15 => ![1624141257966,87830933696,15815019417,483334926]
    | 16 => ![2271035278582,121684695154,29681063397,399557401]
    | 17 => ![1211761180966,87647904617,15551151621,488401361]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt3,rt2,rt6,rt1,rt0,rt463,rt2,rt407,rt6,rt6,rt885,rt6,rt3,rt6,rt0,rt2,rt1,rt0,rt0,rt886,rt593,(89621676,3045734),(168028744,1557156),rt693,rt431] [rt10,rt10,rt10,rt10,rt10,rt10,rt421,rt421,rt887,rt887,rt393,rt159,rt159,rt159,rt393,rt159,rt159,rt159,rt393,rt159,rt594,rt888,rt888,rt693,rt431],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt381,rt2,rt1,rt2,rt208,rt383,rt202,rt6,rt3,rt535,rt6,rt0,(324579793,731197),rt1,rt1,rt1,rt1,rt0,rt536,rt333,rt694,rt889,rt160,rt231] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt537,rt537,rt197,rt17,rt17,rt17,rt197,rt17,rt17,rt17,rt197,rt17,rt334,rt538,rt538,rt160,rt231],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt584,rt0,rt2,rt1,rt0,rt202,rt0,rt0,rt535,rt6,rt0,rt6,rt2,rt2,rt0,rt0,rt0,rt536,rt333,rt694,rt889,rt160,rt231] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt537,rt537,rt197,rt17,rt17,rt17,rt197,rt17,rt17,rt17,rt197,rt17,rt334,rt538,rt538,rt160,rt231],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt2,rt1,rt0,rt0,rt70,rt0,rt33,rt0,rt2,rt377,rt0,rt1,rt0,rt2,rt1,rt539,rt1,rt6,rt284,(48878179,5694954),(90815138,3004398),rt285,rt890,rt891] [rt4,rt4,rt4,rt4,rt4,rt4,rt422,rt422,rt146,rt146,rt695,rt89,rt89,rt89,rt695,rt89,rt89,rt89,rt695,rt89,(128654712,2075339),rt54,rt54,rt890,rt891],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt1,rt0,rt0,rt2,rt70,rt1,rt33,rt2,rt0,rt377,rt1,rt1,rt0,rt0,rt1,rt539,rt2,rt3,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt0,rt0,rt3,rt0,rt1,rt1,rt33,rt0,rt6,rt377,rt6,rt2,rt6,rt0,rt2,rt539,rt1,rt0,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt1,rt6,rt2,rt2,rt0,rt1,rt33,rt6,rt0,rt377,rt0,rt0,rt6,rt0,rt2,rt0,rt0,rt0,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt12,rt2,rt12,rt2,rt1,rt3,rt2,rt409,rt2,rt3,rt3,rt0,rt12,rt0,rt16,rt0,rt32,rt12,rt12,(69751277,3947332),rt213,rt335,(169759618,1537390),rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,(157520212,1677159),(158715518,1663509),rt95,rt30,rt30,rt30,rt12,rt30,rt30,rt30,rt95,rt30,rt214,rt892,rt892,rt54,rt161],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt6,rt1,rt1,rt0,rt0,rt33,rt0,rt3,rt377,rt6,rt0,rt6,rt3,rt1,rt539,rt1,rt0,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt0,rt0,rt0,rt2,rt1,rt1,rt1,rt893,rt0,rt2,(134557075,1984473),rt2,rt6,rt0,(235474901,1076706),rt3,(191110057,1358372),rt0,rt0,(69403093,3969004),(52835536,5256267),(92362975,2950788),(169609777,1539101),rt894,rt895] [rt198,rt198,rt198,rt198,rt198,rt198,rt696,rt696,(157923243,1672557),rt3,rt697,rt215,rt215,rt215,rt697,rt215,rt215,rt215,rt697,rt215,(139071069,1916497),rt896,rt896,rt894,rt895],
quote90 1413 121683910002 4958077 250671290 990891 0 0 [rt2,rt1,rt41,rt1,rt0,rt0,rt2,(203294901,1258429),rt6,rt2,rt1,rt2,rt0,rt41,rt0,rt0,rt0,rt0,rt1,(105892682,2555462),(59504546,4654043),(94971419,2861988),(185313111,1406384),rt897,rt898] [rt286,rt286,rt286,rt286,rt286,rt286,rt899,rt899,(240953447,1045768),rt2,rt698,rt336,rt336,rt336,rt698,rt336,rt336,rt336,rt698,rt336,(156624907,1687383),rt900,rt900,rt897,rt898],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt0,rt0,rt2,rt0,rt2,rt33,rt0,rt0,rt377,rt2,rt0,rt1,rt3,rt0,rt539,rt1,rt0,rt284,(48584195,5729854),(90700152,3008381),rt285,rt901,rt902] [rt4,rt4,rt4,rt4,rt4,rt4,rt423,rt423,rt146,rt146,rt699,rt89,rt89,rt89,rt699,rt89,rt89,rt89,rt699,rt89,(127880900,2090197),rt54,rt54,rt901,rt902],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt41,rt0,rt2,rt1,rt1,rt33,rt41,rt3,rt377,rt6,rt3,rt2,rt0,rt0,rt0,rt3,rt0,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt3,rt3,rt1,rt1,rt32,rt12,rt0,rt33,rt0,rt1,rt12,rt2,rt3,rt0,rt1,rt0,rt0,rt1,rt0,rt284,rt213,rt335,rt285,rt54,rt161] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt146,rt146,rt95,rt30,rt30,rt30,rt95,rt30,rt30,rt30,rt95,rt30,rt214,rt54,rt54,rt54,rt161]]
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg mn ≤ 84005884771798314 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 vx1 84005884771798314 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_1_0_0 84005884771798314 ≤ 86836031145777730 := by decide +kernel
end p_31_3_1_0_0_v

namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx0,
![1233040152786,0,11830899597,0],
![0,132036614520,0,0],
vx0,
![0,0,0,1019346837],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2355132335189,370566608360,32657780665,759342426],
![17780971077000,272439444732,90568431484,0],
vx69,
![0,377166625382,1738180245,0],
![24830758742341,223213452432,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![764002902488,77543387789,14326504495,532028672]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901770,249721244]
    | 3 => ![585363824750,51513496085,11046669345,249721296]
    | 4 => ![585363824750,51513496085,11046669345,249721296]
    | 5 => ![888100506877,77543387789,14326504495,532028672]
    | 7 => vx33
    | 9 => vx33
    | 10 => vx33
    | 12 => vx33
    | 13 => ![760936716008,77543387789,14326504495,532028672]
    | 15 => ![1266050518878,78077086001,14980594152,519469887]
    | 16 => ![1776371819588,106278521525,25912336553,456122507]
    | 17 => ![940742580877,77543387789,14326504495,532028672]
    | 18 => vx33
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt2,rt465,rt325,rt308,rt410,rt572,rt6,rt2,rt885,rt6,rt0,rt6,rt1,rt2,rt0,rt0,rt0,rt886,rt593,(89621676,3045734),(167840645,1559304),rt693,rt431] [rt11,rt11,rt11,rt11,rt11,rt11,rt497,rt497,(149563667,1768020),(149563667,1768020),rt393,rt159,rt159,rt159,rt393,rt159,rt159,rt159,rt393,rt159,rt594,(118090229,2278178),(118090229,2278178),rt693,rt431],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt2,rt136,rt137,rt138,rt191,rt326,rt2,rt1,rt535,rt6,rt0,rt6,rt2,rt0,rt1,rt0,rt0,rt536,rt333,rt694,(166755444,1571697),rt160,rt231] [rt11,rt11,rt11,rt11,rt11,rt11,rt279,rt279,rt595,rt595,rt197,rt17,rt17,rt17,rt197,rt17,rt17,rt17,rt197,rt17,rt334,rt903,rt903,rt160,rt231],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt225,rt136,rt137,rt138,rt191,rt326,rt2,rt2,rt535,rt2,rt0,rt6,rt0,rt0,rt0,rt3,rt2,rt536,rt333,rt694,(166755444,1571697),rt160,rt231] [rt11,rt11,rt11,rt11,rt11,rt11,rt279,rt279,rt595,rt3,rt197,rt17,rt17,rt17,rt197,rt17,rt17,rt17,rt197,rt17,rt334,rt903,rt903,rt160,rt231],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt0,rt0,rt2,rt2,rt309,rt0,rt36,rt0,rt0,rt394,rt0,rt3,rt3,rt0,rt1,rt477,rt0,rt2,rt253,(48162144,5779958),(90535076,3014098),rt478,(119536432,2250411),(132350798,2017697)] [rt5,rt5,rt5,rt5,rt5,rt5,rt499,rt499,rt185,rt185,rt700,rt50,rt50,rt50,rt700,rt50,rt50,rt50,rt700,rt50,(126769999,2111526),rt162,rt162,(119536432,2250411),(132350798,2017697)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt0,rt0,rt3,rt0,rt49,rt0,rt36,rt2,rt2,rt394,rt2,rt0,rt0,rt0,rt2,rt477,rt2,rt2,rt253,rt432,rt782,rt478,rt162,rt433] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt185,rt185,rt163,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt163,rt46,rt434,rt162,rt162,rt162,rt433],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt1,rt0,rt2,rt250,rt126,rt49,rt0,rt36,rt41,rt1,rt3,rt41,rt0,rt2,(233548215,1087586),rt1,rt0,rt0,rt0,rt253,rt432,rt782,rt478,rt162,rt433] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt185,rt1,rt163,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt163,rt46,rt434,rt162,rt162,rt162,rt433],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt2,rt2,rt0,rt0,rt49,rt53,rt36,rt2,rt2,rt394,rt6,rt2,rt41,(233548215,1087586),rt3,rt477,rt0,rt0,rt253,rt432,rt782,rt478,rt162,rt433] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt1,rt185,rt163,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt163,rt46,rt434,rt162,rt162,rt162,rt433],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt3,rt3,rt3,rt1,rt0,rt12,rt0,rt36,rt2,rt32,rt16,rt0,rt32,rt0,rt12,rt0,rt3,rt3,rt3,rt253,rt432,rt782,rt478,rt162,rt433] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt1,rt185,rt12,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt163,rt46,rt434,rt162,rt162,rt162,rt433],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt1,rt2,rt2,rt126,rt374,rt53,rt36,rt6,rt0,rt3,rt2,rt0,rt6,rt0,rt0,rt0,rt3,rt1,rt253,(46851177,5947090),(90022319,3031858),rt478,(119157868,2257679),(132091808,2021597)] [rt5,rt5,rt5,rt5,rt5,rt5,rt500,rt500,rt185,rt185,rt701,rt337,rt337,rt337,rt701,rt337,rt337,rt337,rt701,rt337,(123319339,2177779),rt162,rt162,(119157868,2257679),(132091808,2021597)],
quote90 12055 78076300108 5434260628 137436572 1941111 0 0 [rt2,rt0,rt2,rt0,rt0,(172190668,1515069),rt3,(102606756,2640653),rt3,rt2,(136793304,1950798),rt2,rt0,rt1,rt2,rt2,(194286149,1332066),rt2,rt0,(70556516,3902549),(52058537,5337927),(92059069,2961314),(169918054,1535581),(120661585,2228808),(133120553,2006105)] [rt254,rt254,rt254,rt254,rt254,rt254,rt904,rt904,(160547814,1642585),rt1,rt702,rt338,rt338,rt338,rt702,rt338,rt338,rt338,rt702,rt338,(137025892,1947295),(119551864,2250114),(119551864,2250114),(120661585,2228808),(133120553,2006105)],
quote90 12055 106277732654 904814470 202924386 1260521 0 0 [rt0,rt2,rt12,rt2,rt6,rt0,rt1,rt1,rt2,rt0,rt1,rt1,rt0,rt3,rt2,rt1,rt2,rt1,rt1,(99324259,2735807),(57319582,4836457),(94116816,2890044),(182298283,1431354),(122180806,2199638),(134159904,1990454)] [rt435,rt435,rt1,rt435,rt435,rt435,rt905,rt905,rt1,rt2,rt1,rt339,rt339,rt339,rt0,rt339,rt339,rt339,rt3,rt339,(150873752,1753059),(128262416,2082871),(128262416,2082871),(122180806,2199638),(134159904,1990454)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt3,rt6,rt312,rt2,rt411,rt53,rt36,rt0,rt2,rt394,rt0,rt1,rt0,rt2,rt0,rt477,rt2,rt3,rt253,(48704846,5715531),(90747343,3006746),rt478,(119693147,2247402),(132458012,2016082)] [rt5,rt5,rt5,rt5,rt5,rt5,rt501,rt501,rt185,rt185,rt703,rt50,rt50,rt50,rt703,rt50,rt50,rt50,rt703,rt50,(128198473,2084099),rt162,rt162,(119693147,2247402),(132458012,2016082)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt2,rt2,rt250,rt126,rt49,rt53,rt36,rt6,rt0,rt394,rt2,rt1,rt6,rt2,rt2,rt0,rt2,rt0,rt253,rt432,rt782,rt478,rt162,rt433] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt185,rt3,rt163,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt163,rt46,rt434,rt162,rt162,rt162,rt433],
quote90 12055 77542600340 6087537359 102550706 2642277 0 0 [rt12,rt3,rt12,rt52,rt1,rt12,rt3,rt36,rt0,rt0,rt32,rt0,rt1,rt0,rt1,rt2,rt477,rt0,rt2,rt253,(46882788,5942984),(90034683,3031430),rt478,(119166996,2257504),(132098053,2021503)] [rt5,rt5,rt5,rt5,rt5,rt5,rt829,rt829,rt185,rt185,(124573760,2153694),rt596,rt596,rt596,(124573760,2153694),rt596,rt596,rt596,(124573760,2153694),rt596,(123402542,2176181),rt162,rt162,(119166996,2257504),(132098053,2021503)]]
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg mn ≤ 78700230768398191 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 vx1 78700230768398191 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_3_3_0_0 78700230768398191 ≤ 81530377142377607 := by decide +kernel
end p_31_3_3_0_0_v

namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![508590161004,0,9450389899,0],
![0,119801322290,0,0],
vx0,
vx57,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,422068447690,40458669205,0],
![17256144161000,272151105213,84505508428,696534666],
vx0,
![18753295401306,600498258351,221218,0],
![24447458199695,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1338519965038,95737736321,16617081460,456013698]
  | some i => match i.val with
    | 1 => ![635935335965,51513249772,12004901818,249721230]
    | 3 => ![585363821985,51513468655,11046669345,249721316]
    | 4 => ![585363821985,51513468655,11046669345,249721316]
    | 5 => ![1582229779038,95737736321,16617081675,456013698]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![1338519965038,95737736321,17742281973,456013698]
    | 13 => vx7
    | 15 => ![1963380459039,95737736321,16617081675,456013698]
    | 16 => ![2624527525038,133524096434,35287846477,363763668]
    | 17 => ![1472091219039,95737736321,16617081675,456013698]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt0,rt1,rt2,rt1,rt2,rt449,rt6,rt0,rt749,rt6,rt1,rt6,rt2,rt1,rt0,rt1,rt0,rt750,rt316,rt450,(169808888,1536827),rt540,rt431] [rt15,rt15,rt15,rt15,rt15,rt15,rt271,rt271,rt643,rt643,rt302,rt106,rt106,rt106,rt302,rt106,rt106,rt106,rt302,rt106,rt317,rt540,rt540,rt540,rt431],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt2,rt0,rt451,rt3,rt0,rt245,rt2,rt0,rt415,rt6,rt1,rt2,rt0,rt2,rt644,rt1,rt0,rt416,rt147,rt246,rt906,rt160,rt231] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt380,rt380,rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt3,rt160,rt160,rt160,rt231],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt6,rt0,rt2,rt303,rt0,rt245,rt6,rt1,rt415,rt2,rt0,rt6,rt0,rt0,rt644,(195002993,1326129),rt0,rt416,rt147,rt246,rt906,rt160,rt231] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt380,rt380,rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt3,rt160,rt160,rt160,rt231],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt1,rt0,rt0,rt6,rt0,rt188,rt0,rt39,rt2,rt0,rt200,rt0,rt0,rt0,rt0,rt3,rt452,rt0,rt6,rt173,(48030656,5795567),(88367410,3089176),rt269,rt40,rt907] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt752,rt752,rt454,rt14,rt14,rt14,rt454,rt14,rt14,rt14,rt454,rt14,(153285967,1725513),rt40,rt40,rt40,rt907],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt2,rt3,rt1,rt2,rt2,rt188,rt3,rt39,rt0,rt0,rt200,rt6,rt2,rt0,rt0,rt2,rt452,rt3,rt0,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt3,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt39,rt0,rt2,rt200,rt6,rt2,rt41,rt1,rt0,rt1,rt1,rt2,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt39,rt6,rt0,rt200,rt6,rt0,rt6,rt751,rt0,rt3,rt2,rt3,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt16,rt3,rt12,rt0,rt2,rt16,rt2,rt455,rt0,rt3,(138738091,1921512),rt0,rt3,rt2,rt16,rt1,rt3,rt1,rt3,(71559616,3847791),rt204,rt205,rt1,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt206,rt206,rt206,rt51,rt206,rt206,rt206,rt51,rt206,rt221,rt908,rt908,rt40,rt164],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt1,rt2,rt1,rt1,rt3,rt39,rt6,rt2,rt200,rt41,rt0,rt41,rt0,rt0,rt1,rt0,rt2,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt3,rt1,rt2,rt0,rt0,rt0,rt39,rt2,rt6,rt200,rt2,rt0,rt1,rt751,rt0,rt452,rt0,rt2,rt173,(51960044,5348569),(89904308,3035945),rt269,rt40,rt909] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt1,rt1,rt456,rt14,rt14,rt14,rt456,rt14,rt14,rt14,rt456,rt14,rt3,rt40,rt40,rt40,rt909],
quote90 0 133523302147 0 202924386 1260521 0 0 [rt0,rt0,rt3,rt1,rt0,rt2,rt3,rt2,rt1,rt0,rt2,rt1,rt2,rt0,rt0,rt0,rt0,rt1,rt1,(117732154,2285053),(58775993,4711641),(92570223,2943610),(192188392,1349440),rt910,rt911] [rt247,rt247,rt247,rt247,rt247,rt247,rt645,rt645,rt0,rt0,rt0,rt207,rt207,rt207,rt794,rt207,rt207,rt207,rt0,rt207,rt1,rt912,rt912,rt910,rt911],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt39,rt6,rt2,rt200,rt6,rt2,rt6,rt0,rt2,rt1,rt0,rt0,rt173,(46895207,5941371),(87923303,3104558),rt269,rt40,rt913] [rt7,rt7,rt7,rt7,rt7,rt7,rt273,rt273,rt646,rt646,rt457,rt14,rt14,rt14,rt457,rt14,rt14,rt14,rt457,rt14,rt1,rt40,rt40,rt40,rt913],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt2,rt0,rt188,rt753,rt39,rt6,rt2,rt200,rt6,rt2,rt2,rt3,rt1,rt3,rt1,rt0,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt16,rt3,rt3,rt3,rt1,rt3,rt39,rt0,rt0,rt3,rt1,rt12,rt0,rt1,rt2,rt0,rt1,rt0,rt173,rt204,rt205,rt1,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt3,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164]]
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg mn ≤ 91834306446532730 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 vx1 91834306446532730 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_0_0_0 91834306446532730 ≤ 94825675542809930 := by decide +kernel
end p_31_8_0_0_0_v

namespace p_31_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![25266567190,0,4948261543,0],
![0,83562929966,3316003699,0],
vx0,
vx25,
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
![16945028558206,0,0,0],
vx44,
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901818,249721230]
    | 3 => vx46
    | 4 => vx46
    | 5 => vx47
    | 7 => vx4
    | 9 => vx4
    | 10 => vx4
    | 12 => ![1338519965037,95737736321,17742282008,456014154]
    | 13 => vx4
    | 15 => vx48
    | 16 => ![2435646487082,126762091047,38608233268,367945784]
    | 17 => ![1472091219038,95737736321,16617081488,456014154]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt3,rt2,rt2,rt2,rt0,rt2,rt449,rt6,rt0,rt487,rt6,rt1,rt2,rt0,rt2,rt1,rt488,rt0,rt489,rt241,rt242,rt321,rt149,rt150] [rt15,rt15,rt15,rt15,rt15,rt15,rt271,rt271,rt417,rt417,rt189,rt56,rt56,rt56,rt189,rt56,rt56,rt56,rt189,rt56,rt0,rt704,rt704,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt0,rt451,rt303,rt0,rt245,rt6,rt0,rt275,rt6,rt1,rt6,(203864050,1255215),rt1,rt3,rt319,rt2,rt276,rt99,rt100,rt151,rt57,rt58] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt1,rt395,rt395,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt1,rt6,rt0,rt3,rt303,rt0,rt245,rt6,rt1,rt275,rt2,rt1,rt2,rt1,rt1,rt1,rt319,rt2,rt276,rt99,rt100,rt151,rt57,rt58] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt1,rt395,rt395,rt57,rt58],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt1,rt2,rt1,rt1,rt188,rt0,rt39,rt0,rt0,rt92,rt2,rt0,rt2,rt0,rt2,rt223,rt0,rt801,rt83,rt755,rt756,rt110,rt37,rt492] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt419,rt419,rt304,rt8,rt8,rt8,rt304,rt8,rt8,rt8,rt304,rt8,rt802,rt69,rt69,rt37,rt492],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt0,rt2,rt2,rt188,rt0,rt39,rt0,rt0,rt92,rt2,rt0,rt1,rt0,rt0,rt223,rt190,rt2,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt2,rt2,rt2,rt2,rt0,rt0,rt39,rt2,(282742531,878201),rt92,rt6,rt0,rt2,rt0,rt0,rt0,rt190,rt1,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt459,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt2,rt1,rt3,rt2,rt0,rt1,rt39,rt2,rt0,rt92,rt6,rt0,rt41,rt0,rt0,rt1,rt1,rt2,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt459,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt3,rt32,rt16,rt0,rt2,rt1,rt2,rt455,rt3,rt3,rt12,rt0,rt12,rt6,rt16,rt1,rt3,rt32,rt3,rt757,rt107,rt108,(162684716,1618183),rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt109,rt109,rt109,rt26,rt109,rt109,rt109,rt26,rt109,rt1,rt705,rt705,rt37,rt59],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt39,rt6,rt3,rt92,rt6,rt0,rt0,rt0,rt0,rt223,rt1,rt0,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt0,rt3,rt1,rt0,rt2,rt39,rt0,rt6,rt92,rt2,rt2,rt2,rt797,rt2,rt223,(230541030,1104568),rt2,rt83,rt758,rt759,rt110,rt37,rt493] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt3,rt1,rt305,rt8,rt8,rt8,rt305,rt8,rt8,rt8,rt305,rt8,rt0,rt69,rt69,rt37,rt493],
quote90 0 126761304877 0 202924386 1260521 0 0 [rt0,rt0,rt0,rt1,rt2,rt0,rt2,rt6,rt41,rt2,rt3,rt2,rt0,rt6,rt2,rt2,rt1,rt1,rt0,rt798,rt799,rt800,(186315465,1398082),rt647,rt648] [rt201,rt201,rt201,rt201,rt201,rt201,rt490,rt490,rt569,rt569,rt406,rt148,rt148,rt148,rt406,rt148,rt148,rt148,rt406,rt148,rt1,rt914,rt914,rt647,rt648],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt1,rt1,rt2,rt1,rt188,rt1,rt39,rt0,rt2,rt92,rt1,rt3,rt0,rt2,rt1,rt223,(173586569,1503508),rt1,rt83,rt761,rt762,rt110,rt37,rt494] [rt7,rt7,rt7,rt7,rt7,rt7,rt273,rt273,rt420,rt420,rt306,rt8,rt8,rt8,rt306,rt8,rt8,rt8,rt306,rt8,rt0,rt69,rt69,rt37,rt494],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt1,rt3,rt2,rt0,rt3,rt1,rt39,rt6,rt0,rt92,rt6,rt3,rt2,rt0,rt0,rt223,rt190,rt1,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt1,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt3,rt12,rt3,rt32,rt3,rt12,rt0,rt39,rt2,rt2,rt92,rt2,rt12,rt1,rt3,rt0,rt0,rt1,rt0,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt3,rt69,rt69,rt37,rt59]]
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg mn ≤ 89488653223150055 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 vx1 89488653223150055 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_8_8_0_0 89488653223150055 ≤ 92480022319427255 := by decide +kernel
end p_31_8_8_0_0_v

namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨vx1,![588141858072,42300503528,3521843131,272713145],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![508590161004,0,9450389899,0],
![0,119801322290,0,0],
vx0,
vx57,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,694219552902,40458669205,0],
![17256144161000,0,84505508428,696534666],
vx0,
![18753295401306,600498258351,221218,0],
![24447458199695,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![635935335966,51513249772,12004901819,249721230]
    | 3 => ![585363821986,51513468656,11046669346,249721316]
    | 4 => ![585363821986,51513468656,11046669346,249721316]
    | 5 => ![1582229779038,95737736321,16617081675,456013698]
    | 7 => vx7
    | 9 => vx7
    | 10 => vx7
    | 12 => ![1338519965038,95737736321,17742281973,456013698]
    | 13 => vx7
    | 15 => ![1963380459039,95737736321,16617081675,456013698]
    | 16 => ![2624527525038,133524096434,35287846191,363763668]
    | 17 => ![1472091219039,95737736321,16617081675,456013698]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt1,rt0,rt1,rt0,rt0,rt449,rt6,rt2,rt749,rt6,rt0,rt41,rt0,rt1,rt0,rt1,rt2,rt750,rt316,rt450,(169808888,1536827),rt540,rt431] [rt15,rt15,rt15,rt15,rt15,rt15,rt271,rt271,rt643,rt643,rt302,rt106,rt106,rt106,rt302,rt106,rt106,rt106,rt302,rt106,rt317,rt540,rt540,rt540,rt431],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt0,rt451,rt303,rt2,rt245,rt6,rt2,rt415,rt2,rt0,rt6,rt1,rt2,rt0,rt0,rt2,rt416,rt147,rt246,rt906,rt160,rt231] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt380,rt380,rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt187,rt160,rt160,rt160,rt231],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt1,rt6,rt0,rt0,rt303,rt2,rt245,rt6,rt1,rt415,rt2,rt0,rt6,rt3,rt2,rt644,(195002993,1326129),rt2,rt416,rt147,rt246,rt906,rt160,rt231] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt380,rt380,rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt187,rt160,rt160,rt160,rt231],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt0,rt1,rt2,rt0,rt188,rt2,rt39,rt0,rt1,rt3,rt0,rt2,rt2,rt1,rt1,rt452,rt0,rt2,rt173,(48030656,5795567),(88367410,3089176),rt269,rt40,rt907] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt1,rt752,rt454,rt14,rt14,rt14,rt454,rt14,rt14,rt14,rt454,rt14,(153285967,1725513),rt40,rt40,rt40,rt907],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt1,rt1,rt2,rt0,rt2,rt188,rt2,rt39,rt0,rt2,rt200,rt2,rt0,rt0,rt0,rt0,rt452,rt1,rt0,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt39,rt0,rt2,rt200,rt41,rt0,rt2,rt0,rt0,rt3,rt2,rt0,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt2,rt2,rt3,rt3,rt0,rt0,rt39,rt41,rt1,rt200,rt6,rt2,rt6,rt0,rt1,rt1,rt0,rt2,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt16,rt12,rt3,rt2,rt1,rt1,(249891248,995296),rt455,rt2,rt3,(138738091,1921512),rt0,rt32,rt2,rt3,rt2,rt12,rt1,rt3,(71559616,3847791),rt204,rt205,(172317990,1514014),rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt206,rt206,rt206,rt51,rt206,rt206,rt206,rt51,rt206,rt221,rt908,rt908,rt40,rt164],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt3,rt0,rt2,rt2,rt188,rt1,rt39,rt2,rt0,rt200,rt2,rt1,rt0,rt2,rt2,rt452,rt0,rt3,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt2,rt0,rt2,rt39,rt1,rt6,rt200,rt2,rt2,rt0,rt2,rt1,rt0,rt0,rt0,rt173,(51960044,5348569),(89904308,3035945),rt269,rt40,rt909] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,(156092561,1693463),rt1,rt456,rt14,rt14,rt14,rt456,rt14,rt14,rt14,rt456,rt14,rt1,rt40,rt40,rt40,rt909],
quote90 0 133523302147 0 250671290 990891 0 0 [rt1,rt0,rt3,rt0,rt2,rt2,rt3,(241697525,1041567),rt0,rt0,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt0,rt0,(117732154,2285053),(58775993,4711641),(92570223,2943610),rt0,rt910,rt911] [rt247,rt247,rt247,rt247,rt247,rt247,rt645,rt645,rt2,rt1,rt794,rt207,rt207,rt207,rt0,rt207,rt207,rt207,rt0,rt207,rt0,rt912,rt912,rt910,rt911],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt0,rt2,rt1,rt0,rt1,rt39,rt41,rt1,rt200,rt6,rt0,rt6,rt1,rt2,rt0,rt0,rt2,rt173,(46895207,5941371),(87923303,3104558),rt269,rt40,rt913] [rt7,rt7,rt7,rt7,rt7,rt7,rt273,rt273,rt646,rt646,rt457,rt14,rt14,rt14,rt457,rt14,rt14,rt14,rt457,rt14,(149662274,1766894),rt40,rt40,rt40,rt913],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt2,rt0,rt1,rt0,rt2,rt0,rt753,rt39,rt2,rt3,rt200,rt2,(248261572,1004499),rt6,rt2,rt0,rt1,rt1,rt2,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt12,rt16,rt1,rt32,rt12,rt32,rt0,rt32,rt0,rt2,rt16,rt0,rt12,rt3,rt1,rt0,rt1,rt1,rt1,rt173,rt204,rt205,rt269,rt40,rt164] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt98,rt98,rt51,rt14,rt14,rt14,rt51,rt14,rt14,rt14,rt51,rt14,rt221,rt40,rt40,rt40,rt164]]
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg mn ≤ 87956512132510675 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 vx1 87956512132510675 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_1_0_0 87956512132510675 ≤ 90786658506490091 := by decide +kernel
end p_31_9_1_0_0_v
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

namespace p_31_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![25266567190,83562929966,8264265241,0],
vx0,
vx0,
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx70,
![16907999857001,270653930373,0,753119405],
![16945028558206,0,0,0],
![0,361068772691,0,5275],
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901819,249721230]
    | 3 => vx54
    | 4 => vx54
    | 5 => vx47
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => ![1338519965037,95737736321,17742282009,456014154]
    | 13 => vx6
    | 15 => vx48
    | 16 => ![2535984513037,130354214892,36844368363,360748359]
    | 17 => ![1472091219038,95737736321,16617081489,456014154]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt3,rt0,rt0,rt0,rt449,rt6,rt0,rt487,rt6,rt2,rt2,rt1,rt1,rt0,rt488,rt1,rt489,rt241,rt242,rt321,rt149,rt150] [rt15,rt15,rt15,rt15,rt15,rt15,rt271,rt271,rt417,rt417,rt189,rt56,rt56,rt56,rt189,rt56,rt56,rt56,rt189,rt56,rt0,rt704,rt704,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt6,rt0,rt451,rt303,rt0,rt245,rt6,rt0,rt275,rt6,rt1,rt6,rt1,rt2,rt418,rt319,rt1,rt276,rt99,rt100,rt151,rt57,rt58] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt0,rt395,rt395,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt6,rt0,rt0,rt3,rt0,rt245,rt6,rt2,rt275,rt795,rt754,rt2,rt2,rt2,rt418,rt319,rt2,rt276,rt99,rt100,rt151,rt57,rt58] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt496,rt395,rt395,rt57,rt58],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt2,rt188,rt1,rt39,rt1,rt2,rt92,rt1,rt3,rt0,rt3,rt0,rt223,rt1,rt801,rt83,rt755,rt756,rt110,rt37,rt492] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt419,rt419,rt304,rt8,rt8,rt8,rt304,rt8,rt8,rt8,rt304,rt8,rt802,rt69,rt69,rt37,rt492],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt2,rt0,rt1,rt2,rt188,rt2,rt39,rt2,rt2,rt92,rt2,rt2,rt0,rt0,rt3,rt223,rt190,rt1,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt2,rt1,rt1,rt1,rt3,rt3,rt1,rt39,rt3,rt2,rt92,rt6,rt0,rt2,rt0,rt2,rt1,rt190,rt1,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt2,rt6,rt3,rt1,rt0,rt1,rt39,rt6,rt0,rt92,rt2,rt3,rt6,rt0,rt0,rt0,rt3,rt1,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt1,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt12,rt3,rt12,rt0,rt1,rt16,rt1,rt455,rt1,rt3,rt3,rt0,rt52,rt2,rt1,rt2,rt3,rt3,rt3,rt757,rt107,rt108,(162684716,1618183),rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt109,rt109,rt109,rt26,rt109,rt109,rt109,rt26,rt109,rt0,rt705,rt705,rt37,rt59],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt1,rt0,rt1,rt2,rt1,rt0,rt39,rt41,rt0,rt92,rt6,rt2,rt6,rt0,rt1,rt0,rt190,rt0,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt2,rt2,rt0,rt6,rt2,rt1,rt2,rt39,rt2,rt6,rt92,rt6,rt3,rt0,rt797,rt2,rt3,rt0,rt3,rt83,rt758,rt759,rt110,rt37,rt493] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt760,rt760,rt305,rt8,rt8,rt8,rt305,rt8,rt8,rt8,rt305,rt8,rt0,rt69,rt69,rt37,rt493],
quote90 0 130353431388 0 250671290 990891 0 0 [rt1,rt2,rt1,rt0,rt0,rt1,rt0,rt2,rt2,rt0,rt0,rt6,rt1,rt2,rt0,rt1,rt2,rt0,rt0,(118706884,2266338),(56622041,4897993),(90323942,3021411),(184317883,1414627),(117130678,2296601),(129664051,2058156)] [rt706,rt706,rt706,rt706,rt706,rt706,(144090015,1840918),(144090015,1840918),(190399259,1364259),(190399259,1364259),(145525615,1819299),rt16,rt16,rt16,(145525615,1819299),rt16,rt16,rt16,(145525615,1819299),rt16,rt0,(129683377,2057865),(129683377,2057865),(117130678,2296601),(129664051,2058156)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt1,rt188,rt2,rt39,rt0,rt0,rt92,rt2,rt2,rt1,rt0,rt1,rt1,rt0,rt0,rt83,rt761,rt762,rt110,rt37,rt494] [rt7,rt7,rt7,rt7,rt7,rt7,rt273,rt273,rt420,rt420,rt306,rt8,rt8,rt8,rt306,rt8,rt8,rt8,rt306,rt8,rt1,rt69,rt69,rt37,rt494],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt6,rt3,rt0,rt0,rt188,rt0,rt39,rt41,rt1,rt92,rt6,rt0,rt6,rt0,rt3,rt0,rt190,rt2,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt16,rt16,rt3,rt32,rt3,rt1,rt1,rt16,rt3,rt1,rt32,rt0,rt1,rt0,rt2,rt0,rt0,rt190,rt0,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt459,rt69,rt69,rt37,rt59]]
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg mn ≤ 87680024138152629 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 vx1 87680024138152629 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_8_0_0 87680024138152629 ≤ 90575071385905445 := by decide +kernel
end p_31_9_8_0_0_v

namespace p_31_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx9,
vx0,
![25266567190,83562929966,8264265241,0],
vx0,
vx0,
vx25,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx70,
![16907999857001,270653930373,0,753119405],
vx0,
![16945028558206,361068772691,0,5275],
vx45] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![635935335964,51513249772,12004901819,249721230]
    | 3 => vx54
    | 4 => vx54
    | 5 => vx47
    | 7 => vx6
    | 9 => vx6
    | 10 => vx6
    | 12 => ![1338519965037,95737736321,17742282009,456014154]
    | 13 => vx6
    | 15 => vx48
    | 16 => ![2435646487082,126762091047,38608233269,367945784]
    | 17 => ![1472091219038,95737736321,16617081489,456014154]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt3,rt1,rt6,rt2,rt2,rt1,rt0,rt449,rt6,rt0,rt487,rt2,rt0,rt6,rt2,rt2,rt0,rt488,rt0,rt489,rt241,rt242,rt321,rt149,rt150] [rt15,rt15,rt15,rt15,rt15,rt15,rt271,rt271,rt417,rt417,rt189,rt56,rt56,rt56,rt189,rt56,rt56,rt56,rt189,rt56,rt1,rt704,rt704,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt1,rt451,rt303,rt0,rt245,rt2,rt1,rt275,rt795,rt1,rt6,rt2,rt0,rt418,rt319,rt2,rt276,rt99,rt100,rt151,rt57,rt58] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt0,rt395,rt395,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt6,rt0,rt0,rt303,rt0,rt245,rt6,rt0,rt275,rt2,rt0,rt2,rt0,rt2,rt418,rt319,rt0,rt276,rt99,rt100,rt151,rt57,rt58] [rt15,rt15,rt15,rt15,rt15,rt15,rt121,rt121,rt222,rt222,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt0,rt395,rt395,rt57,rt58],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt0,rt3,rt1,rt1,rt0,rt188,rt2,rt39,rt0,rt0,rt92,rt2,rt3,rt2,rt1,rt1,rt223,rt0,rt801,rt83,rt755,rt756,rt110,rt37,rt492] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt419,rt419,rt304,rt8,rt8,rt8,rt304,rt8,rt8,rt8,rt304,rt8,rt802,rt69,rt69,rt37,rt492],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt0,rt0,rt3,rt0,rt0,rt39,rt1,rt0,rt92,rt1,rt1,rt2,rt0,rt0,rt223,rt190,rt3,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt0,rt0,rt1,rt2,rt0,rt0,rt1,rt39,rt1,rt2,rt92,rt6,rt2,rt6,rt0,rt1,rt0,rt190,rt2,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt459,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt39,rt6,rt0,rt92,rt6,rt0,rt2,rt1,rt2,rt0,rt1,rt0,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt0,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt12,rt3,rt12,rt2,rt2,rt12,rt1,rt455,rt1,rt16,rt16,rt2,rt12,rt1,rt32,rt1,rt12,rt3,rt3,rt757,rt107,rt108,rt1,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt109,rt109,rt109,rt26,rt109,rt109,rt109,rt26,rt109,rt0,rt705,rt705,rt37,rt59],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt2,rt0,rt3,rt2,rt188,rt1,rt39,rt6,rt1,rt92,rt2,rt2,rt6,rt0,rt2,rt3,rt190,rt0,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt459,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt3,rt0,rt2,rt3,rt1,rt39,rt1,(282742531,878201),rt92,rt6,rt1,rt3,rt2,rt2,rt1,rt0,rt2,rt83,rt758,rt759,rt110,rt37,rt493] [rt7,rt7,rt7,rt7,rt7,rt7,rt122,rt122,rt3,rt1,rt305,rt8,rt8,rt8,rt305,rt8,rt8,rt8,rt305,rt8,rt0,rt69,rt69,rt37,rt493],
quote90 0 126761304877 0 250671290 990891 0 0 [rt3,rt1,rt1,rt1,rt0,rt1,rt1,rt6,rt6,rt2,rt0,rt41,rt0,rt2,rt0,rt3,rt1,rt3,rt0,rt798,rt799,rt800,(186315465,1398082),rt647,rt648] [rt201,rt201,rt201,rt201,rt201,rt201,rt490,rt490,rt569,rt569,rt406,rt148,rt148,rt148,rt406,rt148,rt148,rt148,rt406,rt148,(236636540,1070146),rt914,rt914,rt647,rt648],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt2,rt0,rt1,rt1,rt0,rt188,rt2,rt39,rt2,rt1,rt92,rt3,rt1,rt2,rt1,rt2,rt1,rt0,rt3,rt83,rt761,rt762,rt110,rt37,rt494] [rt7,rt7,rt7,rt7,rt7,rt7,rt273,rt273,rt420,rt420,rt306,rt8,rt8,rt8,rt306,rt8,rt8,rt8,rt306,rt8,rt3,rt69,rt69,rt37,rt494],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt3,rt2,rt0,rt0,rt0,rt0,rt3,rt39,rt41,rt0,rt92,rt6,rt0,rt6,rt2,rt0,rt3,rt190,rt2,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt459,rt69,rt69,rt37,rt59],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt12,rt16,rt16,rt16,rt3,rt2,rt39,rt0,rt2,rt12,rt2,rt3,rt1,rt2,rt0,rt223,rt190,rt1,rt83,rt107,rt108,rt110,rt37,rt59] [rt7,rt7,rt7,rt7,rt7,rt7,rt19,rt19,rt48,rt48,rt26,rt8,rt8,rt8,rt26,rt8,rt8,rt8,rt26,rt8,rt459,rt69,rt69,rt37,rt59]]
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg mn ≤ 85610858334097919 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 vx1 85610858334097919 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_31_9_9_0_0 85610858334097919 ≤ 88441004708077335 := by decide +kernel
end p_31_9_9_0_0_v

namespace p_3_1_0_0_0_v
private def lg : Ledger := ⟨vx1,![588141858072,42300503528,3521843132,272713145],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,58184302085,0,474460520],
vx0,
![1835813030826,10794753167,22790720796,0],
![996722370485,0,0,0],
vx0,
![0,117561134119,0,391298727],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1844675436650,661867318627,22520487567,0],
![24674403423000,0,120717699177,961285242],
![19008926484960,0,0,0],
![0,590079250360,4468047359,0],
![25364812578041,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx55
  | some i => match i.val with
    | 1 => ![635935335966,51513334439,12004901462,249721230]
    | 3 => ![585363818748,51513260661,11046669212,249721289]
    | 4 => ![585363818748,51513260661,11046669212,249721289]
    | 5 => ![1582229779038,95737744307,16617081460,456013298]
    | 7 => vx55
    | 9 => vx55
    | 10 => vx55
    | 12 => ![1338519965038,95737744307,17742281893,456013298]
    | 13 => ![1338519965038,95737744307,16617081500,456013298]
    | 15 => ![1963380459039,95737744307,16617081545,456013298]
    | 16 => ![2891672293039,127783708259,30591639958,348638006]
    | 17 => ![1472091219039,95737744307,16617081500,456013298]
    | 18 => ![1338519965038,95737744307,16617081500,456013298]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt3,rt0,rt0,rt0,rt0,rt0,rt1,rt449,rt2,rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt0,rt0,rt1,(100835389,2692001),rt915,rt916,rt2,(147612805,1790298),(152646497,1732815)] [rt15,rt15,rt15,rt15,rt15,rt15,(55213214,5023534),(55213214,5023534),rt0,rt2,(182977553,1425728),rt597,rt597,rt597,(182977553,1425728),rt597,rt597,rt597,(182977553,1425728),rt597,rt917,(144575646,1833605),(144575646,1833605),(147612805,1790298),(152646497,1732815)],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,(264881988,940959),(309968292,782537),rt2,rt451,rt303,rt0,rt245,rt2,rt1,rt3,rt1,rt0,rt0,rt1,rt0,rt0,rt2,rt1,(98313725,2765100),rt541,rt542,(204527017,1251471),rt918,rt919] [rt15,rt15,rt15,rt15,rt15,rt15,rt920,rt920,(223707901,1143155),(223707901,1143155),rt707,rt340,rt340,rt340,rt707,rt340,rt340,rt340,rt707,rt340,rt543,rt921,rt921,rt918,rt919],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt3,(309968292,782537),rt0,rt1,rt303,rt2,rt245,rt3,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt1,rt2,rt0,(98313725,2765100),rt541,rt542,(204527017,1251471),rt918,rt919] [rt15,rt15,rt15,rt15,rt15,rt15,rt920,rt920,rt0,(223707901,1143155),rt707,rt340,rt340,rt340,rt707,rt340,rt340,rt340,rt707,rt340,rt543,rt921,rt921,rt918,rt919],
quote90 12055 95736942237 4898115191 152450219 1735057 0 0 [rt2,rt2,rt1,rt1,rt0,rt188,rt0,rt39,rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt2,rt3,rt2,rt479,(64530314,4280702),(124733241,2150632),(206847027,1238370),(148679021,1778122),(153375932,1724485)] [rt7,rt7,rt7,rt7,rt7,rt7,(71368050,3858249),(71368050,3858249),rt1,rt0,rt1,rt216,rt216,rt216,(199132390,1291928),rt216,rt216,rt216,rt0,rt216,(134501708,1985307),rt232,rt232,(148679021,1778122),(153375932,1724485)],
quote90 12055 95736942237 5147999947 152450219 1735057 0 0 [rt0,rt0,rt0,rt1,rt6,rt0,rt0,rt39,rt0,rt0,rt0,rt0,rt2,rt3,rt0,rt0,rt2,rt0,rt0,rt479,rt598,rt599,rt0,rt341,rt342] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt0,rt1,rt1,rt74,rt74,rt74,rt0,rt74,rt74,rt74,rt344,rt74,rt600,rt232,rt232,rt341,rt342],
quote90 12055 95736942237 4861717899 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt2,rt0,rt1,rt39,rt3,rt6,rt0,rt6,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt479,rt598,rt599,rt2,rt341,rt342] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt1,rt2,rt0,rt74,rt74,rt74,rt344,rt74,rt74,rt74,rt344,rt74,rt600,rt232,rt232,rt341,rt342],
quote90 12055 95736942237 5275673070 152450219 1735057 0 0 [rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt39,rt0,rt0,rt0,rt1,rt0,rt0,rt3,rt0,rt2,rt0,rt0,rt479,rt598,rt599,rt0,rt341,rt342] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt783,rt783,rt344,rt74,rt74,rt74,rt344,rt74,rt74,rt74,rt344,rt74,rt600,rt232,rt232,rt341,rt342],
quote90 12055 95736942237 4690458545 162773159 1617173 0 0 [rt1,rt0,rt0,rt2,rt0,rt0,rt0,rt455,rt2,rt0,rt3,rt0,rt0,rt0,rt3,rt0,rt2,rt1,rt1,(106665750,2537030),rt598,rt599,(208121320,1231174),rt341,rt342] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt2,(242712509,1035835),rt344,rt74,rt74,rt74,rt344,rt74,rt74,rt74,rt344,rt74,rt600,rt232,rt232,rt341,rt342],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt1,rt0,rt0,rt1,rt1,rt3,rt3,rt39,rt12,rt3,rt922,rt16,rt0,rt3,rt16,rt0,rt12,rt1,rt0,rt479,rt598,rt599,rt2,rt341,rt342] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt1,rt1,rt0,rt74,rt74,rt74,rt344,rt74,rt74,rt74,rt0,rt74,rt600,rt232,rt232,rt341,rt342],
quote90 12055 95736942237 4585502711 152450219 1735057 0 0 [rt0,rt0,rt1,rt0,rt0,rt0,rt2,rt39,rt2,rt6,rt922,rt6,rt1,rt2,rt2,rt0,rt0,rt3,rt2,rt479,(68459702,4027724),(126270139,2121123),(206847027,1238370),(149094581,1773377),(154152206,1715621)] [rt7,rt7,rt7,rt7,rt7,rt7,(87458206,3120667),(87458206,3120667),rt2,rt0,rt2,rt216,rt216,rt216,rt0,rt216,rt216,rt216,rt2,rt216,(142691804,1861973),rt232,rt232,(149094581,1773377),(154152206,1715621)],
quote90 0 127782923123 0 202924386 1260521 0 0 [rt0,rt1,rt1,rt2,rt0,rt2,rt1,(209531728,1223209),rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt0,rt0,(140479850,1895283),(78029722,3517976),(130013251,2052898),(222673254,1148998),(152577216,1733607),(156042821,1694031)] [rt708,rt708,rt708,rt708,rt708,rt708,(130431766,2046595),(130431766,2046595),rt0,rt1,rt2,rt601,rt601,rt601,rt6,rt601,rt601,rt601,rt2,rt601,(162638770,1618707),(156669628,1686873),(156669628,1686873),(152577216,1733607),(156042821,1694031)],
quote90 12055 95736942237 5089945554 152450219 1735057 0 0 [rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt39,rt0,rt0,rt922,rt0,rt1,rt2,rt1,rt0,rt0,rt1,rt1,rt479,(63394865,4360638),(124289134,2159159),rt2,(148351140,1781867),(153151617,1727047)] [rt7,rt7,rt7,rt7,rt7,rt7,(66400143,4155917),(66400143,4155917),rt783,rt783,(194164482,1333074),rt216,rt216,rt216,(194164482,1333074),rt216,rt216,rt216,rt0,rt216,(132135072,2020946),rt232,rt232,(148351140,1781867),(153151617,1727047)],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt0,rt0,rt3,rt3,rt0,rt0,rt0,rt39,rt1,rt2,rt922,rt2,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt479,rt598,rt599,rt2,rt341,rt342] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt2,rt783,rt344,rt74,rt74,rt74,rt344,rt74,rt74,rt74,rt344,rt74,rt600,rt232,rt232,rt341,rt342],
quote90 12055 95736942237 5351968051 152450219 1735057 0 0 [rt3,rt1,rt1,rt3,rt12,rt3,rt0,rt39,rt0,rt0,rt1,rt3,rt3,rt2,rt2,rt1,rt1,rt0,rt1,rt479,rt598,rt599,(206847027,1238370),rt341,rt342] [rt7,rt7,rt7,rt7,rt7,rt7,rt343,rt343,rt2,rt0,rt1,rt74,rt74,rt74,rt344,rt74,rt74,rt74,rt3,rt74,rt600,rt232,rt232,rt341,rt342]]
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg mn ≤ 108492028086583452 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 vx1 108492028086583452 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_3_1_0_0_0 108492028086583452 ≤ 111387075334336268 := by decide +kernel
end p_3_1_0_0_0_v

namespace p_9_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx71,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![1175972472882,119304283292,18310204076,0],
vx0,
vx0,
![0,0,0,839144678],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,390876206315,25420042688,184729643],
![63161971163001,902234683426,99237416947,997216556],
vx0,
vx56,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx35
  | some i => match i.val with
    | 1 => ![635935335966,51513250086,12004901819,249721133]
    | 3 => ![585363914966,51513296317,11046669264,249721282]
    | 4 => ![585363914966,51513296317,11046669264,249721282]
    | 5 => ![2105468589607,105928267619,18080706584,417307301]
    | 7 => vx35
    | 9 => ![1807852646607,105928267619,18319255222,417306539]
    | 10 => vx35
    | 12 => ![1828509507607,106169319304,20027840339,412380540]
    | 13 => vx35
    | 15 => ![2462647867608,105928267619,18080706584,417307301]
    | 16 => ![3474117212298,143941446005,38057542300,205668441]
    | 17 => ![1866602954304,105928267619,18080706584,417307301]
    | 18 => vx35
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt1,rt0,rt1,(195952001,1318269),rt0,rt784,rt1,rt0,rt1,rt3,rt2,rt0,rt3,rt1,rt0,rt0,rt1,(93047412,2927083),rt593,(272609579,913806),rt923,rt544,rt545] [rt31,rt31,rt31,rt31,rt31,rt31,rt287,rt287,(177957800,1467303),(177957800,1467303),rt709,rt345,rt345,rt345,rt709,rt345,rt345,rt345,rt709,rt345,rt594,rt546,rt546,rt544,rt545],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt0,rt0,rt436,rt1,rt437,rt2,rt2,rt0,rt3,rt3,rt3,rt2,rt2,rt0,rt0,rt3,rt924,rt333,rt602,rt547,rt288,rt289] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt548,rt548,rt396,rt165,rt165,rt165,rt396,rt165,rt165,rt165,rt396,rt165,rt334,rt290,rt290,rt288,rt289],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt6,rt0,rt0,rt0,rt436,rt0,rt437,rt1,rt0,(175509162,1487584),rt1,rt0,rt1,rt0,rt0,rt0,rt0,rt6,rt924,rt333,rt602,rt547,rt288,rt289] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt548,rt548,rt396,rt165,rt165,rt165,rt396,rt165,rt165,rt165,rt396,rt165,rt334,rt290,rt290,rt288,rt289],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt1,rt1,rt2,rt1,rt1,rt0,rt3,rt96,rt0,rt0,rt0,rt1,rt0,rt0,rt1,rt2,rt6,rt0,rt6,rt291,(50426148,5514302),(274408498,907485),rt346,rt130,rt925] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,rt0,rt0,rt926,rt23,rt23,rt23,rt3,rt23,rt23,rt23,rt3,rt23,(132729200,2011999),rt131,rt131,rt130,rt925],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt0,rt1,rt0,rt0,rt1,rt1,rt96,rt1,rt2,rt1,rt1,rt2,rt1,rt3,rt3,rt6,rt1,rt0,rt291,rt397,rt6,rt346,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt0,rt0,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt1,rt0,rt2,rt1,(210566081,1217368),rt0,rt785,rt0,rt2,(186884964,1393365),rt6,rt2,rt41,rt3,rt2,rt2,rt2,rt2,(96393267,2820771),rt397,rt549,(182657820,1428376),rt927,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt270,rt0,rt104,rt347,rt347,rt347,rt104,rt347,rt347,rt347,rt104,rt347,rt398,rt928,rt928,rt927,rt199],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt96,rt0,rt0,rt1,rt2,rt1,rt1,rt0,rt0,rt0,rt1,rt0,rt291,rt397,rt549,rt0,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt270,rt270,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt16,rt1,rt3,rt2,rt0,rt0,rt2,(137176936,1945021),rt1,rt1,rt32,rt2,rt3,rt3,rt12,rt0,rt3,rt1,rt3,(100889544,2690432),(47570899,5853610),rt2,rt0,rt929,rt930] [rt255,rt255,rt255,rt255,rt255,rt255,rt710,rt710,(188089107,1383392),(188089107,1383392),rt711,rt348,rt348,rt348,rt711,rt348,rt348,rt348,rt711,rt348,(125213753,2141406),rt931,rt931,rt929,rt930],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt1,rt0,rt3,rt2,rt2,rt1,rt96,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt291,rt397,rt549,rt346,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt270,rt270,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt2,rt2,rt2,rt2,rt0,rt1,rt1,rt96,rt1,rt2,rt0,rt6,rt2,rt0,rt2,rt2,rt0,rt1,rt2,rt291,(54108410,5131675),(275848737,902424),rt346,rt130,rt932] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,rt1,rt2,rt712,rt23,rt23,rt23,rt712,rt23,rt23,rt23,rt712,rt23,(142421464,1866044),rt131,rt131,rt130,rt932],
quote90 0 143940659853 0 250671290 990891 0 0 [rt2,rt1,rt0,rt0,rt2,rt1,rt0,(260668044,955765),rt0,rt0,rt0,rt2,rt1,rt0,rt0,rt3,rt1,rt0,rt2,(148336127,1782038),(64535929,4280307),(279927242,888094),(205011486,1248735),rt933,rt934] [rt399,rt399,rt399,rt399,rt399,rt399,rt935,rt935,rt2,rt2,rt936,rt349,rt349,rt349,rt936,rt349,rt349,rt349,rt936,rt349,(169868261,1536149),rt937,rt937,rt933,rt934],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt2,rt1,rt1,rt0,rt2,rt1,rt96,rt2,rt0,rt938,rt0,rt3,rt2,rt2,rt2,rt2,rt1,rt0,rt291,(47963617,5803525),(273445330,910869),rt346,rt130,rt939] [rt9,rt9,rt9,rt9,rt9,rt9,rt292,rt292,rt0,rt1,rt940,rt23,rt23,rt23,rt940,rt23,rt23,rt23,rt940,rt23,(126247447,2121559),rt131,rt131,rt130,rt939],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt3,rt0,rt1,rt1,rt0,rt0,rt96,rt2,rt0,rt938,rt0,rt2,rt1,rt2,rt3,rt1,rt0,rt3,rt291,rt397,rt6,rt346,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt270,rt270,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt3,rt16,rt0,rt3,rt32,rt0,rt2,rt96,rt0,rt0,rt1,rt2,rt16,rt0,rt1,rt0,rt1,rt0,rt2,rt291,rt397,rt2,rt346,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt270,rt1,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199]]
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg mn ≤ 107371122138913149 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 vx1 107371122138913149 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_0_0_0_0 107371122138913149 ≤ 110362491235190349 := by decide +kernel
end p_9_0_0_0_0_v

namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx71,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![1175972472882,119304283292,13711173993,0],
![0,0,2096509295,0],
![0,0,2502520790,0],
![0,0,0,839144678],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1473665351388,661182867560,25420042688,1181949526],
![63161971163001,0,99237416947,0],
![0,631928022181,0,0],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx36
  | some i => match i.val with
    | 1 => ![635935335966,51513250086,12004901817,249721133]
    | 3 => ![585363914966,51513258252,11046669262,249721271]
    | 4 => ![585363914966,51513258252,11046669262,249721271]
    | 5 => ![2105468589607,105928267619,18080706582,417306539]
    | 7 => vx36
    | 9 => ![1807852646607,105928267619,18319255220,417306539]
    | 10 => vx36
    | 12 => ![1828509507607,106169394342,20027840337,412380540]
    | 13 => vx36
    | 15 => ![2462647867608,105928267619,18080706582,417306539]
    | 16 => ![3474117214980,143941446005,38057542298,205668441]
    | 17 => ![1866602954304,105928267619,18080706582,417306539]
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt1,rt0,rt0,(195952001,1318269),rt1,rt784,rt0,rt2,(180398102,1447092),rt0,rt0,rt2,rt2,rt2,rt2,rt1,rt2,(93047412,2927083),rt593,rt6,rt923,rt544,rt545] [rt31,rt31,rt31,rt31,rt31,rt31,rt287,rt287,(177957800,1467303),rt0,rt709,rt345,rt345,rt345,rt709,rt345,rt345,rt345,rt709,rt345,rt594,rt546,rt546,rt544,rt545],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt6,rt6,rt1,rt2,rt436,rt0,rt437,rt1,rt1,(175509162,1487584),rt1,rt0,rt2,rt3,rt0,rt0,rt1,rt2,rt924,rt333,rt602,rt547,rt288,rt289] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt548,rt548,rt396,rt165,rt165,rt165,rt396,rt165,rt165,rt165,rt396,rt165,rt334,rt290,rt290,rt288,rt289],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt1,rt0,rt0,rt436,rt1,rt437,rt2,rt0,rt1,rt1,rt1,rt1,rt3,rt1,rt2,rt0,rt0,rt924,rt333,rt602,rt547,rt288,rt289] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt548,rt548,rt396,rt165,rt165,rt165,rt396,rt165,rt165,rt165,rt396,rt165,rt334,rt290,rt290,rt288,rt289],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt1,rt0,rt0,rt0,rt2,rt2,rt96,rt0,rt0,rt0,rt2,rt3,rt3,rt1,rt0,rt6,rt3,rt41,rt291,(50426148,5514302),(274408498,907485),rt346,rt130,rt925] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,rt0,rt1,rt926,rt23,rt23,rt23,rt926,rt23,rt23,rt23,rt926,rt23,(132729200,2011999),rt131,rt131,rt130,rt925],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt3,rt1,rt1,rt2,rt0,rt2,rt96,rt0,rt1,rt1,rt1,rt3,rt0,rt0,rt1,rt6,rt1,rt1,rt291,rt397,rt549,rt346,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt1,rt1,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt2,rt0,rt1,rt2,rt1,(210566081,1217368),rt0,rt785,rt0,rt6,rt0,rt41,rt2,rt6,rt0,rt0,rt3,rt0,rt2,(96393267,2820771),rt397,rt549,(182657820,1428376),rt927,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt270,rt270,rt104,rt347,rt347,rt347,rt104,rt347,rt347,rt347,rt104,rt347,rt398,rt928,rt928,rt927,rt199],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt0,rt2,rt0,rt0,rt2,rt3,rt96,rt3,rt1,rt0,rt0,rt2,rt2,rt0,rt2,rt0,rt0,rt1,rt291,rt397,rt549,rt346,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt270,rt270,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt1,rt12,rt0,rt2,rt1,rt0,rt1,(137176936,1945021),rt2,rt12,rt3,rt0,rt12,rt0,rt12,rt2,rt16,rt3,rt16,(100889544,2690432),(47570899,5853610),rt6,rt0,rt929,rt930] [rt255,rt255,rt255,rt255,rt255,rt255,rt710,rt710,rt3,(188089107,1383392),rt711,rt348,rt348,rt348,rt711,rt348,rt348,rt348,rt711,rt348,(125213753,2141406),rt931,rt931,rt929,rt930],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt2,rt2,rt0,rt0,rt0,rt2,rt96,rt2,rt1,rt0,rt0,rt1,rt2,rt3,rt2,rt1,rt1,rt0,rt291,rt397,rt549,rt346,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt270,rt270,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt1,rt0,rt2,rt0,rt0,rt2,rt2,rt96,rt2,rt6,rt938,rt6,rt1,rt0,rt6,rt1,rt0,rt0,rt1,rt291,(54108410,5131675),(275848737,902424),rt0,rt130,rt932] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,rt0,rt2,rt712,rt23,rt23,rt23,rt712,rt23,rt23,rt23,rt712,rt23,(142421464,1866044),rt131,rt131,rt130,rt932],
quote90 0 143940659853 0 202924386 1260521 0 0 [rt2,rt3,rt3,rt0,rt0,rt3,rt0,rt6,rt1,rt0,rt0,rt1,rt2,rt2,rt3,rt0,rt0,rt2,rt0,(148336127,1782038),(64535929,4280307),(279927242,888094),(205011486,1248735),rt933,rt934] [rt399,rt399,rt399,rt399,rt399,rt399,rt935,rt935,rt6,(286640307,864506),rt2,rt349,rt349,rt349,rt2,rt349,rt349,rt349,rt936,rt349,(169868261,1536149),rt937,rt937,rt933,rt934],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt0,rt0,rt0,rt2,rt0,rt1,rt1,rt96,rt1,rt1,rt1,rt0,rt1,rt1,rt0,rt1,rt3,rt0,rt1,rt291,(47963617,5803525),(273445330,910869),rt346,rt130,rt939] [rt9,rt9,rt9,rt9,rt9,rt9,rt292,rt292,(190370438,1364497),rt0,rt3,rt23,rt23,rt23,rt940,rt23,rt23,rt23,rt3,rt23,(126247447,2121559),rt131,rt131,rt130,rt939],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt1,rt0,rt1,rt0,rt3,rt3,rt96,rt2,rt0,rt938,rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt0,rt291,rt397,rt549,rt346,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt270,rt270,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt16,rt1,rt16,rt32,rt32,rt0,rt2,rt96,rt1,rt0,rt0,rt0,rt16,rt0,rt0,rt1,rt0,rt0,rt0,rt291,rt397,rt6,rt346,rt130,rt199] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt1,rt270,rt104,rt23,rt23,rt23,rt104,rt23,rt23,rt23,rt104,rt23,rt398,rt131,rt131,rt130,rt199]]
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg mn ≤ 103205935043485538 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 vx1 103205935043485538 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_1_1_0_0 103205935043485538 ≤ 106036081417464954 := by decide +kernel
end p_9_1_1_0_0_v

namespace p_9_8_8_0_0_v
private def lg : Ledger := ⟨vx1,![1023401594641,52743908790,5042928469,238468906],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![0,0,6459167945,0],
![0,0,1452035671,0],
![0,0,6101317019,0],
![0,67053815980,0,1061435466],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908270,750235604506,51478309790,72832333],
![16907999857001,0,58896470437,1253203505],
![16895575865799,0,0,0],
![0,595125752547,0,0],
![24369135476202,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx37
  | some i => match i.val with
    | 1 => ![635935335965,51513252455,12004901819,249721334]
    | 3 => ![585363815999,51513487354,11046669221,249721334]
    | 4 => ![585363815999,51513487354,11046669221,249721334]
    | 5 => ![2105468493516,105928267619,18080706583,417306554]
    | 7 => vx37
    | 9 => ![1807852646606,105928267619,18319255055,417306554]
    | 10 => vx37
    | 12 => ![1807852646606,107291996163,20353630684,417306554]
    | 13 => vx37
    | 15 => ![2462647867608,105928267619,18080706583,417306554]
    | 16 => ![3018281383798,164097412161,46070797014,320844744]
    | 17 => ![1866603067607,105928267619,18080706583,417306554]
    | 18 => vx37
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt0,rt0,rt1,rt1,rt2,rt784,rt0,rt0,(158471145,1666300),rt2,rt0,rt0,rt3,rt0,rt0,rt0,rt0,(81737718,3350956),rt241,rt242,rt321,rt149,rt150] [rt31,rt31,rt31,rt31,rt31,rt31,rt287,rt287,rt941,rt941,rt287,rt90,rt90,rt90,rt287,rt90,rt90,rt90,rt287,rt90,rt845,rt350,rt350,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt1,rt2,rt436,rt0,rt437,rt1,rt0,rt942,rt1,rt2,rt0,rt2,rt0,rt2,rt1,rt3,rt943,rt99,rt100,rt151,rt57,rt58] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt550,rt550,rt129,rt90,rt90,rt90,rt129,rt90,rt90,rt90,rt129,rt90,rt496,rt166,rt166,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt1,rt1,rt1,rt1,rt436,rt0,rt437,rt2,rt0,rt942,rt0,rt0,rt3,rt1,rt0,rt3,(202294872,1265735),rt0,rt943,rt99,rt100,rt151,rt57,rt58] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt550,rt550,rt129,rt90,rt90,rt90,rt129,rt90,rt90,rt90,rt129,rt90,rt0,rt166,rt166,rt57,rt58],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt1,rt3,rt2,rt2,rt2,rt2,rt1,rt96,rt1,rt2,rt1,rt1,rt3,rt1,rt1,rt1,rt2,rt0,rt2,rt293,(47696520,5837294),(86832912,3143152),rt294,rt97,rt944] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,rt3,(134249530,1989104),rt713,rt24,rt24,rt24,rt713,rt24,rt24,rt24,rt713,rt24,rt1,rt132,rt132,rt97,rt944],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt0,rt3,rt2,rt0,rt1,rt1,rt0,rt96,rt3,rt1,rt400,rt0,rt0,rt3,rt2,rt2,(232559578,1093169),rt0,rt2,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,rt0,rt132,rt132,rt97,rt167],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt0,rt3,rt2,rt2,rt0,rt0,rt785,rt0,rt6,(164958008,1592223),rt2,rt2,rt6,rt0,rt2,rt1,(225374747,1133742),rt0,(85083574,3214498),rt351,rt352,(161615506,1630393),rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt353,rt353,rt353,rt25,rt353,rt353,rt353,rt25,rt353,rt1,rt945,rt945,rt97,rt167],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt96,rt2,rt2,rt3,rt0,rt2,rt1,rt2,rt1,rt0,rt1,rt0,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,rt0,rt132,rt132,rt97,rt167],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt3,rt0,rt2,rt2,rt1,rt2,rt2,(139408377,1911418),rt0,rt0,(175337475,1489006),rt0,rt2,rt1,rt3,rt1,rt1,rt0,rt0,(90437194,3017488),rt351,rt352,(163919442,1604083),rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt354,rt354,rt354,rt25,rt354,rt354,rt354,rt25,rt354,rt3,rt946,rt946,rt97,rt167],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt0,rt2,rt0,rt0,rt0,rt0,rt3,rt96,rt16,rt12,rt1,rt12,rt0,rt12,rt32,rt1,rt16,rt1,rt1,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,rt0,rt132,rt132,rt97,rt167],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt0,rt2,rt2,rt1,rt0,rt1,rt96,rt0,rt2,rt400,rt41,rt0,rt2,rt6,rt0,rt0,rt0,rt0,rt293,(51378782,5411373),(88273151,3092441),rt294,rt97,rt947] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,rt1,(155640077,1698630),rt714,rt24,rt24,rt24,rt714,rt24,rt24,rt24,rt714,rt24,rt1,rt132,rt132,rt97,rt947],
quote90 0 164096621165 0 202924386 1260521 0 0 [rt0,rt0,rt12,rt0,rt2,rt2,rt1,rt6,rt2,rt1,rt2,rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt1,(158113947,1670379),(57106961,4855214),(90513609,3014842),(193044206,1342352),rt948,rt949] [rt401,rt401,rt401,rt401,rt401,rt401,rt438,rt438,rt0,rt3,rt438,rt355,rt355,rt355,rt438,rt355,rt355,rt355,rt438,rt355,rt2,rt950,rt950,rt948,rt949],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt2,rt1,rt0,rt1,rt0,rt0,rt2,rt96,rt0,rt2,rt400,rt1,rt0,rt0,rt3,rt3,rt0,rt1,rt0,rt293,(45233989,6163992),(85869745,3182434),rt294,rt97,rt951] [rt9,rt9,rt9,rt9,rt9,rt9,rt292,rt292,rt952,rt952,rt292,rt24,rt24,rt24,rt292,rt24,rt24,rt24,rt292,rt24,(192561090,1346354),rt132,rt132,rt97,rt951],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt2,rt2,rt0,rt2,rt2,rt0,rt0,rt96,rt1,rt0,rt400,rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt1,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,rt0,rt132,rt132,rt97,rt167],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt32,rt16,rt1,rt16,rt3,rt1,rt2,rt96,rt0,rt0,rt400,rt0,rt3,rt0,rt0,rt0,rt0,rt2,rt1,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,rt3,rt132,rt132,rt97,rt167]]
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg mn ≤ 101640808542566891 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 vx1 101640808542566891 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_8_8_0_0 101640808542566891 ≤ 104632177638844091 := by decide +kernel
end p_9_8_8_0_0_v

namespace p_9_9_0_0_0_v
private def lg : Ledger := ⟨vx1,vx71,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![525913376677,96521480763,10385544500,0],
![0,0,5951501631,0],
vx0,
![0,0,0,932884366],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1979340723594,432800923445,33364653128,149105761],
![60873479347000,883092768825,84662475103,1104291252],
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx38
  | some i => match i.val with
    | 1 => ![635935335966,51513263387,12004901818,249721133]
    | 3 => ![585363918966,51513258252,11046669229,249721271]
    | 4 => ![585363918966,51513258252,11046669229,249721271]
    | 5 => ![2105468593607,105928267619,18080706583,417307429]
    | 7 => vx38
    | 9 => ![1807852646607,105928267619,18319255263,417306539]
    | 10 => vx38
    | 12 => ![1828509507607,106169319304,20027840338,412380540]
    | 13 => vx38
    | 15 => ![2462647867607,105928267619,18080706583,417307429]
    | 16 => ![3327604409607,243580756475,40633129373,215546324]
    | 17 => ![1866602954135,105928267619,18080706583,417307429]
    | 18 => vx38
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt0,rt0,rt0,rt0,rt0,rt2,rt784,rt2,rt0,(170330969,1530865),rt0,rt1,rt0,rt2,rt2,rt2,rt2,rt0,(87854891,3106927),rt316,rt786,rt787,rt439,rt440] [rt31,rt31,rt31,rt31,rt31,rt31,rt287,rt287,(139027443,1917154),(139027443,1917154),(104712685,2583597),rt603,rt603,rt603,(104712685,2583597),rt603,rt603,rt603,(104712685,2583597),rt603,rt317,rt441,rt441,rt439,rt440],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt6,rt3,(247532228,1008618),rt436,rt1,rt437,rt0,rt2,(165442029,1586695),rt1,rt0,rt0,rt6,rt2,rt3,rt3,rt0,(85333227,3204316),rt147,rt551,rt442,rt234,rt235] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt953,rt953,rt715,rt356,rt356,rt356,rt715,rt356,rt356,rt356,rt715,rt356,rt187,rt236,rt236,rt234,rt235],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt0,rt3,rt1,rt436,rt2,rt437,rt0,rt1,(165442029,1586695),rt1,rt3,rt3,rt0,rt0,rt0,rt2,rt0,(85333227,3204316),rt147,rt551,rt442,rt234,rt235] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt953,rt953,rt715,rt356,rt356,rt356,rt715,rt356,rt356,rt356,rt715,rt356,rt187,rt236,rt236,rt234,rt235],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt0,rt1,rt1,rt0,rt1,rt3,rt0,rt96,rt1,rt0,rt0,rt6,rt2,rt2,rt0,rt1,(249403966,998048),rt1,rt6,rt552,(48937656,5687893),(264598516,941955),rt604,rt295,(133646500,1998185)] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,rt1,(165745121,1583234),(124835906,2148660),rt64,rt64,rt64,(124835906,2148660),rt64,rt64,rt64,(124835906,2148660),rt64,(156180586,1692457),rt296,rt296,rt295,(133646500,1998185)],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt1,rt1,rt0,rt0,rt1,rt0,rt96,rt1,rt0,rt1,rt1,rt0,rt1,rt6,rt0,rt2,rt0,rt2,rt552,rt716,rt788,rt604,rt295,rt402] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt3,rt443,rt256,rt64,rt64,rt64,rt256,rt64,rt64,rt64,rt256,rt64,rt717,rt296,rt296,rt295,rt402],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt1,rt0,rt0,rt1,rt0,rt0,rt785,rt3,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt1,rt3,rt0,(91200746,2991043),rt716,rt788,(172914344,1509075),(121659834,2209641),rt402] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt443,rt443,rt256,rt605,rt605,rt605,rt256,rt605,rt605,rt605,rt256,rt605,rt717,(121659972,2209638),(121659972,2209638),(121659834,2209641),rt402],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt1,rt2,rt1,rt1,rt2,(207824141,1232852),rt6,rt96,rt6,rt1,rt1,rt0,rt0,rt6,rt2,rt0,rt0,rt0,rt1,rt552,rt716,rt788,rt604,rt295,rt402] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt443,rt443,rt256,rt64,rt64,rt64,rt256,rt64,rt64,rt64,rt256,rt64,rt717,rt296,rt296,rt295,rt402],
quote90 12055 106168537391 4200023737 183741584 1419400 0 0 [rt16,rt1,rt3,rt0,rt2,rt0,rt0,(137176936,1945021),rt1,rt16,rt3,rt0,rt1,rt3,rt1,rt0,rt32,rt3,rt3,(95697023,2840954),(46082407,6046939),rt6,rt0,(123021257,2183502),(133082429,2006679)] [rt255,rt255,rt255,rt255,rt255,rt255,rt710,rt710,(149158750,1772644),(149158750,1772644),(112343383,2401657),rt606,rt606,rt606,(112343383,2401657),rt606,rt606,rt606,(112343383,2401657),rt606,rt3,(123021395,2183499),(123021395,2183499),(123021257,2183502),(133082429,2006679)],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt1,rt2,rt2,rt1,rt1,rt2,rt96,rt2,rt0,rt1,rt0,rt0,rt0,rt6,rt2,rt0,rt0,rt1,rt552,rt716,rt788,rt604,rt295,rt402] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt443,rt443,rt256,rt64,rt64,rt64,rt256,rt64,rt64,rt64,rt256,rt64,rt717,rt296,rt296,rt295,rt402],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt1,rt0,rt1,rt0,rt0,rt0,rt1,rt96,rt1,rt2,rt3,rt6,rt1,rt0,rt6,rt2,rt3,rt0,rt0,rt552,(52619918,5277372),(266038755,936894),rt604,rt295,(134373953,1987231)] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,rt0,rt0,(140946837,1888251),rt64,rt64,rt64,rt3,rt64,rt64,rt64,(140946837,1888251),rt64,rt1,rt296,rt296,rt295,(134373953,1987231)],
quote90 0 243579975656 0 202924386 1260521 0 0 [rt1,rt2,rt12,rt0,rt0,rt0,rt1,rt2,rt2,rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt3,rt0,rt0,(149921467,1763934),(61536995,4493359),(269526483,924639),(198184869,1299775),(139439814,1910945),(136135575,1960703)] [rt718,rt718,rt718,rt718,rt718,rt718,(156239714,1691782),(156239714,1691782),rt0,rt2,(179961563,1450708),rt607,rt607,rt607,(179961563,1450708),rt607,rt607,rt607,(179961563,1450708),rt607,(196390359,1314638),(139439952,1910943),(139439952,1910943),(139439814,1910945),(136135575,1960703)],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt2,rt2,rt0,rt1,rt2,rt1,rt1,rt96,rt0,rt0,rt1,rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt2,rt552,(46475125,5995932),(263635348,945339),rt604,rt295,(133160012,2005511)] [rt9,rt9,rt9,rt9,rt9,rt9,rt292,rt292,(151440082,1746592),(151440082,1746592),(114061636,2360688),rt64,rt64,rt64,(114061636,2360688),rt64,rt64,rt64,(114061636,2360688),rt64,(148321616,1782204),rt296,rt296,rt295,(133160012,2005511)],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt3,rt1,rt0,rt1,rt1,rt1,rt1,rt96,rt0,rt0,(175600746,1486825),rt2,rt0,rt0,rt0,rt0,rt3,rt1,rt0,rt552,rt716,rt788,rt604,rt295,rt402] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt443,rt443,rt256,rt64,rt64,rt64,rt256,rt64,rt64,rt64,rt256,rt64,rt717,rt296,rt296,rt295,rt402],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt3,rt3,rt1,rt16,rt2,rt0,rt96,rt0,rt0,rt3,rt2,rt32,rt1,rt0,rt0,rt1,rt1,rt0,rt552,rt716,rt2,rt0,rt295,rt402] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt443,rt1,rt256,rt64,rt64,rt64,rt256,rt64,rt64,rt64,rt256,rt64,rt717,rt296,rt296,rt295,rt402]]
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg mn ≤ 102687030274021847 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 vx1 102687030274021847 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_0_0_0 102687030274021847 ≤ 105582077521774663 := by decide +kernel
end p_9_9_0_0_0_v

namespace p_9_9_8_0_0_v
private def lg : Ledger := ⟨vx1,![1023401594640,52743908790,5042928470,238468906],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![0,0,7911203616,0],
vx0,
![0,67053815980,6101317019,0],
![0,0,0,1061435466],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2384863908271,479581674134,110374780227,1326031705],
![16907999857000,270653930373,0,0],
vx0,
![16895575865799,361068772691,0,4133],
![24369135476202,234056979856,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx39
  | some i => match i.val with
    | 1 => ![635935335966,51513252455,12004901818,249721334]
    | 3 => ![585363816000,51513487353,11046669220,249721334]
    | 4 => ![585363816000,51513487353,11046669220,249721334]
    | 5 => ![2105468493516,105928267619,18080706583,417306922]
    | 7 => vx39
    | 9 => ![1807852646606,105928267619,18319255055,417306554]
    | 10 => vx39
    | 12 => ![1807852646606,107291996163,20353630684,417306554]
    | 13 => vx39
    | 15 => ![2462647867607,105928267619,18080706583,417306922]
    | 16 => ![3018281383798,164097412161,46070797014,320844744]
    | 17 => ![1866603067607,105928267619,18080706583,417306922]
    | 18 => vx39
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt784,rt1,rt0,rt3,rt0,rt1,rt0,rt0,rt0,rt2,rt2,rt1,(81737718,3350956),rt241,rt242,rt321,rt149,rt150] [rt31,rt31,rt31,rt31,rt31,rt31,rt287,rt287,rt941,rt941,rt287,rt90,rt90,rt90,rt287,rt90,rt90,rt90,rt287,rt90,rt0,rt350,rt350,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt6,rt41,rt0,rt2,rt436,rt2,rt437,rt0,rt2,rt942,rt2,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt943,rt99,rt100,rt151,rt57,rt58] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt550,rt550,rt129,rt90,rt90,rt90,rt129,rt90,rt90,rt90,rt129,rt90,rt1,rt166,rt166,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt41,rt0,rt0,rt2,rt0,rt436,rt3,rt437,rt1,rt1,rt942,rt0,rt2,rt0,rt0,rt0,rt0,(202294872,1265735),rt0,rt943,rt99,rt100,rt151,rt57,rt58] [rt31,rt31,rt31,rt31,rt31,rt31,rt129,rt129,rt550,rt550,rt129,rt90,rt90,rt90,rt129,rt90,rt90,rt90,rt129,rt90,rt1,rt166,rt166,rt57,rt58],
quote90 12055 105927470216 4440081915 165877968 1581717 0 0 [rt2,rt1,rt1,rt0,rt0,rt2,rt0,rt96,rt0,rt0,rt400,rt0,rt2,rt6,rt0,rt0,(232559578,1093169),rt2,rt6,rt293,(47696520,5837294),(86832912,3143152),rt294,rt97,rt944] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,(134249530,1989104),(134249530,1989104),rt713,rt24,rt24,rt24,rt713,rt24,rt24,rt24,rt713,rt24,rt1,rt132,rt132,rt97,rt944],
quote90 12055 105927470216 4715318858 165877968 1581717 0 0 [rt2,rt0,rt1,rt0,rt1,rt3,rt0,rt96,rt0,rt0,rt3,rt0,rt2,rt0,rt1,rt2,(232559578,1093169),rt3,rt0,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,rt0,rt132,rt132,rt97,rt167],
quote90 12055 105927470216 4399991917 168066489 1556725 0 0 [rt0,rt0,rt1,rt3,rt0,(210566081,1217368),rt1,rt785,rt1,rt2,(164958008,1592223),rt0,rt1,rt6,rt1,rt1,rt1,rt1,rt0,(85083574,3214498),rt351,rt352,(161615506,1630393),rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt353,rt353,rt353,rt25,rt353,rt353,rt353,rt25,rt353,rt0,rt945,rt945,rt97,rt167],
quote90 12055 105927470216 4855945124 165877968 1581717 0 0 [rt2,rt3,rt1,rt0,rt0,rt0,rt1,rt96,rt1,rt2,rt400,rt0,rt2,rt3,rt2,rt0,rt1,rt1,rt1,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,(189982729,1367709),rt132,rt132,rt97,rt167],
quote90 12055 107291193391 4147242780 186730486 1394645 0 0 [rt0,rt1,rt1,rt0,rt3,rt2,rt1,(139408377,1911418),rt0,rt1,(175337475,1489006),rt0,rt0,rt2,rt1,rt2,rt2,rt1,rt0,(90437194,3017488),rt351,rt352,(163919442,1604083),rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt354,rt354,rt354,rt25,rt354,rt354,rt354,rt25,rt354,rt1,rt946,rt946,rt97,rt167],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt3,rt0,rt1,rt2,rt2,rt0,rt12,rt96,rt3,rt1,rt400,rt3,rt0,rt3,rt3,rt2,rt3,rt0,rt1,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,rt0,rt132,rt132,rt97,rt167],
quote90 12055 105927470216 4095753174 165877968 1581717 0 0 [rt0,rt1,rt1,rt0,rt2,rt2,rt1,rt96,rt2,rt2,rt400,rt6,rt0,rt0,rt6,rt2,rt2,rt1,rt0,rt293,(51378782,5411373),(88273151,3092441),rt294,rt97,rt947] [rt9,rt9,rt9,rt9,rt9,rt9,rt233,rt233,(155640077,1698630),(155640077,1698630),rt714,rt24,rt24,rt24,rt714,rt24,rt24,rt24,rt714,rt24,rt0,rt132,rt132,rt97,rt947],
quote90 0 164096621165 0 250671290 990891 0 0 [rt0,rt1,rt12,rt1,rt0,rt0,rt2,rt2,rt0,rt1,rt2,rt0,rt0,rt0,rt1,rt0,rt2,rt2,rt0,(158113947,1670379),(57106961,4855214),(90513609,3014842),(193044206,1342352),rt948,rt949] [rt401,rt401,rt401,rt401,rt401,rt401,rt438,rt438,(188915522,1376548),rt0,rt438,rt355,rt355,rt355,rt438,rt355,rt355,rt355,rt438,rt355,(243104331,1033622),rt950,rt950,rt948,rt949],
quote90 12055 105927470216 4651374526 165877968 1581717 0 0 [rt1,rt0,rt2,rt2,rt3,rt0,rt3,rt96,rt0,rt2,rt400,rt2,rt2,rt2,rt0,rt0,rt2,rt0,rt2,rt293,(45233989,6163992),(85869745,3182434),rt294,rt97,rt951] [rt9,rt9,rt9,rt9,rt9,rt9,rt292,rt292,rt952,rt952,rt292,rt24,rt24,rt24,rt292,rt24,rt24,rt24,rt292,rt24,rt0,rt132,rt132,rt97,rt951],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt1,rt2,rt1,rt1,rt0,rt1,rt0,rt96,rt0,rt1,rt400,rt1,rt3,rt1,rt0,rt0,rt2,rt2,rt1,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,rt0,rt132,rt132,rt97,rt167],
quote90 12055 105927470216 4939980652 165877968 1581717 0 0 [rt3,rt32,rt16,rt12,rt12,rt0,rt2,rt96,rt2,rt2,rt400,rt0,rt3,rt0,rt0,rt0,rt0,rt2,rt1,rt293,rt351,rt352,rt294,rt97,rt167] [rt9,rt9,rt9,rt9,rt9,rt9,rt25,rt25,rt168,rt168,rt25,rt24,rt24,rt24,rt25,rt24,rt24,rt24,rt25,rt24,rt0,rt132,rt132,rt97,rt167]]
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg mn ≤ 99698141583902661 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 vx1 99698141583902661 := approve _ lg mn tickets _ success amount
theorem total : totalFee p_9_9_8_0_0 99698141583902661 ≤ 102593188831655477 := by decide +kernel
end p_9_9_8_0_0_v

namespace pk1_10_10_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,2246513395,544672636],
![0,0,16247187074,0],
![1066815654517,0,0,0],
![116218437968,65157194792,0,0],
![0,0,0,508937904],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2012410550566,432672364709,36853999842,1233764111],
![60873479347000,240271739122,81645336881,0],
vx0,
![0,624030015323,0,3328],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![635935335966,51513357325,12004901818,249721277]
    | 3 => ![585363918966,51513261048,11046669201,249721295]
    | 4 => ![585363918966,51513261048,11046669201,249721295]
    | 5 => ![1240277826967,87647904617,15551151903,488401154]
    | 7 => vx19
    | 9 => vx19
    | 10 => vx19
    | 12 => ![1032521225875,87647904617,15947329061,488400276]
    | 13 => vx19
    | 15 => ![1625121841967,87941629678,15785890744,483893631]
    | 16 => ![2162855533967,127391731159,31582782943,229603549]
    | 17 => ![1211761180967,87647904617,15551151903,488401154]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt2,rt0,rt2,rt3,rt2,rt954,rt2,rt0,rt1,rt3,rt0,rt0,rt0,rt0,rt0,rt0,rt0,(86612237,3152152),rt316,rt786,rt787,rt439,rt440] [rt10,rt10,rt10,rt10,rt10,rt10,rt553,rt553,rt0,(197081774,1308912),(103221038,2622846),rt608,rt608,rt608,(103221038,2622846),rt608,rt608,rt608,(103221038,2622846),rt608,rt317,rt441,rt441,rt439,rt440],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt381,rt6,rt1,rt373,rt208,rt1,rt554,rt0,rt1,(163032802,1614208),rt0,rt3,rt0,rt0,rt2,rt1,rt2,rt0,(84090573,3254997),rt147,rt551,rt442,rt234,rt235] [rt10,rt10,rt10,rt10,rt10,rt10,rt297,rt297,rt955,rt955,rt719,rt357,rt357,rt357,rt719,rt357,rt357,rt357,rt719,rt357,rt187,rt236,rt236,rt234,rt235],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt584,rt0,rt1,rt208,rt0,rt554,rt2,rt2,(163032802,1614208),rt0,rt0,rt2,rt1,rt1,rt0,rt0,rt2,(84090573,3254997),rt147,rt551,rt442,rt234,rt235] [rt10,rt10,rt10,rt10,rt10,rt10,rt297,rt297,rt955,rt955,rt719,rt357,rt357,rt357,rt719,rt357,rt357,rt357,rt719,rt357,rt187,rt236,rt236,rt234,rt235],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt1,rt2,rt0,rt2,rt2,rt70,rt1,rt1,rt3,rt0,(173698193,1502583),rt2,rt3,rt0,rt1,rt2,(246701790,1013307),rt0,rt6,rt555,rt661,(263993060,944082),rt237,rt80,rt720] [rt4,rt4,rt4,rt4,rt4,rt4,rt556,rt556,rt0,rt0,(116571457,2307338),rt358,rt358,rt358,(116571457,2307338),rt358,rt358,rt358,(116571457,2307338),rt358,rt1,rt81,rt81,rt80,rt720],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt1,rt1,rt1,rt70,rt0,rt1,rt0,rt0,(173698193,1502583),rt2,rt1,rt2,rt0,rt0,rt2,rt2,rt2,rt555,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt0,rt217,rt75,rt75,rt75,rt217,rt75,rt75,rt75,rt217,rt75,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt3,rt0,rt2,rt2,rt0,rt70,rt0,rt244,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt2,rt2,rt0,rt0,rt555,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,(203861321,1255230),rt217,rt75,rt75,rt75,rt217,rt75,rt75,rt75,rt217,rt75,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt2,rt0,rt1,rt2,rt0,rt6,rt244,rt2,rt1,(173698193,1502583),rt0,rt0,rt6,rt6,rt2,rt0,rt0,rt1,rt555,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,(203861321,1255230),rt2,rt217,rt75,rt75,rt75,rt217,rt75,rt75,rt75,rt217,rt75,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt3,rt2,rt16,rt2,rt0,rt12,rt0,rt1,rt1,rt12,rt1,rt1,rt3,rt2,rt12,rt0,rt16,rt3,rt32,(90634242,3010664),rt88,rt2,rt3,rt721,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt1,rt2,rt217,rt75,rt75,rt75,rt217,rt75,rt75,rt75,rt217,rt75,rt3,rt722,rt722,rt721,rt91],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt3,rt41,rt2,rt0,rt0,rt0,rt244,rt0,rt2,rt0,rt6,rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt555,rt88,rt378,rt0,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt2,rt217,rt75,rt75,rt75,rt217,rt75,rt75,rt75,rt217,rt75,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt0,rt2,rt0,rt0,rt2,rt3,rt0,rt1,rt2,rt6,rt0,rt6,rt0,rt2,rt6,rt0,rt1,rt1,rt0,(90209403,3025378),(51357152,5413710),(265544851,938629),(173022495,1508179),(121735928,2208180),(134124486,1990987)] [rt257,rt257,rt257,rt257,rt257,rt257,rt723,rt723,rt0,rt1,(133930233,1993913),rt609,rt609,rt609,(133930233,1993913),rt609,rt609,rt609,rt3,rt609,(163902211,1604279),(121736067,2208177),(121736067,2208177),(121735928,2208180),(134124486,1990987)],
quote90 0 127390948846 0 202924386 1260521 0 0 [rt0,rt0,rt2,rt0,rt2,rt0,rt2,rt2,rt2,rt12,rt0,rt0,rt0,rt0,rt3,rt0,rt2,rt0,rt2,(131780172,2026290),rt662,(267713132,931011),(190912521,1360008),rt724,rt725] [rt143,rt143,rt143,rt143,rt143,rt143,(104823317,2580959),(104823317,2580959),rt2,rt6,(158185251,1669565),rt610,rt610,rt610,(158185251,1669565),rt610,rt610,rt610,(158185251,1669565),rt610,(181594313,1437184),rt726,rt726,rt724,rt725],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt0,rt2,rt1,rt3,rt70,rt2,rt3,rt0,rt2,rt1,rt2,rt2,rt0,rt2,rt3,rt0,rt0,rt1,rt555,rt663,(263878074,944486),rt237,rt80,rt727] [rt4,rt4,rt4,rt4,rt4,rt4,rt557,rt557,rt2,rt2,(115285191,2332034),rt358,rt358,rt358,(115285191,2332034),rt358,rt358,rt358,(115285191,2332034),rt358,rt1,rt81,rt81,rt80,rt727],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt6,rt2,rt3,rt1,rt0,rt244,rt1,rt1,rt0,rt1,rt0,rt2,rt2,rt1,rt0,rt3,rt2,rt555,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt0,(203861321,1255230),rt217,rt75,rt75,rt75,rt217,rt75,rt75,rt75,rt217,rt75,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt3,rt16,rt1,rt3,rt12,rt1,rt244,rt0,rt0,rt1,rt2,rt12,rt2,rt0,rt0,rt3,rt2,rt2,rt555,rt88,rt378,rt1,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt1,rt0,rt217,rt75,rt75,rt75,rt217,rt75,rt75,rt75,rt217,rt75,rt102,rt81,rt81,rt80,rt91]]
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg mn ≤ 91225003856353920 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 vx1 91225003856353920 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_0_0 91225003856353920 ≤ 94197824026819256 := by decide +kernel
end pk1_10_10_0_0_v

namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,95258374184,17112087425,573817388],
![0,58147244100,0,0],
![492629652417,0,0,0],
![583085492116,0,0,0],
![0,0,0,576434318],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2198299889838,671675271251,37950706226,1092571936],
![60873479347000,0,83202969289,0],
vx0,
![0,613405868823,0,3328],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124879,77543387789,14326504345,532028920]
  | some i => match i.val with
    | 1 => ![635935335966,51513357326,12004901818,249721244]
    | 3 => ![585363918966,51513254308,11046669233,249721244]
    | 4 => ![585363811047,51513254308,11046669233,249721244]
    | 5 => ![888100506879,77543387789,14326504419,532028920]
    | 7 => ![718212180879,77543387789,14326504377,532028920]
    | 9 => ![718212180879,77543387789,14326504345,532028920]
    | 10 => ![718212180879,77543387789,14326504419,532028920]
    | 12 => ![718212133859,77543387789,14326504345,532028920]
    | 13 => ![760936628879,77543387789,14326504345,532028920]
    | 15 => ![1266050435380,78077086001,14980594196,519470135]
    | 16 => ![1684838849875,162540982563,27521417590,300253567]
    | 17 => ![940742580879,77543387789,14326504419,532028920]
    | 18 => ![718212180879,77543387789,14326504419,532028920]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt2,rt465,rt325,rt308,rt6,(139435896,1911004),rt2,rt0,(154379198,1713029),rt0,rt3,rt0,rt2,rt6,rt0,rt2,rt0,(79627135,3442202),rt316,rt786,rt787,rt439,rt440] [rt11,rt11,rt11,rt11,rt11,rt11,rt728,rt728,(181187546,1440553),(181187546,1440553),(94836314,2865904),rt611,rt611,rt611,(94836314,2865904),rt611,rt611,rt611,(94836314,2865904),rt611,rt317,rt441,rt441,rt439,rt440],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt382,rt225,rt136,rt137,rt138,rt6,rt789,rt6,rt1,rt1,rt2,rt0,rt0,rt6,rt2,rt1,rt3,rt0,(77105471,3561818),rt147,rt551,rt442,rt234,rt235] [rt11,rt11,rt11,rt11,rt11,rt11,rt403,rt403,rt956,rt956,rt729,rt359,rt359,rt359,rt729,rt359,rt359,rt359,rt729,rt359,rt187,rt236,rt236,rt234,rt235],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt225,rt136,rt137,rt138,rt2,rt3,rt6,rt2,(149490257,1768858),rt2,rt0,rt0,rt6,rt6,rt2,rt2,rt3,(77105471,3561818),rt147,rt6,rt442,rt234,rt235] [rt11,rt11,rt11,rt11,rt11,rt11,rt403,rt403,rt956,rt956,rt729,rt359,rt359,rt359,rt729,rt359,rt359,rt359,rt729,rt359,rt187,rt236,rt236,rt234,rt235],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt1,rt0,rt1,rt1,rt309,rt0,rt3,rt0,rt1,rt957,rt0,rt0,rt0,rt0,rt3,(227815847,1119957),rt2,rt6,rt480,rt813,(263712998,945066),rt612,rt258,(133199233,2004921)] [rt5,rt5,rt5,rt5,rt5,rt5,rt730,rt730,rt1,rt3,(105053875,2575462),rt169,rt169,rt169,(105053875,2575462),rt169,rt169,rt169,(105053875,2575462),rt169,(148955198,1774969),rt259,rt259,rt258,(133199233,2004921)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt0,rt2,rt2,rt0,rt0,rt49,rt1,rt558,rt1,rt1,rt1,rt2,rt1,rt1,rt2,rt2,(227815847,1119957),rt2,rt0,rt480,rt226,rt958,rt612,rt258,rt444] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt0,rt3,rt313,rt119,rt119,rt119,rt313,rt119,rt119,rt119,rt313,rt119,rt3,rt259,rt259,rt258,rt444],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt1,rt0,rt0,rt0,rt49,rt2,rt1,rt0,rt6,rt3,rt6,rt0,rt6,rt1,rt3,rt0,rt3,rt1,rt480,rt226,rt958,rt612,rt258,rt444] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt0,rt0,rt313,rt119,rt119,rt119,rt313,rt119,rt119,rt119,rt313,rt119,rt280,rt259,rt259,rt258,rt444],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt2,rt250,rt126,rt49,rt6,rt1,rt0,rt1,rt957,rt2,rt0,rt0,rt1,rt41,rt0,rt1,rt0,rt480,rt226,rt958,rt612,rt258,rt444] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt559,rt559,rt313,rt119,rt119,rt119,rt313,rt119,rt119,rt119,rt313,rt119,rt280,rt259,rt259,rt258,rt444],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt16,rt2,rt16,rt0,rt2,rt49,rt1,rt558,rt2,rt12,rt16,rt0,rt12,rt2,rt12,rt2,rt16,rt3,rt1,rt480,rt226,rt2,rt0,rt258,rt444] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt1,rt0,rt313,rt119,rt119,rt119,rt313,rt119,rt119,rt119,rt313,rt119,rt280,rt259,rt259,rt258,rt444],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt1,rt1,rt6,rt312,rt126,rt374,rt2,(152928510,1729595),rt6,rt0,rt3,rt0,rt2,rt1,rt1,rt0,rt2,rt2,rt2,rt480,rt815,(263200241,946868),rt612,rt258,(132940243,2008821)] [rt5,rt5,rt5,rt5,rt5,rt5,rt731,rt731,rt559,rt559,(99318028,2735987),rt169,rt169,rt169,(99318028,2735987),rt169,rt169,rt169,(99318028,2735987),rt169,(144771355,1830658),rt259,rt259,rt258,(132940243,2008821)],
quote90 12055 78076300108 5434260628 137436572 1941111 0 0 [rt0,rt1,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt41,(163738139,1606153),rt2,rt0,rt1,rt6,rt0,rt2,rt0,rt0,(84454378,3240159),(50570045,5498755),rt6,(173551861,1503795),(122108382,2201029),(133968988,1993329)] [rt254,rt254,rt254,rt254,rt254,rt254,(73580488,3737476),(73580488,3737476),(192171694,1349579),rt0,(122101694,2201157),rt613,rt613,rt613,(122101694,2201157),rt613,rt613,rt613,(122101694,2201157),rt613,(161390223,1632965),(122108520,2201026),(122108520,2201026),(122108382,2201029),(133968988,1993329)],
quote90 0 162540201744 0 226152863 1129348 0 0 [rt0,rt1,rt16,rt1,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt3,rt1,rt1,rt1,(117456545,2290344),rt821,rt6,(187754379,1386165),(132101070,2021458),(134821918,1980485)] [rt227,rt227,rt1,rt1,rt227,rt227,(92470357,2947069),(92470357,2947069),rt0,rt1,(140991564,1887577),rt614,rt614,rt614,(140991564,1887577),rt614,rt614,rt614,(140991564,1887577),rt614,rt0,(132101208,2021456),(132101208,2021456),(132101070,2021458),(134821918,1980485)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt1,rt6,rt2,rt2,rt411,rt6,rt1,rt6,rt0,rt957,rt1,rt1,rt2,rt2,rt2,rt2,rt0,rt0,rt480,rt825,(263925264,944320),rt612,rt258,(133306447,2003306)] [rt5,rt5,rt5,rt5,rt5,rt5,rt732,rt732,rt559,rt559,(107428350,2518847),rt169,rt169,rt169,(107428350,2518847),rt169,rt169,rt169,(107428350,2518847),rt169,(150687188,1755190),rt259,rt259,rt258,(133306447,2003306)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt6,rt250,rt2,rt49,rt6,rt558,rt2,rt2,rt957,rt2,rt0,rt2,rt0,rt2,rt2,rt1,rt2,rt480,rt226,rt958,rt612,rt258,rt444] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt559,rt559,rt313,rt119,rt119,rt119,rt313,rt119,rt119,rt119,rt313,rt119,rt280,rt259,rt259,rt258,rt444],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt1,rt1,rt16,rt0,rt3,rt16,rt1,rt32,rt2,rt0,rt32,rt0,rt3,rt0,rt3,rt3,rt1,rt1,rt2,rt480,(46124938,6041415),rt6,rt0,rt258,(133090831,2006553)] [rt5,rt5,rt5,rt5,rt5,rt5,rt733,rt733,rt1,rt1,(102653099,2639309),rt169,rt169,rt169,(102653099,2639309),rt169,rt169,rt169,(102653099,2639309),rt169,rt3,rt259,rt259,rt258,(133090831,2006553)]]
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg mn ≤ 83408837822417648 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 vx1 83408837822417648 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_2_0 83408837822417648 ≤ 86271460785138080 := by decide +kernel
end pk1_10_10_2_0_v

namespace pk1_10_10_8_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,0,544672636],
![0,0,16169174972,0],
![500832302445,0,0,0],
![0,35427440206,0,0],
![0,0,0,641103717],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2574222148606,750369135573,56106646934,1302326315],
![16907999857001,0,54740341785,0],
![16982449788805,0,0,0],
![0,576334738167,0,4133],
vx60] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => ![635935335964,51513253241,12004901819,249721349]
    | 3 => ![585363811676,51513487353,11046669338,249721349]
    | 4 => ![585363811676,51513487353,11046669338,249721349]
    | 5 => vx61
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => ![1032521344331,87647904617,15947328925,488401234]
    | 13 => vx2
    | 15 => ![1624869515966,87951001085,15793385100,482625724]
    | 16 => ![1997651909951,122903807368,34486940132,409996364]
    | 17 => vx62
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt6,rt0,rt0,rt1,rt0,rt954,rt2,rt0,rt3,rt1,rt2,rt2,rt0,rt6,rt0,rt1,rt2,(80495064,3401637),rt241,rt242,rt321,rt149,rt150] [rt10,rt10,rt10,rt10,rt10,rt10,rt553,rt553,(144860086,1829322),(144860086,1829322),(72449645,3799206),rt218,rt218,rt218,(72449645,3799206),rt218,rt218,rt218,(72449645,3799206),rt218,rt1,rt350,rt350,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt381,rt584,rt1,rt373,rt208,rt0,rt554,rt1,rt0,(151172978,1749642),rt3,rt1,rt2,rt1,rt6,rt0,rt0,rt0,(77973401,3520648),rt99,rt100,rt151,rt57,rt58] [rt10,rt10,rt10,rt10,rt10,rt10,rt297,rt297,rt959,rt959,rt734,rt218,rt218,rt218,rt734,rt218,rt218,rt218,rt734,rt218,rt0,rt166,rt166,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt804,rt1,rt6,rt1,rt0,rt208,rt383,rt554,rt1,rt0,rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt3,rt2,(77973401,3520648),rt99,rt100,rt151,rt57,rt58] [rt10,rt10,rt10,rt10,rt10,rt10,rt297,rt297,rt959,rt959,rt734,rt218,rt218,rt218,rt734,rt218,rt218,rt218,rt734,rt218,rt0,rt166,rt166,rt57,rt58],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt6,rt1,rt3,rt0,rt70,rt1,(190298088,1365097),rt1,rt2,rt3,rt0,rt3,rt2,rt0,rt2,(229857402,1108429),rt2,rt2,rt560,rt763,rt764,rt133,rt42,rt502] [rt4,rt4,rt4,rt4,rt4,rt4,rt556,rt556,rt0,rt0,(85800063,3185276),rt66,rt66,rt66,(85800063,3185276),rt66,rt66,rt66,(85800063,3185276),rt66,rt3,rt82,rt82,rt42,rt502],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt1,rt3,rt1,rt1,rt70,(219030256,1169570),rt244,rt2,rt0,(161838369,1627848),rt1,rt1,rt0,rt1,rt2,(229857402,1108429),(196432991,1314285),rt2,rt560,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt404,rt1,rt219,rt66,rt66,rt66,rt219,rt66,rt66,rt66,rt219,rt66,rt460,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt0,rt0,rt2,rt2,rt1,rt0,rt244,rt0,rt41,rt1,rt2,rt0,rt6,rt3,rt0,rt1,rt1,rt2,rt560,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt1,rt404,rt219,rt66,rt66,rt66,rt219,rt66,rt66,rt66,rt219,rt66,rt0,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt0,rt2,rt2,rt3,rt1,rt1,rt244,rt1,rt0,rt1,rt2,rt2,rt0,rt0,rt6,rt0,rt1,rt0,rt560,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt404,rt404,rt219,rt66,rt66,rt66,rt219,rt66,rt66,rt66,rt219,rt66,rt460,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt12,rt0,rt12,rt2,rt3,rt12,rt1,rt244,rt1,rt32,rt3,rt0,rt16,rt0,rt1,rt3,rt0,rt32,rt12,(84517069,3237602),rt111,rt112,rt1,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt404,rt404,rt219,rt615,rt615,rt615,rt219,rt615,rt615,rt615,rt219,rt615,rt1,rt735,rt735,rt42,rt61],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt2,rt0,rt1,rt0,rt1,rt244,rt1,rt2,rt1,rt0,rt0,rt0,rt1,rt2,rt0,rt3,rt1,rt560,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt404,rt404,rt219,rt66,rt66,rt66,rt219,rt66,rt66,rt66,rt219,rt66,rt0,rt82,rt82,rt42,rt61],
quote90 12055 87950217584 4959727167 144893370 1828820 0 0 [rt1,rt0,rt0,rt2,rt0,rt0,rt0,rt1,rt0,rt2,(163074254,1613734),rt2,rt0,rt2,rt2,rt1,rt2,rt0,rt0,(84111953,3254125),(50113415,5548315),(87778230,3109583),(161732146,1629061),(113792200,2367113),(128378232,2080648)] [rt736,rt736,rt736,rt736,rt736,rt736,(80556919,3399115),(80556919,3399115),rt0,rt0,(103147460,2624979),rt616,rt616,rt616,(103147460,2624979),rt616,rt616,rt616,(103147460,2624979),rt616,rt2,(113792338,2367109),(113792338,2367109),(113792200,2367113),(128378232,2080648)],
quote90 0 122903019346 0 250671290 990891 0 0 [rt2,rt1,rt6,rt0,rt1,rt3,rt3,rt6,rt1,rt2,rt1,rt2,rt2,rt0,rt2,rt2,rt1,rt0,rt2,(133305519,2003320),rt767,rt768,rt830,rt503,rt504] [rt180,rt180,rt180,rt180,rt180,rt180,(97371638,2792410),(97371638,2792410),(239859446,1051946),(239859446,1051946),(119962180,2242236),rt617,rt617,rt617,(119962180,2242236),rt617,rt617,rt617,(119962180,2242236),rt617,rt0,rt737,rt737,rt503,rt504],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt0,rt1,rt1,rt1,rt70,rt3,rt1,rt0,rt0,(161838369,1627848),rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt6,rt560,rt770,rt771,rt133,rt42,rt505] [rt4,rt4,rt4,rt4,rt4,rt4,rt557,rt557,rt1,(168981863,1546272),(84513797,3237736),rt66,rt66,rt66,(84513797,3237736),rt66,rt66,rt66,(84513797,3237736),rt66,rt0,rt82,rt82,rt42,rt505],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt1,rt6,rt1,rt2,rt1,rt0,rt244,rt0,rt1,(161838369,1627848),rt0,rt0,rt2,rt2,rt2,rt3,rt0,rt2,rt560,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt404,rt404,rt219,rt66,rt66,rt66,rt219,rt66,rt66,rt66,rt219,rt66,rt1,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt12,rt3,rt2,rt12,rt12,rt0,rt1,rt1,rt0,rt1,rt1,rt12,rt1,rt3,rt1,rt2,rt1,rt1,rt560,rt111,rt112,rt1,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt404,rt404,rt219,rt66,rt66,rt66,rt219,rt66,rt66,rt66,rt219,rt66,rt0,rt82,rt82,rt42,rt61]]
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg mn ≤ 88190319468177085 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 vx1 88190319468177085 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_10_8_0 88190319468177085 ≤ 91163139638642421 := by decide +kernel
end pk1_10_10_8_0_v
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

namespace pk1_10_2_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463983,76355444412,946899874,544672636],
![0,0,19519958541,0],
![1826066639286,0,0,0],
![0,88036757346,0,0],
vx0,
![0,0,0,417657594],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1513761727765,390650887554,24115679711,1159857245],
![63161971163001,883443669045,101013988416,0],
vx56,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901818,249721277]
    | 3 => ![585363914964,51513296316,11046669235,249721295]
    | 4 => ![585363914964,51513296316,11046669241,249721295]
    | 5 => ![1240277826965,87647904617,15551151903,488400647]
    | 7 => vx20
    | 9 => vx20
    | 10 => vx20
    | 12 => ![1032521234471,87647904617,15947329048,488400507]
    | 13 => vx20
    | 15 => ![1625121837965,87941629678,15785890744,483893942]
    | 16 => ![2271035278582,121684695154,29681063038,300253567]
    | 17 => ![1211761180966,87647904617,15551151903,488400647]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt1,rt2,rt2,rt2,rt463,rt1,rt954,rt3,rt0,(177988875,1467046),rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt2,(91804758,2970122),rt593,(272609579,913806),rt923,rt544,rt545] [rt10,rt10,rt10,rt10,rt10,rt10,rt553,rt553,(208897091,1226793),rt2,(132225663,2019581),rt618,rt618,rt618,(132225663,2019581),rt618,rt618,rt618,(132225663,2019581),rt618,rt594,rt546,rt546,rt544,rt545],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt381,rt6,rt1,rt373,rt208,rt2,rt554,rt3,rt0,rt1,rt2,rt1,rt1,rt2,rt41,rt2,rt1,rt0,(89283094,3057461),rt333,rt602,rt547,rt288,rt289] [rt10,rt10,rt10,rt10,rt10,rt10,rt297,rt297,rt2,rt0,rt738,rt360,rt360,rt360,rt738,rt360,rt360,rt360,rt738,rt360,rt334,rt290,rt290,rt288,rt289],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt381,rt584,rt2,rt1,rt208,rt3,rt554,rt1,rt1,(173099935,1507538),rt0,rt0,rt1,rt1,rt1,rt2,rt3,rt3,(89283094,3057461),rt333,rt602,rt547,rt288,rt289] [rt10,rt10,rt10,rt10,rt10,rt10,rt297,rt297,(203159173,1259195),rt2,rt738,rt360,rt360,rt360,rt738,rt360,rt360,rt360,rt738,rt360,rt334,rt290,rt290,rt288,rt289],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt2,rt1,rt0,rt70,rt1,(190298088,1365097),rt0,rt1,rt1,rt0,rt0,rt2,rt1,rt3,rt6,rt0,rt41,rt561,(48878179,5694954),(273803042,909612),rt739,rt298,(138295630,1928175)] [rt4,rt4,rt4,rt4,rt4,rt4,rt556,rt556,rt0,rt1,(145576082,1818540),rt361,rt361,rt361,(145576082,1818540),rt361,rt361,rt361,(145576082,1818540),rt361,(128654712,2075339),rt299,rt299,rt298,(138295630,1928175)],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt2,rt1,rt3,rt0,rt70,rt1,rt1,rt3,rt3,rt0,rt1,rt0,rt3,rt2,rt1,rt0,rt1,rt1,rt561,rt213,rt960,rt739,rt298,rt362] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt0,rt238,rt76,rt76,rt76,rt238,rt76,rt76,rt76,rt238,rt76,rt214,rt299,rt299,rt298,rt362],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt0,rt0,rt0,rt1,rt70,rt0,rt3,rt0,rt2,rt1,rt6,rt3,rt6,rt2,rt1,rt1,rt0,rt0,rt561,rt213,rt960,rt739,rt298,rt362] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt1,rt238,rt76,rt76,rt76,rt238,rt76,rt76,rt76,rt238,rt76,rt214,rt299,rt299,rt298,rt362],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt2,rt1,rt41,rt3,rt1,rt3,rt0,rt244,rt0,rt2,rt3,rt2,rt0,rt0,rt0,rt0,rt2,rt0,rt1,rt561,rt213,rt6,rt0,rt298,rt362] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt619,rt619,rt238,rt76,rt76,rt76,rt238,rt76,rt76,rt76,rt238,rt76,rt214,rt299,rt299,rt298,rt362],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt12,rt0,rt3,rt0,(245343478,1020978),rt16,rt1,rt3,rt0,rt12,rt32,rt2,rt16,rt1,rt16,rt0,rt12,rt1,rt12,(95826762,2837193),rt213,rt6,(182948801,1425966),(128719935,2074087),rt362] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt0,rt238,rt76,rt76,rt76,rt238,rt76,rt76,rt76,rt238,rt76,rt214,(128720073,2074084),(128720073,2074084),(128719935,2074087),rt362],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt6,rt0,rt2,rt1,rt1,rt244,rt0,rt3,rt1,rt1,rt0,rt2,rt0,rt2,rt2,rt1,rt0,rt561,rt213,rt960,rt739,rt298,rt362] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt619,rt619,rt238,rt76,rt76,rt76,rt238,rt76,rt76,rt76,rt238,rt76,rt214,rt299,rt299,rt298,rt362],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt2,rt3,rt0,rt0,rt2,rt1,rt1,rt0,rt1,rt41,rt1,rt6,rt2,rt2,rt2,rt1,rt1,rt0,rt1,(95401924,2849508),(52845644,5255278),(275354833,904160),(182765972,1427480),(128591298,2076557),(139079426,1916372)] [rt257,rt257,rt257,rt257,rt257,rt257,rt723,rt723,rt1,rt2,(162934858,1615326),rt620,rt620,rt620,rt1,rt620,rt620,rt620,(162934858,1615326),rt620,(139097675,1916097),(128591437,2076554),(128591437,2076554),(128591298,2076557),(139079426,1916372)],
quote90 1413 121683910002 4958077 202924386 1260521 0 0 [rt1,rt0,rt16,rt0,rt1,rt1,rt2,rt0,rt1,rt1,rt0,rt2,rt0,rt1,rt1,rt2,rt3,rt0,rt2,(131968168,2023459),(59504546,4654043),rt6,(198502294,1297146),(139663149,1907581),(140394932,1896562)] [rt286,rt286,rt286,rt286,rt1,rt286,(109702873,2464615),(109702873,2464615),rt1,rt0,(192069434,1350426),rt621,rt621,rt621,(192069434,1350426),rt621,rt621,rt621,(192069434,1350426),rt621,(156624907,1687383),(139663287,1907579),(139663287,1907579),(139663149,1907581),(140394932,1896562)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt3,rt0,rt2,rt0,rt0,rt0,rt1,(186425666,1397169),rt0,rt1,rt1,rt0,rt2,rt1,rt0,rt1,rt0,rt1,rt1,rt561,(48584195,5729854),(273688056,910016),rt0,rt298,(138237551,1929049)] [rt4,rt4,rt4,rt4,rt4,rt4,rt557,rt557,rt2,rt619,(144289816,1837909),rt361,rt361,rt361,(144289816,1837909),rt361,rt361,rt361,(144289816,1837909),rt361,(127880900,2090197),rt299,rt299,rt298,(138237551,1929049)],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt3,rt2,rt2,rt1,rt0,rt0,rt0,rt244,rt0,rt0,rt1,rt2,rt1,rt0,rt0,rt2,rt2,rt3,rt1,rt561,rt213,rt960,rt739,rt298,rt362] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt619,rt619,rt238,rt76,rt76,rt76,rt238,rt76,rt76,rt76,rt238,rt76,rt214,rt299,rt299,rt298,rt362],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt16,rt3,rt12,rt2,rt12,rt3,rt3,rt12,rt1,rt2,rt3,rt2,rt1,rt3,rt2,rt3,rt1,rt1,rt0,rt561,rt213,rt6,rt739,rt298,rt362] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt0,rt1,rt12,rt76,rt76,rt76,rt238,rt76,rt76,rt76,rt238,rt76,rt214,rt299,rt299,rt298,rt362]]
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg mn ≤ 93954605800019431 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 vx1 93954605800019431 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_10_2_0_0 93954605800019431 ≤ 96927425970484767 := by decide +kernel
end pk1_10_2_0_0_v

namespace pk1_14_10_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx26,
vx0,
![593634496691,114755480412,10558167391,0],
vx0,
![61052236571,0,0,0],
![0,0,0,1273472933],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2568153850957,1050195692090,126434869800,0],
![60873479347000,0,0,680011513],
vx56,
vx0,
![0,236174510044,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901819,249721277]
    | 3 => ![585363918965,51513318878,11046669345,249721296]
    | 4 => ![585363918965,51513318878,11046669345,249721296]
    | 5 => ![1240277826966,87647904617,15551151904,488401154]
    | 7 => vx21
    | 9 => vx21
    | 10 => vx21
    | 12 => ![1032521238893,87647904617,15947329049,488400276]
    | 13 => vx21
    | 15 => ![1624141257966,87830933696,15815019419,483334719]
    | 16 => ![2162855533966,190425717753,31582782944,300253567]
    | 17 => ![1211761180966,87647904617,15551151904,488401154]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt0,rt2,rt463,rt0,rt407,rt6,rt3,rt749,rt6,rt1,rt2,rt2,rt2,rt1,rt0,rt0,rt750,rt316,rt786,rt787,rt439,rt440] [rt10,rt10,rt10,rt10,rt10,rt10,rt421,rt421,(149563612,1768021),(149563612,1768021),rt302,rt106,rt106,rt106,rt302,rt106,rt106,rt106,rt302,rt106,rt317,rt441,rt441,rt439,rt440],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt381,rt6,rt0,rt373,rt1,rt383,rt202,rt41,rt0,rt415,rt6,rt0,rt2,rt0,rt0,rt644,rt1,rt2,rt416,rt147,rt551,rt442,rt234,rt235] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt961,rt961,rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt187,rt236,rt236,rt234,rt235],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt0,rt6,rt0,rt0,rt208,rt0,rt202,rt2,rt0,rt415,rt2,rt0,rt2,rt0,rt0,rt644,rt0,rt3,rt416,rt147,rt551,rt442,rt234,rt235] [rt10,rt10,rt10,rt10,rt10,rt10,rt224,rt224,rt961,rt961,rt134,rt17,rt17,rt17,rt134,rt17,rt17,rt17,rt134,rt17,rt187,rt236,rt236,rt234,rt235],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt0,rt2,rt1,rt70,rt0,rt33,rt3,rt2,rt740,rt2,rt0,rt2,rt0,rt2,(189197927,1374209),rt0,rt6,rt562,rt661,(263993060,944082),rt237,rt80,rt720] [rt4,rt4,rt4,rt4,rt4,rt4,rt422,rt422,rt3,rt1,(115263972,2332442),rt89,rt89,rt89,(115263972,2332442),rt89,rt89,rt89,(115263972,2332442),rt89,rt836,rt81,rt81,rt80,rt720],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt1,rt2,rt0,rt0,rt70,rt0,rt33,rt1,rt1,rt740,rt0,rt0,rt2,rt0,rt3,(189197927,1374209),rt0,rt0,rt562,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt363,rt363,rt239,rt77,rt77,rt77,rt239,rt77,rt77,rt77,rt239,rt77,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt33,rt2,rt2,rt740,rt6,rt3,rt6,rt0,rt3,rt0,rt1,rt0,rt562,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt363,rt363,rt239,rt77,rt77,rt77,rt239,rt77,rt77,rt77,rt239,rt77,rt3,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt2,rt6,rt0,rt2,rt0,rt2,rt33,rt41,rt1,rt740,rt2,rt1,rt6,rt0,rt0,rt0,rt0,rt3,rt562,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt363,rt363,rt239,rt77,rt77,rt77,rt239,rt77,rt77,rt77,rt239,rt77,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt12,rt2,rt12,rt0,rt2,rt1,rt0,rt409,rt2,rt12,rt12,rt0,rt12,rt3,rt52,rt0,rt16,rt16,rt12,(69751260,3947333),rt88,rt2,(173205325,1506665),rt721,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,(158715479,1663510),(158715479,1663510),rt239,rt77,rt77,rt77,rt239,rt77,rt77,rt77,rt239,rt77,rt102,rt722,rt722,rt721,rt91],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt1,rt41,rt1,rt0,rt3,rt0,rt33,rt6,rt1,rt3,rt6,rt3,rt41,rt0,rt2,rt0,rt0,rt0,rt562,rt88,rt6,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt363,rt363,rt239,rt77,rt77,rt77,rt239,rt77,rt77,rt77,rt239,rt77,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt893,rt2,rt2,(134557042,1984473),rt41,rt1,rt0,(235474843,1076707),rt1,rt1,rt1,rt0,(69403076,3969005),(51347044,5414802),(265540897,938643),(173055484,1507906),rt962,rt963] [rt198,rt198,rt198,rt198,rt198,rt198,rt696,rt696,(157923204,1672557),(157923204,1672557),(137074402,1946565),rt215,rt215,rt215,(137074402,1946565),rt215,rt215,rt215,(137074402,1946565),rt215,rt3,rt964,rt964,rt962,rt963],
quote90 0 190424936934 0 250671290 990891 0 0 [rt0,rt3,rt16,rt0,rt2,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt1,rt2,rt1,rt2,(110897190,2436139),rt662,rt6,(190912521,1360008),rt724,rt725] [rt143,rt143,rt143,rt0,rt1,rt0,(130485056,2045793),(130485056,2045793),rt0,rt2,(167683166,1561102),rt622,rt622,rt622,(167683166,1561102),rt622,rt622,rt622,rt1,rt622,rt0,rt726,rt726,rt724,rt725],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt2,rt2,rt6,rt0,rt2,rt0,rt0,rt33,rt6,rt0,rt740,rt6,rt2,rt6,rt0,rt0,rt0,rt3,rt0,rt562,rt663,rt6,rt237,rt80,rt727] [rt4,rt4,rt4,rt4,rt4,rt4,rt423,rt423,rt363,rt363,(113643715,2370653),rt89,rt89,rt89,(113643715,2370653),rt89,rt89,rt89,(113643715,2370653),rt89,rt1,rt81,rt81,rt80,rt727],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt3,rt41,rt0,rt0,rt0,rt0,rt33,rt6,rt1,rt740,rt2,rt3,rt6,rt2,rt3,rt1,rt3,rt1,rt562,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt363,rt363,rt239,rt77,rt77,rt77,rt239,rt77,rt77,rt77,rt239,rt77,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt3,rt0,rt1,rt12,rt0,rt33,rt3,rt0,rt52,rt1,rt12,rt1,rt0,rt1,rt1,rt2,rt2,rt562,rt88,rt378,rt0,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt44,rt44,rt363,rt363,rt239,rt77,rt77,rt77,rt239,rt77,rt77,rt77,rt32,rt77,rt102,rt81,rt81,rt80,rt91]]
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg mn ≤ 89515806808982663 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 vx1 89515806808982663 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_0_0 89515806808982663 ≤ 92488626979447999 := by decide +kernel
end pk1_14_10_0_0_v

namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
vx0,
![392311319203,0,10644768481,0],
![0,63438297466,0,0],
vx0,
![0,0,0,1135446876],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx70,
![16907999857001,270653930373,0,782146050],
![17026905558652,0,0,0],
![0,565710591666,0,0],
vx65] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504489,532028409]
  | some i => match i.val with
    | 1 => vx66
    | 3 => ![585363813137,51513487354,11046669222,249721465]
    | 4 => ![585363813137,51513487354,11046669222,249721465]
    | 5 => ![888100506877,77543387789,14326504489,532028409]
    | 7 => vx40
    | 9 => vx40
    | 10 => vx40
    | 12 => vx40
    | 13 => ![760936555853,77543387789,14326504489,532028409]
    | 15 => ![1266441862878,78221676128,14968968655,516709879]
    | 16 => ![1545057033877,118627640135,29978679873,463766449]
    | 17 => ![940742580877,77543387789,14326504489,532028409]
    | 18 => vx40
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt2,rt2,rt2,rt0,rt308,rt410,rt572,rt6,rt0,rt487,rt2,rt0,rt6,rt0,rt1,rt0,rt488,rt0,rt489,rt241,rt242,rt321,rt149,rt150] [rt11,rt11,rt11,rt11,rt11,rt11,rt497,rt497,(142461086,1865448),(142461086,1865448),rt189,rt56,rt56,rt56,rt189,rt56,rt56,rt56,rt189,rt56,rt0,rt350,rt350,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt382,rt225,rt136,rt137,rt138,rt191,rt326,rt6,rt0,rt275,rt2,rt0,rt2,rt0,rt0,rt418,rt319,rt0,rt276,rt99,rt100,rt151,rt57,rt58] [rt11,rt11,rt11,rt11,rt11,rt11,rt279,rt279,rt965,rt965,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt0,rt166,rt166,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt225,rt136,rt137,rt138,rt191,rt326,rt6,rt3,rt275,rt2,rt754,rt6,rt0,rt0,rt418,rt319,rt2,rt276,rt99,rt100,rt151,rt57,rt58] [rt11,rt11,rt11,rt11,rt11,rt11,rt279,rt279,rt965,rt965,rt79,rt18,rt18,rt18,rt79,rt18,rt18,rt18,rt79,rt18,rt496,rt166,rt166,rt57,rt58],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt2,rt0,rt0,rt1,rt309,rt53,rt36,rt1,rt2,rt623,rt2,rt3,rt1,rt2,rt0,(180951217,1442511),(171095161,1524142),(247240271,1010266),rt481,rt578,rt579,rt114,rt43,rt516] [rt5,rt5,rt5,rt5,rt5,rt5,rt499,rt499,rt364,rt364,(83856071,3264561),rt170,rt170,rt170,(83856071,3264561),rt170,rt170,rt170,(83856071,3264561),rt170,rt1,rt105,rt105,rt43,rt516],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt0,rt2,rt1,rt0,rt49,rt53,rt36,rt1,rt0,rt623,rt0,rt0,rt0,rt2,rt1,rt0,rt1,rt1,rt481,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt364,rt364,rt314,rt120,rt120,rt120,rt314,rt120,rt120,rt120,rt314,rt120,rt0,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt3,rt1,rt0,rt49,rt1,rt36,rt1,rt6,rt623,rt2,rt2,rt2,rt0,rt1,rt1,rt1,rt1,rt481,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt364,rt1,rt314,rt120,rt120,rt120,rt314,rt120,rt120,rt120,rt314,rt120,rt0,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt1,rt966,rt250,rt126,rt49,rt53,rt36,rt6,rt1,rt623,rt6,rt2,rt2,rt0,rt12,(180951217,1442511),rt3,rt0,rt481,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt364,rt364,rt314,rt120,rt120,rt120,rt314,rt120,rt120,rt120,rt314,rt120,rt0,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt3,rt0,rt12,rt1,rt0,rt12,rt3,rt36,rt1,rt16,rt12,rt2,rt1,rt2,rt3,rt1,rt0,rt16,rt12,rt481,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt364,rt3,rt314,rt120,rt120,rt120,rt314,rt120,rt120,rt120,rt314,rt120,rt0,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt2,rt6,rt312,rt2,rt374,rt53,rt36,rt6,rt0,rt623,rt6,rt1,rt2,rt2,rt1,rt1,rt1,rt2,rt481,rt580,rt581,rt114,rt43,rt518] [rt5,rt5,rt5,rt5,rt5,rt5,rt500,rt500,rt364,rt364,(76630859,3584332),rt170,rt170,rt170,(76630859,3584332),rt170,rt170,rt170,(76630859,3584332),rt170,rt3,rt105,rt105,rt43,rt518],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt0,rt1,rt1,rt1,rt2,rt0,rt2,rt773,rt1,rt2,(130682301,2042823),rt6,rt1,rt2,rt2,rt6,rt0,rt3,rt3,(67404525,4093401),(49332943,5640967),(87472965,3120156),(162239857,1623263),rt668,rt669] [rt140,rt140,rt140,rt140,rt140,rt140,rt819,rt819,(153375619,1724489),(153375619,1724489),(105352746,2568336),rt624,rt624,rt624,(105352746,2568336),rt624,rt624,rt624,(105352746,2568336),rt624,rt0,rt967,rt967,rt668,rt669],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt1,rt2,rt6,rt6,rt6,rt1,rt2,rt1,rt0,rt1,rt3,rt2,rt2,rt6,rt2,rt2,rt1,rt2,rt1,(106903765,2531355),rt671,rt672,rt848,rt520,rt521] [rt175,rt175,rt175,rt175,rt0,rt175,(98892733,2748316),(98892733,2748316),rt3,rt0,(121183149,2218794),rt625,rt625,rt625,(121183149,2218794),rt625,rt625,rt625,(121183149,2218794),rt625,rt0,rt968,rt968,rt520,rt521],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt1,rt0,rt0,rt1,rt1,rt411,rt0,rt36,rt0,rt2,rt623,rt3,rt2,rt2,rt2,rt1,rt0,rt1,rt0,rt481,rt582,rt583,rt114,rt43,rt522] [rt5,rt5,rt5,rt5,rt5,rt5,rt501,rt501,rt364,rt364,(86847100,3142574),rt170,rt170,rt170,(86847100,3142574),rt170,rt170,rt170,(86847100,3142574),rt170,rt0,rt105,rt105,rt43,rt522],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt6,rt250,rt2,rt49,rt53,rt36,rt2,rt0,rt623,(278341584,893665),rt1,rt6,rt2,rt1,rt1,rt1,rt1,rt481,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt364,rt364,rt314,rt120,rt120,rt120,rt314,rt120,rt120,rt120,rt314,rt120,rt0,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt3,rt3,rt12,rt1,rt12,rt12,rt0,rt32,rt1,rt0,rt16,rt2,rt3,rt1,rt2,rt1,rt0,(164924840,1592601),rt0,rt481,(44883802,6213562),(85732776,3188021),rt3,rt43,rt969] [rt5,rt5,rt5,rt5,rt5,rt5,rt970,rt970,rt3,rt1,(80831912,3387899),rt170,rt170,rt170,(80831912,3387899),rt170,rt170,rt170,(80831912,3387899),rt170,rt0,rt105,rt105,rt43,rt969]]
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg mn ≤ 79595809765325474 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 vx1 79595809765325474 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_10_10_0 79595809765325474 ≤ 82458432728045906 := by decide +kernel
end pk1_14_10_10_0_v

namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx28,
vx0,
vx63,
vx51,
![0,7239721623,0,0],
![0,132079773695,0,1556500787],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2726468742593,1278135765250,41382440002,0],
![60873479347000,0,87313029357,447816687],
vx0,
vx56,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![635935335966,51513251478,12004901819,249721277]
    | 3 => ![585363814151,51513251478,11046669234,249721277]
    | 4 => ![585363918966,51513251478,11046669234,249721277]
    | 5 => ![1240277826967,87647904617,15551151904,488401154]
    | 7 => vx22
    | 9 => vx22
    | 10 => vx22
    | 12 => ![1032521231060,87647904617,15947329058,488400276]
    | 13 => vx22
    | 15 => ![1624141257967,87830934212,15815019419,483334719]
    | 16 => ![2162855533967,127391731159,31582782944,345046641]
    | 17 => ![1211761180967,87647904617,15551151904,488401154]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt0,rt2,rt463,rt0,rt407,rt1,(258142397,964640),rt831,rt2,rt0,rt0,rt832,rt1,(164612536,1596168),rt3,rt1,rt833,rt316,rt786,rt787,rt439,rt440] [rt10,rt10,rt10,rt10,rt10,rt10,rt424,rt424,rt506,rt506,rt384,rt152,rt152,rt152,rt384,rt152,rt152,rt152,rt384,rt152,rt317,rt441,rt441,rt439,rt440],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt381,rt6,rt0,rt373,rt1,rt383,rt202,rt3,rt576,rt507,rt2,rt1,rt0,rt508,rt0,rt1,rt774,rt3,rt509,rt147,rt6,rt442,rt234,rt235] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt375,rt375,rt192,rt21,rt21,rt21,rt192,rt21,rt21,rt21,rt192,rt21,rt187,rt236,rt236,rt234,rt235],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt6,rt2,rt0,rt208,rt1,rt202,rt2,rt576,rt507,rt0,rt0,rt3,rt508,rt1,rt780,rt774,rt0,rt509,rt147,rt551,rt442,rt234,rt235] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt375,rt375,rt192,rt21,rt21,rt21,rt192,rt21,rt21,rt21,rt192,rt21,rt187,rt236,rt236,rt234,rt235],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt1,rt0,rt3,rt0,rt70,rt2,rt33,rt0,rt3,rt141,rt2,rt2,rt0,rt412,rt0,rt282,rt0,rt682,rt127,rt661,(263993060,944082),rt237,rt80,rt720] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,rt62,rt62,rt193,rt22,rt22,rt22,rt193,rt22,rt22,rt22,rt193,rt22,rt1,rt81,rt81,rt80,rt720],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt3,rt3,rt0,rt2,rt2,rt70,rt1,rt33,rt2,rt2,rt141,rt2,(227130601,1123827),rt0,rt1,rt1,rt282,rt0,rt2,rt127,rt88,rt6,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt3,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt2,rt2,rt2,rt3,rt70,rt1,rt33,rt0,(271008129,919433),rt141,rt1,(227130601,1123827),rt0,rt0,rt1,rt282,rt3,rt0,rt127,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt6,rt0,rt0,rt3,rt0,rt33,rt2,rt6,rt141,rt3,rt0,rt1,rt412,rt1,rt1,rt464,rt1,rt127,rt88,rt378,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt2,rt0,rt6,rt0,rt1,(180510702,1446159),rt0,rt409,rt0,rt2,(123698422,2170500),rt0,rt0,rt2,(216472257,1184015),rt1,(175687622,1486106),rt464,rt2,rt837,rt88,rt6,(173205325,1506665),rt721,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt511,rt511,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt722,rt722,rt721,rt91],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt3,rt1,rt0,rt3,rt12,rt33,rt12,rt1,rt141,rt32,rt0,rt1,rt1,rt0,rt16,rt0,rt1,rt127,rt88,rt6,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt32,rt12,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt81,rt81,rt80,rt91],
quote90 12055 87830146096 4965497717 145091848 1825832 0 0 [rt1,rt0,rt1,rt2,rt0,rt0,rt3,rt893,rt2,rt2,(123023371,2183461),rt2,rt0,rt1,rt2,rt6,rt1,rt2,rt0,(63454130,4356465),(51347044,5414802),rt6,(173055484,1507906),rt962,rt963] [rt198,rt198,rt198,rt198,rt198,rt198,(83236865,3289815),(83236865,3289815),(144386680,1836451),(144386680,1836451),(126908274,2108871),rt626,rt626,rt626,(126908274,2108871),rt626,rt626,rt626,(126908274,2108871),rt626,rt1,rt964,rt964,rt962,rt963],
quote90 0 127390948846 0 202924386 1260521 0 0 [rt0,rt0,rt1,rt0,rt3,rt1,rt0,rt2,rt0,rt2,rt0,rt0,rt2,rt1,rt0,rt0,rt2,rt0,rt0,rt839,rt662,(267713132,931011),(190912521,1360008),rt724,rt725] [rt143,rt143,rt143,rt143,rt143,rt3,rt512,rt512,rt1,rt12,rt0,rt154,rt154,rt154,rt0,rt154,rt154,rt154,rt0,rt154,rt0,rt726,rt726,rt724,rt725],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt1,rt0,rt6,rt3,rt0,rt70,rt1,rt33,rt0,rt2,rt141,rt1,rt1,rt1,rt2,rt0,rt0,rt1,rt0,rt127,rt663,(263878074,944486),rt237,rt80,rt727] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,rt3,rt3,rt193,rt22,rt22,rt22,rt193,rt22,rt22,rt22,rt193,rt22,(150302139,1759587),rt81,rt81,rt80,rt727],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt1,rt6,rt1,rt3,rt70,rt1,rt33,rt1,(271008129,919433),rt141,rt2,rt0,rt0,rt412,rt1,rt1,rt464,rt0,rt127,rt88,rt6,rt237,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt3,rt81,rt81,rt80,rt91],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt52,rt0,rt1,rt3,rt12,rt1,rt33,rt3,rt0,rt141,rt3,rt3,rt2,rt2,rt2,rt282,rt0,rt0,rt127,rt88,rt6,rt0,rt80,rt91] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt62,rt62,rt38,rt13,rt13,rt13,rt38,rt13,rt13,rt13,rt38,rt13,rt102,rt81,rt81,rt80,rt91]]
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg mn ≤ 89004752963549045 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 vx1 89004752963549045 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_0_0 89004752963549045 ≤ 91977573134014381 := by decide +kernel
end pk1_14_14_0_0_v

namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx64,
vx0,
![379829594280,0,9570285972,0],
vx0,
![0,91660976449,0,0],
![0,0,0,1404010669],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2987500060239,473339837788,63529952354,0],
![16907999857001,270653930373,55188651113,666047131],
![0,0,0,4133],
![17026905558652,565710591666,0,0],
vx65] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504429,532028776]
  | some i => match i.val with
    | 1 => vx66
    | 3 => vx14
    | 4 => vx14
    | 5 => ![888100506877,77543387789,14326504429,532028776]
    | 7 => vx41
    | 9 => vx41
    | 10 => vx41
    | 12 => vx41
    | 13 => ![760936548300,77543387789,14326504429,532028776]
    | 15 => ![1266441862878,78221676128,14968968571,516710246]
    | 16 => ![1545057033877,118627640135,29978679998,463766448]
    | 17 => ![940742580877,77543387789,14326504429,532028776]
    | 18 => vx41
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,rt6,rt465,rt325,rt308,rt410,rt572,rt0,rt2,rt841,rt2,rt0,rt0,rt842,rt1,rt1,rt843,rt0,rt844,rt241,rt242,rt321,rt149,rt150] [rt11,rt11,rt11,rt11,rt11,rt11,rt664,rt664,rt775,rt775,rt385,rt155,rt155,rt155,rt385,rt155,rt155,rt155,rt385,rt155,rt0,rt350,rt350,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt382,rt2,rt136,rt137,rt138,rt191,rt326,rt2,rt776,rt513,rt0,(186477215,1396743),rt0,rt514,rt1,rt3,rt577,rt0,rt515,rt99,rt100,rt151,rt57,rt58] [rt11,rt11,rt11,rt11,rt11,rt11,rt18,rt18,rt386,rt386,rt194,rt21,rt21,rt21,rt194,rt21,rt21,rt21,rt194,rt21,rt1,rt166,rt166,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt225,rt136,rt137,rt138,rt191,rt326,rt1,rt2,rt513,rt2,rt0,rt0,rt514,rt2,rt665,rt3,rt0,rt515,rt99,rt100,rt151,rt57,rt58] [rt11,rt11,rt11,rt11,rt11,rt11,rt18,rt18,rt386,rt386,rt194,rt21,rt21,rt21,rt194,rt21,rt21,rt21,rt194,rt21,rt1,rt166,rt166,rt57,rt58],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt0,rt2,rt0,rt0,rt309,rt1,rt36,rt1,rt0,rt181,rt0,rt2,rt1,rt2,rt3,rt466,(164555304,1596821),rt2,rt174,rt578,rt579,rt114,rt43,rt516] [rt5,rt5,rt5,rt5,rt5,rt5,rt666,rt666,rt73,rt73,rt467,rt34,rt34,rt34,rt467,rt34,rt34,rt34,rt467,rt34,rt1,rt105,rt105,rt43,rt516],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt1,rt3,rt0,rt0,rt49,rt0,rt36,rt2,rt0,rt181,rt6,rt0,rt0,rt0,rt1,rt466,rt387,rt2,rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt413,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,(247659351,1007900),rt6,rt2,rt126,rt49,rt53,rt36,rt3,rt2,rt181,rt0,rt2,rt2,rt517,rt0,rt0,rt387,rt0,rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt3,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt413,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt2,rt3,rt0,rt0,rt3,rt49,rt53,rt36,rt0,rt2,rt181,rt3,rt0,rt0,rt517,rt0,rt0,rt387,rt2,rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt0,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt0,rt0,rt966,rt250,rt0,rt49,rt53,rt36,rt0,rt6,rt181,rt0,rt2,rt1,rt517,rt0,rt466,rt387,rt1,rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt0,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt3,rt0,rt0,rt2,rt12,rt1,rt36,rt1,rt3,rt181,rt3,rt2,rt12,rt16,rt0,rt3,rt1,rt2,rt174,rt580,rt581,rt114,rt43,rt518] [rt5,rt5,rt5,rt5,rt5,rt5,rt667,rt667,rt73,rt73,rt519,rt34,rt34,rt34,rt519,rt34,rt34,rt34,rt519,rt34,rt0,rt105,rt105,rt43,rt518],
quote90 12055 78220890194 5427311731 137329917 1942717 0 0 [rt0,rt1,rt0,rt0,rt0,(172057042,1516176),rt1,rt773,rt1,rt6,(125200247,2141665),rt12,rt2,rt0,(219100452,1169174),rt2,rt1,rt1,rt3,(64576939,4277420),(49332943,5640967),(87472965,3120156),(162239857,1623263),rt668,rt669] [rt140,rt140,rt140,rt140,rt140,rt140,rt846,rt846,rt847,rt847,rt670,rt328,rt328,rt328,rt670,rt328,rt328,rt328,rt670,rt328,rt2,rt967,rt967,rt668,rt669],
quote90 5328 118626852359 70490037 207390180 1235302 0 0 [rt0,rt0,rt0,rt41,rt6,rt3,rt6,rt0,rt3,rt41,(201780407,1269996),rt1,rt2,rt0,rt6,rt0,rt2,rt1,rt0,(104076180,2598773),rt671,rt672,rt848,rt520,rt521] [rt175,rt175,rt175,rt175,rt175,rt0,rt849,rt849,rt1,rt2,rt777,rt329,rt329,rt329,rt777,rt329,rt329,rt329,rt777,rt329,rt0,rt968,rt968,rt520,rt521],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt1,rt2,rt1,rt411,rt53,rt36,rt1,rt0,rt181,rt0,rt2,rt0,rt3,rt2,rt1,(170658030,1527763),rt0,rt174,rt582,rt583,rt114,rt43,rt522] [rt5,rt5,rt5,rt5,rt5,rt5,rt673,rt673,rt73,rt73,rt468,rt34,rt34,rt34,rt468,rt34,rt34,rt34,rt468,rt34,(195716502,1320219),rt105,rt105,rt43,rt522],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt1,rt2,rt250,rt2,rt49,rt53,rt36,rt2,rt2,rt181,rt1,rt2,rt2,rt517,rt0,rt3,rt387,rt0,rt174,rt115,rt116,rt114,rt43,rt94] [rt5,rt5,rt5,rt5,rt5,rt5,rt144,rt144,rt73,rt73,rt84,rt27,rt27,rt27,rt84,rt27,rt27,rt27,rt84,rt27,rt0,rt105,rt105,rt43,rt94],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt32,rt3,rt12,rt1,rt12,(145957181,1812801),rt1,rt36,rt0,rt3,rt181,rt2,rt1,rt2,rt0,rt3,rt0,rt3,rt2,rt174,(44883802,6213562),(85732776,3188021),rt114,rt43,rt969] [rt5,rt5,rt5,rt5,rt5,rt5,(68055696,4052870),(68055696,4052870),rt73,rt73,(94261684,2885026),rt34,rt34,rt34,(94261684,2885026),rt34,rt34,rt34,(94261684,2885026),rt34,rt1,rt105,rt105,rt43,rt969]]
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg mn ≤ 79194309650275699 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 vx1 79194309650275699 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_10_0 79194309650275699 ≤ 82056932612996131 := by decide +kernel
end pk1_14_14_10_0_v

namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,4066581045,0,171145470],
vx0,
![67664035122,5495329965,4850705413,0],
vx0,
![0,120736496133,0,0],
![0,0,0,2132751588],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![3168467879911,731853613047,122165458278,184209743],
![16907999857001,0,0,0],
vx0,
![16982449788805,576334738167,0,0],
vx60] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx2
  | some i => match i.val with
    | 1 => ![635935335964,51513251478,12004901819,249721277]
    | 3 => ![585363813149,51513487354,11046669243,249721354]
    | 4 => ![585363813149,51513487354,11046669243,249721354]
    | 5 => vx61
    | 7 => vx2
    | 9 => vx2
    | 10 => vx2
    | 12 => ![1032521344331,87647904617,15947329086,488401234]
    | 13 => vx2
    | 15 => ![1624163858967,87874619712,15814348403,482124979]
    | 16 => ![1997651909951,133728493577,34486940132,409996364]
    | 17 => vx62
    | 18 => vx2
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt1,rt0,(306786480,793718),rt0,rt2,rt463,rt1,rt407,rt0,rt0,rt855,rt1,rt856,rt1,rt857,rt2,(139635272,1908001),rt858,rt1,rt859,rt241,rt242,rt321,rt149,rt150] [rt10,rt10,rt10,rt10,rt10,rt10,rt741,rt741,(91266495,2988765),(91266495,2988765),rt388,rt156,rt156,rt156,rt388,rt156,rt156,rt156,rt388,rt156,rt3,rt350,rt350,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt584,rt0,rt373,rt1,rt383,rt202,rt2,rt2,rt523,rt0,rt524,rt3,rt676,rt3,rt525,rt526,rt1,rt527,rt99,rt100,rt151,rt57,rt58] [rt10,rt10,rt10,rt10,rt10,rt10,rt741,rt741,rt971,rt971,rt195,rt63,rt63,rt63,rt195,rt63,rt63,rt63,rt195,rt63,rt3,rt166,rt166,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt2,rt0,rt2,rt208,rt0,rt202,rt1,rt2,rt523,rt2,rt524,rt2,rt3,rt0,rt525,rt526,rt3,rt527,rt99,rt100,rt151,rt57,rt58] [rt10,rt10,rt10,rt10,rt10,rt10,rt741,rt741,rt971,rt971,rt195,rt63,rt63,rt63,rt195,rt63,rt63,rt63,rt195,rt63,rt0,rt166,rt166,rt57,rt58],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt0,rt3,rt2,rt0,rt1,rt33,rt2,rt0,rt627,rt1,(194303339,1331924),rt2,rt0,rt1,rt790,rt1,rt1,rt563,rt763,rt764,rt133,rt42,rt502] [rt4,rt4,rt4,rt4,rt4,rt4,rt300,rt300,(117960109,2280676),(117960109,2280676),rt742,rt67,rt67,rt67,rt742,rt67,rt67,rt67,rt742,rt67,rt1,rt82,rt82,rt42,rt502],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt2,rt0,rt1,rt3,rt0,rt70,rt0,rt33,rt0,rt2,rt627,rt0,rt791,rt1,rt3,rt0,rt790,rt628,rt0,rt563,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt300,rt300,rt365,rt365,rt240,rt67,rt67,rt67,rt240,rt67,rt67,rt67,rt240,rt67,rt1,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt0,rt1,rt0,rt0,rt0,rt70,rt1,rt33,rt1,rt0,rt627,rt12,rt791,rt0,rt0,rt2,rt790,rt628,rt3,rt563,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt300,rt300,rt365,rt365,rt240,rt67,rt67,rt67,rt240,rt67,rt67,rt67,rt240,rt67,rt460,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt6,rt1,rt3,rt70,rt0,rt33,rt2,rt3,rt627,rt0,rt791,rt2,rt0,rt1,rt1,rt628,rt1,rt563,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt300,rt300,rt365,rt365,rt240,rt67,rt67,rt67,rt240,rt67,rt67,rt67,rt240,rt67,rt0,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt1,rt0,rt2,rt0,rt0,rt0,rt0,rt409,rt0,rt1,(106112389,2550224),rt1,rt791,rt2,rt0,rt0,rt3,rt628,rt1,(54731623,5070673),rt111,rt112,(161906488,1627070),rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,(83933252,3261413),(83933252,3261413),rt365,rt365,rt240,rt629,rt629,rt629,rt240,rt629,rt629,rt629,rt240,rt629,rt0,rt735,rt735,rt42,rt61],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt2,rt0,rt0,rt0,rt12,rt3,rt33,rt3,rt16,rt627,rt3,rt0,rt3,rt1,rt0,rt3,rt628,rt1,rt563,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt300,rt300,rt365,rt365,rt240,rt67,rt67,rt67,rt32,rt67,rt67,rt67,rt240,rt67,rt0,rt82,rt82,rt42,rt61],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt0,rt0,rt2,rt1,rt1,(181774050,1435696),rt2,rt766,rt2,rt2,(105433916,2566400),rt1,(196809975,1311163),rt0,(184509373,1413041),rt3,(149746730,1765930),rt3,rt1,(54381674,5104927),rt807,rt808,(161755887,1628790),rt659,rt660] [rt135,rt135,rt135,rt135,rt135,rt135,(83233354,3289958),(83233354,3289958),(123742769,2169649),(123742769,2169649),(108763382,2487015),rt630,rt630,rt630,(108763382,2487015),rt630,rt630,rt630,(108763382,2487015),rt630,rt1,rt972,rt972,rt659,rt660],
quote90 0 133727702391 0 202924386 1260521 0 0 [rt0,rt2,rt32,rt1,rt0,rt0,rt0,rt0,rt2,rt3,rt0,rt0,rt3,rt1,rt0,rt2,rt1,rt2,rt0,(103520073,2614177),rt767,rt768,rt830,rt503,rt504] [rt180,rt180,rt180,rt180,rt0,rt180,(181510152,1437882),(181510152,1437882),rt0,rt3,rt1,rt631,rt631,rt631,rt3,rt631,rt631,rt631,rt0,rt631,(229692955,1109357),rt737,rt737,rt503,rt504],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt0,rt3,rt2,rt0,rt3,rt0,rt1,rt33,rt1,rt0,rt627,rt6,(194303339,1331924),rt0,(182159402,1432504),rt0,rt790,rt1,rt1,rt563,rt770,rt771,rt133,rt42,rt505] [rt4,rt4,rt4,rt4,rt4,rt4,rt300,rt300,(115388273,2330055),(115388273,2330055),rt742,rt67,rt67,rt67,rt742,rt67,rt67,rt67,rt742,rt67,(195202889,1324473),rt82,rt82,rt42,rt505],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt6,rt2,rt0,rt3,rt0,rt33,rt3,rt2,rt627,rt0,rt791,rt1,(182159402,1432504),rt1,rt3,rt628,(201998529,1268189),rt563,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt300,rt300,rt365,rt365,rt240,rt67,rt67,rt67,rt240,rt67,rt67,rt67,rt240,rt67,rt1,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt3,rt3,rt3,rt2,rt16,rt1,rt1,rt16,rt3,rt2,rt32,rt0,rt3,rt6,rt1,rt0,rt790,rt628,rt3,rt563,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt300,rt300,rt365,rt365,rt240,rt67,rt67,rt67,rt240,rt67,rt67,rt67,rt240,rt67,rt1,rt82,rt82,rt42,rt61]]
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg mn ≤ 85873597981802877 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 vx1 85873597981802877 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_12_0 85873597981802877 ≤ 88846418152268213 := by decide +kernel
end pk1_14_14_12_0_v

namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨vx1,vx67,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx28,
vx0,
![247215720079,7194624433,6444316980,0],
![0,0,1853243245,0],
vx0,
![0,89932129809,0,1556500787],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![2987500060239,743993768161,60869365539,648544704],
![16907999857001,0,57849237928,0],
![16982449788805,0,0,4133],
vx44,
![24282261553196,215265965476,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901818,249721277]
    | 3 => ![585363812854,51513487352,11046669255,249721277]
    | 4 => ![585363812854,51513487352,11046669255,249721277]
    | 5 => ![1240277826965,87647904617,15551151903,488401234]
    | 7 => vx23
    | 9 => vx23
    | 10 => vx23
    | 12 => ![1032521344331,87647904617,15947328944,488401234]
    | 13 => vx23
    | 15 => ![1624163858967,87874625308,15814348402,482125347]
    | 16 => ![1997651909951,122903807368,34486940131,409996364]
    | 17 => ![1211761180967,87647904617,15551151903,488401234]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt6,rt3,rt2,rt3,rt0,rt407,rt0,rt0,rt841,rt0,rt0,rt2,rt842,rt0,(164612481,1596168),rt843,rt0,rt844,rt241,rt242,rt321,rt149,rt150] [rt10,rt10,rt10,rt10,rt10,rt10,rt424,rt424,(107587547,2515051),(107587547,2515051),rt385,rt155,rt155,rt155,rt385,rt155,rt155,rt155,rt385,rt155,rt845,rt350,rt350,rt149,rt150],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt381,rt6,rt3,rt373,rt208,rt383,rt202,rt1,rt776,rt513,rt0,rt1,rt0,rt514,rt3,rt665,rt577,rt2,rt515,rt99,rt100,rt151,rt57,rt58] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt973,rt973,rt194,rt21,rt21,rt21,rt194,rt21,rt21,rt21,rt194,rt21,rt496,rt166,rt166,rt57,rt58],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt2,rt0,rt3,rt208,rt1,rt202,rt0,rt2,rt513,rt2,rt1,rt0,rt514,rt1,rt1,rt577,rt1,rt515,rt99,rt100,rt151,rt57,rt58] [rt10,rt10,rt10,rt10,rt10,rt10,rt228,rt228,rt973,rt973,rt194,rt21,rt21,rt21,rt194,rt21,rt21,rt21,rt194,rt21,rt3,rt166,rt166,rt57,rt58],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt0,rt0,rt6,rt2,rt0,rt70,rt3,rt33,rt3,rt0,rt632,rt2,rt2,rt0,rt2,rt0,(172816716,1509884),(172607177,1511619),(236125804,1073030),rt564,rt763,rt764,rt133,rt42,rt502] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,rt3,(134281160,1988628),(102725921,2637198),rt22,rt22,rt22,(102725921,2637198),rt22,rt22,rt22,(102725921,2637198),rt22,rt0,rt82,rt82,rt42,rt502],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt1,rt0,rt3,rt3,rt0,rt70,rt0,rt33,rt2,rt0,rt632,rt1,rt0,rt0,rt2,rt0,(172816716,1509884),rt3,(236125804,1073030),rt564,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt366,rt366,rt220,rt22,rt22,rt22,rt220,rt22,rt22,rt22,rt220,rt22,rt0,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt2,rt0,rt41,rt1,rt0,rt70,rt3,rt33,rt0,rt6,rt632,rt1,rt0,rt2,(212934891,1203991),rt0,rt0,rt1,rt2,rt564,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt366,rt366,rt220,rt22,rt22,rt22,rt220,rt22,rt22,rt22,rt220,rt22,rt460,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt1,rt0,rt1,rt0,rt1,rt1,rt2,rt33,rt3,(271008042,919433),rt632,rt2,rt2,rt1,rt2,rt1,rt1,rt1,rt1,rt564,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt366,rt366,rt220,rt22,rt22,rt22,rt220,rt22,rt22,rt22,rt220,rt22,rt1,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt12,rt2,rt32,rt1,rt2,rt12,rt2,rt409,rt2,rt12,rt32,rt0,rt32,rt0,rt12,rt1,rt12,rt3,rt16,(63802293,4331955),rt111,rt112,rt1,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt366,rt366,rt220,rt633,rt633,rt633,rt220,rt633,rt633,rt633,rt220,rt633,rt460,rt735,rt735,rt42,rt61],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt0,rt6,rt0,rt2,rt1,rt3,rt33,rt1,rt2,rt632,rt2,rt1,rt0,rt2,rt1,rt1,(148522266,1779913),rt2,rt564,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt366,rt366,rt220,rt22,rt22,rt22,rt220,rt22,rt22,rt22,rt220,rt22,rt1,rt82,rt82,rt42,rt61],
quote90 12055 87873830457 4963398278 145085694 1825924 0 0 [rt2,rt1,rt0,rt0,rt0,rt0,rt0,rt766,rt2,rt6,(123019910,2183528),rt0,rt0,rt0,(215284862,1190721),rt1,rt0,rt2,rt1,(63452344,4356591),rt807,rt808,(161755887,1628790),rt659,rt660] [rt135,rt135,rt135,rt135,rt135,rt135,rt838,rt838,rt3,(144382618,1836512),(126904704,2108940),rt327,rt327,rt327,(126904704,2108940),rt327,rt327,rt327,(126904704,2108940),rt327,rt1,rt972,rt972,rt659,rt660],
quote90 0 122903019346 0 268141178 929507 0 0 [rt0,rt0,rt6,rt1,rt0,rt12,rt2,rt2,rt0,rt6,rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt0,rt1,(112590743,2395759),rt767,rt768,rt830,rt503,rt504] [rt180,rt180,rt180,rt180,rt180,rt180,(137923824,1933774),(137923824,1933774),rt0,rt0,(154980242,1706165),rt634,rt634,rt634,rt1,rt634,rt634,rt634,(154980242,1706165),rt634,rt0,rt737,rt737,rt503,rt504],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt3,rt0,rt1,rt2,rt0,rt70,rt2,rt33,rt3,rt3,rt632,rt0,rt2,rt2,rt1,rt2,rt1,(169301297,1542624),rt0,rt564,rt770,rt771,rt133,rt42,rt505] [rt4,rt4,rt4,rt4,rt4,rt4,rt229,rt229,(131709324,2027357),(131709324,2027357),(100758451,2694232),rt22,rt22,rt22,(100758451,2694232),rt22,rt22,rt22,(100758451,2694232),rt22,(195202889,1324473),rt82,rt82,rt42,rt505],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt2,rt0,rt2,rt2,(239248441,1055397),rt0,rt2,rt33,rt0,rt6,rt632,rt2,rt0,rt2,(212934891,1203991),rt3,rt1,(148522266,1779913),rt3,rt564,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt366,rt366,rt220,rt22,rt22,rt22,rt220,rt22,rt22,rt22,rt220,rt22,rt1,rt82,rt82,rt42,rt61],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt3,rt16,rt0,rt12,rt3,rt0,rt33,rt0,rt2,rt16,rt0,rt3,rt2,rt0,rt0,rt0,(148522266,1779913),rt1,rt564,rt111,rt112,rt133,rt42,rt61] [rt4,rt4,rt4,rt4,rt4,rt4,rt45,rt45,rt366,rt366,rt220,rt22,rt22,rt22,rt220,rt22,rt22,rt22,rt220,rt22,rt0,rt82,rt82,rt42,rt61]]
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg mn ≤ 86396407541902628 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 vx1 86396407541902628 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_14_8_0 86396407541902628 ≤ 89369227712367964 := by decide +kernel
end pk1_14_14_8_0_v

namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx49,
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
![63161971163001,268552913592,102380572028,532553328],
![0,604266608953,0,0],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504379,532029230]
  | some i => match i.val with
    | 1 => ![635935335964,51513397499,12004901818,249721244]
    | 3 => ![585363824750,51513296317,11046669345,249721296]
    | 4 => ![585363914964,51513296317,11046669345,249721296]
    | 5 => ![888100506877,77543387789,14326504396,532029230]
    | 7 => ![718212139531,77543387789,14326504396,532029230]
    | 9 => vx72
    | 10 => vx72
    | 12 => ![718212139531,77543387789,14326504396,532029230]
    | 13 => ![760936624877,77543387789,14326504396,532029230]
    | 15 => ![1266050444714,78077086001,14980594154,519470445]
    | 16 => ![1776371880877,106278521525,25912336553,353967320]
    | 17 => ![940742580877,77543387789,14326504396,532029230]
    | 18 => vx72
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt1,rt6,rt2,rt325,rt308,rt410,rt572,rt0,rt2,rt885,rt41,rt0,rt2,rt0,rt0,(180993739,1442159),rt2,rt3,rt886,rt593,(272609579,913806),rt923,rt544,rt545] [rt11,rt11,rt11,rt11,rt11,rt11,rt497,rt497,(149563667,1768020),rt1,rt393,rt159,rt159,rt159,rt393,rt159,rt159,rt159,rt393,rt159,rt594,rt546,rt546,rt544,rt545],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt382,rt2,rt136,rt137,rt138,rt191,rt326,rt6,rt3,rt535,rt6,rt0,rt6,rt3,rt0,rt0,rt0,rt0,rt536,rt333,rt6,rt547,rt288,rt289] [rt11,rt11,rt11,rt11,rt11,rt11,rt279,rt279,rt595,rt595,rt197,rt17,rt17,rt17,rt197,rt17,rt17,rt17,rt197,rt17,rt334,rt290,rt290,rt288,rt289],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt0,rt225,rt136,rt137,rt138,rt191,rt326,rt6,rt0,rt535,rt6,rt0,rt2,rt0,rt0,rt3,rt2,rt0,rt536,rt333,rt602,rt547,rt288,rt289] [rt11,rt11,rt11,rt11,rt11,rt11,rt279,rt279,rt595,rt595,rt197,rt17,rt17,rt17,rt197,rt17,rt17,rt17,rt197,rt17,rt334,rt290,rt290,rt288,rt289],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt2,rt0,rt0,rt2,rt309,rt0,rt36,rt1,rt0,rt394,rt0,rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt253,(48162144,5779958),(273522980,910596),rt482,rt260,(138154173,1930305)] [rt5,rt5,rt5,rt5,rt5,rt5,rt499,rt499,rt185,rt185,rt700,rt50,rt50,rt50,rt700,rt50,rt50,rt50,rt700,rt50,(126769999,2111526),rt261,rt261,rt260,(138154173,1930305)],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt2,rt2,rt0,rt0,rt2,rt49,rt3,rt36,rt3,rt1,rt394,rt0,rt1,rt0,rt1,rt2,rt477,rt1,rt1,rt253,rt432,rt6,rt482,rt260,rt445] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt185,rt1,rt163,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt163,rt46,rt434,rt261,rt261,rt260,rt445],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt0,rt6,rt2,rt2,rt49,rt53,rt36,rt6,rt1,rt394,rt6,rt2,rt6,rt1,rt2,rt477,rt2,rt0,rt253,rt432,(272837947,913004),rt482,rt260,rt445] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt185,rt1,rt163,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt163,rt46,rt434,rt261,rt261,rt260,rt445],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt3,rt3,rt0,rt1,rt49,rt53,rt36,rt6,rt6,rt3,rt6,rt1,rt2,rt2,rt3,rt3,rt1,rt0,rt253,rt432,(272837947,913004),rt482,rt260,rt445] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt185,rt185,rt163,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt163,rt46,rt434,rt261,rt261,rt260,rt445],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt12,rt0,rt16,rt0,rt0,rt49,rt53,rt36,rt0,rt32,rt394,rt1,rt12,rt1,rt3,rt0,rt3,rt32,rt16,rt253,rt432,rt6,rt482,rt260,rt445] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt1,rt3,rt163,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt16,rt46,rt434,rt261,rt261,rt260,rt445],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt1,rt1,rt6,rt312,rt2,rt374,rt53,rt36,rt2,rt1,rt394,rt6,rt1,rt6,rt0,rt2,rt477,rt0,rt1,rt253,(46851177,5947090),(273010223,912398),rt482,rt260,(137895183,1934205)] [rt5,rt5,rt5,rt5,rt5,rt5,rt500,rt500,rt1,rt1,rt701,rt337,rt337,rt337,rt701,rt337,rt337,rt337,rt701,rt337,(123319339,2177779),rt261,rt261,rt260,(137895183,1934205)],
quote90 12055 78076300108 5434260628 137436572 1941111 0 0 [rt1,rt3,rt1,rt0,rt0,rt0,rt1,(102606756,2640653),rt0,rt2,(136793304,1950798),rt6,rt1,rt0,rt2,rt2,rt1,rt0,rt2,(70556516,3902549),(52058537,5337927),(275046972,905242),(183295337,1423096),(128963752,2069406),(138923928,1918713)] [rt254,rt254,rt254,rt254,rt254,rt254,rt904,rt904,(160547814,1642585),(160547814,1642585),rt702,rt338,rt338,rt338,rt702,rt338,rt338,rt338,rt702,rt338,(137025892,1947295),(128963890,2069403),(128963890,2069403),(128963752,2069406),(138923928,1918713)],
quote90 12055 106277732654 904814470 202924386 1260521 0 0 [rt0,rt1,rt12,rt2,rt0,rt1,rt0,rt0,rt3,rt2,rt1,rt2,rt2,rt0,rt6,rt2,rt1,rt2,rt0,(99324259,2735807),(57319582,4836457),(277104720,898011),(195675566,1320558),(137674304,1937531),(139963279,1903062)] [rt435,rt435,rt435,rt1,rt435,rt435,rt905,rt905,rt2,rt2,(182094728,1433040),rt339,rt339,rt339,rt1,rt339,rt339,rt339,(182094728,1433040),rt339,(150873752,1753059),(137674442,1937529),(137674442,1937529),(137674304,1937531),(139963279,1903062)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt2,rt312,rt126,rt411,rt0,rt36,rt6,rt0,rt394,rt2,rt2,rt2,rt0,rt0,rt1,rt0,rt1,rt253,(48704846,5715531),(273735246,909851),rt482,rt260,(138261387,1928690)] [rt5,rt5,rt5,rt5,rt5,rt5,rt501,rt501,rt185,rt185,rt703,rt50,rt50,rt50,rt703,rt50,rt50,rt50,rt703,rt50,(128198473,2084099),rt261,rt261,rt260,(138261387,1928690)],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt0,rt966,rt250,rt2,rt49,rt53,rt36,rt2,rt1,rt394,rt6,rt0,rt6,rt0,rt1,rt0,rt2,rt1,rt253,rt432,(272837947,913004),rt482,rt260,rt445] [rt5,rt5,rt5,rt5,rt5,rt5,rt93,rt93,rt185,rt185,rt163,rt46,rt46,rt46,rt163,rt46,rt46,rt46,rt163,rt46,rt434,rt261,rt261,rt260,rt445],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt32,rt3,rt16,rt2,rt12,(145957181,1812801),rt1,rt32,rt6,rt0,rt3,rt1,rt0,rt3,rt0,rt0,rt477,rt0,rt2,rt253,(47613430,5848086),rt2,rt482,rt260,(138045771,1931937)] [rt5,rt5,rt5,rt5,rt5,rt5,rt970,rt970,rt185,rt1,rt12,rt50,rt50,rt50,rt12,rt50,rt50,rt50,rt12,rt50,(125325703,2139256),rt261,rt261,rt260,(138045771,1931937)]]
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg mn ≤ 84628852060038304 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 vx1 84628852060038304 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_14_2_2_0 84628852060038304 ≤ 87491475022758736 := by decide +kernel
end pk1_14_2_2_0_v

namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨vx1,vx67,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![161077463982,76355444412,0,544672636],
![0,0,23426289796,0],
![1394315956725,0,0,0],
![1506284963232,0,0,0],
vx0,
![0,118920807930,0,313523857],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![1895310549095,222496418873,22170737080,1441876549],
![24674403423000,252502669450,90734568492,0],
vx0,
![9988533152710,768211417693,0,4634],
![22349882650291,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![635935335965,51513251478,12004901819,249721277]
    | 3 => ![585363810038,51513400548,11046669507,249721295]
    | 4 => ![585363810038,51513400548,11046669507,249721295]
    | 5 => ![1240277826965,87647904617,15551151904,488401239]
    | 7 => vx24
    | 9 => vx24
    | 10 => vx24
    | 12 => ![1032521267966,87647904617,15947329308,488401239]
    | 13 => vx24
    | 15 => ![1625121753034,87941629678,15785890418,483894148]
    | 16 => ![2340140494968,118039040586,28466245209,394600029]
    | 17 => ![1211761180966,87647904617,15551151904,488401239]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt2,rt2,rt0,rt2,rt463,rt0,rt954,rt2,rt2,rt1,rt0,rt1,rt2,rt2,rt3,rt0,rt2,rt0,(99592735,2728024),rt915,rt916,(170725366,1527205),rt974,rt379] [rt10,rt10,rt10,rt10,rt10,rt10,rt553,rt553,rt2,(226618237,1126720),(180693606,1444644),rt635,rt635,rt635,(180693606,1444644),rt635,rt635,rt635,(180693606,1444644),rt635,rt917,rt975,rt975,rt974,rt379],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt381,rt2,rt2,rt373,rt208,rt0,rt554,rt0,rt2,(188199074,1382481),rt0,rt2,rt0,rt2,rt2,rt3,rt1,rt2,(97071071,2801123),rt541,rt542,rt976,rt565,rt186] [rt10,rt10,rt10,rt10,rt10,rt10,rt297,rt297,rt2,rt2,rt743,rt367,rt367,rt367,rt743,rt367,rt367,rt367,rt743,rt367,rt543,rt566,rt566,rt565,rt186],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt2,rt584,rt2,rt2,rt208,rt0,rt554,rt2,rt0,(188199074,1382481),rt0,rt1,rt1,rt1,rt0,rt0,rt0,rt1,(97071071,2801123),rt541,rt542,rt976,rt565,rt186] [rt10,rt10,rt10,rt10,rt10,rt10,rt297,rt297,(220880319,1159123),(220880319,1159123),rt743,rt367,rt367,rt367,rt743,rt367,rt367,rt367,rt743,rt367,rt543,rt566,rt566,rt565,rt186],
quote90 12055 87647116147 5261728299 142671045 1862286 0 0 [rt2,rt1,rt0,rt3,rt1,rt70,rt2,(190298088,1365097),rt3,rt2,rt0,rt2,rt0,rt0,rt0,rt2,rt6,rt3,rt2,rt567,(63889345,4325826),(124482539,2155445),rt568,rt262,rt835] [rt4,rt4,rt4,rt4,rt4,rt4,rt556,rt556,rt2,rt1,rt1,rt368,rt368,rt368,rt0,rt368,rt368,rt368,rt0,rt368,(133165726,2005425),rt301,rt301,rt262,rt835],
quote90 12055 87647116147 5491487033 138593452 1923690 0 0 [rt0,rt1,rt2,rt3,rt0,rt70,rt2,rt244,rt1,rt2,rt0,rt2,rt0,rt0,rt1,rt2,(282445191,879246),rt3,rt2,rt567,rt636,rt637,rt568,rt262,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt1,rt1,rt78,rt78,rt78,rt315,rt78,rt78,rt78,rt0,rt78,rt638,rt301,rt301,rt262,rt153],
quote90 12055 87647116147 5228262489 138593452 1923690 0 0 [rt1,rt2,rt3,rt0,rt0,rt0,rt3,rt3,rt0,rt41,rt0,rt0,rt1,rt6,rt0,rt1,rt0,rt3,rt1,rt567,rt636,rt637,rt568,rt262,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt1,rt315,rt78,rt78,rt78,rt315,rt78,rt78,rt78,rt315,rt78,rt638,rt301,rt301,rt262,rt153],
quote90 12055 87647116147 5608877208 138593452 1923690 0 0 [rt0,rt0,rt2,rt2,rt0,rt0,rt1,rt244,rt2,rt6,rt0,rt1,rt0,rt3,rt1,rt2,rt0,rt0,rt0,rt567,rt636,rt637,rt568,rt262,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,(233397784,1088436),rt2,rt315,rt78,rt78,rt78,rt315,rt78,rt78,rt78,rt315,rt78,rt638,rt301,rt301,rt262,rt153],
quote90 12055 87647116147 5070796571 138593452 1923690 0 0 [rt52,rt2,rt1,rt1,rt1,rt12,rt0,rt244,rt0,rt12,rt16,rt2,rt32,rt1,rt12,rt2,rt3,rt3,rt1,(103614740,2611433),rt636,rt637,(172456241,1512869),rt262,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt0,rt0,rt78,rt78,rt78,rt315,rt78,rt78,rt78,rt315,rt78,rt638,(121337712,2215826),(121337712,2215826),rt262,rt153],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt0,rt1,rt41,rt2,rt0,rt0,rt0,rt244,rt0,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt0,rt567,rt636,rt637,rt568,rt262,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,(233397784,1088436),rt315,rt78,rt78,rt78,rt315,rt78,rt78,rt78,rt315,rt78,rt638,rt301,rt301,rt262,rt153],
quote90 12055 87940839594 4960177866 144824611 1829856 0 0 [rt1,rt2,rt1,rt1,rt3,(181446947,1438405),rt1,rt2,rt0,rt6,rt1,rt6,rt2,rt1,rt6,rt0,rt1,rt2,rt0,(103189901,2623748),(67856810,4065250),(126034330,2125651),(172273411,1514384),(121208883,2218299),(129521241,2060307)] [rt257,rt257,rt257,rt257,rt257,rt257,rt723,rt723,rt0,rt1,rt0,rt639,rt639,rt639,rt1,rt639,rt639,rt639,rt1,rt639,(141435185,1880897),(121209075,2218296),(121209075,2218296),(121208883,2218299),(129521241,2060307)],
quote90 6082 118038254256 91838046 261158141 954043 0 0 [rt0,rt2,rt2,rt0,rt1,rt2,rt0,rt2,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt2,rt1,(136559256,1954322),(75228137,3650870),(128917470,2070294),(186633948,1395444),(124914607,2147149),(130977491,2038377)] [rt0,rt0,rt0,rt0,rt0,rt0,(112819934,2390294),(112819934,2390294),rt6,rt6,(243654436,1030516),rt640,rt640,rt640,(243654436,1030516),rt640,rt640,rt640,(243654436,1030516),rt640,(156799376,1685391),(131312944,2033326),(131312944,2033326),(124914607,2147149),(130977491,2038377)],
quote90 12055 87647116147 5438108411 142671045 1862286 0 0 [rt3,rt0,rt0,rt1,rt0,rt70,rt0,rt0,rt1,rt1,rt12,rt0,rt2,rt1,rt0,rt0,rt3,rt3,rt0,rt567,(63595361,4346523),(124367553,2157653),rt568,rt262,rt840] [rt4,rt4,rt4,rt4,rt4,rt4,rt557,rt557,rt3,rt2,(192757759,1344725),rt368,rt368,rt368,rt0,rt368,rt368,rt368,rt0,rt368,(132552968,2014653),rt301,rt301,rt262,rt840],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt1,rt0,rt6,rt2,rt0,rt0,rt1,rt244,rt0,rt2,rt0,rt2,rt0,rt1,rt3,rt0,rt1,rt3,rt0,rt567,rt636,rt637,rt568,rt262,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt2,rt315,rt78,rt78,rt78,rt315,rt78,rt78,rt78,rt0,rt78,rt638,rt301,rt301,rt262,rt153],
quote90 12055 87647116147 5679027299 138593452 1923690 0 0 [rt3,rt3,rt1,rt0,rt1,rt16,rt0,rt12,rt2,rt2,rt0,rt0,rt3,rt3,rt3,rt0,rt0,rt2,rt0,rt567,rt636,rt637,rt568,rt262,rt153] [rt4,rt4,rt4,rt4,rt4,rt4,rt65,rt65,rt2,rt1,rt1,rt78,rt78,rt78,rt0,rt78,rt78,rt78,rt315,rt78,rt638,rt301,rt301,rt262,rt153]]
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg mn ≤ 95787239607411763 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 vx1 95787239607411763 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_0_0 95787239607411763 ≤ 98760059777877099 := by decide +kernel
end pk1_18_18_0_0_v

namespace pk1_18_18_18_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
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
  | none => ![834875124876,77543387789,14326504607,532028974]
  | some i => match i.val with
    | 1 => ![635935335963,51513247379,12004901818,249721244]
    | 3 => ![585363811893,51513400549,11046669174,249721244]
    | 4 => ![585363811893,51513400549,11046669174,249721244]
    | 5 => ![888100506876,77543387789,14326504607,532028974]
    | 7 => vx42
    | 9 => vx42
    | 10 => vx42
    | 12 => vx42
    | 13 => ![760936556477,77543387789,14326504607,532028974]
    | 15 => ![1269073426878,78506557701,14890787090,518574119]
    | 16 => ![1882540326877,100809829043,24045974918,432000399]
    | 17 => ![940742580876,77543387789,14326504607,532028974]
    | 18 => vx42
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt2,rt2,(264419241,942585),rt465,rt325,rt308,rt6,(139435896,1911004),rt6,rt2,rt1,rt0,rt2,rt2,rt0,rt6,rt3,rt0,rt2,(92607633,2942315),rt915,rt916,(158332258,1667886),(111400088,2424148),rt248] [rt11,rt11,rt11,rt11,rt11,rt11,rt728,rt728,(210724009,1216476),(210724009,1216476),rt744,rt369,rt369,rt369,rt744,rt369,rt369,rt369,rt744,rt369,rt917,(111400300,2424143),(111400300,2424143),(111400088,2424148),rt248],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt382,rt225,rt136,rt137,rt138,rt6,rt789,rt6,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt2,rt1,rt1,rt977,rt541,rt542,(157247057,1680279),rt978,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt403,rt403,rt0,rt745,rt405,rt171,rt171,rt171,rt405,rt171,rt171,rt171,rt405,rt171,rt543,rt979,rt979,rt978,rt101],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt6,rt1,rt225,rt136,rt137,rt138,rt6,rt789,rt6,rt0,rt0,rt0,rt3,rt0,rt1,rt6,rt3,rt1,rt1,rt977,rt541,rt542,(157247057,1680279),rt978,rt101] [rt11,rt11,rt11,rt11,rt11,rt11,rt403,rt403,rt745,rt745,rt405,rt171,rt171,rt171,rt405,rt171,rt171,rt171,rt405,rt171,rt543,rt979,rt979,rt978,rt101],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt2,rt3,rt0,rt2,rt2,rt309,rt1,(170196805,1532397),rt0,rt2,rt792,rt1,rt0,rt1,rt0,rt1,rt2,rt2,rt6,rt263,(63173310,4376235),(124202477,2160822),rt483,rt264,rt428] [rt5,rt5,rt5,rt5,rt5,rt5,rt730,rt730,rt2,rt0,rt1,rt172,rt172,rt172,rt1,rt172,rt172,rt172,rt1,rt172,(131673280,2027900),rt265,rt265,rt264,rt428],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt2,rt3,rt0,rt2,rt49,rt1,rt1,rt2,rt2,rt1,rt0,rt2,rt2,rt2,rt2,rt6,rt3,rt0,rt263,rt446,rt447,rt483,rt264,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt3,rt0,rt3,rt47,rt47,rt47,rt182,rt47,rt47,rt47,rt182,rt47,rt448,rt265,rt265,rt264,rt72],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt0,rt1,rt0,rt1,rt1,rt49,rt2,rt1,rt3,rt2,rt792,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt0,rt263,rt446,rt447,rt483,rt264,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt3,rt0,rt182,rt47,rt47,rt47,rt182,rt47,rt47,rt47,rt182,rt47,rt448,rt265,rt265,rt264,rt72],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt0,rt2,rt966,rt2,rt2,rt49,rt2,rt1,rt6,rt1,rt0,rt0,rt0,rt1,rt2,rt6,rt1,rt3,rt0,rt263,rt446,rt447,rt483,rt264,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt2,rt484,rt182,rt47,rt47,rt47,rt182,rt47,rt47,rt47,rt182,rt47,rt448,rt265,rt265,rt264,rt72],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt3,rt2,rt12,rt2,rt0,rt12,rt0,rt558,rt1,rt16,rt16,rt1,rt12,rt1,rt3,rt2,rt1,rt12,rt3,rt263,rt446,rt447,rt483,rt264,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt3,rt0,rt182,rt47,rt47,rt47,rt1,rt47,rt47,rt47,rt182,rt47,rt448,rt265,rt265,rt264,rt72],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt1,rt1,rt6,rt312,rt2,rt374,rt6,rt1,rt2,rt1,rt792,rt2,rt0,rt2,rt2,rt41,rt2,rt2,rt0,rt263,(61862343,4468527),(123689720,2170667),rt483,rt264,rt429] [rt5,rt5,rt5,rt5,rt5,rt5,rt731,rt731,rt484,rt484,rt746,rt370,rt370,rt370,rt746,rt370,rt370,rt370,rt746,rt370,(128940809,2069846),rt265,rt265,rt264,rt429],
quote90 12055 78505773101 5413620461 136612652 1953518 0 0 [rt0,rt1,rt2,rt3,rt1,rt0,rt1,rt2,rt1,rt6,(188446211,1380435),rt2,rt0,rt2,rt41,rt3,rt12,rt0,rt3,(97198542,2797427),(67100868,4112302),(125738659,2131328),(160307961,1645324),(112790164,2391004),(124913640,2147168)] [rt747,rt747,rt747,rt747,rt747,rt747,(73716842,3730032),(73716842,3730032),rt1,rt0,(194397058,1331148),rt641,rt641,rt641,rt0,rt641,rt641,rt641,rt1,rt641,(139859560,1904624),(112790376,2390999),(112790376,2390999),(112790164,2391004),(124913640,2147168)],
quote90 12055 100809043203 1324038350 202924386 1260521 0 0 [rt1,rt0,rt6,rt2,rt6,rt0,rt6,rt0,rt6,rt0,rt1,rt0,rt0,rt1,rt0,rt2,rt1,rt2,rt2,(121291142,2216720),(73425268,3745949),(128212316,2083833),(170676237,1527612),(115806727,2322021),(126163063,2123179)] [rt414,rt414,rt414,rt414,rt3,rt414,rt980,rt980,rt0,rt6,(222928041,1147559),rt371,rt371,rt371,(222928041,1147559),rt371,rt371,rt371,(222928041,1147559),rt371,(153041623,1728303),(120085346,2239871),(120085346,2239871),(115806727,2322021),(126163063,2123179)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt0,rt2,rt3,rt0,rt411,rt2,(177345381,1472376),rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt263,(63716012,4338029),(124414744,2156747),rt483,rt264,rt430] [rt5,rt5,rt5,rt5,rt5,rt5,rt732,rt732,rt0,rt1,rt0,rt172,rt172,rt172,rt981,rt172,rt172,rt172,rt0,rt172,(132804444,2010866),rt265,rt265,rt264,rt430],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt2,rt2,rt2,rt2,rt49,rt6,rt558,rt6,rt6,rt0,rt0,rt2,rt2,rt0,rt6,rt1,rt0,rt1,rt263,rt446,rt447,rt483,rt264,rt72] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt2,rt484,rt182,rt47,rt47,rt47,rt182,rt47,rt47,rt47,rt182,rt47,rt448,rt265,rt265,rt264,rt72],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt52,rt16,rt1,rt1,rt3,rt3,rt3,rt16,rt2,rt1,rt3,rt0,rt12,rt2,rt0,rt0,rt0,rt0,rt0,rt263,(62624596,4414865),(123987859,2164943),rt483,rt264,(124029326,2164147)] [rt5,rt5,rt5,rt5,rt5,rt5,rt733,rt733,rt0,rt1,rt1,rt372,rt372,rt372,rt1,rt372,rt372,rt372,(175672058,1486235),rt372,(130529587,2045122),rt265,rt265,rt264,(124029326,2164147)]]
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg mn ≤ 86580966489036843 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 vx1 86580966489036843 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_18_0 86580966489036843 ≤ 89443589451757275 := by decide +kernel
end pk1_18_18_18_0_v

namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨vx1,vx3,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![365229005750,208556574093,14751888633,932148547],
vx0,
![2694545461732,0,7292788120,0],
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
![2179936398639,219840243621,115559644364,0],
![24674403423001,252502669450,0,1323373486],
![10032988922557,0,0,0],
![0,533088088392,0,4634],
![22305426880444,224499182801,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![834875124877,77543387789,14326504650,532028568]
  | some i => match i.val with
    | 1 => ![635935335964,51513247379,12004901818,249721244]
    | 3 => ![585363811893,51513561860,11046669506,249721244]
    | 4 => ![585363811893,51513561860,11046669506,249721244]
    | 5 => ![888100506877,77543387789,14326504650,532028568]
    | 7 => vx43
    | 9 => vx43
    | 10 => vx43
    | 12 => vx43
    | 13 => ![760936556478,77543387789,14326504650,532028568]
    | 15 => ![1269602173879,78478058469,14875079858,521496608]
    | 16 => ![1882540329541,100809829043,24045975274,448507063]
    | 17 => ![940742580877,77543387789,14326504650,532028568]
    | 18 => vx43
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 12055 51512460826 7076422806 162228344 1623394 109372908 2472482 [rt0,rt0,(264419241,942585),rt465,rt325,rt308,rt0,rt3,rt6,rt3,rt0,rt0,rt0,rt1,rt3,rt2,rt2,rt0,rt2,(92607633,2942315),rt915,rt916,(170725366,1527205),rt974,rt379] [rt11,rt11,rt11,rt11,rt11,rt11,rt728,rt728,rt0,rt2,rt744,rt369,rt369,rt369,rt744,rt369,rt369,rt369,rt744,rt369,rt917,rt975,rt975,rt974,rt379],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt0,rt382,rt0,rt136,rt137,rt138,rt2,rt789,rt6,rt2,rt0,rt0,rt2,rt1,rt1,rt6,rt2,rt0,rt3,rt977,rt541,rt542,rt976,rt565,rt186] [rt11,rt11,rt11,rt11,rt11,rt11,rt403,rt403,rt0,rt745,rt405,rt171,rt171,rt171,rt405,rt171,rt171,rt171,rt405,rt171,rt543,rt566,rt566,rt565,rt186],
quote90 12055 51512460826 7076422806 149279259 1771268 109372908 2472482 [rt2,rt2,rt2,rt136,rt137,rt138,rt2,rt789,rt2,rt0,(174656529,1494646),rt0,rt2,rt2,rt1,rt6,rt0,rt0,rt0,rt977,rt541,rt542,rt976,rt565,rt186] [rt11,rt11,rt11,rt11,rt11,rt11,rt403,rt403,rt745,rt745,rt405,rt171,rt171,rt171,rt405,rt171,rt171,rt171,rt405,rt171,rt543,rt566,rt566,rt565,rt186],
quote90 12055 77542600340 5715895589 119208089 2256715 0 0 [rt0,rt2,rt1,rt1,rt0,rt309,rt2,rt1,rt0,rt2,rt792,rt1,rt1,rt1,rt0,rt1,rt6,rt1,rt6,rt263,(63173310,4376235),(124202477,2160822),rt485,rt266,rt656] [rt5,rt5,rt5,rt5,rt5,rt5,rt730,rt730,rt0,rt0,(178072833,1466351),rt172,rt172,rt172,(178072833,1466351),rt172,rt172,rt172,rt0,rt172,(131673280,2027900),rt267,rt267,rt266,rt656],
quote90 12055 77542600340 5920516119 96404311 2820451 0 0 [rt1,rt1,rt2,rt1,rt1,rt49,rt0,rt558,rt0,rt1,rt1,rt2,rt0,rt2,rt0,rt0,rt6,rt0,rt0,rt263,rt446,rt447,rt485,rt266,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt0,rt1,rt1,rt47,rt47,rt47,rt182,rt47,rt47,rt47,rt182,rt47,rt448,rt267,rt267,rt266,rt139],
quote90 12055 77542600340 5686091317 96404311 2820451 0 0 [rt2,rt2,rt2,rt3,rt0,rt49,rt2,rt1,rt0,rt6,rt1,rt2,rt0,rt6,rt2,rt0,rt2,rt1,rt0,rt263,rt446,rt447,rt485,rt266,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt2,rt1,rt182,rt47,rt47,rt47,rt182,rt47,rt47,rt47,rt182,rt47,rt448,rt267,rt267,rt266,rt139],
quote90 12055 77542600340 6025062481 96404311 2820451 0 0 [rt1,rt2,rt2,rt250,rt126,rt49,rt6,rt1,rt41,rt0,rt792,rt1,rt0,rt0,rt2,rt6,rt0,rt0,rt0,rt263,rt446,rt447,rt485,rt266,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt2,rt484,rt182,rt47,rt47,rt47,rt182,rt47,rt47,rt47,rt182,rt47,rt448,rt267,rt267,rt266,rt139],
quote90 12055 77542600340 5545853952 96404311 2820451 0 0 [rt32,rt0,rt1,rt0,rt0,rt12,rt2,rt558,rt3,rt3,rt16,rt2,rt12,rt2,rt12,rt1,rt12,rt12,rt12,rt263,rt446,rt447,rt485,rt266,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt3,rt2,rt1,rt47,rt47,rt47,rt182,rt47,rt47,rt47,rt182,rt47,rt448,rt267,rt267,rt266,rt139],
quote90 12055 77542600340 6087537359 102139133 2654208 0 0 [rt0,rt0,rt0,rt2,rt2,rt374,rt2,rt1,rt6,rt2,rt0,rt1,rt2,rt0,rt2,rt6,rt1,rt1,rt2,rt263,(61862343,4468527),(123689720,2170667),rt485,rt266,rt657] [rt5,rt5,rt5,rt5,rt5,rt5,rt731,rt731,rt2,rt484,rt746,rt370,rt370,rt370,rt746,rt370,rt370,rt370,rt746,rt370,(128940809,2069846),rt267,rt267,rt266,rt657],
quote90 12055 78477270941 5414990254 136468548 1955688 0 0 [rt0,rt1,rt1,rt0,rt0,rt1,rt1,rt2,rt2,rt6,rt1,rt6,rt0,rt0,rt6,rt1,rt1,rt0,rt2,(97157206,2798626),(67106319,4111963),(125740791,2131287),(172683280,1510989),(121497262,2212763),(129372977,2062539)] [rt748,rt748,rt748,rt748,rt748,rt748,(73740691,3728730),(73740691,3728730),rt0,rt2,rt0,rt642,rt642,rt642,rt1,rt642,rt642,rt642,rt1,rt642,(139870922,1904453),(121497454,2212759),(121497454,2212759),(121497262,2212763),(129372977,2062539)],
quote90 12055 100809043203 1324038350 202924386 1260521 0 0 [rt1,rt2,rt0,rt12,rt6,rt0,rt2,rt1,rt1,rt3,rt2,rt2,rt0,rt0,rt0,rt2,rt0,rt2,rt0,(121291142,2216720),(73425268,3745949),(128212316,2083833),(183069346,1424968),(124526341,2154604),(130621323,2043741)] [rt414,rt414,rt414,rt414,rt414,rt414,rt980,rt980,rt1,rt0,rt0,rt371,rt371,rt371,rt0,rt371,rt371,rt371,rt2,rt371,(153041623,1728303),(128804940,2072455),(128804940,2072455),(124526341,2154604),(130621323,2043741)],
quote90 12055 77542600340 5872977722 126274145 2121046 0 0 [rt0,rt3,rt2,rt2,rt126,rt411,rt6,(177345381,1472376),rt2,rt0,rt1,rt0,rt1,rt6,rt0,rt2,rt1,rt1,rt0,rt263,(63716012,4338029),(124414744,2156747),rt485,rt266,rt658] [rt5,rt5,rt5,rt5,rt5,rt5,rt732,rt732,rt484,rt2,rt981,rt172,rt172,rt172,rt981,rt172,rt172,rt172,rt981,rt172,(132804444,2010866),rt267,rt267,rt266,rt658],
quote90 12055 77542600340 6087537359 96404311 2820451 0 0 [rt0,rt2,rt6,rt250,rt126,rt49,rt6,rt558,rt6,rt3,rt0,rt0,rt1,rt0,rt0,rt41,rt1,rt2,rt1,rt263,rt446,rt447,rt485,rt266,rt139] [rt5,rt5,rt5,rt5,rt5,rt5,rt145,rt145,rt484,rt484,rt182,rt47,rt47,rt47,rt182,rt47,rt47,rt47,rt182,rt47,rt448,rt267,rt267,rt266,rt139],
quote90 12055 77542600340 6087537359 112063768 2408324 0 0 [rt3,rt12,rt16,rt0,rt32,(145957181,1812801),rt0,rt32,rt1,rt2,rt3,rt0,rt3,rt0,rt1,rt2,rt1,rt1,rt0,rt263,(62624596,4414865),(123987859,2164943),rt485,rt266,(128487586,2078548)] [rt5,rt5,rt5,rt5,rt5,rt5,rt733,rt733,rt2,rt1,rt3,rt372,rt372,rt372,rt0,rt372,rt372,rt372,(175672058,1486235),rt372,(130529587,2045122),rt267,rt267,rt266,(128487586,2078548)]]
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg mn ≤ 87892205922595972 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 vx1 87892205922595972 := approve _ lg mn tickets _ success amount
theorem total : totalFee pk1_18_18_2_0 87892205922595972 ≤ 90754828885316404 := by decide +kernel
end pk1_18_18_2_0_v
end
end Band78A1.Early80

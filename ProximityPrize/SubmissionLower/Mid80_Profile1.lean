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

section Prof_p_19_19_16_0_0
def p_19_19_16_0_0 : Profile := ⟨HS292, ML548, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_19_19_16_0_0_seedTab (i : ℕ) : Mass := ML549.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 0) i k = p_19_19_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_seedLimit_eq : p_19_19_16_0_0.seedLimit = 1555013436 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 0) p_19_19_16_0_0.history p_19_19_16_0_0_seedTab p_19_19_16_0_0_seedRun]; decide +kernel
private def p_19_19_16_0_0_pointTab (i : ℕ) : Mass := ML550.getD i (fun _ => 0)
private theorem p_19_19_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_16_0_0.cutWeight 2) i k = p_19_19_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_16_0_0.cutWeight 2) p_19_19_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_16_0_0_pointLimit_eq : p_19_19_16_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_16_0_0.cutWeight 2) (fun _ => p_19_19_16_0_0.initialMass) p_19_19_16_0_0_pointTab p_19_19_16_0_0_pointRun]; decide +kernel
theorem p_19_19_16_0_0_valid : p_19_19_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_16_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_16_0_0
section Prof_p_19_19_18_0_0
def p_19_19_18_0_0 : Profile := ⟨HS12, ML36, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_19_19_18_0_0_seedTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 0) i k = p_19_19_18_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_seedLimit_eq : p_19_19_18_0_0.seedLimit = 1406356878 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 0) p_19_19_18_0_0.history p_19_19_18_0_0_seedTab p_19_19_18_0_0_seedRun]; decide +kernel
private def p_19_19_18_0_0_pointTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem p_19_19_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_18_0_0.cutWeight 2) i k = p_19_19_18_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_18_0_0.cutWeight 2) p_19_19_18_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_18_0_0_pointLimit_eq : p_19_19_18_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_18_0_0.cutWeight 2) (fun _ => p_19_19_18_0_0.initialMass) p_19_19_18_0_0_pointTab p_19_19_18_0_0_pointRun]; decide +kernel
theorem p_19_19_18_0_0_valid : p_19_19_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_18_0_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_18_0_0
section Prof_p_19_19_1_0_0
def p_19_19_1_0_0 : Profile := ⟨HS106, ML266, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_19_19_1_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 0) i k = p_19_19_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_seedLimit_eq : p_19_19_1_0_0.seedLimit = 1563464500 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 0) p_19_19_1_0_0.history p_19_19_1_0_0_seedTab p_19_19_1_0_0_seedRun]; decide +kernel
private def p_19_19_1_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem p_19_19_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_19_1_0_0.cutWeight 2) i k = p_19_19_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_19_1_0_0.cutWeight 2) p_19_19_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_19_1_0_0_pointLimit_eq : p_19_19_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_19_1_0_0.cutWeight 2) (fun _ => p_19_19_1_0_0.initialMass) p_19_19_1_0_0_pointTab p_19_19_1_0_0_pointRun]; decide +kernel
theorem p_19_19_1_0_0_valid : p_19_19_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_19_1_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_19_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_19_1_0_0
section Prof_p_19_1_0_0_0
def p_19_1_0_0_0 : Profile := ⟨HS200, ML429, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_19_1_0_0_0_seedTab (i : ℕ) : Mass := ML426.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 0) i k = p_19_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_seedLimit_eq : p_19_1_0_0_0.seedLimit = 1688707110 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 0) p_19_1_0_0_0.history p_19_1_0_0_0_seedTab p_19_1_0_0_0_seedRun]; decide +kernel
private def p_19_1_0_0_0_pointTab (i : ℕ) : Mass := ML427.getD i (fun _ => 0)
private theorem p_19_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_0_0_0.cutWeight 2) i k = p_19_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_0_0_0.cutWeight 2) p_19_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_0_0_0_pointLimit_eq : p_19_1_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_0_0_0.cutWeight 2) (fun _ => p_19_1_0_0_0.initialMass) p_19_1_0_0_0_pointTab p_19_1_0_0_0_pointRun]; decide +kernel
theorem p_19_1_0_0_0_valid : p_19_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_0_0_0
section Prof_p_19_1_1_0_0
def p_19_1_1_0_0 : Profile := ⟨HS293, ML429, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_19_1_1_0_0_seedTab (i : ℕ) : Mass := ML426.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 0) i k = p_19_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_seedLimit_eq : p_19_1_1_0_0.seedLimit = 1688707110 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 0) p_19_1_1_0_0.history p_19_1_1_0_0_seedTab p_19_1_1_0_0_seedRun]; decide +kernel
private def p_19_1_1_0_0_pointTab (i : ℕ) : Mass := ML427.getD i (fun _ => 0)
private theorem p_19_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_1_1_0_0.cutWeight 2) i k = p_19_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_19_1_1_0_0.cutWeight 2) p_19_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_1_1_0_0_pointLimit_eq : p_19_1_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_1_1_0_0.cutWeight 2) (fun _ => p_19_1_1_0_0.initialMass) p_19_1_1_0_0_pointTab p_19_1_1_0_0_pointRun]; decide +kernel
theorem p_19_1_1_0_0_valid : p_19_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_1_1_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_1_1_0_0
section Prof_p_1_0_0_0_0
def p_1_0_0_0_0 : Profile := ⟨HS13, ML39, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_1_0_0_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 0) i k = p_1_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_seedLimit_eq : p_1_0_0_0_0.seedLimit = 2135714301 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 0) p_1_0_0_0_0.history p_1_0_0_0_0_seedTab p_1_0_0_0_0_seedRun]; decide +kernel
private def p_1_0_0_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_1_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_1_0_0_0_0.cutWeight 2) i k = p_1_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_1_0_0_0_0.cutWeight 2) p_1_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_1_0_0_0_0_pointLimit_eq : p_1_0_0_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_1_0_0_0_0.cutWeight 2) (fun _ => p_1_0_0_0_0.initialMass) p_1_0_0_0_0_pointTab p_1_0_0_0_0_pointRun]; decide +kernel
theorem p_1_0_0_0_0_valid : p_1_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_1_0_0_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_1_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_1_0_0_0_0
section Prof_p_22_16_0_0_0
def p_22_16_0_0_0 : Profile := ⟨HS107, ML267, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_22_16_0_0_0_seedTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 0) i k = p_22_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_seedLimit_eq : p_22_16_0_0_0.seedLimit = 1639779866 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 0) p_22_16_0_0_0.history p_22_16_0_0_0_seedTab p_22_16_0_0_0_seedRun]; decide +kernel
private def p_22_16_0_0_0_pointTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem p_22_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_22_16_0_0_0.cutWeight 2) i k = p_22_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_22_16_0_0_0.cutWeight 2) p_22_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_22_16_0_0_0_pointLimit_eq : p_22_16_0_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_22_16_0_0_0.cutWeight 2) (fun _ => p_22_16_0_0_0.initialMass) p_22_16_0_0_0_pointTab p_22_16_0_0_0_pointRun]; decide +kernel
theorem p_22_16_0_0_0_valid : p_22_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_22_16_0_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_22_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_22_16_0_0_0
section Prof_p_23_17_1_0_0
def p_23_17_1_0_0 : Profile := ⟨HS201, ML430, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_23_17_1_0_0_seedTab (i : ℕ) : Mass := ML268.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 0) i k = p_23_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_seedLimit_eq : p_23_17_1_0_0.seedLimit = 1611179066 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 0) p_23_17_1_0_0.history p_23_17_1_0_0_seedTab p_23_17_1_0_0_seedRun]; decide +kernel
private def p_23_17_1_0_0_pointTab (i : ℕ) : Mass := ML269.getD i (fun _ => 0)
private theorem p_23_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_17_1_0_0.cutWeight 2) i k = p_23_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_17_1_0_0.cutWeight 2) p_23_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_17_1_0_0_pointLimit_eq : p_23_17_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_17_1_0_0.cutWeight 2) (fun _ => p_23_17_1_0_0.initialMass) p_23_17_1_0_0_pointTab p_23_17_1_0_0_pointRun]; decide +kernel
theorem p_23_17_1_0_0_valid : p_23_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_17_1_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_17_1_0_0
section Prof_p_23_1_1_0_0
def p_23_1_1_0_0 : Profile := ⟨HS294, ML551, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_23_1_1_0_0_seedTab (i : ℕ) : Mass := ML552.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 0) i k = p_23_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_seedLimit_eq : p_23_1_1_0_0.seedLimit = 1624267174 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 0) p_23_1_1_0_0.history p_23_1_1_0_0_seedTab p_23_1_1_0_0_seedRun]; decide +kernel
private def p_23_1_1_0_0_pointTab (i : ℕ) : Mass := ML553.getD i (fun _ => 0)
private theorem p_23_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_1_1_0_0.cutWeight 2) i k = p_23_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_1_1_0_0.cutWeight 2) p_23_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_1_1_0_0_pointLimit_eq : p_23_1_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_1_1_0_0.cutWeight 2) (fun _ => p_23_1_1_0_0.initialMass) p_23_1_1_0_0_pointTab p_23_1_1_0_0_pointRun]; decide +kernel
theorem p_23_1_1_0_0_valid : p_23_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_1_1_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_1_1_0_0
section Prof_p_23_23_7_0_0
def p_23_23_7_0_0 : Profile := ⟨HS14, ML40, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_23_23_7_0_0_seedTab (i : ℕ) : Mass := ML41.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 0) i k = p_23_23_7_0_0_seedTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_seedLimit_eq : p_23_23_7_0_0.seedLimit = 1302030172 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 0) p_23_23_7_0_0.history p_23_23_7_0_0_seedTab p_23_23_7_0_0_seedRun]; decide +kernel
private def p_23_23_7_0_0_pointTab (i : ℕ) : Mass := ML42.getD i (fun _ => 0)
private theorem p_23_23_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_23_7_0_0.cutWeight 2) i k = p_23_23_7_0_0_pointTab i k := running_eq_table_fast 25 (p_23_23_7_0_0.cutWeight 2) p_23_23_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_23_7_0_0_pointLimit_eq : p_23_23_7_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_23_7_0_0.cutWeight 2) (fun _ => p_23_23_7_0_0.initialMass) p_23_23_7_0_0_pointTab p_23_23_7_0_0_pointRun]; decide +kernel
theorem p_23_23_7_0_0_valid : p_23_23_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_23_7_0_0 W11 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_23_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_23_7_0_0
section Prof_p_23_3_1_0_0
def p_23_3_1_0_0 : Profile := ⟨HS108, ML270, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_23_3_1_0_0_seedTab (i : ℕ) : Mass := ML271.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 0) i k = p_23_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_seedLimit_eq : p_23_3_1_0_0.seedLimit = 1510634460 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 0) p_23_3_1_0_0.history p_23_3_1_0_0_seedTab p_23_3_1_0_0_seedRun]; decide +kernel
private def p_23_3_1_0_0_pointTab (i : ℕ) : Mass := ML272.getD i (fun _ => 0)
private theorem p_23_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_23_3_1_0_0.cutWeight 2) i k = p_23_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_23_3_1_0_0.cutWeight 2) p_23_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_23_3_1_0_0_pointLimit_eq : p_23_3_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_23_3_1_0_0.cutWeight 2) (fun _ => p_23_3_1_0_0.initialMass) p_23_3_1_0_0_pointTab p_23_3_1_0_0_pointRun]; decide +kernel
theorem p_23_3_1_0_0_valid : p_23_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_23_3_1_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_23_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_23_3_1_0_0
section Prof_p_24_16_0_0_0
def p_24_16_0_0_0 : Profile := ⟨HS202, ML431, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_24_16_0_0_0_seedTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 0) i k = p_24_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_seedLimit_eq : p_24_16_0_0_0.seedLimit = 2001846498 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 0) p_24_16_0_0_0.history p_24_16_0_0_0_seedTab p_24_16_0_0_0_seedRun]; decide +kernel
private def p_24_16_0_0_0_pointTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_24_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_0_0_0.cutWeight 2) i k = p_24_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_0_0_0.cutWeight 2) p_24_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_0_0_0_pointLimit_eq : p_24_16_0_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_0_0_0.cutWeight 2) (fun _ => p_24_16_0_0_0.initialMass) p_24_16_0_0_0_pointTab p_24_16_0_0_0_pointRun]; decide +kernel
theorem p_24_16_0_0_0_valid : p_24_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_0_0_0
section Prof_p_24_16_16_0_0
def p_24_16_16_0_0 : Profile := ⟨HS295, ML554, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_24_16_16_0_0_seedTab (i : ℕ) : Mass := ML555.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 0) i k = p_24_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_seedLimit_eq : p_24_16_16_0_0.seedLimit = 1993083374 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 0) p_24_16_16_0_0.history p_24_16_16_0_0_seedTab p_24_16_16_0_0_seedRun]; decide +kernel
private def p_24_16_16_0_0_pointTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem p_24_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_16_16_0_0.cutWeight 2) i k = p_24_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_24_16_16_0_0.cutWeight 2) p_24_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_16_16_0_0_pointLimit_eq : p_24_16_16_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_16_16_0_0.cutWeight 2) (fun _ => p_24_16_16_0_0.initialMass) p_24_16_16_0_0_pointTab p_24_16_16_0_0_pointRun]; decide +kernel
theorem p_24_16_16_0_0_valid : p_24_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_16_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_16_16_0_0
section Prof_p_24_24_8_0_0
def p_24_24_8_0_0 : Profile := ⟨HS15, ML43, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_24_24_8_0_0_seedTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 0) i k = p_24_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_seedLimit_eq : p_24_24_8_0_0.seedLimit = (49317009097 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 0) p_24_24_8_0_0.history p_24_24_8_0_0_seedTab p_24_24_8_0_0_seedRun]; decide +kernel
private def p_24_24_8_0_0_pointTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_24_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_8_0_0.cutWeight 2) i k = p_24_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_8_0_0.cutWeight 2) p_24_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_8_0_0_pointLimit_eq : p_24_24_8_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_8_0_0.cutWeight 2) (fun _ => p_24_24_8_0_0.initialMass) p_24_24_8_0_0_pointTab p_24_24_8_0_0_pointRun]; decide +kernel
theorem p_24_24_8_0_0_valid : p_24_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_8_0_0
section Prof_p_24_8_8_0_0
def p_24_8_8_0_0 : Profile := ⟨HS109, ML273, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_24_8_8_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 0) i k = p_24_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_seedLimit_eq : p_24_8_8_0_0.seedLimit = (49371727197 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 0) p_24_8_8_0_0.history p_24_8_8_0_0_seedTab p_24_8_8_0_0_seedRun]; decide +kernel
private def p_24_8_8_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_24_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_8_8_0_0.cutWeight 2) i k = p_24_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_24_8_8_0_0.cutWeight 2) p_24_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_8_8_0_0_pointLimit_eq : p_24_8_8_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_8_8_0_0.cutWeight 2) (fun _ => p_24_8_8_0_0.initialMass) p_24_8_8_0_0_pointTab p_24_8_8_0_0_pointRun]; decide +kernel
theorem p_24_8_8_0_0_valid : p_24_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_8_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_8_8_0_0
section Prof_p_25_16_0_0_0
def p_25_16_0_0_0 : Profile := ⟨HS203, ML432, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_25_16_0_0_0_seedTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 0) i k = p_25_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_seedLimit_eq : p_25_16_0_0_0.seedLimit = 1978236818 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 0) p_25_16_0_0_0.history p_25_16_0_0_0_seedTab p_25_16_0_0_0_seedRun]; decide +kernel
private def p_25_16_0_0_0_pointTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_25_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_16_0_0_0.cutWeight 2) i k = p_25_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_16_0_0_0.cutWeight 2) p_25_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_16_0_0_0_pointLimit_eq : p_25_16_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_16_0_0_0.cutWeight 2) (fun _ => p_25_16_0_0_0.initialMass) p_25_16_0_0_0_pointTab p_25_16_0_0_0_pointRun]; decide +kernel
theorem p_25_16_0_0_0_valid : p_25_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_16_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_16_0_0_0
section Prof_p_25_17_16_0_0
def p_25_17_16_0_0 : Profile := ⟨HS296, ML557, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_25_17_16_0_0_seedTab (i : ℕ) : Mass := ML555.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 0) i k = p_25_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_seedLimit_eq : p_25_17_16_0_0.seedLimit = 1964482574 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 0) p_25_17_16_0_0.history p_25_17_16_0_0_seedTab p_25_17_16_0_0_seedRun]; decide +kernel
private def p_25_17_16_0_0_pointTab (i : ℕ) : Mass := ML556.getD i (fun _ => 0)
private theorem p_25_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_16_0_0.cutWeight 2) i k = p_25_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_16_0_0.cutWeight 2) p_25_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_16_0_0_pointLimit_eq : p_25_17_16_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_16_0_0.cutWeight 2) (fun _ => p_25_17_16_0_0.initialMass) p_25_17_16_0_0_pointTab p_25_17_16_0_0_pointRun]; decide +kernel
theorem p_25_17_16_0_0_valid : p_25_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_16_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_16_0_0
section Prof_p_25_17_1_0_0
def p_25_17_1_0_0 : Profile := ⟨HS16, ML46, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_25_17_1_0_0_seedTab (i : ℕ) : Mass := ML47.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 0) i k = p_25_17_1_0_0_seedTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_seedLimit_eq : p_25_17_1_0_0.seedLimit = 1973245698 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 0) p_25_17_1_0_0.history p_25_17_1_0_0_seedTab p_25_17_1_0_0_seedRun]; decide +kernel
private def p_25_17_1_0_0_pointTab (i : ℕ) : Mass := ML48.getD i (fun _ => 0)
private theorem p_25_17_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_17_1_0_0.cutWeight 2) i k = p_25_17_1_0_0_pointTab i k := running_eq_table_fast 25 (p_25_17_1_0_0.cutWeight 2) p_25_17_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_17_1_0_0_pointLimit_eq : p_25_17_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_17_1_0_0.cutWeight 2) (fun _ => p_25_17_1_0_0.initialMass) p_25_17_1_0_0_pointTab p_25_17_1_0_0_pointRun]; decide +kernel
theorem p_25_17_1_0_0_valid : p_25_17_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_17_1_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_17_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_17_1_0_0
section Prof_p_25_1_0_0_0
def p_25_1_0_0_0 : Profile := ⟨HS110, ML274, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_25_1_0_0_0_seedTab (i : ℕ) : Mass := ML275.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 0) i k = p_25_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_seedLimit_eq : p_25_1_0_0_0.seedLimit = 1982377674 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 0) p_25_1_0_0_0.history p_25_1_0_0_0_seedTab p_25_1_0_0_0_seedRun]; decide +kernel
private def p_25_1_0_0_0_pointTab (i : ℕ) : Mass := ML276.getD i (fun _ => 0)
private theorem p_25_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_1_0_0_0.cutWeight 2) i k = p_25_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_1_0_0_0.cutWeight 2) p_25_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_1_0_0_0_pointLimit_eq : p_25_1_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_1_0_0_0.cutWeight 2) (fun _ => p_25_1_0_0_0.initialMass) p_25_1_0_0_0_pointTab p_25_1_0_0_0_pointRun]; decide +kernel
theorem p_25_1_0_0_0_valid : p_25_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_1_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_1_0_0_0
section Prof_p_25_24_16_0_0
def p_25_24_16_0_0 : Profile := ⟨HS204, ML433, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_25_24_16_0_0_seedTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 0) i k = p_25_24_16_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_seedLimit_eq : p_25_24_16_0_0.seedLimit = 1958307500 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 0) p_25_24_16_0_0.history p_25_24_16_0_0_seedTab p_25_24_16_0_0_seedRun]; decide +kernel
private def p_25_24_16_0_0_pointTab (i : ℕ) : Mass := ML415.getD i (fun _ => 0)
private theorem p_25_24_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_16_0_0.cutWeight 2) i k = p_25_24_16_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_16_0_0.cutWeight 2) p_25_24_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_16_0_0_pointLimit_eq : p_25_24_16_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_16_0_0.cutWeight 2) (fun _ => p_25_24_16_0_0.initialMass) p_25_24_16_0_0_pointTab p_25_24_16_0_0_pointRun]; decide +kernel
theorem p_25_24_16_0_0_valid : p_25_24_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_16_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_16_0_0
section Prof_p_25_24_24_0_0
def p_25_24_24_0_0 : Profile := ⟨HS297, ML558, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_25_24_24_0_0_seedTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 0) i k = p_25_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_seedLimit_eq : p_25_24_24_0_0.seedLimit = (48607127572 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 0) p_25_24_24_0_0.history p_25_24_24_0_0_seedTab p_25_24_24_0_0_seedRun]; decide +kernel
private def p_25_24_24_0_0_pointTab (i : ℕ) : Mass := ML415.getD i (fun _ => 0)
private theorem p_25_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_24_0_0.cutWeight 2) i k = p_25_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_24_0_0.cutWeight 2) p_25_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_24_0_0_pointLimit_eq : p_25_24_24_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_24_0_0.cutWeight 2) (fun _ => p_25_24_24_0_0.initialMass) p_25_24_24_0_0_pointTab p_25_24_24_0_0_pointRun]; decide +kernel
theorem p_25_24_24_0_0_valid : p_25_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_24_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_24_0_0
section Prof_p_25_24_8_0_0
def p_25_24_8_0_0 : Profile := ⟨HS17, ML49, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_25_24_8_0_0_seedTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 0) i k = p_25_24_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_seedLimit_eq : p_25_24_8_0_0.seedLimit = (48726767097 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 0) p_25_24_8_0_0.history p_25_24_8_0_0_seedTab p_25_24_8_0_0_seedRun]; decide +kernel
private def p_25_24_8_0_0_pointTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_25_24_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_24_8_0_0.cutWeight 2) i k = p_25_24_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_24_8_0_0.cutWeight 2) p_25_24_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_24_8_0_0_pointLimit_eq : p_25_24_8_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_24_8_0_0.cutWeight 2) (fun _ => p_25_24_8_0_0.initialMass) p_25_24_8_0_0_pointTab p_25_24_8_0_0_pointRun]; decide +kernel
theorem p_25_24_8_0_0_valid : p_25_24_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_24_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_24_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_24_8_0_0
section Prof_p_25_25_0_0_0
def p_25_25_0_0_0 : Profile := ⟨HS111, ML277, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_25_25_0_0_0_seedTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 0) i k = p_25_25_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_seedLimit_eq : p_25_25_0_0_0.seedLimit = 1962150064 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 0) p_25_25_0_0_0.history p_25_25_0_0_0_seedTab p_25_25_0_0_0_seedRun]; decide +kernel
private def p_25_25_0_0_0_pointTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_25_25_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_0_0_0.cutWeight 2) i k = p_25_25_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_0_0_0.cutWeight 2) p_25_25_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_0_0_0_pointLimit_eq : p_25_25_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_0_0_0.cutWeight 2) (fun _ => p_25_25_0_0_0.initialMass) p_25_25_0_0_0_pointTab p_25_25_0_0_0_pointRun]; decide +kernel
theorem p_25_25_0_0_0_valid : p_25_25_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_0_0_0 W52 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_0_0_0
section Prof_p_25_25_24_0_0
def p_25_25_24_0_0 : Profile := ⟨HS205, ML434, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_25_25_24_0_0_seedTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 0) i k = p_25_25_24_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_seedLimit_eq : p_25_25_24_0_0.seedLimit = (48482349572 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 0) p_25_25_24_0_0.history p_25_25_24_0_0_seedTab p_25_25_24_0_0_seedRun]; decide +kernel
private def p_25_25_24_0_0_pointTab (i : ℕ) : Mass := ML415.getD i (fun _ => 0)
private theorem p_25_25_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_24_0_0.cutWeight 2) i k = p_25_25_24_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_24_0_0.cutWeight 2) p_25_25_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_24_0_0_pointLimit_eq : p_25_25_24_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_24_0_0.cutWeight 2) (fun _ => p_25_25_24_0_0.initialMass) p_25_25_24_0_0_pointTab p_25_25_24_0_0_pointRun]; decide +kernel
theorem p_25_25_24_0_0_valid : p_25_25_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_24_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_24_0_0
section Prof_p_25_25_8_0_0
def p_25_25_8_0_0 : Profile := ⟨HS298, ML559, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_25_25_8_0_0_seedTab (i : ℕ) : Mass := ML44.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 0) i k = p_25_25_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_seedLimit_eq : p_25_25_8_0_0.seedLimit = (48601989097 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 0) p_25_25_8_0_0.history p_25_25_8_0_0_seedTab p_25_25_8_0_0_seedRun]; decide +kernel
private def p_25_25_8_0_0_pointTab (i : ℕ) : Mass := ML45.getD i (fun _ => 0)
private theorem p_25_25_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_25_8_0_0.cutWeight 2) i k = p_25_25_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_25_8_0_0.cutWeight 2) p_25_25_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_25_8_0_0_pointLimit_eq : p_25_25_8_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_25_8_0_0.cutWeight 2) (fun _ => p_25_25_8_0_0.initialMass) p_25_25_8_0_0_pointTab p_25_25_8_0_0_pointRun]; decide +kernel
theorem p_25_25_8_0_0_valid : p_25_25_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_25_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_25_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_25_8_0_0
section Prof_p_25_8_0_0_0
def p_25_8_0_0_0 : Profile := ⟨HS18, ML50, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_25_8_0_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 0) i k = p_25_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_seedLimit_eq : p_25_8_0_0_0.seedLimit = 1975930060 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 0) p_25_8_0_0_0.history p_25_8_0_0_0_seedTab p_25_8_0_0_0_seedRun]; decide +kernel
private def p_25_8_0_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_25_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_0_0_0.cutWeight 2) i k = p_25_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_0_0_0.cutWeight 2) p_25_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_0_0_0_pointLimit_eq : p_25_8_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_0_0_0.cutWeight 2) (fun _ => p_25_8_0_0_0.initialMass) p_25_8_0_0_0_pointTab p_25_8_0_0_0_pointRun]; decide +kernel
theorem p_25_8_0_0_0_valid : p_25_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_0_0_0
section Prof_p_25_8_8_0_0
def p_25_8_8_0_0 : Profile := ⟨HS112, ML278, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_25_8_8_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 0) i k = p_25_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_seedLimit_eq : p_25_8_8_0_0.seedLimit = (48781485197 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 0) p_25_8_8_0_0.history p_25_8_8_0_0_seedTab p_25_8_8_0_0_seedRun]; decide +kernel
private def p_25_8_8_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_25_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_8_8_0_0.cutWeight 2) i k = p_25_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_8_8_0_0.cutWeight 2) p_25_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_8_8_0_0_pointLimit_eq : p_25_8_8_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_8_8_0_0.cutWeight 2) (fun _ => p_25_8_8_0_0.initialMass) p_25_8_8_0_0_pointTab p_25_8_8_0_0_pointRun]; decide +kernel
theorem p_25_8_8_0_0_valid : p_25_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_8_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_8_8_0_0
section Prof_p_25_9_0_0_0
def p_25_9_0_0_0 : Profile := ⟨HS206, ML435, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_25_9_0_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 0) i k = p_25_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_seedLimit_eq : p_25_9_0_0_0.seedLimit = 1970938940 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 0) p_25_9_0_0_0.history p_25_9_0_0_0_seedTab p_25_9_0_0_0_seedRun]; decide +kernel
private def p_25_9_0_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_25_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_0_0_0.cutWeight 2) i k = p_25_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_0_0_0.cutWeight 2) p_25_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_0_0_0_pointLimit_eq : p_25_9_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_0_0_0.cutWeight 2) (fun _ => p_25_9_0_0_0.initialMass) p_25_9_0_0_0_pointTab p_25_9_0_0_0_pointRun]; decide +kernel
theorem p_25_9_0_0_0_valid : p_25_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_0_0_0 W14 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_0_0_0
section Prof_p_25_9_8_0_0
def p_25_9_8_0_0 : Profile := ⟨HS299, ML53, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_25_9_8_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 0) i k = p_25_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_seedLimit_eq : p_25_9_8_0_0.seedLimit = (48656707197 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 0) p_25_9_8_0_0.history p_25_9_8_0_0_seedTab p_25_9_8_0_0_seedRun]; decide +kernel
private def p_25_9_8_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_25_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_8_0_0.cutWeight 2) i k = p_25_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_8_0_0.cutWeight 2) p_25_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_8_0_0_pointLimit_eq : p_25_9_8_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_8_0_0.cutWeight 2) (fun _ => p_25_9_8_0_0.initialMass) p_25_9_8_0_0_pointTab p_25_9_8_0_0_pointRun]; decide +kernel
theorem p_25_9_8_0_0_valid : p_25_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_8_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_8_0_0
section Prof_p_25_9_9_0_0
def p_25_9_9_0_0 : Profile := ⟨HS19, ML53, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_25_9_9_0_0_seedTab (i : ℕ) : Mass := ML51.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 0) i k = p_25_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_seedLimit_eq : p_25_9_9_0_0.seedLimit = (48656707197 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 0) p_25_9_9_0_0.history p_25_9_9_0_0_seedTab p_25_9_9_0_0_seedRun]; decide +kernel
private def p_25_9_9_0_0_pointTab (i : ℕ) : Mass := ML52.getD i (fun _ => 0)
private theorem p_25_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_25_9_9_0_0.cutWeight 2) i k = p_25_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_25_9_9_0_0.cutWeight 2) p_25_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_25_9_9_0_0_pointLimit_eq : p_25_9_9_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_25_9_9_0_0.cutWeight 2) (fun _ => p_25_9_9_0_0.initialMass) p_25_9_9_0_0_pointTab p_25_9_9_0_0_pointRun]; decide +kernel
theorem p_25_9_9_0_0_valid : p_25_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_25_9_9_0_0 W12 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_25_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_25_9_9_0_0
section Prof_p_26_0_0_0_0
def p_26_0_0_0_0 : Profile := ⟨HS113, ML279, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_26_0_0_0_0_seedTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 0) i k = p_26_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_seedLimit_eq : p_26_0_0_0_0.seedLimit = 1660948130 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 0) p_26_0_0_0_0.history p_26_0_0_0_0_seedTab p_26_0_0_0_0_seedRun]; decide +kernel
private def p_26_0_0_0_0_pointTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_26_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_0_0_0_0.cutWeight 2) i k = p_26_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_0_0_0_0.cutWeight 2) p_26_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_0_0_0_0_pointLimit_eq : p_26_0_0_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_0_0_0_0.cutWeight 2) (fun _ => p_26_0_0_0_0.initialMass) p_26_0_0_0_0_pointTab p_26_0_0_0_0_pointRun]; decide +kernel
theorem p_26_0_0_0_0_valid : p_26_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_0_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_0_0_0_0
section Prof_p_26_24_24_0_0
def p_26_24_24_0_0 : Profile := ⟨HS207, ML436, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_26_24_24_0_0_seedTab (i : ℕ) : Mass := ML68.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 0) i k = p_26_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_seedLimit_eq : p_26_24_24_0_0.seedLimit = (40375807672 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 0) p_26_24_24_0_0.history p_26_24_24_0_0_seedTab p_26_24_24_0_0_seedRun]; decide +kernel
private def p_26_24_24_0_0_pointTab (i : ℕ) : Mass := ML69.getD i (fun _ => 0)
private theorem p_26_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_24_24_0_0.cutWeight 2) i k = p_26_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_26_24_24_0_0.cutWeight 2) p_26_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_24_24_0_0_pointLimit_eq : p_26_24_24_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_24_24_0_0.cutWeight 2) (fun _ => p_26_24_24_0_0.initialMass) p_26_24_24_0_0_pointTab p_26_24_24_0_0_pointRun]; decide +kernel
theorem p_26_24_24_0_0_valid : p_26_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_24_24_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_24_24_0_0
section Prof_p_26_2_0_0_0
def p_26_2_0_0_0 : Profile := ⟨HS300, ML560, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_26_2_0_0_0_seedTab (i : ℕ) : Mass := ML290.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 0) i k = p_26_2_0_0_0_seedTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_seedLimit_eq : p_26_2_0_0_0.seedLimit = 1548793628 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 0) p_26_2_0_0_0.history p_26_2_0_0_0_seedTab p_26_2_0_0_0_seedRun]; decide +kernel
private def p_26_2_0_0_0_pointTab (i : ℕ) : Mass := ML291.getD i (fun _ => 0)
private theorem p_26_2_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_26_2_0_0_0.cutWeight 2) i k = p_26_2_0_0_0_pointTab i k := running_eq_table_fast 25 (p_26_2_0_0_0.cutWeight 2) p_26_2_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_26_2_0_0_0_pointLimit_eq : p_26_2_0_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_26_2_0_0_0.cutWeight 2) (fun _ => p_26_2_0_0_0.initialMass) p_26_2_0_0_0_pointTab p_26_2_0_0_0_pointRun]; decide +kernel
theorem p_26_2_0_0_0_valid : p_26_2_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_26_2_0_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_26_2_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_26_2_0_0_0
section Prof_p_27_0_0_0_0
def p_27_0_0_0_0 : Profile := ⟨HS20, ML54, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_0_0_0_0_seedTab (i : ℕ) : Mass := ML55.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 0) i k = p_27_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_seedLimit_eq : p_27_0_0_0_0.seedLimit = 1637338450 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 0) p_27_0_0_0_0.history p_27_0_0_0_0_seedTab p_27_0_0_0_0_seedRun]; decide +kernel
private def p_27_0_0_0_0_pointTab (i : ℕ) : Mass := ML56.getD i (fun _ => 0)
private theorem p_27_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_0_0_0_0.cutWeight 2) i k = p_27_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_27_0_0_0_0.cutWeight 2) p_27_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_0_0_0_0_pointLimit_eq : p_27_0_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_0_0_0_0.cutWeight 2) (fun _ => p_27_0_0_0_0.initialMass) p_27_0_0_0_0_pointTab p_27_0_0_0_0_pointRun]; decide +kernel
theorem p_27_0_0_0_0_valid : p_27_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_0_0_0_0 W13 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_0_0_0_0
section Prof_p_27_10_10_0_0
def p_27_10_10_0_0 : Profile := ⟨HS114, ML280, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_10_10_0_0_seedTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 0) i k = p_27_10_10_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_seedLimit_eq : p_27_10_10_0_0.seedLimit = (33537613597 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 0) p_27_10_10_0_0.history p_27_10_10_0_0_seedTab p_27_10_10_0_0_seedRun]; decide +kernel
private def p_27_10_10_0_0_pointTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem p_27_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_10_0_0.cutWeight 2) i k = p_27_10_10_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_10_0_0.cutWeight 2) p_27_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_10_0_0_pointLimit_eq : p_27_10_10_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_10_0_0.cutWeight 2) (fun _ => p_27_10_10_0_0.initialMass) p_27_10_10_0_0_pointTab p_27_10_10_0_0_pointRun]; decide +kernel
theorem p_27_10_10_0_0_valid : p_27_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_10_0_0 W53 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_10_0_0
section Prof_p_27_10_8_0_0
def p_27_10_8_0_0 : Profile := ⟨HS208, ML437, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_10_8_0_0_seedTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 0) i k = p_27_10_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_seedLimit_eq : p_27_10_8_0_0.seedLimit = (37156434247 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 0) p_27_10_8_0_0.history p_27_10_8_0_0_seedTab p_27_10_8_0_0_seedRun]; decide +kernel
private def p_27_10_8_0_0_pointTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem p_27_10_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_10_8_0_0.cutWeight 2) i k = p_27_10_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_10_8_0_0.cutWeight 2) p_27_10_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_10_8_0_0_pointLimit_eq : p_27_10_8_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_10_8_0_0.cutWeight 2) (fun _ => p_27_10_8_0_0.initialMass) p_27_10_8_0_0_pointTab p_27_10_8_0_0_pointRun]; decide +kernel
theorem p_27_10_8_0_0_valid : p_27_10_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_10_8_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_10_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_10_8_0_0
section Prof_p_27_11_8_0_0
def p_27_11_8_0_0 : Profile := ⟨HS301, ML57, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_27_11_8_0_0_seedTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 0) i k = p_27_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_seedLimit_eq : p_27_11_8_0_0.seedLimit = (37031656247 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 0) p_27_11_8_0_0.history p_27_11_8_0_0_seedTab p_27_11_8_0_0_seedRun]; decide +kernel
private def p_27_11_8_0_0_pointTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem p_27_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_27_11_8_0_0.cutWeight 2) i k = p_27_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_27_11_8_0_0.cutWeight 2) p_27_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_27_11_8_0_0_pointLimit_eq : p_27_11_8_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_27_11_8_0_0.cutWeight 2) (fun _ => p_27_11_8_0_0.initialMass) p_27_11_8_0_0_pointTab p_27_11_8_0_0_pointRun]; decide +kernel
theorem p_27_11_8_0_0_valid : p_27_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_27_11_8_0_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_27_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_27_11_8_0_0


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
private def vx2:Vec:=![1567778436688,59223334966,4718754320,178676067]
private def vx3:Vec:=![478314692287,31364744823,3624590114,142034207]
private def vx4:Vec:=![2144254639553,114490952910,16953919364,429533463]
private def vx5:Vec:=![2144254639553,114490952910,16953919784,429532490]
private def vx6:Vec:=![867039903889,46172425747,2699214416,231852765]
private def vx7:Vec:=![482621246039,37037720009,1425446510,272923400]
private def vx8:Vec:=![2144254639553,114491141046,16953919785,429532490]
private def vx9:Vec:=![0,0,157282875,0]
private def vx10:Vec:=![2144254643553,114491241600,16953919785,429533372]
private def vx11:Vec:=![2144254658456,114490952910,16953919268,429532628]
private def vx12:Vec:=![2144254645114,114491040224,16953919365,429533369]
private def vx13:Vec:=![2144254643553,114490952910,16953919784,429533372]
private def vx14:Vec:=![2144254653878,114491141047,16953919784,429532627]
private def vx15:Vec:=![2144254643553,114491241602,16953919784,429533372]
private def vx16:Vec:=![2144254645114,114490980004,16953919238,429532503]
private def vx17:Vec:=![2144254645114,114490952910,16953919238,429532503]
private def vx18:Vec:=![1164446075197,92504018971,14324132772,512602426]
private def vx19:Vec:=![1164446075197,92504119795,14324132360,512602426]
private def vx20:Vec:=![118699013798,62830266473,0,455857278]
private def vx21:Vec:=![1515229162174,101591266258,15341267201,477363124]
private def vx22:Vec:=![0,0,17195399998,0]
private def vx23:Vec:=![2144254643553,114491241602,16953919420,429532575]
private def vx24:Vec:=![1515229169410,101591266258,15341267300,477363124]
private def vx25:Vec:=![26360447061981,165592874120,0,0]
private def vx26:Vec:=![1515229162174,101591266259,15341267200,477363124]
private def vx27:Vec:=![2144254638523,114491107650,16953919169,429532490]
private def vx28:Vec:=![1515229162174,101591067728,15341267168,477363181]
private def vx29:Vec:=![1164446068086,92504012049,14324132360,512602530]
private def vx30:Vec:=![1109525541121,66904467106,16449806460,197770245]
private def vx31:Vec:=![2144254643553,114491241601,16953919420,429532575]
private def vx32:Vec:=![26707074473190,0,0,0]
private def vx33:Vec:=![2144254654800,114490978433,16953919364,429532627]
private def vx34:Vec:=![2144254643553,114490952910,16953919420,429532490]
private def vx35:Vec:=![2144254643553,114490952910,16953919420,429532575]
private def vx36:Vec:=![1515229169410,101591266257,15341267300,477363124]
private def vx37:Vec:=![1515229174706,101591000125,15341267397,477364263]
private def vx38:Vec:=![1164446109952,92503919838,14324132650,512602682]
private def vx39:Vec:=![372382353937,76989966246,12873623924,481633385]
private def vx40:Vec:=![77414909839,24675086942,0,332436242]
private def vx41:Vec:=![26838815956500,0,0,0]
private def vx42:Vec:=![0,30116033668,0,303547141]
private def vx43:Vec:=![2078054323896,0,0,0]
private def vx44:Vec:=![26577749408261,0,0,0]
private def vx45:Vec:=![1515229163370,101591067728,15341267168,477363290]
private def vx46:Vec:=![1515229162174,101591266259,15341267168,477363290]
private def vx47:Vec:=![1601678042976,0,0,0]
private def vx48:Vec:=![1384149591627,70283392973,21691587405,179790345]
private def vx49:Vec:=![720380439628,55813533913,13372966879,223247281]
private def vx50:Vec:=![1384149591628,70283392973,21691587405,179790345]
private def vx51:Vec:=![2576501118379,125218759114,24127938345,383045512]
private def vx52:Vec:=![660915945787,0,0,0]
private def vx53:Vec:=![2144254648374,114491040223,16953919364,429532627]
private def vx54:Vec:=![2144254654800,114491040223,16953919364,429532627]
private def vx55:Vec:=![1164446109952,92503949294,14324132650,512602682]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(250671290,991188)
private def rt4:Nat×Nat:=(129133709,2066761)
private def rt5:Nat×Nat:=(103377428,2619096)
private def rt6:Nat×Nat:=(98935012,2747912)
private def rt7:Nat×Nat:=(83918506,3262990)
private def rt8:Nat×Nat:=(95996894,2833108)
private def rt9:Nat×Nat:=(115173309,2334881)
private def rt10:Nat×Nat:=(93544212,2910746)
private def rt11:Nat×Nat:=(103936890,2602873)
private def rt12:Nat×Nat:=(126437629,2118541)
private def rt13:Nat×Nat:=(64122264,4310718)
private def rt14:Nat×Nat:=(90528956,3015212)
private def rt15:Nat×Nat:=(87342188,3125620)
private def rt16:Nat×Nat:=(94698056,2870771)
private def rt17:Nat×Nat:=(104504932,2589325)
private def rt18:Nat×Nat:=(327800896,720094)
private def rt19:Nat×Nat:=(110315244,2450747)
private def rt20:Nat×Nat:=(142906256,1859300)
private def rt21:Nat×Nat:=(149525600,1768984)
private def rt22:Nat×Nat:=(139055090,1917312)
private def rt23:Nat×Nat:=(156478065,1689566)
private def rt24:Nat×Nat:=(150249421,1760716)
private def rt25:Nat×Nat:=(194872559,1327606)
private def rt26:Nat×Nat:=(61639058,4486632)
private def rt27:Nat×Nat:=(185078992,1408744)
private def rt28:Nat×Nat:=(143212513,1854687)
private def rt29:Nat×Nat:=(159357452,1656674)
private def rt30:Nat×Nat:=(152106445,1739503)
private def rt31:Nat×Nat:=(134761449,1981988)
private def rt32:Nat×Nat:=(146856485,1799796)
private def rt33:Nat×Nat:=(129076461,2067860)
private def rt34:Nat×Nat:=(102536472,2643481)
private def rt35:Nat×Nat:=(81950046,3343297)
private def rt36:Nat×Nat:=(104363720,2592693)
private def rt37:Nat×Nat:=(57976022,4779975)
private def rt38:Nat×Nat:=(100872216,2691739)
private def rt39:Nat×Nat:=(73291532,3754372)
private def rt40:Nat×Nat:=(85415743,3201908)
private def rt41:Nat×Nat:=(93242934,2921184)
private def rt42:Nat×Nat:=(79846092,3432843)
private def rt43:Nat×Nat:=(119044011,2260541)
private def rt44:Nat×Nat:=(103921018,2603333)
private def rt45:Nat×Nat:=(98001004,2774995)
private def rt46:Nat×Nat:=(48021850,5798347)
private def rt47:Nat×Nat:=(97420851,2791818)
private def rt48:Nat×Nat:=(86967603,3138598)
private def rt49:Nat×Nat:=(115273658,2332954)
private def rt50:Nat×Nat:=(77350167,3551273)
private def rt51:Nat×Nat:=(104839795,2581338)
private def rt52:Nat×Nat:=(99790230,2723113)
private def rt53:Nat×Nat:=(115240505,2333590)
private def rt54:Nat×Nat:=(101152990,2683597)
private def rt55:Nat×Nat:=(122823282,2187957)
private def rt56:Nat×Nat:=(123867710,2167898)
private def rt57:Nat×Nat:=(118878412,2263722)
private def rt58:Nat×Nat:=(98103397,2772026)
private def rt59:Nat×Nat:=(142316453,1868185)
private def rt60:Nat×Nat:=(210384130,1218760)
private def rt61:Nat×Nat:=(124216616,2161197)
private def rt62:Nat×Nat:=(133375445,2002866)
private def rt63:Nat×Nat:=(108331641,2498057)
private def rt64:Nat×Nat:=(94028434,2893970)
private def rt65:Nat×Nat:=(139055228,1917310)
private def rt66:Nat×Nat:=(93909551,2898089)
private def rt67:Nat×Nat:=(106536519,2540871)
private def rt68:Nat×Nat:=(90234144,3025426)
private def rt69:Nat×Nat:=(144202607,1839773)
private def rt70:Nat×Nat:=(114316047,2355327)
private def rt71:Nat×Nat:=(160289413,1646028)
private def rt72:Nat×Nat:=(115308974,2332275)
private def rt73:Nat×Nat:=(115241276,2333576)
private def rt74:Nat×Nat:=(134761623,1981986)
private def rt75:Nat×Nat:=(112270156,2404122)
private def rt76:Nat×Nat:=(96350473,2822856)
private def rt77:Nat×Nat:=(104276565,2594772)
private def rt78:Nat×Nat:=(121088227,2221280)
private def rt79:Nat×Nat:=(90069037,3031146)
private def rt80:Nat×Nat:=(129545502,2060558)
private def rt81:Nat×Nat:=(109270259,2475670)
private def rt82:Nat×Nat:=(207744717,1233669)
private def rt83:Nat×Nat:=(73323125,3752647)
private def rt84:Nat×Nat:=(129404050,2062689)
private def rt85:Nat×Nat:=(152136662,1739158)
private def rt86:Nat×Nat:=(105685245,2561174)
private def rt87:Nat×Nat:=(92292007,2954130)
private def rt88:Nat×Nat:=(99853384,2721282)
private def rt89:Nat×Nat:=(143212668,1854685)
private def rt90:Nat×Nat:=(65796591,4194739)
private def rt91:Nat×Nat:=(108456486,2495079)
private def rt92:Nat×Nat:=(203888051,1255455)
private def rt93:Nat×Nat:=(103546039,2614206)
private def rt94:Nat×Nat:=(98561532,2758742)
private def rt95:Nat×Nat:=(168233715,1555280)
private def rt96:Nat×Nat:=(65410517,4219998)
private def rt97:Nat×Nat:=(80810127,3389801)
private def rt98:Nat×Nat:=(86794273,3145669)
private def rt99:Nat×Nat:=(163842035,1605447)
private def rt100:Nat×Nat:=(107010834,2529558)
private def rt101:Nat×Nat:=(146054966,1811870)
private def rt102:Nat×Nat:=(138407266,1927070)
private def rt103:Nat×Nat:=(114380432,2353791)
private def rt104:Nat×Nat:=(141394655,1882070)
private def rt105:Nat×Nat:=(112107136,2408010)
private def rt106:Nat×Nat:=(60123878,4606457)
private def rt107:Nat×Nat:=(113557083,2373428)
private def rt108:Nat×Nat:=(127416854,2099734)
private def rt109:Nat×Nat:=(156814163,1685726)
private def rt110:Nat×Nat:=(149906321,1764635)
private def rt111:Nat×Nat:=(156266565,1691982)
private def rt112:Nat×Nat:=(179934074,1451369)
private def rt113:Nat×Nat:=(154757403,1709221)
private def rt114:Nat×Nat:=(220923774,1159224)
private def rt115:Nat×Nat:=(106932191,2531434)
private def rt116:Nat×Nat:=(124593835,2153953)
private def rt117:Nat×Nat:=(80846704,3388309)
private def rt118:Nat×Nat:=(107233710,2524243)
private def rt119:Nat×Nat:=(150807658,1754339)
private def rt120:Nat×Nat:=(195234544,1324607)
private def rt121:Nat×Nat:=(83223753,3291334)
private def rt122:Nat×Nat:=(164645125,1596273)
private def rt123:Nat×Nat:=(148223003,1783864)
private def rt124:Nat×Nat:=(150249559,1760714)
private def rt125:Nat×Nat:=(171652443,1519981)
private def rt126:Nat×Nat:=(125181830,2142660)
private def rt127:Nat×Nat:=(170896436,1526245)
private def rt128:Nat×Nat:=(216674117,1183229)
private def rt129:Nat×Nat:=(128699355,2075103)
private def rt130:Nat×Nat:=(106198993,2548921)
private def rt131:Nat×Nat:=(107494271,2518028)
private def rt132:Nat×Nat:=(143467545,1850845)
private def rt133:Nat×Nat:=(126743421,2112668)
private def rt134:Nat×Nat:=(139483491,1910858)
private def rt135:Nat×Nat:=(138228102,1929769)
private def rt136:Nat×Nat:=(139055245,1917309)
private def rt137:Nat×Nat:=(147396288,1793307)
private def rt138:Nat×Nat:=(119968299,2242789)
private def rt139:Nat×Nat:=(145796340,1815766)
private def rt140:Nat×Nat:=(188809886,1377835)
private def rt141:Nat×Nat:=(132329364,2018624)
private def rt142:Nat×Nat:=(103224497,2623530)
private def rt143:Nat×Nat:=(110244615,2452432)
private def rt144:Nat×Nat:=(103185217,2624669)
private def rt145:Nat×Nat:=(105205666,2572612)
private def rt146:Nat×Nat:=(119148628,2258532)
private def rt147:Nat×Nat:=(105793185,2558600)
private def rt148:Nat×Nat:=(119662190,2248669)
private def rt149:Nat×Nat:=(112802325,2391430)
private def rt150:Nat×Nat:=(129414426,2062532)
private def rt151:Nat×Nat:=(116946509,2300825)
private def rt152:Nat×Nat:=(127082417,2106157)
private def rt153:Nat×Nat:=(181103710,1441679)
private def rt154:Nat×Nat:=(79360527,3455882)
private def rt155:Nat×Nat:=(130879929,2040457)
private def rt156:Nat×Nat:=(113509779,2374557)
private def rt157:Nat×Nat:=(105466538,2566390)
private def rt158:Nat×Nat:=(105466547,2566390)
private def rt159:Nat×Nat:=(112345480,2402326)
private def rt160:Nat×Nat:=(111345950,2426165)
private def rt161:Nat×Nat:=(124623191,2153389)
private def rt162:Nat×Nat:=(86906180,3141104)
private def rt163:Nat×Nat:=(59430510,4661290)
private def rt164:Nat×Nat:=(59347470,4667857)
private def rt165:Nat×Nat:=(64362429,4293805)
private def rt166:Nat×Nat:=(61759603,4477099)
private def rt167:Nat×Nat:=(119411026,2253492)
private def rt168:Nat×Nat:=(133378923,2002814)
private def rt169:Nat×Nat:=(133025996,2008130)
private def rt170:Nat×Nat:=(216762443,1182730)
private def rt171:Nat×Nat:=(189931564,1368542)
private def rt172:Nat×Nat:=(105594410,2563341)
private def rt173:Nat×Nat:=(149818684,1765636)
private def rt174:Nat×Nat:=(141459523,1881093)
private def rt175:Nat×Nat:=(151170556,1750194)
private def rt176:Nat×Nat:=(172174599,1515655)
private def rt177:Nat×Nat:=(140641971,1893408)
private def rt178:Nat×Nat:=(150611240,1756583)
private def rt179:Nat×Nat:=(140341882,1897928)
private def rt180:Nat×Nat:=(100776600,2694512)
private def rt181:Nat×Nat:=(105104484,2575025)
private def rt182:Nat×Nat:=(96498497,2818563)
private def rt183:Nat×Nat:=(125078307,2144648)
private def rt184:Nat×Nat:=(93789571,2902246)
private def rt185:Nat×Nat:=(97613960,2786218)
private def rt186:Nat×Nat:=(105584395,2563579)
private def rt187:Nat×Nat:=(114633409,2347758)
private def rt188:Nat×Nat:=(85222808,3209779)
private def rt189:Nat×Nat:=(82841139,3306943)
private def rt190:Nat×Nat:=(101195690,2682359)
private def rt191:Nat×Nat:=(82939434,3302933)
private def rt192:Nat×Nat:=(216074136,1186619)
private def rt193:Nat×Nat:=(190712883,1362069)
private def rt194:Nat×Nat:=(74761624,3674098)
private def rt195:Nat×Nat:=(108586582,2491976)
private def rt196:Nat×Nat:=(187463822,1388987)
private def rt197:Nat×Nat:=(80404011,3406370)
private def rt198:Nat×Nat:=(52992654,5242456)
private def rt199:Nat×Nat:=(178526480,1463031)
private def rt200:Nat×Nat:=(116412636,2311079)
private def rt201:Nat×Nat:=(133926730,1994562)
private def rt202:Nat×Nat:=(173806881,1502132)
private def rt203:Nat×Nat:=(120104879,2240166)
private def rt204:Nat×Nat:=(110300402,2451101)
private def rt205:Nat×Nat:=(164786160,1594662)
private def rt206:Nat×Nat:=(137376249,1942601)
private def rt207:Nat×Nat:=(167916711,1558902)
private def rt208:Nat×Nat:=(140530884,1895081)
private def rt209:Nat×Nat:=(123467208,2175590)
private def rt210:Nat×Nat:=(97863633,2778979)
private def rt211:Nat×Nat:=(123467227,2175590)
private def rt212:Nat×Nat:=(150405939,1758928)
private def rt213:Nat×Nat:=(119641564,2249065)
private def rt214:Nat×Nat:=(128682761,2075422)
private def rt215:Nat×Nat:=(106900396,2532192)
private def rt216:Nat×Nat:=(117745400,2285482)
private def rt217:Nat×Nat:=(140748229,1891807)
private def rt218:Nat×Nat:=(148518003,1780494)
private def rt219:Nat×Nat:=(121740286,2208757)
private def rt220:Nat×Nat:=(141526368,1880086)
private def rt221:Nat×Nat:=(123056209,2183484)
private def rt222:Nat×Nat:=(149258497,1772035)
private def rt223:Nat×Nat:=(149906459,1764633)
private def rt224:Nat×Nat:=(135241943,1974750)
private def rt225:Nat×Nat:=(171311318,1522807)
private def rt226:Nat×Nat:=(97349624,2793883)
private def rt227:Nat×Nat:=(183349614,1423072)
private def rt228:Nat×Nat:=(147276817,1794672)
private def rt229:Nat×Nat:=(140385060,1897278)
private def rt230:Nat×Nat:=(118165614,2277411)
private def rt231:Nat×Nat:=(118000506,2280582)
private def rt232:Nat×Nat:=(126976771,2108186)
private def rt233:Nat×Nat:=(105213851,2572417)
private def rt234:Nat×Nat:=(159149083,1659055)
private def rt235:Nat×Nat:=(150464333,1758261)
private def rt236:Nat×Nat:=(156625094,1687886)
private def rt237:Nat×Nat:=(105329008,2569670)
private def rt238:Nat×Nat:=(135319095,1973588)
private def rt239:Nat×Nat:=(95770931,2839661)
private def rt240:Nat×Nat:=(107932796,2507569)
private def rt241:Nat×Nat:=(203889985,1255444)
private def rt242:Nat×Nat:=(135189850,1975535)
private def rt243:Nat×Nat:=(147149569,1796125)
private def rt244:Nat×Nat:=(176720818,1477991)
private def rt245:Nat×Nat:=(139418965,1911830)
private def rt246:Nat×Nat:=(149774539,1766140)
private def rt247:Nat×Nat:=(132330460,2018607)
private def rt248:Nat×Nat:=(111661385,2418641)
private def rt249:Nat×Nat:=(227320630,1123090)
private def rt250:Nat×Nat:=(134256644,1989592)
private def rt251:Nat×Nat:=(113303595,2379474)
private def rt252:Nat×Nat:=(114333279,2354916)
private def rt253:Nat×Nat:=(156089755,1694001)
private def rt254:Nat×Nat:=(174754060,1494285)
private def rt255:Nat×Nat:=(101483364,2674018)
private def rt256:Nat×Nat:=(40395796,6919229)
private def rt257:Nat×Nat:=(138881522,1919926)
private def rt258:Nat×Nat:=(63618707,4346179)
private def rt259:Nat×Nat:=(93094175,2926338)
private def rt260:Nat×Nat:=(109367937,2473341)
private def rt261:Nat×Nat:=(76783412,3578165)
private def rt262:Nat×Nat:=(118748933,2266208)
private def rt263:Nat×Nat:=(117218452,2295602)
private def rt264:Nat×Nat:=(107038284,2528904)
private def rt265:Nat×Nat:=(50656879,5491015)
private def rt266:Nat×Nat:=(102766474,2636811)
private def rt267:Nat×Nat:=(115467981,2329222)
private def rt268:Nat×Nat:=(57782513,4797052)
private def rt269:Nat×Nat:=(117222089,2295533)
private def rt270:Nat×Nat:=(297437113,826816)
private def rt271:Nat×Nat:=(77785782,3530603)
private def rt272:Nat×Nat:=(158826152,1662743)
private def rt273:Nat×Nat:=(116854719,2302588)
private def rt274:Nat×Nat:=(125239119,2141559)
private def rt275:Nat×Nat:=(113145722,2383239)
private def rt276:Nat×Nat:=(142351975,1867649)
private def rt277:Nat×Nat:=(106295454,2546620)
private def rt278:Nat×Nat:=(101015654,2687580)
private def rt279:Nat×Nat:=(98850663,2750358)
private def rt280:Nat×Nat:=(97720598,2783126)
private def rt281:Nat×Nat:=(102318011,2649815)
private def rt282:Nat×Nat:=(106150702,2550073)
private def rt283:Nat×Nat:=(105999293,2553684)
private def rt284:Nat×Nat:=(118646732,2268171)
private def rt285:Nat×Nat:=(104865029,2580736)
private def rt286:Nat×Nat:=(116454522,2310274)
private def rt287:Nat×Nat:=(116250538,2314192)
private def rt288:Nat×Nat:=(124230126,2160938)
private def rt289:Nat×Nat:=(109150586,2478525)
private def rt290:Nat×Nat:=(111612310,2419812)
private def rt291:Nat×Nat:=(110097702,2455936)
private def rt292:Nat×Nat:=(160962844,1638336)
private def rt293:Nat×Nat:=(123903215,2167216)
private def rt294:Nat×Nat:=(114493682,2351090)
private def rt295:Nat×Nat:=(123415954,2176575)
private def rt296:Nat×Nat:=(111433893,2424067)
private def rt297:Nat×Nat:=(120830387,2226232)
private def rt298:Nat×Nat:=(113953675,2363970)
private def rt299:Nat×Nat:=(108755522,2487947)
private def rt300:Nat×Nat:=(117617562,2287937)
private def rt301:Nat×Nat:=(289838109,853525)
private def rt302:Nat×Nat:=(115139150,2335696)
private def rt303:Nat×Nat:=(127046842,2106841)
private def rt304:Nat×Nat:=(112231054,2405055)
private def rt305:Nat×Nat:=(74409545,3693323)
private def rt306:Nat×Nat:=(83520443,3279230)
private def rt307:Nat×Nat:=(134745245,1982232)
private def rt308:Nat×Nat:=(76032922,3613776)
private def rt309:Nat×Nat:=(73553190,3740084)
private def rt310:Nat×Nat:=(86354054,3163628)
private def rt311:Nat×Nat:=(77453009,3546393)
private def rt312:Nat×Nat:=(73516153,3742107)
private def rt313:Nat×Nat:=(83520461,3279229)
private def rt314:Nat×Nat:=(71714468,3840487)
private def rt315:Nat×Nat:=(54449544,5099809)
private def rt316:Nat×Nat:=(69611024,3957245)
private def rt317:Nat×Nat:=(62433425,4429648)
private def rt318:Nat×Nat:=(61088141,4530200)
private def rt319:Nat×Nat:=(58739041,4715973)
private def rt320:Nat×Nat:=(62285135,4440091)
private def rt321:Nat×Nat:=(55107157,5035421)
private def rt322:Nat×Nat:=(79787055,3435644)
private def rt323:Nat×Nat:=(55563363,4992883)
private def rt324:Nat×Nat:=(77370044,3550330)
private def rt325:Nat×Nat:=(100578660,2700251)
private def rt326:Nat×Nat:=(63891883,4326942)
private def rt327:Nat×Nat:=(56135899,4942359)
private def rt328:Nat×Nat:=(56129522,4942922)
private def rt329:Nat×Nat:=(64810289,4262267)
private def rt330:Nat×Nat:=(79803753,3434852)
private def rt331:Nat×Nat:=(74383524,3694744)
private def rt332:Nat×Nat:=(65096795,4242090)
private def rt333:Nat×Nat:=(66791458,4132797)
private def rt334:Nat×Nat:=(83923235,3262797)
private def rt335:Nat×Nat:=(79682655,3440598)
private def rt336:Nat×Nat:=(73214191,3758595)
private def rt337:Nat×Nat:=(143640914,1848234)
private def rt338:Nat×Nat:=(152399529,1736155)
private def rt339:Nat×Nat:=(167262808,1566371)
private def rt340:Nat×Nat:=(113030139,2385996)
private def rt341:Nat×Nat:=(152605703,1733800)
private def rt342:Nat×Nat:=(141690372,1877615)
private def rt343:Nat×Nat:=(151328487,1748389)
private def rt344:Nat×Nat:=(141941969,1873826)
private def rt345:Nat×Nat:=(113507823,2374603)
private def rt346:Nat×Nat:=(136348330,1958084)
private def rt347:Nat×Nat:=(147942125,1787072)
private def rt348:Nat×Nat:=(113507613,2374608)
private def rt349:Nat×Nat:=(105466521,2566391)
private def rt350:Nat×Nat:=(129296417,2064310)
private def rt351:Nat×Nat:=(143976708,1843176)
private def rt352:Nat×Nat:=(136617284,1954033)
private def rt353:Nat×Nat:=(131833094,2026099)
private def rt354:Nat×Nat:=(112345359,2402328)
private def rt355:Nat×Nat:=(236392027,1071848)
private def rt356:Nat×Nat:=(142678097,1862737)
private def rt357:Nat×Nat:=(179874364,1451864)
private def rt358:Nat×Nat:=(165680927,1584441)
private def rt359:Nat×Nat:=(101463674,2674589)
private def rt360:Nat×Nat:=(99117353,2742625)
private def rt361:Nat×Nat:=(113662806,2370907)
private def rt362:Nat×Nat:=(101550981,2672057)
private def rt363:Nat×Nat:=(111071901,2432701)
private def rt364:Nat×Nat:=(94904617,2864781)
private def rt365:Nat×Nat:=(111198759,2429675)
private def rt366:Nat×Nat:=(103013442,2629650)
private def rt367:Nat×Nat:=(94854594,2866232)
private def rt368:Nat×Nat:=(97427586,2791623)
private def rt369:Nat×Nat:=(116086366,2317345)
private def rt370:Nat×Nat:=(110064582,2456726)
private def rt371:Nat×Nat:=(122939690,2185722)
private def rt372:Nat×Nat:=(112036205,2409702)
private def rt373:Nat×Nat:=(113863495,2366120)
private def rt374:Nat×Nat:=(118015839,2280288)
private def rt375:Nat×Nat:=(83713807,3271341)
private def rt376:Nat×Nat:=(224254492,1140410)
private def rt377:Nat×Nat:=(187162448,1391483)
private def rt378:Nat×Nat:=(107022193,2529287)
private def rt379:Nat×Nat:=(176336329,1481176)
private def rt380:Nat×Nat:=(219143971,1169278)
private def rt381:Nat×Nat:=(129829025,2056287)
private def rt382:Nat×Nat:=(62811150,4403048)
private def rt383:Nat×Nat:=(127423572,2099605)
private def rt384:Nat×Nat:=(123575865,2173503)
private def rt385:Nat×Nat:=(55936712,4959936)
private def rt386:Nat×Nat:=(113477553,2375325)
private def rt387:Nat×Nat:=(165376654,1587917)
private def rt388:Nat×Nat:=(105321322,2569854)
private def rt389:Nat×Nat:=(103164167,2625279)
private def rt390:Nat×Nat:=(150477055,1758115)
private def rt391:Nat×Nat:=(104278311,2594730)
private def rt392:Nat×Nat:=(206546629,1240437)
private def rt393:Nat×Nat:=(98525555,2759785)
private def rt394:Nat×Nat:=(99280417,2737896)
private def rt395:Nat×Nat:=(96776098,2810514)
private def rt396:Nat×Nat:=(105500260,2565586)
private def rt397:Nat×Nat:=(122275666,2198475)
private def rt398:Nat×Nat:=(101242283,2681008)
private def rt399:Nat×Nat:=(105487261,2565896)
private def rt400:Nat×Nat:=(98176236,2769914)
private def rt401:Nat×Nat:=(100178372,2711858)
private def rt402:Nat×Nat:=(94111379,2891097)
private def rt403:Nat×Nat:=(105225789,2572132)
private def rt404:Nat×Nat:=(118661527,2267887)
private def rt405:Nat×Nat:=(100883171,2691421)
private def rt406:Nat×Nat:=(95094376,2859279)
private def rt407:Nat×Nat:=(105626933,2562565)
private def rt408:Nat×Nat:=(110117553,2455462)
private def rt409:Nat×Nat:=(90386325,3020154)
private def rt410:Nat×Nat:=(113695439,2370129)
private def rt411:Nat×Nat:=(117071901,2298417)
private def rt412:Nat×Nat:=(85125834,3213736)
private def rt413:Nat×Nat:=(93506007,2912070)
private def rt414:Nat×Nat:=(41366113,6755227)
private def rt415:Nat×Nat:=(114533956,2350130)
private def rt416:Nat×Nat:=(99068449,2744043)
private def rt417:Nat×Nat:=(112258661,2404396)
private def rt418:Nat×Nat:=(102679958,2639320)
private def rt419:Nat×Nat:=(110823049,2438636)
private def rt420:Nat×Nat:=(91214428,2991463)
private def rt421:Nat×Nat:=(78711891,3486660)
private def rt422:Nat×Nat:=(77107872,3562770)
private def rt423:Nat×Nat:=(85717954,3189579)
private def rt424:Nat×Nat:=(95318486,2852780)
private def rt425:Nat×Nat:=(86800814,3145402)
private def rt426:Nat×Nat:=(113579251,2372900)
private def rt427:Nat×Nat:=(90193094,3026848)
private def rt428:Nat×Nat:=(74672606,3678959)
private def rt429:Nat×Nat:=(91932633,2966581)
private def rt430:Nat×Nat:=(102726706,2637964)
private def rt431:Nat×Nat:=(96397507,2821492)
private def rt432:Nat×Nat:=(115034612,2338189)
private def rt433:Nat×Nat:=(96642410,2814390)
private def rt434:Nat×Nat:=(89204185,3061110)
private def rt435:Nat×Nat:=(103159074,2625427)
private def rt436:Nat×Nat:=(96782705,2810322)
private def rt437:Nat×Nat:=(93371702,2916723)
private def rt438:Nat×Nat:=(74271062,3700885)
private def rt439:Nat×Nat:=(126493002,2117478)
private def rt440:Nat×Nat:=(129542124,2060609)
private def rt441:Nat×Nat:=(105969493,2554395)
private def rt442:Nat×Nat:=(116582315,2307820)
private def rt443:Nat×Nat:=(128683165,2075414)
private def rt444:Nat×Nat:=(99431206,2733524)
private def rt445:Nat×Nat:=(108906094,2484356)
private def rt446:Nat×Nat:=(90349708,3021422)
private def rt447:Nat×Nat:=(113704065,2369923)
private def rt448:Nat×Nat:=(54382849,5106339)
private def rt449:Nat×Nat:=(141315208,1883267)
private def rt450:Nat×Nat:=(55347272,5011952)
private def rt451:Nat×Nat:=(121800953,2207592)
private def rt452:Nat×Nat:=(148024177,1786135)
private def rt453:Nat×Nat:=(110040459,2457301)
private def rt454:Nat×Nat:=(131784234,2026835)
private def rt455:Nat×Nat:=(176039909,1483632)
private def rt456:Nat×Nat:=(128015925,2088229)
private def rt457:Nat×Nat:=(103836478,2605785)
private def rt458:Nat×Nat:=(105571331,2563891)
private def rt459:Nat×Nat:=(93681553,2905988)
private def rt460:Nat×Nat:=(79179774,3464459)
private def rt461:Nat×Nat:=(87940592,3104888)
private def rt462:Nat×Nat:=(178980448,1459270)
private def rt463:Nat×Nat:=(121074181,2221550)
private def rt464:Nat×Nat:=(236828565,1069382)
private def rt465:Nat×Nat:=(112641105,2395275)
private def rt466:Nat×Nat:=(147483389,1792312)
private def rt467:Nat×Nat:=(128904795,2071157)
private def rt468:Nat×Nat:=(114861112,2342327)
private def rt469:Nat×Nat:=(138803402,1921103)
private def rt470:Nat×Nat:=(132107555,2021965)
private def rt471:Nat×Nat:=(164278188,1600465)
private def rt472:Nat×Nat:=(124250844,2160540)
private def rt473:Nat×Nat:=(98701037,2754697)
private def rt474:Nat×Nat:=(105682763,2561233)
private def rt475:Nat×Nat:=(133901319,1994945)
private def rt476:Nat×Nat:=(173565768,1504130)
private def rt477:Nat×Nat:=(129532258,2060757)
private def rt478:Nat×Nat:=(103784283,2607298)
private def rt479:Nat×Nat:=(147735473,1789433)
private def rt480:Nat×Nat:=(110300391,2451101)
private def rt481:Nat×Nat:=(124463175,2156462)
private def rt482:Nat×Nat:=(62955559,4392879)
private def rt483:Nat×Nat:=(125919412,2128494)
private def rt484:Nat×Nat:=(106834394,2533767)
private def rt485:Nat×Nat:=(94257919,2886020)
private def rt486:Nat×Nat:=(120104896,2240166)
private def rt487:Nat×Nat:=(94819666,2867244)
private def rt488:Nat×Nat:=(99473083,2732310)
private def rt489:Nat×Nat:=(140353838,1897748)
private def rt490:Nat×Nat:=(121924100,2205227)
private def rt491:Nat×Nat:=(169315228,1542926)
private def rt492:Nat×Nat:=(96916230,2806451)
private def rt493:Nat×Nat:=(121995677,2203852)
private def rt494:Nat×Nat:=(79985195,3426242)
private def rt495:Nat×Nat:=(99267146,2738281)
private def rt496:Nat×Nat:=(142708856,1862274)
private def rt497:Nat×Nat:=(92855841,2934596)
private def rt498:Nat×Nat:=(145733414,1816714)
private def rt499:Nat×Nat:=(153831080,1719802)
private def rt500:Nat×Nat:=(151759557,1743465)
private def rt501:Nat×Nat:=(189547329,1371725)
private def rt502:Nat×Nat:=(201090907,1276088)
private def rt503:Nat×Nat:=(137279273,1944061)
private def rt504:Nat×Nat:=(81504727,3361464)
private def rt505:Nat×Nat:=(143887958,1844512)
private def rt506:Nat×Nat:=(152568540,1734224)
private def rt507:Nat×Nat:=(128006876,2088402)
private def rt508:Nat×Nat:=(152099035,1739587)
private def rt509:Nat×Nat:=(98965716,2747022)
private def rt510:Nat×Nat:=(146726753,1801751)
private def rt511:Nat×Nat:=(154510658,1712039)
private def rt512:Nat×Nat:=(114654879,2347246)
private def rt513:Nat×Nat:=(149803622,1765808)
private def rt514:Nat×Nat:=(177640892,1470368)
private def rt515:Nat×Nat:=(139513331,1910409)
private def rt516:Nat×Nat:=(114654893,2347245)
private def rt517:Nat×Nat:=(211563199,1212100)
private def rt518:Nat×Nat:=(145532246,1819744)
private def rt519:Nat×Nat:=(214751634,1194089)
private def rt520:Nat×Nat:=(141941985,1873825)
private def rt521:Nat×Nat:=(192725833,1345392)
private def rt522:Nat×Nat:=(156166635,1693123)
private def rt523:Nat×Nat:=(304121480,803322)
private def rt524:Nat×Nat:=(140526735,1895144)
private def rt525:Nat×Nat:=(144060051,1841920)
private def rt526:Nat×Nat:=(123131133,2182045)
private def rt527:Nat×Nat:=(140526289,1895150)
private def rt528:Nat×Nat:=(123467172,2175591)
private def rt529:Nat×Nat:=(88733158,3077429)
private def rt530:Nat×Nat:=(141526157,1880089)
private def rt531:Nat×Nat:=(122498161,2194202)
private def rt532:Nat×Nat:=(142947709,1858676)
private def rt533:Nat×Nat:=(106073507,2551914)
private def rt534:Nat×Nat:=(124984710,2146445)
private def rt535:Nat×Nat:=(121604235,2211370)
private def rt536:Nat×Nat:=(170005454,1535042)
private def rt537:Nat×Nat:=(149554463,1768654)
private def rt538:Nat×Nat:=(128785824,2073442)
private def rt539:Nat×Nat:=(122794543,2188509)
private def rt540:Nat×Nat:=(141588529,1879150)
private def rt541:Nat×Nat:=(106365261,2544955)
private def rt542:Nat×Nat:=(123631832,2172429)
private def rt543:Nat×Nat:=(122903090,2186425)
private def rt544:Nat×Nat:=(105579234,2563702)
private def rt545:Nat×Nat:=(149184185,1772884)
private def rt546:Nat×Nat:=(152919164,1730219)
private def rt547:Nat×Nat:=(150334722,1759741)
private def rt548:Nat×Nat:=(143829879,1845387)
private def rt549:Nat×Nat:=(122650827,2191269)
private def rt550:Nat×Nat:=(122961394,2185305)
private def rt551:Nat×Nat:=(108939250,2483565)
private def rt552:Nat×Nat:=(146335608,1807643)
private def rt553:Nat×Nat:=(160873456,1639357)
private def rt554:Nat×Nat:=(121203369,2219069)
private def rt555:Nat×Nat:=(142323129,1868084)
private def rt556:Nat×Nat:=(127296303,2102050)
private def rt557:Nat×Nat:=(87118907,3133356)
private def rt558:Nat×Nat:=(109159489,2478312)
private def rt559:Nat×Nat:=(138983364,1918392)
private def rt560:Nat×Nat:=(178951695,1459508)
private def rt561:Nat×Nat:=(135298934,1973892)
private def rt562:Nat×Nat:=(132035673,2023047)
private def rt563:Nat×Nat:=(134665279,1983437)
private def rt564:Nat×Nat:=(112105746,2408043)
private def rt565:Nat×Nat:=(131539377,2030523)
private def rt566:Nat×Nat:=(136973362,1948669)
private def rt567:Nat×Nat:=(142081186,1871728)
private def rt568:Nat×Nat:=(153361576,1725165)
private def rt569:Nat×Nat:=(129156269,2066421)
private def rt570:Nat×Nat:=(108483826,2494427)
private def rt571:Nat×Nat:=(90277224,3023934)
private def rt572:Nat×Nat:=(114007449,2362687)
private def rt573:Nat×Nat:=(140467452,1896037)
private def rt574:Nat×Nat:=(116991916,2299953)
private def rt575:Nat×Nat:=(190795902,1361381)
private def rt576:Nat×Nat:=(83565393,3277396)
private def rt577:Nat×Nat:=(139169869,1915583)
private def rt578:Nat×Nat:=(84653537,3233004)
private def rt579:Nat×Nat:=(114855172,2342469)
private def rt580:Nat×Nat:=(63009187,4389102)
private def rt581:Nat×Nat:=(144604690,1833716)
private def rt582:Nat×Nat:=(127160801,2104652)
private def rt583:Nat×Nat:=(127835776,2091689)
private def rt584:Nat×Nat:=(107335302,2521820)
private def rt585:Nat×Nat:=(128222444,2084262)
private def rt586:Nat×Nat:=(178325587,1464695)
private def rt587:Nat×Nat:=(118821386,2264817)
private def rt588:Nat×Nat:=(170096628,1534000)
private def rt589:Nat×Nat:=(192166866,1350023)
private def rt590:Nat×Nat:=(111177414,2430184)
private def rt591:Nat×Nat:=(111022071,2433889)
private def rt592:Nat×Nat:=(124694479,2152020)
private def rt593:Nat×Nat:=(120403619,2234429)
private def rt594:Nat×Nat:=(223296816,1145819)
private def rt595:Nat×Nat:=(225606828,1132771)
private def rt596:Nat×Nat:=(234140763,1084565)
private def rt597:Nat×Nat:=(171979454,1517272)
private def rt598:Nat×Nat:=(138289348,1928846)
private def rt599:Nat×Nat:=(247885412,1006924)
private def rt600:Nat×Nat:=(186369605,1398052)
private def rt601:Nat×Nat:=(146256364,1808836)
private def rt602:Nat×Nat:=(90107131,3029827)
private def rt603:Nat×Nat:=(135540939,1970246)
private def rt604:Nat×Nat:=(134153221,1991150)
private def rt605:Nat×Nat:=(87288975,3127464)
private def rt606:Nat×Nat:=(190503649,1363802)
private def rt607:Nat×Nat:=(193704898,1337280)
private def rt608:Nat×Nat:=(122699168,2190341)
private def rt609:Nat×Nat:=(50259986,5533911)
private def rt610:Nat×Nat:=(101961307,2660159)
private def rt611:Nat×Nat:=(169115167,1545212)
private def rt612:Nat×Nat:=(217818346,1176766)
private def rt613:Nat×Nat:=(140241551,1899440)
private def rt614:Nat×Nat:=(164454856,1598446)
private def rt615:Nat×Nat:=(160233130,1646671)
private def rt616:Nat×Nat:=(129897996,2055248)
private def rt617:Nat×Nat:=(101044642,2686739)
private def rt618:Nat×Nat:=(115842295,2322033)
private def rt619:Nat×Nat:=(113197138,2382013)
private def rt620:Nat×Nat:=(135067653,1977376)
private def rt621:Nat×Nat:=(128834463,2072508)
private def rt622:Nat×Nat:=(101272934,2680119)
private def rt623:Nat×Nat:=(114783693,2344173)
private def rt624:Nat×Nat:=(114213467,2357773)
private def rt625:Nat×Nat:=(100657883,2697954)
private def rt626:Nat×Nat:=(137700468,1937717)
private def rt627:Nat×Nat:=(226801536,1126022)
private def rt628:Nat×Nat:=(103287031,2621717)
private def rt629:Nat×Nat:=(132548961,2015316)
private def rt630:Nat×Nat:=(143924548,1843961)
private def rt631:Nat×Nat:=(134497454,1985965)
private def rt632:Nat×Nat:=(162641195,1619164)
private def rt633:Nat×Nat:=(206823861,1238871)
private def rt634:Nat×Nat:=(148716831,1778223)
private def rt635:Nat×Nat:=(75764066,3626533)
private def rt636:Nat×Nat:=(148136001,1784857)
private def rt637:Nat×Nat:=(134406541,1987334)
private def rt638:Nat×Nat:=(185099041,1408578)
private def rt639:Nat×Nat:=(210648963,1217264)
private def rt640:Nat×Nat:=(99134036,2742141)
private def rt641:Nat×Nat:=(198525104,1297346)
private def rt642:Nat×Nat:=(116293570,2313365)
private def rt643:Nat×Nat:=(146086399,1811397)
private def rt644:Nat×Nat:=(148677087,1778677)
private def rt645:Nat×Nat:=(192570092,1346682)
private def rt646:Nat×Nat:=(152778022,1731831)
private def rt647:Nat×Nat:=(158207968,1669805)
private def rt648:Nat×Nat:=(151633629,1744904)
private def rt649:Nat×Nat:=(157425049,1678748)
private def rt650:Nat×Nat:=(129577569,2060075)
private def rt651:Nat×Nat:=(238464490,1060141)
private def rt652:Nat×Nat:=(170802497,1527023)
private def rt653:Nat×Nat:=(147056969,1797183)
private def rt654:Nat×Nat:=(152324980,1737007)
private def rt655:Nat×Nat:=(143914633,1844111)
private def rt656:Nat×Nat:=(154015898,1717691)
private def rt657:Nat×Nat:=(159054841,1660131)
private def rt658:Nat×Nat:=(288539812,858088)
private def rt659:Nat×Nat:=(143427425,1851450)
private def rt660:Nat×Nat:=(152253474,1737823)
private def rt661:Nat×Nat:=(145996457,1812751)
private def rt662:Nat×Nat:=(154011037,1717747)
private def rt663:Nat×Nat:=(158311218,1668625)
private def rt664:Nat×Nat:=(147878551,1787798)
private def rt665:Nat×Nat:=(146994758,1797894)
private def rt666:Nat×Nat:=(154694009,1709945)
private def rt667:Nat×Nat:=(163446283,1609967)
private def rt668:Nat×Nat:=(126529398,2116779)
private def rt669:Nat×Nat:=(74665761,3679333)
private def rt670:Nat×Nat:=(150364200,1759405)
private def rt671:Nat×Nat:=(156556590,1688669)
private def rt672:Nat×Nat:=(201748293,1270642)
private def rt673:Nat×Nat:=(150694708,1755629)
private def rt674:Nat×Nat:=(156782701,1686086)
private def rt675:Nat×Nat:=(217853186,1176569)
private def rt676:Nat×Nat:=(143991984,1842945)
private def rt677:Nat×Nat:=(144776109,1831134)
private def rt678:Nat×Nat:=(179171373,1457688)
private def rt679:Nat×Nat:=(145506690,1820129)
private def rt680:Nat×Nat:=(153675970,1721574)
private def rt681:Nat×Nat:=(144453030,1836001)
private def rt682:Nat×Nat:=(152955126,1729808)
private def rt683:Nat×Nat:=(146527410,1804753)
private def rt684:Nat×Nat:=(175077319,1491607)
private def rt685:Nat×Nat:=(137282350,1944015)
private def rt686:Nat×Nat:=(148581120,1779773)
private def rt687:Nat×Nat:=(135436894,1971814)
private def rt688:Nat×Nat:=(147318580,1794195)
private def rt689:Nat×Nat:=(181623655,1437371)
private def rt690:Nat×Nat:=(136377293,1957648)
private def rt691:Nat×Nat:=(147961940,1786846)
private def rt692:Nat×Nat:=(138275689,1929052)
private def rt693:Nat×Nat:=(149260698,1772010)
private def rt694:Nat×Nat:=(136001968,1963302)
private def rt695:Nat×Nat:=(146527428,1804753)
private def rt696:Nat×Nat:=(175077333,1491607)
private def rt697:Nat×Nat:=(217426996,1178977)
private def rt698:Nat×Nat:=(130875994,2040516)
private def rt699:Nat×Nat:=(64231062,4303056)
private def rt700:Nat×Nat:=(130304115,2049131)
private def rt701:Nat×Nat:=(141773197,1876368)
private def rt702:Nat×Nat:=(151385150,1747742)
private def rt703:Nat×Nat:=(140059379,1902184)
private def rt704:Nat×Nat:=(150212669,1761136)
private def rt705:Nat×Nat:=(142701765,1862380)
private def rt706:Nat×Nat:=(139834545,1905570)
private def rt707:Nat×Nat:=(144447661,1836081)
private def rt708:Nat×Nat:=(145532230,1819744)
private def rt709:Nat×Nat:=(141639934,1878375)
private def rt710:Nat×Nat:=(143968940,1843293)
private def rt711:Nat×Nat:=(144655332,1832953)
private def rt712:Nat×Nat:=(153093527,1728227)
private def rt713:Nat×Nat:=(137648363,1938502)
private def rt714:Nat×Nat:=(246752299,1013325)
private def rt715:Nat×Nat:=(115224401,2333900)
private def rt716:Nat×Nat:=(62758906,4406727)
private def rt717:Nat×Nat:=(94496537,2877753)
private def rt718:Nat×Nat:=(139030485,1917682)
private def rt719:Nat×Nat:=(74563073,3684940)
private def rt720:Nat×Nat:=(123654098,2172001)
private def rt721:Nat×Nat:=(69884541,3940410)
private def rt722:Nat×Nat:=(105225657,2572135)
private def rt723:Nat×Nat:=(189691174,1370533)
private def rt724:Nat×Nat:=(199979938,1285293)
private def rt725:Nat×Nat:=(130564747,2045205)
private def rt726:Nat×Nat:=(63990178,4320020)
private def rt727:Nat×Nat:=(186058472,1400630)
private def rt728:Nat×Nat:=(129131571,2066802)
private def rt729:Nat×Nat:=(69254211,3979461)
private def rt730:Nat×Nat:=(149950397,1764131)
private def rt731:Nat×Nat:=(80419504,3405738)
private def rt732:Nat×Nat:=(137548820,1940001)
private def rt733:Nat×Nat:=(148763421,1777690)
private def rt734:Nat×Nat:=(141745346,1876787)
private def rt735:Nat×Nat:=(151366097,1747960)
private def rt736:Nat×Nat:=(140188972,1900232)
private def rt737:Nat×Nat:=(150301328,1760123)
private def rt738:Nat×Nat:=(164586570,1596942)
private def rt739:Nat×Nat:=(134777918,1981740)
private def rt740:Nat×Nat:=(140270229,1899008)
private def rt741:Nat×Nat:=(146116410,1810944)
private def rt742:Nat×Nat:=(156559649,1688634)
private def rt743:Nat×Nat:=(152253835,1737819)
private def rt744:Nat×Nat:=(157872580,1673636)
private def rt745:Nat×Nat:=(151493202,1746508)
private def rt746:Nat×Nat:=(157352205,1679580)
private def rt747:Nat×Nat:=(152793200,1731658)
private def rt748:Nat×Nat:=(150534901,1757455)
private def rt749:Nat×Nat:=(156696598,1687069)
private def rt750:Nat×Nat:=(151390724,1747679)
private def rt751:Nat×Nat:=(157282096,1680381)
private def rt752:Nat×Nat:=(153205969,1726943)
private def rt753:Nat×Nat:=(158523968,1666195)
private def rt754:Nat×Nat:=(162080823,1625565)
private def rt755:Nat×Nat:=(151523623,1746160)
private def rt756:Nat×Nat:=(157349791,1679608)
private def rt757:Nat×Nat:=(175504176,1488070)
private def rt758:Nat×Nat:=(157853665,1673852)
private def rt759:Nat×Nat:=(153999448,1717879)
private def rt760:Nat×Nat:=(159043588,1660260)
private def rt761:Nat×Nat:=(178639323,1462096)
private def rt762:Nat×Nat:=(116440757,2310539)
private def rt763:Nat×Nat:=(114848459,2342629)
private def rt764:Nat×Nat:=(74462748,3690418)
private def rt765:Nat×Nat:=(149604125,1768087)
private def rt766:Nat×Nat:=(84678240,3231996)
private def rt767:Nat×Nat:=(141160319,1885600)
private def rt768:Nat×Nat:=(150965860,1752532)
private def rt769:Nat×Nat:=(168316530,1554334)
private def rt770:Nat×Nat:=(109901268,2460621)
private def rt771:Nat×Nat:=(139163316,1915681)
private def rt772:Nat×Nat:=(149599641,1768138)
private def rt773:Nat×Nat:=(84595201,3235384)
private def rt774:Nat×Nat:=(139452277,1911329)
private def rt775:Nat×Nat:=(149797329,1765880)
private def rt776:Nat×Nat:=(125281094,2140753)
private def rt777:Nat×Nat:=(88256918,3093928)

namespace p_19_19_16_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx39,
vx0,
vx0,
vx0,
![0,0,0,208033497],
![4209110456290,143212504403,19148785583,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,602056389783,0,1417244579],
![6428802228579,0,170059126144,0],
![33092977566948,11313936932,0,0],
![0,438161368095,0,288102370],
![26838815956501,162452308189,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![720380592706,55813580834,13372966817,223248122]
    | 3 => ![1484190994706,71654070530,19752495507,173239632]
    | 4 => ![1113773838077,66714302583,16382767037,197491692]
    | 5 => ![1200800436057,93804163302,14771336167,497108690]
    | 7 => vx18
    | 9 => ![1314022419916,94142363671,16172214927,491098022]
    | 10 => vx18
    | 12 => ![2095358149486,109061301099,23910613507,437747592]
    | 13 => vx18
    | 15 => ![1872589161268,102865565650,21244922147,456824522]
    | 16 => ![2436657014745,132133365487,27954877747,415402292]
    | 17 => ![1758967215247,98618812280,19119513327,473510862]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt2,rt1,rt1,rt588,rt0,rt589,rt1,rt0,rt590,rt2,rt1,rt2,rt2,rt0,rt0,rt1,rt4,(128276171,2083230),(105919841,2555579),rt3,(224745974,1137633),(134876228,1980259),(146935010,1798614)] [rt68,rt68,rt68,rt68,rt68,rt68,rt163,rt163,rt230,rt230,rt163,rt142,rt142,rt142,rt1,rt142,rt142,rt142,rt1,rt142,rt142,(148304830,1782929),(148547853,1780153),(134876228,1980259),(146935010,1798614)],
quote90 11901 71653271920 6360661760 250671290 991188 178908550 1459866 [rt0,rt0,rt0,rt0,rt0,rt11,rt2,rt0,rt2,rt9,(165080759,1591297),rt9,rt4,rt9,rt11,rt2,rt2,rt0,rt4,(145754331,1816399),(119905969,2243987),rt1,(231356885,1100290),(137150083,1946007),(148490632,1780806)] [rt4,rt4,rt4,rt4,rt4,rt4,(88244844,3094347),(88244844,3094347),rt2,rt4,(88244844,3094347),rt273,rt273,rt273,rt2,rt273,rt273,rt273,rt0,rt273,rt273,(152036636,1740300),(152917393,1730239),(137150083,1946007),(148490632,1780806)],
quote90 11901 66713520699 6550714841 215562662 1189508 162205550 1624140 [rt1,rt1,rt2,rt0,rt2,(204692028,1250913),rt0,rt1,rt1,rt1,(138939825,1919048),rt1,rt1,rt0,rt0,rt0,rt0,rt0,rt3,(136522198,1955465),(113123265,2383775),(277155388,898102),(227864938,1120015),(136047356,1962618),(147736218,1789424)] [rt195,rt195,rt195,rt195,rt195,rt195,rt438,rt438,rt2,(147673066,1790145),rt438,rt143,rt143,rt143,rt1,rt143,rt143,rt143,rt1,rt143,rt143,(150609360,1756604),(150609360,1756604),(136047356,1962618),(147736218,1789424)],
quote90 11901 93803308093 5385515825 135516770 1970611 0 0 [rt1,rt0,rt2,rt0,rt1,rt4,rt2,rt0,rt16,rt48,rt591,rt9,rt2,rt2,rt0,rt0,rt0,rt0,rt0,(128201985,2084655),(105879535,2556540),(268458326,928670),(224717915,1137792),(134869675,1980358),(146930526,1798681)] [rt79,rt79,rt79,rt79,rt79,rt79,rt164,rt164,rt231,rt231,rt164,rt144,rt144,rt144,rt1,rt144,rt144,rt144,rt0,rt144,rt144,(148529307,1780365),(148529307,1780365),(134869675,1980358),(146930526,1798681)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt4,rt2,rt3,rt0,rt122,rt18,rt196,rt0,rt4,rt91,rt0,rt3,rt3,rt3,rt0,rt4,rt1,rt0,rt232,rt233,(267659083,931479),rt376,rt31,rt32] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt170,rt34,rt34,rt34,rt170,rt34,rt34,rt123,rt123,rt31,rt32],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt4,rt0,rt0,rt0,rt1,rt0,rt4,rt0,rt1,rt2,(119012329,2261150),rt1,rt1,rt3,rt4,rt9,rt3,rt1,rt3,(132040011,2022982),(107952741,2507094),rt3,(226169603,1129592),(135206736,1975281),(147161121,1795993)] [rt94,rt94,rt94,rt94,rt94,rt94,rt258,rt258,rt439,rt439,rt258,rt145,rt145,rt145,(222405128,1150856),rt145,rt145,rt145,rt1,rt145,rt145,(148608996,1779454),(149488813,1769404),(135206736,1975281),(147161121,1795993)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt1,rt1,rt1,rt4,rt4,rt0,rt0,rt1,rt0,rt91,rt0,rt3,rt1,rt1,rt0,rt0,rt3,rt0,rt232,rt233,rt3,rt376,rt31,rt32] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt170,rt34,rt34,rt34,rt170,rt34,rt34,rt123,rt123,rt31,rt32],
quote90 11901 109060472132 4309671036 219363354 1168039 0 0 [rt0,rt2,rt2,rt0,rt1,rt11,rt2,rt2,rt0,rt11,rt0,rt9,rt9,rt11,rt2,rt0,rt1,rt4,rt4,(153241102,1726542),(122259775,2198780),rt1,rt2,(137532763,1940243),(148752436,1777816)] [rt139,rt139,rt139,rt139,rt139,rt139,rt259,rt259,rt638,rt4,rt259,rt146,rt146,rt146,rt1,rt146,rt146,rt146,rt4,rt146,rt146,(152123681,1739306),(154789086,1708859),(137532763,1940243),(148752436,1777816)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,(251300513,988976),rt1,rt3,rt639,rt122,rt3,rt0,rt0,rt0,rt91,rt1,rt3,rt1,rt4,rt3,rt0,rt1,rt0,rt232,rt233,rt3,rt376,rt31,rt32] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt170,rt34,rt34,rt34,rt170,rt34,rt34,rt123,rt123,rt31,rt32],
quote90 11901 102864763848 4161123851 194907470 1327317 0 0 [rt2,rt2,rt0,rt1,rt0,rt1,rt16,rt1,rt0,rt9,rt2,rt2,rt0,rt11,rt2,rt9,rt0,rt1,rt0,(145937838,1813634),(118180654,2277123),(283227458,876760),(231426294,1099898),(136869582,1950233),rt2] [rt440,rt440,rt440,rt440,rt440,rt440,(84690338,3231502),(84690338,3231502),(168389700,1553499),(168389700,1553499),(84690338,3231502),rt9,rt9,rt9,rt1,rt9,rt9,rt9,rt4,rt9,rt9,(150664059,1755979),(152963270,1729715),(136869582,1950233),rt2],
quote90 0 132132511386 0 202924386 1260898 0 0 [rt3,rt0,rt3,rt2,rt3,rt4,rt1,rt1,rt2,rt0,(198238484,1299720),rt2,rt3,rt2,rt1,rt0,rt4,rt3,rt2,(164321279,1599972),(128509297,2078753),rt1,(238379616,1060620),(138548805,1924938),(149447546,1769876)] [rt0,rt0,rt0,rt0,rt0,rt0,rt441,rt441,(210699019,1216981),(210699019,1216981),rt441,rt274,rt274,rt274,rt3,rt274,rt274,rt274,rt3,rt274,rt274,(157559130,1677217),(157559130,1677217),(138548805,1924938),(149447546,1769876)],
quote90 11901 98617974969 5075529165 175408308 1488865 0 0 [rt9,rt2,rt4,rt0,rt4,rt2,rt0,rt9,rt1,rt0,rt9,rt1,rt11,rt2,rt16,rt1,rt11,rt2,rt4,(140114801,1901349),(116100123,2317081),rt0,rt1,(136531331,1955328),rt2] [rt442,rt442,rt442,rt442,rt442,rt442,rt197,rt197,rt2,(159867201,1650851),rt197,rt275,rt275,rt275,(239190432,1056040),rt275,rt275,rt275,(239190432,1056040),rt275,rt275,(149663575,1767408),(151507510,1746344),(136531331,1955328),rt2],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt0,rt0,rt3,rt2,rt122,rt3,rt0,rt1,rt2,rt91,rt3,rt1,rt3,rt1,rt3,rt0,rt1,rt0,rt232,rt233,rt3,rt376,rt31,rt32] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt170,rt34,rt34,rt34,rt170,rt34,rt34,rt123,rt123,rt31,rt32],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt0,rt0,rt639,rt122,rt3,rt196,rt2,rt2,rt91,rt0,rt3,rt2,rt0,rt2,rt0,rt3,rt2,rt232,rt233,rt3,rt376,rt31,rt32] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt1,rt34,rt34,rt34,rt1,rt34,rt34,rt123,rt123,rt31,rt32]]
private theorem success : checkAll p_19_19_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707786306355434,32287670029679756,30301097135480296,42972337704694968,25973751839484640,38118564033926560,39397389018160688,45633558058492968⟩,⟨13707781450207794,26712155594047428,25775643871389512,35772338706978360,22784595944723404,32455998876413368,33146597637663584,39810321261102768⟩,⟨13707780759928962,23005444934028084,20495953371843676,28584026802764148,18859486283843224,26804662107682480,25103051332180812,31838636412841428⟩,⟨13707780512081566,20843197203832052,20495953123996280,26703079245400364,18859486035995828,24956946551965488,25103051084333416,30272221029956680⟩,⟨13322369945471206,20333524384851876,19741711524531568,25601247505633000,18463977559827560,24222278525900020,24075920728388296,29040484292617488⟩,⟨8694166217781452,20333524135474548,18939293577771692,24942781866158032,15155881600071066,23723720053311392,22805820659201236,27990076725446316⟩,⟨6769110102840427,17413312620607898,16012103923788460,23625840677691016,11833915233678616,22483720258706332,19535875858514932,26031044540863256⟩,⟨4119150545682553,14857706973006564,15019988841777552,21797829374327640,11833910656776696,19926769486984236,19535871281613012,24471593870064184⟩,⟨486698820836108,9548395621783320,12839819577776310,20409803289281180,7435888835452704,17163116745875226,17004004864539042,22956315061861188⟩,⟨486697794877240,8436529957671420,12839818551817442,19480969906082452,7435887809493836,15969590822931998,17004003838580174,22225969226414936⟩,⟨486697670589896,8436529833384076,12839818427530098,19480969781795108,7435887685206492,15969590698644654,17004003714292830,22225969102127592⟩,⟨9854781832,7296864708467902,6945476897624396,18528912744814936,7301973633085179,14746223808426370,14247440675927744,21477361801593712⟩,⟨9750750216,7296864604436286,6945476793592780,14242331647278852,6954260968181975,14391492318682444,13899728011024540,21336959361525012⟩]
private theorem credit : claim92 p_19_19_16_0_0 mn introIndices startCap (flat92 47656405227902792) qs92 = true := by decide +kernel
private theorem amount : price p_19_19_16_0_0 lg 47656405227902792 ≤ 97100874516224219 := by decide +kernel
theorem cert : Cert p_19_19_16_0_0 vx1 97100874516224219 := approve _ lg mn tickets _ success 47656405227902792 qs92 credit amount
theorem total : totalFee p_19_19_16_0_0 97100874516224219 ≤ 100499207333044979 := by decide +kernel
end p_19_19_16_0_0_v
namespace p_19_19_18_0_0_v
private def lg : Ledger := ⟨vx1,vx40,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97729874899,4702895977,534748284],
![0,0,17405009903,0],
![0,0,0,219506422],
vx0,
![0,135052331168,0,0],
![3857774176237,0,7244498544,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,536424187,0],
![6912237627576,601634854160,173422070250,1294508596],
![6390006869314,9077773981,0,289261972],
![26702970697635,590691639440,0,0],
vx41] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![864300252938,80345790737,13094769562,562986998]
  | some i => match i.val with
    | 1 => ![720380383464,55813530657,13372966602,223248539]
    | 3 => ![1414461642168,70698705410,21104049092,177805107]
    | 4 => ![1118592274619,66498612909,16306728237,197176387]
    | 5 => ![1074685405938,92295495605,17860609448,537555029]
    | 7 => ![1011358801098,85353938787,14817362362,541701429]
    | 9 => ![1268988670608,89562193601,18647477027,524834049]
    | 10 => ![834646798938,80345790737,13094769562,562986998]
    | 12 => ![1483765001938,100829531404,23175704326,510772789]
    | 13 => ![860211695938,80345790737,13094769120,562986998]
    | 15 => ![1475280247135,92672677339,19975366597,511327589]
    | 16 => ![2184017587908,103775700120,24275975060,464925869]
    | 17 => ![1411718509158,88292255064,18046645486,524462681]
    | 18 => ![797795293303,80345790737,13094769120,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,(272917633,912997),rt1,rt0,rt592,rt1,(171350243,1522485),rt2,(160908281,1638959),rt640,rt2,rt2,rt0,rt2,rt1,rt0,rt4,rt0,(117055755,2298727),(96361668,2822531),rt1,(224542779,1138781),rt31,rt32] [rt117,rt117,rt117,rt117,rt117,rt117,rt198,rt198,rt276,rt276,rt198,rt66,rt66,rt66,rt641,rt66,rt66,rt66,rt641,rt66,rt66,rt123,(148413549,1781687),rt31,rt32],
quote90 11901 70697913209 6397418443 250671290 991188 175773817 1485836 [rt2,rt0,rt1,rt1,rt2,rt11,rt0,rt0,rt0,rt16,(148116480,1785080),rt9,rt2,rt16,rt4,rt0,rt4,rt0,rt4,(138236803,1929638),(109070986,2480423),rt3,rt1,(136827720,1950863),(148270092,1783326)] [rt443,rt443,rt443,rt443,rt443,rt443,(79176494,3464615),(79176494,3464615),rt0,rt2,(79176494,3464615),rt277,rt277,rt277,rt1,rt277,rt277,rt277,rt1,rt277,rt277,(151763406,1743421),(153708811,1721199),(136827720,1950863),(148270092,1783326)],
quote90 11901 66497830514 6559013353 202924386 1260898 161452692 1632740 [rt1,rt0,rt0,rt2,rt1,(186934525,1393372),rt2,rt1,rt0,rt2,(127236492,2103198),rt2,rt1,rt0,rt0,rt0,rt1,rt1,rt3,(125093457,2144357),(103653322,2611095),(276413685,900709),(227582946,1121608),(135946921,1964131),(147667507,1790209)] [rt444,rt444,rt444,rt444,rt444,rt444,(68014980,4056618),(68014980,4056618),(182705827,1428406),(182705827,1428406),(68014980,4056618),rt278,rt278,rt278,(213547429,1200891),rt278,rt278,rt278,(213547429,1200891),rt278,rt278,(150422975,1758733),(150422975,1758733),(135946921,1964131),(147667507,1790209)],
quote90 11901 92294637805 5445444680 144253066 1839013 0 0 [rt1,rt0,rt1,rt0,rt2,rt9,rt11,rt0,rt9,rt11,(118674619,2267636),rt9,rt0,rt16,rt0,rt0,rt1,rt1,rt2,(129350667,2063493),(101431800,2675513),rt3,rt1,(135585747,1969571),(147420416,1793032)] [rt445,rt445,rt445,rt445,rt445,rt445,(63438182,4358892),(63438182,4358892),(170411365,1530405),(170411365,1530405),(63438182,4358892),rt279,rt279,rt279,rt1,rt279,rt279,rt279,rt1,rt279,rt279,(151038187,1751706),(151487277,1746576),(135585747,1969571),(147420416,1793032)],
quote90 11901 85353116034 5616284886 135752846 1967054 0 0 [rt1,rt0,rt0,rt1,rt1,(158074196,1671333),rt1,(197400917,1306659),rt2,(185371445,1406322),(114205555,2357962),rt1,rt3,rt2,rt0,rt0,rt0,rt18,rt0,(121013003,2222725),(100272227,2709137),(272354229,914977),(226039562,1130326),(135397225,1972411),(147291441,1794505)] [rt446,rt446,rt446,rt446,rt446,rt446,(61049219,4533278),(61049219,4533278),(163993992,1603711),(163993992,1603711),(61049219,4533278),rt280,rt280,rt280,rt1,rt280,rt280,rt280,(206581669,1240239),rt280,rt280,(149402861,1770386),(149402861,1770386),(135397225,1972411),(147291441,1794505)],
quote90 11901 89561378970 5527994380 170334034 1531288 0 0 [rt0,rt1,rt2,rt0,rt4,(198341444,1298867),rt1,rt2,rt3,rt2,(132386913,2017757),rt1,rt0,rt1,rt0,rt0,rt1,rt2,rt1,(131506468,2031019),(104989685,2577763),rt3,(230008593,1107906),(136164186,1960858),(147816145,1788511)] [rt447,rt447,rt447,rt447,rt447,rt447,(70768166,3892160),(70768166,3892160),rt0,rt2,(70768166,3892160),rt281,rt281,rt281,rt1,rt281,rt281,rt281,(216300616,1185339),rt281,rt281,(150394269,1759061),(152026227,1740419),(136164186,1960858),(147816145,1788511)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt2,rt2,rt0,rt0,rt2,(130454294,2046868),rt1,(175845400,1485243),rt3,rt2,(101734692,2666730),rt0,rt0,rt3,rt1,rt2,rt0,rt1,rt2,rt642,(97036452,2802964),rt3,rt376,(134871155,1980336),(146931539,1798666)] [rt42,rt42,rt42,rt42,rt42,rt42,rt448,rt448,rt643,rt643,rt448,rt66,rt66,rt66,(199915299,1285828),rt66,rt66,rt66,(199915299,1285828),rt66,(94567164,2875306),rt123,rt123,(134871155,1980336),(146931539,1798666)],
quote90 11901 100828740877 4670669042 199163073 1292060 0 0 [rt4,rt9,rt0,rt4,rt0,rt16,rt0,rt0,rt0,rt9,(147544030,1791619),rt9,rt9,rt9,rt16,rt0,rt0,rt0,rt48,(143912571,1844142),(108922454,2483966),rt3,rt2,(136803572,1951227),(148253572,1783514)] [rt449,rt449,rt449,rt449,rt449,rt449,(78870488,3479135),(78870488,3479135),rt0,rt2,(78870488,3479135),rt282,rt282,rt282,rt0,rt282,rt282,rt282,rt0,rt282,rt282,(153048702,1728739),(155127753,1704990),(136803572,1951227),(148253572,1783514)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt2,rt1,rt1,(229732727,1109464),rt0,(134450059,1986679),rt3,(178963832,1459408),rt1,rt2,(103538849,2614415),rt3,rt4,rt1,rt4,rt3,rt2,rt0,rt0,rt642,(97504571,2789390),rt3,rt1,(134947261,1979189),(146983606,1798021)] [rt42,rt42,rt42,rt42,rt42,rt42,rt450,rt450,rt644,rt644,rt450,rt66,rt66,rt66,(200879721,1277838),rt66,rt66,rt66,(200879721,1277838),rt66,(95023370,2861338),rt123,rt123,(134947261,1979189),(146983606,1798021)],
quote90 11901 92671886715 4647969691 183260172 1423813 0 0 [rt0,rt1,rt0,rt0,rt2,rt2,rt4,rt0,rt9,rt9,rt2,rt1,rt4,rt9,rt2,rt9,rt0,rt1,rt0,(135144522,1976218),(108767091,2487671),rt3,(231384644,1100133),(136778313,1951607),(148236291,1783712)] [rt451,rt451,rt451,rt451,rt451,rt451,(78550408,3494322),(78550408,3494322),rt4,rt0,(78550408,3494322),rt283,rt283,rt283,rt1,rt283,rt283,rt283,rt2,rt283,rt283,(151127061,1750690),(152935741,1730030),(136778313,1951607),(148236291,1783712)],
quote90 11901 103774863062 1047189592 222715298 1149104 0 0 [rt3,rt0,rt3,rt0,rt1,rt2,rt0,rt1,rt1,rt2,rt0,rt2,rt1,rt2,rt0,rt3,rt4,rt2,rt1,(146927011,1798734),(121744774,2208671),rt3,(235841233,1074959),(138888216,1919825),(149679748,1767223)] [rt452,rt452,rt452,rt452,rt452,rt452,(105287137,2570669),(105287137,2570669),(282828481,878162),rt3,(105287137,2570669),rt284,rt284,rt284,rt3,rt284,rt284,rt284,rt3,rt284,rt284,(153742767,1720811),(155881363,1696382),(138888216,1919825),(149679748,1767223)],
quote90 11901 88291407365 5497604369 165565484 1585760 0 0 [rt16,rt1,rt2,rt0,rt1,rt11,rt0,rt0,rt4,rt2,(142459589,1866028),rt2,rt9,rt0,rt9,rt0,rt4,rt2,rt9,(129860355,2055815),(107603210,2515430),rt0,rt0,(136589091,1954458),rt2] [rt453,rt453,rt453,rt453,rt453,rt453,(76152572,3608098),(76152572,3608098),rt1,rt0,(76152572,3608098),rt285,rt285,rt285,rt0,rt285,rt285,rt285,(221685021,1154924),rt285,rt285,(150095082,1762479),(151614699,1745120),(136589091,1954458),rt2],
quote90 11901 80344931026 6026267517 107086614 2527751 0 0 [rt0,rt2,rt0,(220873555,1159508),rt645,rt592,rt1,rt0,rt1,(160908281,1638959),rt640,rt3,rt0,rt1,rt3,rt1,rt1,rt1,rt1,rt642,(96361668,2822531),rt1,rt1,rt31,rt32] [rt42,rt42,rt42,rt42,rt42,rt42,rt198,rt198,rt276,rt276,rt198,rt66,rt66,rt66,rt641,rt66,rt66,rt66,rt641,rt66,rt66,rt123,rt123,rt31,rt32],
quote90 11901 80344931026 6026267517 116013424 2318746 0 0 [rt3,rt2,rt3,rt0,rt0,(135089092,1977053),rt1,(179462555,1455276),rt0,(168526234,1551939),(103827383,2606048),rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt642,(97579436,2787220),rt1,rt376,(134959433,1979006),(146991933,1797926)] [rt42,rt42,rt42,rt42,rt42,rt42,(55501509,4998341),(55501509,4998341),(149091409,1773944),(149091409,1773944),(55501509,4998341),rt66,rt66,rt66,(201033959,1276560),rt66,rt66,rt66,(201033959,1276560),rt66,(95096330,2859222),rt123,rt123,(134959433,1979006),(146991933,1797926)]]
private theorem success : checkAll p_19_19_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10303422201090090,28883305924414412,26896733030214948,39567973599429624,22569387734219292,34714199928661212,35993024912895344,42229193953227624⟩,⟨10303419376838826,23307793520678460,22371281798020544,32367976633609396,19380233871354436,29051636803044408,29742235564294612,36405959187733808⟩,⟨10303418780000238,19601082954099360,17091591391914954,25179664822835420,15455124303914522,23400300127753752,21698689352252108,28434274432912712⟩,⟨10303415347864334,17438832039614824,17091587959779050,23298714081183132,15455120871778618,21552581387748260,21698685920116204,26867855865739460⟩,⟨10303414946596254,16929159017507422,16337346157187112,22196882138288548,15087141504516660,20817913158555564,20671555361043856,25636118925273052⟩,⟨8140431992267447,16929155612613446,15583101350969280,21538413343296932,13069283218460504,20319351530450288,19410628573684656,24585708202585224⟩,⟨4530027777992704,16766483134678090,13456622614069148,20221480785830612,10884078587269770,19483381137061332,16624180608670148,22626684649002856⟩,⟨3741440176534362,13828590647386278,12441047968519294,18597281795152272,10176418605738574,17418744451890882,16624178335221214,21185521731837680⟩,⟨436452474034129,8908504105713105,10701125169198466,17643542324675234,6246150784618462,15215680861021942,14443567460092694,19895891436799624⟩,⟨436452019994805,7868988114044459,10701124715159142,16791711544810540,6246150330579138,14115124569387100,14443567006053370,19226894175802396⟩,⟨436451812040333,7868987906089987,10701124507204670,16791711336856068,6246150122624666,14115124361432628,14443566798098898,19226893967847924⟩,⟨8716710516,6803479529448424,5723696956198232,15918580302313556,6048833690343006,12987049677325714,11772521929830722,18541167290144560⟩,⟨8616601796,6803479429339704,5723696856089512,12527167668827422,5760794305775595,12692593855889502,11484482545263312,18416282095377220⟩]
private theorem credit : claim92 p_19_19_18_0_0 mn introIndices startCap (flat92 44252030476201944) qs92 = true := by decide +kernel
private theorem amount : price p_19_19_18_0_0 lg 44252030476201944 ≤ 91145726819397228 := by decide +kernel
theorem cert : Cert p_19_19_18_0_0 vx1 91145726819397228 := approve _ lg mn tickets _ success 44252030476201944 qs92 credit amount
theorem total : totalFee p_19_19_18_0_0 91145726819397228 ≤ 94544059636217988 := by decide +kernel
end p_19_19_18_0_0_v
namespace p_19_19_1_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx39,
vx0,
vx0,
![0,0,19148785583,0],
vx0,
![4209110456290,143212504403,0,208033497],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,695153659979,186011231104,1234911506],
![11807886793058,0,0,0],
![2362572008458,9201807078,0,284575545],
![28190117902251,348216312731,0,0],
![26577749408261,161412223210,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380592706,55813565820,13372966817,223247990]
    | 3 => ![1461764569706,71346851320,20187181362,174708830]
    | 4 => ![1113773838077,66714302583,16382767037,197492130]
    | 5 => ![1200800436057,93705661064,14771336167,497108690]
    | 7 => vx19
    | 9 => ![1314022419916,94142432045,16172215162,490682895]
    | 10 => vx19
    | 12 => ![2095358149486,109061319755,23910613507,437748030]
    | 13 => vx19
    | 15 => ![1932954897423,102345579579,20994625587,455809335]
    | 16 => ![2380115102866,123484620737,29278356348,419103830]
    | 17 => ![1535087814106,95624395157,17313711875,484382995]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt0,rt0,rt1,rt588,rt1,rt589,rt1,rt2,rt590,rt0,rt3,rt0,rt1,rt1,rt0,rt1,rt1,(128276171,2083230),(105919841,2555579),rt1,(241276653,1044256),(143327292,1852958),(152184970,1738606)] [rt68,rt68,rt68,rt68,rt68,rt68,rt163,rt163,rt230,rt230,rt163,rt142,rt142,rt142,(218216931,1174514),rt142,rt142,rt142,(218216931,1174514),rt142,rt142,(159237620,1658043),(159473933,1655344),(143327292,1852958),(152184970,1738606)],
quote90 11901 71346009834 6372483430 202924386 1260898 177900358 1468218 [rt0,rt1,rt0,rt0,rt0,rt11,rt2,rt1,rt1,rt11,(163498101,1609376),rt16,rt0,rt4,rt11,rt2,rt2,rt1,rt11,rt2,(119495322,2251873),rt3,rt0,(145534384,1819712),(153694917,1721358)] [rt454,rt454,rt454,rt454,rt454,rt454,(87398826,3123658),(87398826,3123658),rt0,rt0,(87398826,3123658),rt286,rt286,rt286,rt1,rt286,rt286,rt286,rt1,rt286,rt286,(163197094,1612814),(164141203,1602029),(145534384,1819712),(153694917,1721358)],
quote90 11901 66713520699 6550714841 215562662 1189508 162205550 1624140 [rt2,rt1,rt0,rt0,rt0,(204692028,1250913),rt0,rt1,rt1,rt2,(138939825,1919048),rt0,rt2,rt2,rt0,rt4,rt1,rt2,rt3,(136522198,1955465),(113123265,2383775),(384107178,614074),(244395617,1026637),(144498420,1835317),(152986178,1729454)] [rt195,rt195,rt195,rt195,rt195,rt195,rt438,rt438,(147673066,1790145),(147673066,1790145),rt438,rt143,rt143,rt143,(233057483,1090684),rt143,rt143,rt143,(233057483,1090684),rt143,rt143,(161535440,1631795),(161535440,1631795),(144498420,1835317),(152986178,1729454)],
quote90 11901 93704778588 5389429709 135516770 1970611 0 0 [rt0,rt0,rt1,rt2,rt1,rt2,rt2,rt2,rt11,rt9,rt591,rt4,rt2,rt2,rt0,rt0,rt0,rt4,rt0,(128201985,2084655),(105879535,2556540),rt3,rt0,(143320739,1853057),(152180486,1738657)] [rt79,rt79,rt79,rt79,rt79,rt79,rt164,rt164,rt231,rt231,rt164,rt144,rt144,rt144,rt1,rt144,rt144,rt144,rt0,rt144,rt144,(159455387,1655556),(159455387,1655556),(143320739,1853057),(152180486,1738657)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt0,rt1,rt3,rt0,rt2,rt0,rt196,rt1,rt455,rt91,rt2,rt3,rt2,rt2,rt0,rt1,rt18,rt2,rt232,rt233,rt18,rt1,rt28,rt30] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt1,rt34,rt34,rt34,rt170,rt34,rt34,rt234,rt234,rt28,rt30],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt2,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt3,(193173506,1341683),(119012329,2261150),rt0,rt0,rt1,rt0,rt0,rt1,rt1,rt1,(132040011,2022982),(107952741,2507094),rt18,(242700282,1036214),(143657800,1847979),(152411081,1736023)] [rt94,rt94,rt94,rt94,rt94,rt94,rt258,rt258,rt439,rt439,rt258,rt145,rt145,rt145,(222405128,1150856),rt145,rt145,rt145,(222405128,1150856),rt145,rt145,(159566726,1654284),(160414893,1644595),(143657800,1847979),(152411081,1736023)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt2,rt0,rt1,rt122,rt0,rt196,rt3,rt455,rt91,rt4,rt1,rt18,rt3,rt1,rt2,rt3,rt4,rt232,rt233,rt1,(240785170,1047032),rt28,rt30] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt170,rt34,rt34,rt34,rt1,rt34,rt34,rt234,rt234,rt28,rt30],
quote90 11901 109060472132 4309671036 202924386 1260898 0 0 [rt1,rt1,rt0,rt0,rt1,rt9,rt1,rt0,rt2,rt11,rt2,rt9,rt9,rt4,rt11,rt0,rt2,rt2,rt2,(153241102,1726542),(122259775,2198780),rt3,rt2,(145983827,1812942),(154002396,1717845)] [rt139,rt139,rt139,rt139,rt139,rt139,rt259,rt259,rt0,rt638,rt259,rt146,rt146,rt146,rt2,rt146,rt146,rt146,rt0,rt146,rt146,(163369598,1610843),(165715166,1584050),(145983827,1812942),(154002396,1717845)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt4,rt1,rt0,rt3,rt639,rt122,rt1,rt2,rt0,rt0,rt91,rt3,rt18,rt2,rt4,rt3,rt2,rt18,rt0,rt232,rt233,rt3,rt1,rt28,rt30] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt1,rt34,rt34,rt34,rt170,rt34,rt34,rt234,rt234,rt28,rt30],
quote90 11901 102344745699 4185961654 192611171 1346342 0 0 [rt0,rt0,rt0,rt0,rt0,rt1,rt9,rt2,rt4,rt9,(162691407,1618590),rt1,rt0,rt9,rt2,rt4,rt1,rt0,rt3,(145252094,1823964),(119286011,2255893),rt3,(247697598,1007985),(145500354,1820224),rt30] [rt456,rt456,rt456,rt456,rt456,rt456,rt48,rt48,rt0,(172917584,1509500),rt48,rt287,rt287,rt287,rt1,rt287,rt287,rt287,rt0,rt287,rt287,(161657740,1630398),(163717914,1606865),(145500354,1820224),rt30],
quote90 0 123483751233 0 268608703 928142 0 0 [rt3,rt0,rt3,rt4,rt0,rt0,rt1,rt3,rt4,rt2,(194248227,1332779),rt0,rt1,rt0,rt4,rt2,rt0,rt1,rt0,(167947248,1558553),(127473958,2098638),rt3,rt3,(146831545,1800172),(154582349,1711220)] [rt199,rt199,rt199,rt199,rt199,rt199,rt457,rt457,(206457950,1240938),rt1,rt457,rt288,rt288,rt288,rt3,rt288,rt288,rt288,rt1,rt288,rt288,(167046134,1568846),(169391702,1542053),(146831545,1800172),(154582349,1711220)],
quote90 11901 95623521847 5197920696 158841324 1662570 0 0 [rt2,rt11,rt9,rt1,rt2,rt2,rt1,rt9,rt0,rt2,rt4,rt4,rt16,rt0,rt9,rt2,rt11,rt4,rt9,(135167400,1975873),(112000669,2410549),rt4,(243883180,1029532),(144315909,1838066),(152861316,1730880)] [rt458,rt458,rt458,rt458,rt458,rt458,(71958281,3827174),(71958281,3827174),(143074567,1856765),(143074567,1856765),(71958281,3827174),rt289,rt289,rt289,(230744702,1103748),rt289,rt289,rt289,rt1,rt289,rt289,(159944480,1649969),(161196740,1635664),(144315909,1838066),(152861316,1730880)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt2,rt2,rt3,rt0,rt122,rt1,rt0,rt2,rt455,rt91,rt1,rt3,rt3,rt3,rt3,rt1,rt3,rt1,rt232,rt233,rt3,(240785170,1047032),rt28,rt30] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt170,rt34,rt34,rt34,rt170,rt34,rt34,rt234,rt234,rt28,rt30],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt1,rt0,rt2,rt2,rt122,rt0,rt196,rt0,rt0,rt91,rt2,rt3,rt0,rt2,rt0,rt0,rt18,rt0,rt232,rt233,rt3,(240785170,1047032),rt28,rt30] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt34,rt34,rt34,rt170,rt34,rt34,rt34,rt1,rt34,rt34,rt234,rt234,rt28,rt30]]
private theorem success : checkAll p_19_19_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228629656090060,29808513379414384,27821940485214920,40493181054429600,23494595189219264,35639407383661184,36918232367895320,43154401408227592⟩,⟨11228618712201784,24232992856041420,23296481133383496,33293175968972348,20305433206717392,29976836138407364,30667434899657568,37331158523096768⟩,⟨11228618021922948,20526282196022068,18016790633837664,26104864064758136,16380323545837214,24325499369676460,22623888594174824,29359473674835416⟩,⟨11228617774075558,18364034465826048,18016790385990272,24223916507394352,16380323297989824,22477783813959480,22623888346327432,27793058291950680⟩,⟨10843207266852530,17854361706233200,17262548845912888,23122084827014324,15984814881208886,21743115847281340,21596758049769636,26561321613998800⟩,⟨6215003306454644,17854361224147656,16460130666444798,22463618954831140,12676718688744198,21244557141984500,20326657747874364,25510913814119412⟩,⟨4289938223456372,14934140741223828,13532932044404438,21146668798306972,9354743354294572,20004548379322296,17056703979130910,23551872661479200⟩,⟨1639976912536685,12378533339860676,12540815208631718,19318655741181784,9354737023630832,17447595853838382,17056697648467170,21992420236918320⟩,⟨60806198853924,9159494477250256,10360627706043038,17930611417547890,6554123323160931,15656117489818240,14524812992805772,20477123190127896⟩,⟨60804108915292,8043088917569744,10360625616104406,17001776970369400,6554121233222299,14539306299676256,14524810902867140,19746776290701884⟩,⟨60803958153376,8043088766807828,10360625465342490,17001776819607484,6554121082460383,14539306148914340,14524810752105224,19746776139939968⟩,⟨27147060616,6898769401869684,6732506710698879,16049717844983912,6550209937669611,13394571012753190,13282689501307876,18998166901762692⟩,⟨15451363492,6898757706172560,5772532890568456,12671275145377522,6046116679200052,13085235430823520,11818634118405016,18857752870028484⟩]
private theorem credit : claim92 p_19_19_1_0_0 mn introIndices startCap (flat92 45177244982588872) qs92 = true := by decide +kernel
private theorem amount : price p_19_19_1_0_0 lg 45177244982588872 ≤ 97505142960756493 := by decide +kernel
theorem cert : Cert p_19_19_1_0_0 vx1 97505142960756493 := approve _ lg mn tickets _ success 45177244982588872 qs92 credit amount
theorem total : totalFee p_19_19_1_0_0 97505142960756493 ≤ 100903475777577253 := by decide +kernel
end p_19_19_1_0_0_v
namespace p_19_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx20,
vx0,
![0,0,31895018624,0],
![0,0,0,245531703],
![0,148409715954,0,0],
![4222319259482,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,198385073318,0],
![16638619198339,767083961394,0,1112424571],
![27975416710228,20943367327,0,0],
![0,269326288380,0,298153144],
vx25] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![720380497283,55813555715,13372966745,223248242]
    | 3 => ![1497571716299,71510990538,19493133606,184660442]
    | 4 => ![1113158567564,66741839328,16392474434,203747022]
    | 5 => vx21
    | 7 => ![1515229162174,101591266258,15854077601,477363124]
    | 9 => ![1515229164250,101591266258,23178658090,477363124]
    | 10 => vx21
    | 12 => ![2602270265172,114698039338,24117359331,405047071]
    | 13 => vx21
    | 15 => ![2212430254100,110253390922,21964000276,424070167]
    | 16 => ![2780426451243,124522482302,28151017046,395868807]
    | 17 => ![2074978837053,106449969250,19856182810,434736171]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt2,rt0,rt0,rt2,rt1,rt290,rt1,rt2,rt593,rt0,rt3,rt1,rt1,rt0,rt0,rt3,rt2,(131416930,2032368),(108555601,2492715),rt3,rt3,rt235,rt236] [rt45,rt45,rt45,rt45,rt45,rt45,rt165,rt165,rt237,rt237,rt165,rt147,rt147,rt147,rt1,rt147,rt147,rt147,(223647145,1143840),rt147,rt147,(168341756,1554046),(168734341,1549562),rt235,rt236],
quote90 11901 71510170956 6366167458 250671290 991188 178439005 1463756 [rt2,rt1,rt0,rt1,rt1,rt11,rt0,(154113470,1716577),rt2,rt9,rt0,rt9,rt0,rt9,rt4,rt4,rt1,rt2,rt9,(148184510,1784303),(122786747,2188659),rt1,rt3,rt646,rt647] [rt238,rt238,rt238,rt238,rt238,rt4,rt459,rt459,(153309706,1725758),(153309706,1725758),rt459,rt148,rt148,rt148,rt0,rt148,rt148,rt148,rt4,rt148,rt148,(172411429,1513693),(172926236,1509428),rt646,rt647],
quote90 11901 66741057877 6549655370 215690397 1188786 162301667 1623042 [rt0,rt0,rt1,rt2,rt0,(219444624,1167579),rt4,(132581114,2014831),rt0,rt1,(148122616,1785010),rt0,rt2,rt3,rt2,rt4,rt4,rt0,rt3,(139689553,1907754),(115747760,2323848),rt18,rt1,rt648,rt649] [rt200,rt200,rt200,rt200,rt200,rt200,rt460,rt460,rt650,rt650,rt460,rt149,rt149,rt149,rt651,rt149,rt149,rt149,rt651,rt149,rt149,rt652,rt652,rt648,rt649],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt1,rt0,rt4,rt1,rt2,rt2,rt67,rt11,rt9,rt72,rt16,rt2,rt2,rt2,rt1,rt0,rt4,rt0,rt150,rt118,rt3,rt0,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt2,rt17,rt17,rt95,rt95,rt24,rt23],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt1,rt0,(278141646,894635),rt1,rt2,rt1,rt291,rt0,rt2,rt72,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt3,(130819386,2041369),rt118,rt18,rt3,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt114,rt17,rt17,rt95,(168584955,1551268),rt24,rt23],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt2,rt0,rt0,rt0,rt1,rt0,rt292,rt1,rt0,rt72,rt0,rt0,rt1,rt0,rt0,rt3,rt3,rt1,(150886729,1753436),rt118,rt0,rt3,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt114,rt17,rt17,rt95,(173601791,1503831),rt24,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt67,rt3,rt2,rt72,rt4,rt1,rt1,rt1,rt0,rt4,rt18,rt1,rt150,rt118,rt3,rt3,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt1,rt17,rt17,rt95,rt95,rt24,rt23],
quote90 11901 114697140857 4062478058 221260108 1157324 0 0 [rt0,rt1,rt1,rt0,rt1,rt11,rt1,(167481604,1563872),rt0,rt4,rt0,rt4,rt9,rt11,rt11,rt1,rt0,rt1,rt16,(153458514,1724058),(127138511,2105080),rt1,rt3,(153485529,1723750),(158691998,1664276)] [rt653,rt653,rt2,rt653,rt653,rt2,(102647092,2640273),(102647092,2640273),(167981796,1558158),rt2,(102647092,2640273),rt293,rt293,rt293,rt1,rt293,rt293,rt293,rt4,rt293,rt293,(171678840,1519763),(174244737,1498505),(153485529,1723750),(158691998,1664276)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt1,(269144973,926257),rt1,rt0,rt192,rt67,rt4,rt0,rt72,rt3,rt3,rt0,rt4,rt3,rt1,rt1,rt0,rt150,rt118,rt3,rt3,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt114,rt17,rt17,rt95,rt95,rt24,rt23],
quote90 11901 110252480850 3808261823 201504518 1272662 0 0 [rt0,rt0,rt0,rt2,rt0,rt2,rt4,(152527720,1734691),rt11,rt9,rt4,rt2,rt0,rt9,rt0,rt9,rt3,rt2,rt0,(147558900,1791450),(120000155,2242178),rt1,(261392755,953504),rt654,(157898026,1673345)] [rt201,rt201,rt201,rt201,rt201,rt201,rt461,rt461,rt655,rt655,rt461,rt151,rt151,rt151,rt0,rt151,rt151,rt151,rt0,rt151,rt151,(170588184,1528799),(172769833,1510724),rt654,(157898026,1673345)],
quote90 0 124521590523 0 250671290 991188 0 0 [rt3,rt1,rt3,rt2,rt1,rt1,rt2,(195493116,1322465),rt0,rt2,rt1,rt0,rt3,rt0,rt4,rt1,rt0,rt3,rt2,(164509631,1597821),(130400727,2047675),rt3,rt3,rt656,rt657] [rt125,rt125,rt125,rt125,rt125,rt125,rt260,rt260,rt462,rt462,rt260,rt152,rt152,rt152,rt3,rt152,rt152,rt152,rt1,rt152,rt152,(174089620,1499790),(177007516,1475615),rt656,rt657],
quote90 11901 106449054588 4755451416 182166739 1432872 0 0 [rt2,rt4,rt11,rt1,rt4,rt1,rt0,(137890096,1934860),rt1,rt1,rt4,rt1,rt4,rt4,rt11,rt1,rt11,rt4,rt4,(141784056,1876204),(117483281,2290516),rt0,rt1,(151915789,1741681),(157618084,1676543)] [rt463,rt463,rt463,rt463,rt463,rt463,(82755309,3310445),(82755309,3310445),(135428925,1971934),(135428925,1971934),(82755309,3310445),rt294,rt294,rt294,(242040025,1039944),rt294,rt294,rt294,rt1,rt294,rt294,(169562864,1540098),(171326123,1522685),(151915789,1741681),(157618084,1676543)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt1,rt0,rt2,rt192,rt67,rt4,rt0,rt72,rt3,rt3,rt3,rt3,rt18,rt4,rt1,rt2,rt150,rt118,rt3,(254529819,977626),rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt114,rt17,rt17,rt95,rt95,rt24,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt0,rt0,rt0,rt0,rt2,rt67,rt1,rt2,rt72,rt0,rt3,rt0,rt4,rt2,rt1,rt1,rt1,rt150,rt118,rt18,rt3,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt1,rt17,rt17,rt95,rt95,rt24,rt23]]
private theorem success : checkAll p_19_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227287487668194,35807171210992516,33820598316793052,46491838886007728,29493253020797396,41638065215239312,42916890199473448,49153059239805728⟩,⟨17227282391841614,30231656535681244,29295144813023328,39291839648612176,26304096886357220,35975499818047192,36666098579297392,43329822202736592⟩,⟨17227282241857276,26243071679826876,24015454853771992,32103528284692468,22378987765771540,30324163589610788,28622552814109144,35358137894769744⟩,⟨15721410302597418,24146358436490812,24015436828568392,30222562949972480,22378969740567940,28476430256537596,28622534788905544,33791704734528796⟩,⟨14063201939289628,23522466564877524,23093860889623360,29086443765549068,21630242861614164,27718136114937332,27570517027320880,32557502887361272⟩,⟨10436035789206988,23034635144050104,21965027180640072,28390945275273548,17397681993931996,26414788445080480,26204525745162648,31495960774290660⟩,⟨7719207971882804,18670809944168580,18671004821449060,26860546133285288,13670938959927654,25073999471545532,22507729258565172,29295083891797072⟩,⟨4828006483236372,16041400195606452,17685567899551124,24894288478024568,13670934813103138,22270173080305716,22507725111740656,27665481779418044⟩,⟨36435363620,10231342671567646,15114052075575102,23123707280827872,11488301232274988,18165461258251356,19658380542891436,25920510880025848⟩,⟨31915485152,8975963153381937,15114047555696634,22140922981163792,11488296712396520,17346173299602786,19658376023012968,25152146809578744⟩,⟨31698208686,8975962936105471,15114047338420168,22140922763887328,11488296495120054,17346173082326320,19658375805736504,25152146592302280⟩,⟨23388979252,7689195253611114,8124203381094286,21133565180377640,8659365744957959,16506399248357524,16783545737072996,24364569743739984⟩,⟨23288358356,7689195152990218,8124203280473390,15813375145105252,8247016008338076,16086532290843942,16371196000453112,24210712282958976⟩]
private theorem credit : claim92 p_19_1_0_0_0 mn introIndices startCap (flat92 51175900774294496) qs92 = true := by decide +kernel
private theorem amount : price p_19_1_0_0_0 lg 51175900774294496 ≤ 107243737557447749 := by decide +kernel
theorem cert : Cert p_19_1_0_0_0 vx1 107243737557447749 := approve _ lg mn tickets _ success 51175900774294496 qs92 credit amount
theorem total : totalFee p_19_1_0_0_0 107243737557447749 ≤ 110642070374268509 := by decide +kernel
end p_19_1_0_0_0_v
namespace p_19_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx20,
vx0,
![0,0,3162462285,245531703],
![0,148409715954,28732556340,0],
vx0,
![4222319259482,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,767083961394,198385073318,0],
![16638619198339,0,0,1112424571],
![717776157010,290269655706,0,0],
![27257640553219,0,0,298153144],
vx25] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![720380497282,55813555715,13372966744,223248242]
    | 3 => ![1497571715745,71510990538,19493133809,184660442]
    | 4 => ![1113158567563,66741839328,16392474433,203747022]
    | 5 => vx26
    | 7 => ![1515229165972,101591266259,15854077600,477363124]
    | 9 => ![1515229183275,101591266259,23178658089,477363124]
    | 10 => ![1515229165972,101591266259,15341267200,477363124]
    | 12 => ![2574965264171,114680411626,24110112446,406069827]
    | 13 => vx26
    | 15 => ![2212430254100,110253390922,21964000210,424070167]
    | 16 => ![2780426451242,124522482302,28151017046,395868807]
    | 17 => ![1903514417171,104355837878,18473157582,444288951]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt2,rt0,rt0,rt0,rt1,rt290,rt0,rt0,rt593,rt0,rt3,rt2,rt0,rt2,rt0,rt3,rt2,(131416930,2032368),(108555601,2492715),rt3,rt1,rt235,rt236] [rt45,rt45,rt45,rt45,rt45,rt45,rt165,rt165,rt237,rt237,rt165,rt147,rt147,rt147,(223647145,1143840),rt147,rt147,rt147,(223647145,1143840),rt147,rt147,(168341756,1554046),(168734341,1549562),rt235,rt236],
quote90 11901 71510170956 6366167458 250671290 991188 178439005 1463756 [rt2,rt0,rt2,rt2,rt1,rt2,rt0,(154113470,1716577),rt1,rt4,rt0,rt11,rt0,rt9,rt2,rt2,rt0,rt4,rt4,(148184510,1784303),(122786747,2188659),rt18,(261629385,952672),rt646,rt647] [rt238,rt238,rt4,rt238,rt238,rt238,rt459,rt459,rt2,rt2,rt459,rt148,rt148,rt148,rt1,rt148,rt148,rt148,rt0,rt148,rt148,(172411429,1513693),(172926236,1509428),rt646,rt647],
quote90 11901 66741057877 6549655370 215690397 1188786 162301667 1623042 [rt1,rt4,rt0,rt1,rt0,(219444624,1167579),rt1,(132581114,2014831),rt2,rt4,(148122616,1785010),rt1,rt2,rt1,rt0,rt1,rt2,rt0,rt18,(139689553,1907754),(115747760,2323848),(406142890,572582),(258416266,963966),rt648,rt649] [rt200,rt200,rt200,rt200,rt200,rt200,rt460,rt460,rt650,rt650,rt460,rt149,rt149,rt149,rt651,rt149,rt149,rt149,rt651,rt149,rt149,rt652,rt652,rt648,rt649],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt0,rt3,rt2,rt2,rt9,rt4,rt67,rt2,rt9,rt72,rt9,rt2,rt2,rt4,rt2,rt0,rt0,rt1,rt150,rt118,rt18,rt0,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt4,rt17,rt17,rt17,rt0,rt17,rt17,rt95,rt95,rt24,rt23],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt2,rt4,rt1,rt1,rt0,rt594,rt291,rt1,rt377,rt72,rt0,rt3,rt1,rt0,rt0,rt0,rt3,rt0,(130819386,2041369),rt118,rt18,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt1,rt17,rt17,rt95,(168584955,1551268),rt24,rt23],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt1,rt2,rt2,rt0,rt464,rt0,rt292,rt18,rt0,rt72,rt0,rt18,rt3,rt0,rt0,rt1,rt1,rt3,(150886729,1753436),rt118,rt1,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt1,rt17,rt17,rt95,(173601791,1503831),rt24,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt2,rt1,rt0,rt0,rt0,rt67,rt3,rt377,rt72,rt0,rt3,rt3,rt3,rt0,rt2,rt1,rt2,rt150,rt118,rt0,rt3,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt114,rt17,rt17,rt95,rt95,rt24,rt23],
quote90 11901 114679599295 4063247333 202924386 1260898 0 0 [rt0,rt1,rt1,rt1,rt1,rt4,rt2,(167431278,1564447),rt2,rt2,(190096262,1367177),rt2,rt4,rt0,rt11,rt1,rt4,rt0,rt4,(153438659,1724285),(126638527,2114683),rt1,rt1,(153404242,1724678),(158636387,1664911)] [(147012781,1797688),(147012781,1797688),rt2,rt4,(147012781,1797688),rt2,(101617022,2670142),(101617022,2670142),(166296087,1577414),(166296087,1577414),(101617022,2670142),rt295,rt295,rt295,rt4,rt295,rt295,rt295,rt2,rt295,rt295,(171674536,1519798),(174239773,1498546),(153404242,1724678),(158636387,1664911)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt1,rt2,rt1,rt595,rt2,rt192,rt67,rt1,rt0,rt72,rt3,rt1,rt0,rt2,rt0,rt0,rt3,rt4,rt150,rt118,rt1,(254529819,977626),rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt114,rt17,rt17,rt95,rt95,rt24,rt23],
quote90 11901 110252480850 3808261823 201504518 1272662 0 0 [rt2,rt0,rt0,rt0,rt2,rt16,rt4,rt2,rt9,rt9,(164511590,1597798),rt2,rt4,rt11,rt2,rt48,rt0,rt2,rt0,(147558900,1791450),(120000155,2242178),rt1,rt3,rt654,rt23] [rt201,rt201,rt201,rt201,rt201,rt201,rt461,rt461,rt655,rt655,rt461,rt151,rt151,rt151,rt0,rt151,rt151,rt151,rt0,rt151,rt151,(170588184,1528799),(172769833,1510724),rt654,rt23],
quote90 0 124521590523 0 250671290 991188 0 0 [rt1,rt2,rt3,rt3,rt0,rt2,rt1,(195493116,1322465),rt0,rt0,(204595998,1251456),rt2,rt1,rt1,rt2,rt0,rt0,rt18,rt1,(164509631,1597821),(130400727,2047675),rt1,rt3,rt656,rt657] [rt125,rt125,rt125,rt125,rt125,rt125,rt260,rt260,rt462,rt462,rt260,rt152,rt152,rt152,rt3,rt152,rt152,rt152,rt3,rt152,rt152,(174089620,1499790),(177007516,1475615),rt656,rt657],
quote90 11901 104354994906 4841041391 169478440 1541062 0 0 [rt4,rt2,rt11,rt1,rt2,rt0,rt0,rt16,rt2,rt2,rt16,rt1,rt4,rt2,rt11,rt0,rt11,rt11,rt4,(137994947,1933281),(114343597,2354670),rt0,rt3,(151405341,1747512),(157268870,1680532)] [rt465,rt465,rt465,rt465,rt465,rt465,(76286905,3601724),(76286905,3601724),(124843393,2149160),(124843393,2149160),(76286905,3601724),rt296,rt296,rt296,(235571621,1076482),rt296,rt296,rt296,rt1,rt296,rt296,(168990028,1546641),(170378845,1530777),(151405341,1747512),(157268870,1680532)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt4,rt1,rt3,rt0,rt0,rt192,rt67,rt0,rt2,rt72,rt1,rt1,rt18,rt0,rt3,rt1,rt18,rt0,rt150,rt118,rt1,rt3,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt114,rt17,rt17,rt95,rt95,rt24,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt1,rt0,rt1,rt1,rt0,rt2,rt67,rt1,rt2,rt72,rt1,rt3,rt1,rt1,rt2,rt1,rt1,rt1,rt150,rt118,rt1,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt1,rt17,rt17,rt95,rt95,rt24,rt23]]
private theorem success : checkAll p_19_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595754552924028,33175638276248352,31189065382048888,43860305951263568,26861720086053236,39006532280495152,40285357264729288,46521526305061568⟩,⟨14595749356387784,27600123500227420,26663611777569500,36660306613158352,23672563850903392,33343966782593364,34034565543843576,40698289167282752⟩,⟨14595749206674956,23611538644644544,21383921818589672,29471995249510148,19747454730589220,27692630554428468,25991019778926808,32726604859587424⟩,⟨13089877267648774,21514825401542164,21383903793619752,27591029915023840,19747436705619300,25844897221588956,25991001753956888,31160171699580152⟩,⟨11431668884799768,20890933510387480,20462327835133308,26454910711059020,18998709807124108,25086603060447288,24938983972830824,29925969832871216⟩,⟨9393327654889650,20403086029146476,18697941673501888,25759396160369912,14766132879028338,23783239330176828,23572976630258996,28864411659387016⟩,⟨5087658841896297,16039260814182116,16039455691462540,24228997003298792,11039389829941150,22355565341075816,19876180128578660,26663534761810564⟩,⟨2085844157713769,13409853366211748,15081674944188344,22262741648629836,11039387983708402,19638626250910968,19876178282345912,25033934950023308⟩,⟨157875293500534,9685852460338064,12482505246495958,20492160451748744,7818605842554656,17526488827630992,17026833713812286,23288964050946712⟩,⟨157870790067030,8516771003918361,12482500743062454,19509376168529624,7818601339121152,16335333037685054,17026829210378782,22520599996944564⟩,⟨157870572791312,8516770786642643,12482500525786736,19509375951253904,7818601121845434,16335332820409336,17026828993103064,22520599779668848⟩,⟨34964184436,7318462785937482,7717264170834424,18502022553079340,7638109167319043,15114398627839786,15355338373969030,21733027116441684⟩,⟨19823630352,7318447645383398,6836025992162723,14154453813915770,7274376207568072,14743148447195118,14110382376100446,21579154615727488⟩]
private theorem credit : claim92 p_19_1_1_0_0 mn introIndices startCap (flat92 48544367838658592) qs92 = true := by decide +kernel
private theorem amount : price p_19_1_1_0_0 lg 48544367838658592 ≤ 104612204621883427 := by decide +kernel
theorem cert : Cert p_19_1_1_0_0 vx1 104612204621883427 := approve _ lg mn tickets _ success 48544367838658592 qs92 credit amount
theorem total : totalFee p_19_1_1_0_0 104612204621883427 ≤ 108010537438704187 := by decide +kernel
end p_19_1_1_0_0_v
namespace p_1_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,26657776542,0],
vx0,
![0,167105198654,0,0],
![3233678110850,0,0,599282357],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,936541626357,231204716534,846006121],
![30693495357378,0,0,0],
![27250169206318,299174903812,0,3649010],
vx0,
![25122010101851,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![720380439628,55813707684,13372966750,223247218]
    | 3 => ![1491322125628,71148912277,19614270569,195486761]
    | 4 => ![1105964931341,67063856316,16505996634,209362601]
    | 5 => ![2144254632318,114491107650,16953919169,429532490]
    | 7 => vx27
    | 9 => ![2382449228955,115502281500,23655357673,398528768]
    | 10 => ![2144254632318,114491107650,16953919169,429532490]
    | 12 => ![2879060192257,120631137196,22880828518,380646688]
    | 13 => vx27
    | 15 => ![2740174940601,125670161590,21760585634,407106268]
    | 16 => ![3407458295537,128806776000,27142862848,361618508]
    | 17 => ![2577211056953,117127912470,20446126678,401304698]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt119,rt1,rt0,rt120,rt0,rt3,rt2,rt2,rt4,rt0,rt1,rt0,(132531691,2015576),(109868739,2461397),rt1,(289718881,853944),(190359965,1364992),(181396794,1439251)] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt378,rt378,rt378,rt1,rt378,rt378,rt378,rt1,rt378,(107072907,2528078),(190864731,1360811),(191492199,1355612),(190359965,1364992),(181396794,1439251)],
quote90 11901 71148024149 6380100775 250671290 991188 177250726 1473600 [rt2,rt0,rt4,rt2,rt0,rt2,rt1,rt2,rt0,rt2,rt2,rt2,rt0,rt4,rt4,rt1,rt0,rt1,rt2,(149631154,1767778),(123985447,2165637),rt3,rt3,(192655049,1345978),(182966940,1426242)] [rt466,rt466,rt466,rt466,rt466,rt466,(133447078,2001787),(133447078,2001787),(170543590,1529168),(170543590,1529168),(133447078,2001787),rt297,rt297,rt297,rt1,rt297,rt297,rt297,rt4,rt297,rt297,(195130186,1325472),(195767065,1320195),(192655049,1345978),(182966940,1426242)],
quote90 11901 67063073185 6537266082 217184110 1180349 163425649 1610203 [rt1,rt0,rt0,rt0,rt0,rt0,rt2,(172564810,1512422),rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt1,rt0,rt1,rt1,(141115335,1886277),(116929174,2301158),rt18,rt3,(191507845,1355482),(182182098,1432745)] [rt467,rt467,rt467,rt467,rt467,rt467,(118909686,2263121),(118909686,2263121),(151964996,1741119),(151964996,1741119),(118909686,2263121),rt298,rt298,rt298,(240898448,1046392),rt298,rt298,rt298,(240898448,1046392),rt298,rt298,(193475702,1339179),(193638110,1337834),(191507845,1355482),(182182098,1432745)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt1,rt2,rt2,rt1,rt25,rt11,rt20,rt9,rt4,rt0,rt2,rt0,rt9,rt4,rt0,rt2,rt4,rt1,rt150,rt118,rt3,rt658,rt171,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt17,rt17,rt17,rt0,rt17,rt17,rt17,rt0,rt17,rt17,rt193,rt193,rt171,rt153],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt1,rt2,rt0,rt3,rt0,rt25,rt3,rt20,rt0,rt0,rt27,rt0,rt3,rt1,rt3,rt0,rt1,rt1,rt1,rt150,rt118,rt18,rt658,rt171,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt1,rt17,rt17,rt193,rt193,rt171,rt153],
quote90 11901 115501439450 4490412885 217021560 1181267 0 0 [rt1,rt2,rt0,rt1,rt2,rt3,rt2,(189444023,1372581),rt1,rt2,(201888771,1269478),rt2,rt1,rt1,rt0,rt2,rt3,rt1,rt1,(147774531,1788986),(111595290,2420218),rt0,(295484308,833680),(190640666,1362667),(181588831,1437660)] [rt468,rt468,rt468,rt468,rt468,rt468,(107920774,2507856),(107920774,2507856),(137921313,1934390),(137921313,1934390),(107920774,2507856),rt299,rt299,rt299,(229909536,1108466),rt299,rt299,rt299,rt1,rt299,rt299,(190994169,1359738),(195302909,1324041),(190640666,1362667),(181588831,1437660)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt0,rt2,rt0,rt25,rt0,rt20,rt3,rt1,rt0,rt0,rt3,rt3,rt3,rt4,rt2,rt3,rt0,rt150,rt118,rt1,rt3,rt171,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt1,rt17,rt17,rt193,rt193,rt171,rt153],
quote90 11901 120630304280 3802282469 209915782 1221406 0 0 [rt0,rt2,rt0,rt2,rt1,rt1,rt1,rt0,rt1,rt9,rt2,rt9,rt2,rt4,rt2,rt0,rt4,rt0,rt4,(145652532,1817932),(120688730,2228953),rt18,rt1,(192119071,1350419),(182600259,1429280)] [rt469,rt469,rt469,rt469,rt469,rt469,(126655155,2114363),(126655155,2114363),(161863603,1628046),rt2,(126655155,2114363),rt300,rt300,rt300,rt0,rt300,rt300,rt300,rt1,rt300,rt300,(192420745,1347919),(194772410,1328436),(192119071,1350419),(182600259,1429280)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt3,rt1,rt3,rt4,rt25,rt301,rt20,rt0,rt2,rt27,rt3,rt3,rt0,rt0,rt3,rt2,rt3,rt1,rt150,rt118,rt1,rt658,rt171,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt114,rt17,rt17,rt193,rt193,rt171,rt153],
quote90 11901 125669338022 3071901255 199638330 1288123 0 0 [rt1,rt0,rt2,rt2,rt1,rt4,rt2,(176285884,1481594),rt4,rt2,rt2,rt4,rt0,rt9,rt0,rt16,rt1,rt0,rt2,(142583375,1864164),(118145603,2277796),rt3,rt3,rt171,rt153] [rt470,rt470,rt470,rt470,rt470,rt470,(121415784,2214989),(121415784,2214989),(155167756,1704533),rt2,(121415784,2214989),rt302,rt302,rt302,rt0,rt302,rt302,rt302,rt0,rt302,rt302,(193822335,1336307),(194005120,1334793),rt171,rt153],
quote90 0 128805950359 0 249017018 1000532 0 0 [rt3,rt0,rt3,rt2,rt18,rt0,rt0,(213662807,1200240),rt0,rt2,rt3,rt3,rt1,rt3,rt2,rt0,rt1,rt3,rt0,(157329339,1679842),(130364223,2048225),rt3,(299098303,820977),(193692106,1337386),(183676426,1420365)] [rt471,rt471,rt471,rt471,rt471,rt471,(146588685,1803830),(146588685,1803830),(187338389,1390026),(187338389,1390026),(146588685,1803830),rt303,rt303,rt303,rt1,rt303,rt303,rt303,rt3,rt303,rt303,(194694773,1329079),(197691611,1304251),(193692106,1337386),(183676426,1420365)],
quote90 11901 117127119682 4319009544 187579069 1388032 0 0 [rt2,rt16,rt16,rt2,rt3,rt0,rt0,(167157693,1567572),rt0,rt1,rt9,rt2,rt9,rt4,rt0,rt1,rt4,rt2,rt4,(138982116,1918411),(115161572,2335161),rt1,rt1,(191220470,1357863),rt153] [rt472,rt472,rt472,rt472,rt472,rt472,(115268059,2333061),(115268059,2333061),(147311046,1794281),(147311046,1794281),(115268059,2333061),rt304,rt304,rt304,(237256821,1066963),rt304,rt304,rt304,(237256821,1066963),rt304,rt304,rt193,(193104806,1342252),(191220470,1357863),rt153],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt1,rt3,rt2,rt25,rt3,rt20,rt0,rt0,rt27,rt1,rt1,rt3,rt3,rt3,rt4,rt3,rt2,rt150,rt118,rt3,rt3,rt171,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt17,rt17,rt17,rt114,rt17,rt17,rt17,rt1,rt17,rt17,rt193,rt193,rt171,rt153],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt1,rt1,rt0,rt25,rt1,rt20,rt0,rt1,rt27,rt0,rt1,rt1,rt1,rt1,rt0,rt1,rt1,rt150,rt118,rt18,rt658,rt171,rt153] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt17,rt17,rt17,rt1,rt17,rt17,rt17,rt114,rt17,rt17,rt193,rt193,rt171,rt153]]
private theorem success : checkAll p_1_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686196336674768,44266080059999088,42279507165799624,54950747735014296,37952161869803968,50096974064245880,51375799048480024,57611968088812304⟩,⟨25686181132516208,38690555276355840,37754043553697920,47750738389286768,34762995627031816,44434398558721784,45124997319971992,51788720943411176⟩,⟨24829722442014864,32620260424063676,32474353465322024,40562426896242504,30837886377321576,38783062201160824,37081451425659184,43817036506319776⟩,⟨19794186258327256,30808495524357564,32474341584697032,38681467706101120,29666601230661972,36935335012666240,37081439545034192,42250609490657440⟩,⟨18182157793963420,30021747638225068,31065423927335128,37325163110544816,28147070254684032,35959386761513412,35829785832347676,40992053784444872⟩,⟨15392617930628968,29012420504359184,29455014910590216,36412235426431392,23501350226963772,33570376012238364,34175287849877040,39856465268034048⟩,⟨11838315121256306,24711428104605672,25437170664461156,34297986053984920,19129651689337984,31571936251298328,29787126805287612,37175143893556608⟩,⟨7045771007881266,21620680527625572,24806918701467576,32170564006524712,19129651518616588,28584627665933772,29787126634566216,35401330762248480⟩,⟨17999998988,11384870334991486,21254686832915432,30060584980910000,11971548154159252,23588533549441568,26424678810651800,33273102653104376⟩,⟨17883844196,9987955821905100,21254686716760640,28980106564387772,11971548038004460,22163136452270540,26424678694497008,32432805132967676⟩,⟨17696733424,9987955634794328,21254686529649868,28980106377277000,11971547850893688,22163136265159768,26424678507386236,32432804945856904⟩,⟨17519764192,8556118200970211,11271656219031204,27872615942431152,11971547673924456,20702104182648896,23243186373191468,31571499929806208⟩,⟨17419062632,8556118100268651,11271656118329644,19827756799535664,11401474708739072,20123723797105492,22673113408006084,31395362496372504⟩]
private theorem credit : claim92 p_1_0_0_0_0 mn introIndices startCap (flat92 59634832713633264) qs92 = true := by decide +kernel
private theorem amount : price p_1_0_0_0_0 lg 59634832713633264 ≤ 130309740059425203 := by decide +kernel
theorem cert : Cert p_1_0_0_0_0 vx1 130309740059425203 := approve _ lg mn tickets _ success 59634832713633264 qs92 credit amount
theorem total : totalFee p_1_0_0_0_0 130309740059425203 ≤ 133746139561543679 := by decide +kernel
end p_1_0_0_0_0_v
namespace p_22_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx42,
vx0,
![0,212773196392,4982393018,0],
![0,0,0,1735142269],
![0,0,11318788423,0],
vx43,
![0,0,44569092739,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,149734378830,0],
![13476148660323,646150985002,0,0],
![2960339605172,21059293189,0,0],
![28076743826177,524086965396,0,209332993],
![26577749408260,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229162174,101591067728,15408134199,477363181]
  | some i => match i.val with
    | 1 => ![720380497283,55813602989,13372966672,223248475]
    | 3 => ![1583343930283,70932431072,17830622612,166747935]
    | 4 => ![1224667939283,61794096982,14632775262,202186168]
    | 5 => vx28
    | 7 => ![1515229162174,101591067728,15854077578,477363181]
    | 9 => ![1515229192623,101591067728,23178658213,477363181]
    | 10 => vx28
    | 12 => ![2602264489982,115024132363,24252098726,399673453]
    | 13 => vx28
    | 15 => ![2369151011822,113295622031,19697216548,407021633]
    | 16 => ![2785723217916,135678015076,28027031928,376909480]
    | 17 => ![2182678850172,110244688908,21959832834,419990813]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt290,rt2,rt0,(112026836,2409925),rt0,rt1,rt2,rt1,rt1,rt0,rt2,rt0,(183549053,1421420),(67118482,4112436),rt1,rt1,rt659,rt660] [rt45,rt45,rt45,rt45,rt45,rt45,rt261,rt261,rt45,rt45,rt261,rt96,rt96,rt96,rt2,rt96,rt96,rt96,rt2,rt96,rt96,(154858079,1708071),(155258029,1703502),rt659,rt660],
quote90 11901 70931649322 6388425628 202924386 1260898 176540755 1479482 [rt3,rt2,rt0,rt0,rt2,rt11,rt2,(142568251,1864392),rt2,rt9,rt2,rt48,rt1,rt2,rt4,rt2,rt1,rt0,rt9,rt1,(82920199,3303718),rt3,rt0,rt661,rt662] [rt126,rt126,rt126,rt126,rt126,rt126,rt473,rt473,rt2,(151276924,1748978),rt11,rt97,rt97,rt97,rt16,rt97,rt97,rt97,rt4,rt97,rt97,rt663,rt663,rt661,rt662],
quote90 11901 61793315578 6740015902 192536459 1346961 144878903 1829585 [rt1,rt0,rt0,rt0,rt2,(199218196,1291603),rt0,(120360980,2235248),rt0,rt2,rt2,rt0,rt0,rt1,rt1,rt0,rt0,rt1,rt3,rt1,(76352488,3598613),(371232242,638316),(236203688,1072912),(144928683,1828836),(153280536,1726091)] [rt474,rt474,rt474,rt474,rt474,rt474,(83326772,3287131),(83326772,3287131),rt4,rt4,(101175767,2682937),rt305,rt305,rt305,(201691116,1271116),rt305,rt305,rt305,(201691116,1271116),rt305,rt305,(156120911,1693645),(156120911,1693645),(144928683,1828836),(153280536,1726091)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt4,rt2,rt1,rt2,rt1,rt11,rt9,rt67,rt11,rt9,rt115,rt2,rt0,rt9,rt0,rt2,rt0,rt2,rt0,rt112,rt90,rt3,rt2,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt11,rt13,rt13,rt13,rt11,rt13,rt13,rt113,rt113,rt28,rt30],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt0,rt0,rt3,rt1,rt2,rt1,rt291,rt1,rt2,rt115,rt0,rt1,rt4,rt4,rt0,rt2,rt3,rt2,rt112,rt90,rt18,(234672173,1081563),rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt2,rt13,rt13,rt113,(155108643,1705209),rt28,rt30],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt0,rt0,rt0,rt464,rt2,rt292,rt3,rt0,rt115,rt2,rt2,rt3,rt4,rt2,rt3,rt0,rt3,rt112,rt90,rt18,(242262412,1038687),rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt202,rt13,rt13,rt13,rt202,rt13,rt13,rt113,(160125479,1647901),rt28,rt30],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt2,rt1,rt0,rt0,rt192,rt67,rt1,rt4,rt115,rt4,rt0,rt18,rt3,rt1,rt1,rt2,rt0,rt112,rt90,rt3,rt1,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt113,rt113,rt28,rt30],
quote90 11901 115023283623 4048175248 202924386 1260898 0 0 [rt4,rt0,rt1,rt1,rt1,rt9,rt0,(168417294,1553183),rt0,rt4,(183646035,1420616),rt16,rt11,rt4,rt16,rt1,rt0,rt0,rt9,rt1,(85701286,3190259),rt1,rt2,(146448604,1805941),(154320366,1714213)] [rt664,rt664,rt664,rt664,rt2,rt2,(116596528,2307547),(116596528,2307547),(160653434,1641870),(160653434,1641870),(125871351,2129417),rt306,rt306,rt306,rt9,rt306,rt306,rt306,rt11,rt306,rt306,(158181532,1670107),(160860712,1639503),(146448604,1805941),(154320366,1714213)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt2,rt1,rt595,rt379,rt1,rt67,rt3,rt0,rt115,rt3,rt2,rt3,rt1,rt3,rt0,rt4,rt0,rt112,rt90,rt3,rt596,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt9,rt13,rt13,rt113,rt113,rt28,rt30],
quote90 11901 113294775038 3662951696 180708339 1444955 0 0 [rt2,rt0,rt0,rt4,rt0,rt9,rt16,(136786168,1951489),rt16,rt16,(167194844,1567147),rt2,rt2,rt9,rt4,rt2,rt0,rt0,rt1,(220732795,1160303),(81432748,3364401),rt3,(238654700,1059066),(145754628,1816394),(153845593,1719636)] [rt203,rt203,rt203,rt203,rt203,rt203,rt16,rt16,rt4,rt4,(114595673,2348658),rt154,rt154,rt154,rt1,rt154,rt154,rt154,rt1,rt154,rt154,(157740930,1675140),(157740930,1675140),(145754628,1816394),(153845593,1719636)],
quote90 0 135677227319 0 250671290 991188 0 0 [rt3,rt2,rt3,rt0,rt1,rt1,rt0,(194632108,1329598),rt2,rt4,rt0,rt4,rt2,rt1,rt2,rt3,rt0,rt1,rt2,(243554207,1031390),(89060600,3066084),rt1,(247286633,1010307),rt665,rt666] [rt127,rt127,rt127,rt127,rt127,rt127,rt307,rt307,rt597,rt0,rt307,rt98,rt98,rt98,rt0,rt98,rt98,rt98,rt4,rt98,rt98,rt667,rt667,rt665,rt666],
quote90 11901 110243892048 4600345978 201466286 1272978 0 0 [rt4,rt9,rt9,rt2,rt2,rt2,rt0,rt9,rt1,rt1,rt11,rt0,rt11,rt0,rt4,rt0,rt4,rt4,rt11,rt0,(78018254,3519573),rt0,(240999380,1045822),(145199502,1824756),(153465813,1723975)] [rt475,rt475,rt475,rt475,rt475,rt475,(105576019,2563779),(105576019,2563779),(134749883,1982162),(134749883,1982162),(105576019,2563779),rt308,rt308,rt308,rt2,rt308,rt308,rt308,rt2,rt308,rt308,(156963251,1684023),(159290667,1657437),(145199502,1824756),(153465813,1723975)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt0,(269144973,926257),rt0,rt2,rt192,rt67,rt18,rt2,rt115,rt1,rt0,rt18,rt3,rt3,rt2,rt0,rt2,rt112,rt90,rt3,rt1,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt113,rt113,rt28,rt30],
quote90 11901 101590214412 5208874427 141358960 1882608 0 0 [rt0,rt0,rt0,rt2,rt0,(177104916,1474808),rt0,(107000874,2529796),rt0,rt0,rt115,rt4,rt1,rt0,rt0,rt3,rt0,rt1,rt2,rt0,rt90,rt3,rt1,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt2,rt13,rt13,rt113,(154803202,1708698),rt28,rt30]]
private theorem success : checkAll p_22_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22932506917147808,41512390640472128,39525817746272672,52197058315487328,35198472450277008,47343284644718928,48622109628953056,54858278669285344⟩,⟨22932505695576708,35936879839416336,35000368116758420,44997062952347272,32009320190092312,41680723121782280,42371321883032496,49035045506471680⟩,⟨22932505487967164,31948294925936752,29720678099881880,37808751530802344,28084211011881424,36029386835720672,34327776060219020,41063361140879624⟩,⟨21426646550436032,29851594684329428,29720673076407016,35927799197811100,28084205988406560,34181666504376216,34327771036744156,39496940982367408⟩,⟨19768450747820032,29227715373407740,28799109698153572,34791692574079272,27335491670144384,33423384923467548,33275765835851088,38262751695891480⟩,⟨16141285493221406,28739884848064604,27670276884654576,34096194979288028,23102931697946464,32120038149094960,31909775449177128,37201210478305136⟩,⟨13424475485517780,24376077457803108,24376272335084040,32565813646920280,19376206473562636,30779266985180504,28212996772200152,35000351405432048⟩,⟨10667674581514012,21746665843609960,23357232934986520,30599554126028428,19376200461106992,27975438728309644,28212990759744508,33370747427421896⟩,⟨9487285320,11308562090112154,20819320240653064,28828975445905788,10885771372946976,22405292149226520,25363648707969400,31625779045103820⟩,⟨9316695380,9921009452917694,20819320070063124,27846195495530232,10885771202357036,20991853846577740,25363648537379460,30857419323945244⟩,⟨9215155352,9921009351377666,20819319968523096,27846195393990204,10885771100817008,20991853745037712,25363648435839432,30857419222405216⟩,⟨8752482448,8498767610435130,10898842015077740,26838845657037056,10885770638144104,19543079197004496,21784603900739396,30069850220399456⟩,⟨8652150140,8498767510102822,10898841914745432,19397600772698112,10367400924208858,19017159497311740,21266234186804152,29915992759907032⟩]
private theorem credit : claim92 p_22_16_0_0_0 mn introIndices startCap (flat92 56881130493524448) qs92 = true := by decide +kernel
private theorem amount : price p_22_16_0_0_0 lg 56881130493524448 ≤ 105794596978880151 := by decide +kernel
theorem cert : Cert p_22_16_0_0_0 vx1 105794596978880151 := approve _ lg mn tickets _ success 56881130493524448 qs92 credit amount
theorem total : totalFee p_22_16_0_0_0 105794596978880151 ≤ 109410336836503911 := by decide +kernel
end p_22_16_0_0_0_v
namespace p_23_17_1_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx42,
vx0,
![0,0,23379681530,0],
vx0,
![0,212773196392,0,1167536162],
vx43,
vx0,
![0,0,0,567606107],
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,42387269638,0],
vx0,
![13476148660323,646150985002,144837701842,0],
![2960339605172,21059293189,0,0],
![28076743826177,524086965396,0,209332993],
vx44] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx45
  | some i => match i.val with
    | 1 => ![720380497282,55813602989,13372966672,223248475]
    | 3 => ![1583343930282,70932431072,17830622612,166747935]
    | 4 => ![1176679563282,63898431064,15390068126,193535668]
    | 5 => ![1515229162174,101591067728,15341267168,477363290]
    | 7 => ![1515229162174,101591067728,15854077578,477363290]
    | 9 => ![1515229192623,101591067728,23178658213,477363290]
    | 10 => vx45
    | 12 => ![2761054264171,111727933039,22679469570,413686533]
    | 13 => vx45
    | 15 => ![2262257675171,117449967903,21243306908,410918720]
    | 16 => ![2785723220930,135678015076,28027031928,376909480]
    | 17 => ![2041644010171,102652682325,17045666748,452267033]
    | 18 => ![1515229162174,101591067728,15341267168,477363290]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt2,rt4,rt0,rt0,rt290,rt1,rt2,(112026836,2409925),rt0,rt0,rt0,rt0,rt18,rt0,rt0,rt0,(183549053,1421420),(67118482,4112436),rt1,rt1,rt659,rt660] [rt45,rt45,rt45,rt45,rt45,rt45,rt261,rt261,rt45,rt45,rt261,rt96,rt96,rt96,rt0,rt96,rt96,rt96,rt0,rt96,rt96,(154858079,1708071),(155258029,1703502),rt659,rt660],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt1,rt1,rt1,rt2,rt2,rt4,rt0,(142568251,1864392),rt1,rt0,rt0,rt9,rt0,rt9,rt4,rt1,rt2,rt0,rt11,(226762040,1126245),(82920199,3303718),rt3,rt2,rt661,rt662] [rt126,rt126,rt126,rt126,rt126,rt126,rt473,rt473,(151276924,1748978),rt4,rt9,rt97,rt97,rt97,rt16,rt97,rt97,rt97,rt9,rt97,rt97,rt663,rt663,rt661,rt662],
quote90 11901 63897646899 6659053393 170456489 1529890 152376851 1736414 [rt4,rt2,rt0,rt0,rt2,(207922710,1232664),rt4,(125619958,2134245),rt0,rt0,(144228607,1839381),rt2,rt4,rt1,rt4,rt2,rt0,rt1,rt3,(206398282,1241275),(75473772,3640307),(372465618,635994),(236988447,1068479),(144785822,1830988),(153182800,1727208)] [rt204,rt204,rt204,rt204,rt204,rt204,rt48,rt48,(126171093,2123660),(126171093,2123660),(98854569,2750245),rt309,rt309,rt309,(199369918,1290346),rt309,rt309,rt309,(199369918,1290346),rt309,rt309,(156639605,1687720),(156639605,1687720),(144785822,1830988),(153182800,1727208)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt1,rt2,rt1,rt1,rt2,rt4,rt67,rt9,rt9,rt115,rt4,rt1,rt9,rt1,rt2,rt0,rt1,rt0,rt112,rt90,rt1,rt1,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt4,rt13,rt13,rt13,rt4,rt13,rt13,rt113,rt113,rt28,rt30],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt4,rt0,rt0,rt3,rt0,rt2,rt1,rt291,rt1,rt0,rt115,rt1,rt3,rt2,rt0,rt2,rt1,rt1,rt2,rt112,rt90,(368825219,642848),(234672173,1081563),rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt4,rt13,rt13,rt113,(155108643,1705209),rt28,rt30],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt0,rt4,rt2,rt1,rt2,rt292,rt18,rt476,rt115,rt0,rt1,rt3,rt1,rt0,rt3,rt1,rt3,rt112,rt90,rt18,(242262412,1038687),rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt202,rt13,rt13,rt13,rt202,rt13,rt13,rt113,(160125479,1647901),rt28,rt30],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt1,rt0,rt2,rt0,rt1,rt67,rt3,rt476,rt115,rt2,rt0,rt1,rt3,rt1,rt0,rt4,rt2,rt112,rt90,rt3,rt596,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt113,rt113,rt28,rt30],
quote90 11901 111727063042 4192729172 208068458 1231841 0 0 [rt4,rt0,rt2,rt1,rt2,rt16,rt2,(157496258,1677935),rt0,rt4,(194852097,1327776),rt9,rt9,rt11,rt2,rt4,rt1,rt1,rt4,(242318905,1038368),(88608886,3081734),rt18,rt4,(146921319,1798820),(154643767,1710519)] [rt598,rt598,rt598,rt598,rt4,rt598,(109035811,2481262),(109035811,2481262),rt0,rt0,rt9,rt310,rt310,rt310,rt4,rt310,rt310,rt310,rt4,rt310,rt310,(157341316,1679705),(159783569,1651807),(146921319,1798820),(154643767,1710519)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt0,rt0,rt1,rt2,rt192,rt67,rt3,rt476,rt115,rt3,rt0,rt3,rt0,rt18,rt0,rt2,rt2,rt112,rt90,rt1,rt596,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt13,rt113,rt113,rt28,rt30],
quote90 11901 117449163699 3464524224 194892653 1327440 0 0 [rt0,rt1,rt4,rt0,rt3,rt9,rt4,(147522905,1791861),rt4,rt4,(159651197,1653319),rt2,rt0,rt9,rt0,rt9,rt2,rt1,rt4,(217341602,1179459),(79475422,3450431),rt3,rt1,(145436407,1821188),(153627888,1722123)] [rt477,rt477,rt477,rt477,rt477,rt477,(102131182,2655233),(102131182,2655233),rt4,rt11,(109425242,2471974),rt311,rt311,rt311,rt2,rt311,rt311,rt311,rt0,rt311,rt311,(158799896,1663043),(158799896,1663043),(145436407,1821188),(153627888,1722123)],
quote90 0 135677227319 0 250671290 991188 0 0 [rt3,rt4,rt3,rt2,rt0,rt2,rt2,(194632108,1329598),rt0,rt0,(196593028,1313353),rt4,rt0,rt0,rt1,rt3,rt1,rt0,rt2,(243554207,1031390),(89060600,3066084),rt3,(247286633,1010307),rt665,rt666] [rt127,rt127,rt127,rt127,rt127,rt127,rt307,rt307,rt597,rt597,rt4,rt98,rt98,rt98,rt1,rt98,rt98,rt98,rt2,rt98,rt98,rt667,rt667,rt665,rt666],
quote90 11901 102651815961 4910654996 156382190 1690661 0 0 [rt9,rt9,rt4,rt2,rt0,rt0,rt0,rt11,rt1,rt1,rt4,rt0,rt4,rt2,rt4,rt0,rt4,rt9,rt11,rt0,(75435769,3642110),rt2,rt1,(144779643,1831081),(153178573,1727256)] [rt11,rt11,rt11,rt11,rt11,rt11,(81950218,3343290),(81950218,3343290),(126042963,2126121),(126042963,2126121),(98754179,2753156),rt312,rt312,rt312,rt4,rt312,rt312,rt312,rt2,rt312,rt312,(155028008,1706130),(155924800,1695886),(144779643,1831081),(153178573,1727256)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt3,rt1,rt379,rt1,rt67,rt3,rt0,rt115,rt3,rt2,rt1,rt3,rt1,rt2,rt0,rt0,rt112,rt90,rt3,rt596,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt2,rt13,rt13,rt113,rt113,rt28,rt30],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt4,rt0,rt379,rt2,rt67,rt4,rt476,rt115,rt1,rt0,rt0,rt0,rt3,rt0,rt1,rt0,rt112,rt90,rt3,rt596,rt28,rt30] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt113,rt113,rt28,rt30]]
private theorem success : checkAll p_23_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595663146304242,33175546869628560,31188973975429092,43860214544643776,26861628679433440,39006440873875360,40285265858109504,46521434898441776⟩,⟨14595661924738042,27600036068577672,26663524345919756,36660219181508600,23672476419253648,33343879350943620,34034478112193824,40698201735633008⟩,⟨14595661392067882,23611450830037472,21383834003982596,29471907434903072,19747366915982144,27692542739821392,25990931964319748,32726517044980344⟩,⟨13089802272381184,21514750406274572,21383828798352156,27590954919756240,19747361710351704,25844822226321360,25990926758689308,31160096704312560⟩,⟨11431606296936528,20890870922524336,20462265247270168,26454848123195872,18998647219260976,25086540472584140,24938921384967692,29925907245008084⟩,⟨7804441042338051,20403040397181192,19333432433771164,25759350528404632,14766087247063080,23783193698211564,23572930998293732,28864366027421744⟩,⟨2287102979928144,16924069128519772,16039432979787400,24228974291623632,12637872789611396,22442427629883872,19876157416903516,26663512050135412⟩,⟨2287095810650212,13409825331491404,15031326987553826,22262713613909496,11039359948988080,19638598216190648,19876150247625584,25033906915302968⟩,⟨18289976976,9738007963003476,12482479727684980,20492134932937756,8100878511340727,17433132071287920,17026808195001312,23288938532135720⟩,⟨15738013584,8543160052386527,12482477175721588,19509352601188744,8100875959377335,16288067732827938,17026805643037920,22520576429603688⟩,⟨15634194902,8543159948567845,12482477071902906,19509352497370064,8100875855558653,16288067629009256,17026805539219238,22520576325785008⟩,⟨9916064580,7318437737817626,7717239122714568,18501997504959484,7638084119199187,15114373579719930,15355313325849174,21733002068321828⟩,⟨5805892856,7318433627645902,6836011974425227,14154439796178274,7274362189830576,14743134429457622,14110368358362950,21579140597989992⟩]
private theorem credit : claim92 p_23_17_1_0_0 mn introIndices startCap (flat92 48544286722666632) qs92 = true := by decide +kernel
private theorem amount : price p_23_17_1_0_0 lg 48544286722666632 ≤ 97457753208022588 := by decide +kernel
theorem cert : Cert p_23_17_1_0_0 vx1 97457753208022588 := approve _ lg mn tickets _ success 48544286722666632 qs92 credit amount
theorem total : totalFee p_23_17_1_0_0 97457753208022588 ≤ 100856086024843348 := by decide +kernel
end p_23_17_1_0_0_v
namespace p_23_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx42,
vx0,
![0,212773196392,16771672008,1167536162],
vx0,
vx0,
vx43,
vx0,
![0,0,8357962856,0],
![0,0,0,415973085],
vx0,
vx0,
vx0,
vx0,
![0,0,198738604280,0],
vx0,
![18314362831562,719380476152,0,0],
![28562637026388,306323893315,0,224910307],
vx0,
vx25] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx46
  | some i => match i.val with
    | 1 => ![720380497284,55813645788,13372966672,223248470]
    | 3 => ![1583343930284,70932431072,17830622612,180403083]
    | 4 => ![1244397792284,60976260628,14321424370,205865710]
    | 5 => vx46
    | 7 => ![1515229162174,101591266259,15854077729,477363290]
    | 9 => ![1515229165268,101591266259,23178658088,477363290]
    | 10 => ![1515229163370,101591266259,15341267168,477363290]
    | 12 => ![2602265497714,114967394509,24228634608,404714948]
    | 13 => vx46
    | 15 => ![2369151011824,112497677409,19697216548,416288368]
    | 16 => ![2785723217916,125770933138,28027031928,395606008]
    | 17 => ![1940681115184,103897891753,18089282306,446379195]
    | 18 => ![1515229163370,101591266259,15341267168,477363290]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt2,rt0,(184737638,1411573),rt2,rt290,rt0,rt0,(112026836,2409925),rt1,rt1,rt2,rt1,rt3,rt2,rt0,rt2,(183549053,1421420),(67118482,4112436),rt1,rt1,rt235,rt236] [rt45,rt45,rt45,rt45,rt45,rt45,rt261,rt261,rt45,rt45,rt261,rt96,rt96,rt96,rt2,rt96,rt96,rt96,rt2,rt96,rt96,(163950076,1604213),(164342661,1599728),rt235,rt236],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt0,rt1,rt0,rt0,rt1,rt4,rt2,(142568251,1864392),rt0,rt9,rt0,rt11,rt0,rt11,rt2,rt0,rt0,rt0,rt4,(226762040,1126245),(82920199,3303718),rt1,rt3,(153033365,1728915),(158382657,1667809)] [rt126,rt126,rt126,rt126,rt126,rt126,rt473,rt473,rt2,(151276924,1748978),rt9,rt97,rt97,rt97,rt11,rt97,rt97,rt97,rt9,rt97,rt97,(167395850,1564851),(167395850,1564851),(153033365,1728915),(158382657,1667809)],
quote90 11901 60975476534 6771481622 188439738 1380901 141796221 1876021 [rt1,rt2,rt4,rt0,rt0,(195639451,1321253),rt0,(118198822,2276774),rt0,rt0,(149007595,1774901),rt2,rt0,rt2,rt2,rt0,rt0,rt1,rt18,(209789281,1222120),(76713761,3581470),rt18,(249625693,997094),(152024326,1740441),(157692339,1675695)] [rt478,rt478,rt478,rt478,rt478,rt478,(81829893,3348199),(81829893,3348199),(130351748,2048413),(130351748,2048413),(102130097,2655264),rt194,rt194,rt194,(202645446,1263209),rt194,rt194,rt194,(202645446,1263209),rt194,rt194,(164992289,1592307),(164992289,1592307),(152024326,1740441),(157692339,1675695)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt1,rt4,rt0,rt2,rt2,rt11,rt67,rt4,rt9,rt115,rt9,rt1,rt16,rt1,rt4,rt0,rt1,rt2,rt112,rt90,rt3,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt11,rt13,rt13,rt13,rt11,rt13,rt13,rt99,rt99,rt24,rt23],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt0,rt0,rt1,rt2,rt4,rt594,rt291,rt2,rt0,rt115,rt1,rt3,rt1,rt1,rt1,rt0,rt3,rt2,rt112,rt90,rt18,(248416822,1003923),rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt202,rt13,rt13,rt99,(164193275,1601435),rt24,rt23],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt0,rt0,rt2,rt0,rt464,rt0,rt292,rt1,rt0,rt115,rt0,rt2,rt3,rt2,rt1,rt3,rt0,rt1,rt0,rt90,rt18,(256007060,972434),rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt202,rt13,rt13,rt13,rt202,rt13,rt13,rt99,(169210111,1544127),rt24,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt1,rt1,rt379,rt2,rt67,rt1,rt476,rt115,rt2,rt1,rt1,rt3,rt0,rt1,rt2,rt0,rt112,rt90,rt1,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt99,rt99,rt24,rt23],
quote90 11901 114966486167 4050666069 222280976 1151558 0 0 [rt0,rt1,rt1,rt0,rt0,rt2,rt0,(168254344,1555045),rt0,rt9,(183646107,1420616),rt4,rt9,rt9,rt11,rt1,rt0,rt0,rt2,rt0,(85701304,3190258),rt3,rt3,(153485515,1723750),(158691988,1664276)] [rt479,rt479,rt479,rt479,rt479,rt479,(116483717,2309714),(116483717,2309714),(160653496,1641870),rt4,rt9,rt313,rt313,rt313,rt11,rt313,rt313,rt313,rt11,rt313,rt313,(167501150,1563649),(169929273,1535912),(153485515,1723750),(158691988,1664276)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt3,rt1,rt3,rt1,rt0,rt1,rt67,rt3,rt0,rt115,rt1,rt4,rt3,rt0,rt18,rt4,rt0,rt0,rt0,rt90,rt3,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt202,rt13,rt13,rt13,rt0,rt13,rt13,rt99,rt99,rt24,rt23],
quote90 11901 112496803882 3701065462 180708339 1444955 0 0 [rt0,rt0,rt0,rt1,rt0,rt9,rt16,(136786168,1951489),rt16,rt4,(167194844,1567147),rt1,rt1,rt2,rt1,rt16,rt1,rt0,rt1,(222694305,1149223),(81432748,3364401),rt18,rt1,(152791536,1731677),(158217213,1669699)] [rt203,rt203,rt203,rt203,rt203,rt203,rt16,rt16,rt9,(146261942,1808752),(114595673,2348658),rt154,rt154,rt154,rt1,rt154,rt154,rt154,rt0,rt154,rt154,(166825562,1571366),(166825562,1571366),(152791536,1731677),(158217213,1669699)],
quote90 0 125770031663 0 250671290 991188 0 0 [rt3,rt0,rt3,rt2,rt3,rt0,rt0,(194632108,1329598),rt1,rt0,rt2,rt2,rt0,rt0,rt2,rt3,rt0,rt1,rt1,(243554207,1031390),(89060600,3066084),rt18,rt1,(154031666,1717511),(159065629,1660008)] [rt127,rt127,rt127,rt127,rt127,rt127,rt307,rt307,rt597,rt597,rt307,rt98,rt98,rt98,rt0,rt98,rt98,rt98,rt1,rt98,rt98,rt0,(172530915,1512703),(154031666,1717511),(159065629,1660008)],
quote90 11901 103896982850 4859761603 165956649 1581291 0 0 [rt2,rt4,rt4,rt0,rt2,rt0,rt0,(125619958,2134245),rt0,rt2,rt4,rt4,rt4,rt2,rt4,rt2,rt4,rt4,rt11,(201238628,1274864),(73587039,3738236),rt1,(250733096,990970),(151515986,1746248),rt23] [rt204,rt204,rt204,rt204,rt204,rt204,rt48,rt48,(119809920,2245831),(119809920,2245831),(93870615,2899438),rt314,rt314,rt314,rt0,rt314,rt314,rt314,rt4,rt314,rt314,(164473058,1598239),(165724237,1583946),(151515986,1746248),rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt0,rt3,rt4,rt0,rt192,rt67,rt3,rt476,rt115,rt1,rt1,rt3,rt3,rt3,rt1,rt1,rt3,rt112,rt90,rt3,rt599,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt202,rt13,rt13,rt13,rt0,rt13,rt13,rt99,rt99,rt24,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt0,rt0,rt0,rt2,rt67,rt0,rt0,rt115,rt2,rt0,rt0,rt2,rt1,rt0,rt2,rt4,rt112,rt90,rt3,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt39,rt39,rt10,rt10,rt39,rt13,rt13,rt13,rt2,rt13,rt13,rt13,rt0,rt13,rt13,rt99,rt99,rt24,rt23]]
private theorem success : checkAll p_23_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595782244563730,33175665967888048,31189093073688580,43860333642903264,26861747777692928,39006559972134848,40285384956368992,46521553996701264⟩,⟨14595781022987730,27600155166827360,26663643444169444,36660338279758288,23672595517503336,33343998449193308,34034597210443512,40698320833882696⟩,⟨14595780652640862,23611570090610452,21383953264555576,29472026695476052,19747486176555124,27692662000394372,25991051224892728,32726636305553324⟩,⟨13089908445790644,21514856579684032,21383934971761616,27591061093165700,19747467883761164,25844928399730820,25991032932098768,31160202877722020⟩,⟨11431699781956540,20890964407544352,20462358732290188,26454941608215892,18998740704281024,25086633957604160,24939014869987716,29926000730028104⟩,⟨9393358302409306,20403116676666180,18697972321021644,25759426807889620,14766163526548066,23783269977696564,23573007277778724,28864442306906728⟩,⟨5087688892093344,16039290864379146,16039485741659604,24229027053495836,11039419880138196,22442480391756068,19876210178775720,26663564812007616⟩,⟨2332769161743220,13409875158043458,15019970932970650,22262763440461556,11039409775540124,19638648042742732,19876200074177648,25033956741855036⟩,⟨542871115459141,9558567154021448,12482504514996198,20492159720248976,7894586602244633,17501367684758294,17026832982312528,23288963319446952⟩,⟨542870944866759,8452346610599336,12482504344403816,19509379769870976,7894586431652251,16322621369072210,17026832811720146,22520603598285920⟩,⟨542870843326665,8452346509059242,12482504242863722,19509379668330880,7894586330112157,16322621267532116,17026832710180052,22520603496745824⟩,⟨35330144549,7318463151897595,7717264536794540,18502022919039452,7638109533279156,15114398993799900,15355338739929148,21733027482401796⟩,⟨20187954340,7318448009707386,6836026356486711,14154454178239758,7274376571892060,14743148811519106,14110382740424434,21579154980051476⟩]
private theorem credit : claim92 p_23_1_1_0_0 mn introIndices startCap (flat92 48544414052665320) qs92 = true := by decide +kernel
private theorem amount : price p_23_1_1_0_0 lg 48544414052665320 ≤ 99608180799119292 := by decide +kernel
theorem cert : Cert p_23_1_1_0_0 vx1 99608180799119292 := approve _ lg mn tickets _ success 48544414052665320 qs92 credit amount
theorem total : totalFee p_23_1_1_0_0 99608180799119292 ≤ 103006513615940052 := by decide +kernel
end p_23_1_1_0_0_v
namespace p_23_23_7_0_0_v
private def lg : Ledger := ⟨vx1,vx40,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21483328443,0,353035080],
vx0,
![0,271202661968,10434023618,0],
vx0,
![0,0,14826337509,0],
![2253448317771,0,0,1396397158],
![0,0,146377902593,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,516246558942,0,785386990],
![10904696048192,0,0,0],
![34150575926838,62422134405,24357573512,0],
![0,413577766475,0,0],
![26577749408260,149254023416,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![891937904805,80409262315,13186268006,558645426]
  | some i => match i.val with
    | 1 => ![720380377541,55813539114,13372966966,223248513]
    | 3 => ![1569999553560,71712913103,18089274358,147285320]
    | 4 => ![1167781099250,64296752550,15530491498,176468653]
    | 5 => ![1169809003557,85458572037,15530491498,508904895]
    | 7 => ![1038170226939,82797343367,14262697578,533253315]
    | 9 => ![1236886273939,93717535448,20411970732,452382455]
    | 10 => ![834646798939,80345919999,13094769806,562986998]
    | 12 => ![2217658773939,94289113768,20650793946,445424095]
    | 13 => ![860211695939,80345919999,13094769806,562986998]
    | 15 => ![2082214459939,87180908072,17520850861,493145655]
    | 16 => ![3382778718657,122263087828,30564625586,276779495]
    | 17 => ![1326925083769,83337363995,15458308752,528311215]
    | 18 => ![892295258309,80345919999,13094769806,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt4,rt1,rt0,rt0,rt592,rt0,(92867766,2934182),rt0,(91385484,2985537),(56301713,4927727),rt0,rt0,rt0,rt18,rt1,rt2,rt0,rt0,(152791366,1731679),(55871302,4965709),(301321147,813164),(216962404,1181601),rt28,rt30] [rt117,rt117,rt117,rt117,rt117,rt117,(63296991,4368835),(63296991,4368835),rt117,rt117,(63296991,4368835),rt315,rt315,rt315,rt1,rt315,rt315,rt315,rt4,rt315,rt315,rt668,(143403214,1851814),rt28,rt30],
quote90 11901 71712127258 6358397347 238016711 1062670 179101666 1458266 [rt1,rt2,rt0,rt2,rt0,rt9,rt2,(125619902,2134246),rt1,rt9,(116260712,2313997),rt2,rt1,rt11,rt16,rt0,rt2,rt2,rt11,(195336134,1323766),(71428671,3856093),rt3,rt1,(145741819,1816587),(153836830,1719737)] [rt480,rt480,rt480,rt480,rt480,rt480,rt48,rt48,(166945104,1570000),(166945104,1570000),rt4,rt316,rt316,rt316,rt48,rt316,rt316,rt316,rt48,rt316,rt316,(129950292,2054460),(146633561,1803154),(145741819,1816587),(153836830,1719737)],
quote90 11901 64295969572 6643728238 204348513 1252854 153767181 1720532 [rt0,rt2,rt0,rt0,rt2,(178511318,1463157),rt2,(107850575,2509530),rt0,(142634132,1863399),(87875509,3107143),rt1,rt4,rt2,rt4,rt2,rt1,rt4,rt3,(175195007,1490632),(64063654,4314845),rt1,(219198181,1168972),(144544419,1834624),(153017648,1729094)] [rt16,rt16,rt16,rt16,rt16,rt16,rt669,rt669,(126185242,2123388),(126185242,2123388),(98793714,2752009),rt317,rt317,rt317,rt0,rt317,rt317,rt317,rt1,rt317,rt317,(128197701,2084738),(144880970,1829554),(144544419,1834624),(153017648,1729094)],
quote90 11901 85457682632 5717028804 142481501 1865698 0 0 [rt0,rt1,rt0,rt0,rt1,rt16,rt9,(107850575,2509530),rt11,rt9,(82555327,3318603),rt4,rt2,rt11,rt1,rt1,rt1,rt0,rt1,rt0,(62683243,4412056),rt3,rt4,(144319993,1838005),(152864110,1730848)] [rt16,rt16,rt16,rt16,rt16,rt16,rt669,rt669,(118545702,2270112),(118545702,2270112),(92812519,2936097),rt318,rt318,rt318,rt2,rt318,rt318,rt318,rt4,rt318,rt318,(128197701,2084738),(144880970,1829554),(144319993,1838005),(152864110,1730848)],
quote90 11901 82796493438 5720821289 130850361 2040902 0 0 [rt1,rt0,rt1,(250222688,993722),rt0,rt2,(200883006,1277811),(99046448,2744681),rt0,(118919831,2262926),(73265358,3755801),rt0,rt1,rt1,rt2,rt0,rt2,rt1,rt4,rt2,(60272804,4594679),(302770219,808071),(217884405,1176393),(143928106,1843908),(152596007,1733911)] [rt48,rt48,rt48,rt48,rt48,rt48,(68570597,4022024),(68570597,4022024),(105205728,2572611),(105205728,2572611),(82368305,3326233),rt319,rt319,rt319,rt1,rt319,rt319,rt319,rt0,rt319,rt319,(127329349,2101415),(144012618,1842635),(143928106,1843908),(152596007,1733911)],
quote90 11901 93716748950 5361782933 166024986 1580511 0 0 [rt4,rt0,rt1,rt4,rt4,rt2,rt0,rt4,rt1,(141682262,1877738),(87289071,3127460),rt0,rt0,rt4,rt4,rt1,rt3,rt0,rt3,(174778891,1494079),(63911492,4325561),(312785323,772870),rt1,(144519681,1834997),(153000724,1729287)] [rt481,rt481,rt481,rt481,rt481,rt481,(98134413,2771127),(98134413,2771127),(125343144,2139561),(125343144,2139561),(98134413,2771127),rt320,rt320,rt320,rt0,rt320,rt320,rt320,rt2,rt320,rt320,(130510348,2046024),(148224449,1783847),(144519681,1834997),(153000724,1729287)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt0,rt4,rt1,rt1,rt4,(130454294,2046868),(184433319,1414094),(90935839,3001115),rt0,(95606709,2844423),(58902369,4703057),rt0,rt0,rt1,rt3,rt1,rt1,rt1,rt0,(154636699,1710600),(56546086,4906162),rt3,rt128,rt28,(152181499,1738645)] [rt42,rt42,rt42,rt42,rt42,rt42,rt482,rt482,(84581128,3235958),(84581128,3235958),(66220769,4168329),rt321,rt321,rt321,(245009115,1023172),rt321,rt321,rt321,rt1,rt321,rt321,rt668,rt89,rt28,(152181499,1738645)],
quote90 11901 94288289066 4957496925 189456752 1372475 0 0 [rt0,rt2,rt4,rt0,rt0,rt4,rt0,(143408231,1851739),rt1,rt2,(156503791,1689272),rt11,rt4,rt16,rt4,rt2,rt1,rt0,rt11,rt4,(81870413,3346545),rt3,rt1,(147439429,1792814),(154998224,1706470)] [rt483,rt483,rt483,rt483,rt483,rt483,(99282600,2737833),(99282600,2737833),(189541507,1371773),rt4,rt9,rt322,rt322,rt322,rt2,rt322,rt322,rt322,rt9,rt322,rt322,(130826738,2041258),(148388027,1781978),(147439429,1792814),(154998224,1706470)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,rt1,rt0,(229732727,1109464),rt645,(134450059,1986679),(184433319,1414094),(90935839,3001115),(188642869,1379218),(98535106,2759508),(60706526,4560379),rt3,rt2,rt2,rt18,rt2,rt2,rt1,rt0,(155916864,1695976),(57014205,4864852),rt3,rt128,rt28,(152233566,1738051)] [rt42,rt42,rt42,rt42,rt42,rt42,rt482,rt482,(87171816,3131523),(87171816,3131523),(68249085,4042042),rt323,rt323,rt323,(247037432,1011714),rt323,rt323,rt323,rt0,rt323,rt323,rt668,rt89,rt28,(152233566,1738051)],
quote90 11901 87180040005 4910278625 160741680 1640862 0 0 [rt2,rt1,rt2,rt1,rt1,rt0,rt11,(121672516,2210059),rt0,rt11,rt2,rt0,rt0,rt4,rt2,rt2,rt0,rt2,rt0,rt1,(79390290,3454470),rt3,(221260730,1157321),rt28,(154722370,1709621)] [rt484,rt484,rt484,rt484,rt484,rt484,(84234797,3250087),(84234797,3250087),rt2,rt0,rt2,rt324,rt324,rt324,rt2,rt324,rt324,rt324,rt4,rt324,rt324,(128759710,2073944),(146244230,1809019),rt28,(154722370,1709621)],
quote90 0 122262301494 0 202924386 1260898 0 0 [rt18,rt0,rt3,rt0,rt3,rt1,rt1,rt0,rt0,rt1,rt0,rt3,rt2,rt1,rt3,rt0,rt1,rt4,rt0,rt0,(103204918,2624098),rt3,(234777595,1080967),(150907977,1753193),(157371177,1679364)] [rt600,rt600,rt0,rt600,rt600,rt600,rt2,rt2,rt2,rt0,(268389296,928913),rt325,rt325,rt325,rt1,rt325,rt325,rt325,rt0,rt325,rt325,(138495053,1925748),(155178322,1704413),(150907977,1753193),(157371177,1679364)],
quote90 11901 83336564903 5700122400 141819277 1875674 0 0 [rt4,rt0,rt11,rt2,rt2,rt11,rt2,(107349308,2521486),rt0,(151995997,1740764),(93643264,2907315),rt0,rt4,rt1,rt4,rt3,rt11,rt11,rt9,rt2,(65560194,4209457),rt1,rt1,(144787726,1830959),(153184102,1727193)] [rt485,rt485,rt485,rt485,rt485,rt485,(74318730,3698282),(74318730,3698282),(134467476,1986416),rt4,(105278090,2570885),rt326,rt326,rt326,rt0,rt326,rt326,rt326,rt1,rt326,rt326,(127505575,2098030),(144831530,1830299),(144787726,1830959),(153184102,1727193)],
quote90 11901 80344931026 6026267517 119771173 2246575 0 0 [rt0,rt2,rt0,(229732727,1109464),rt0,(139464715,1911141),(184433319,1414094),(90935839,3001115),rt0,(102210222,2652941),(62970729,4391810),rt0,rt0,rt1,rt0,rt4,rt0,rt1,rt1,(157523463,1677624),(57601690,4813009),rt1,rt128,rt28,(152298909,1737304)] [rt42,rt42,rt42,rt42,rt42,rt42,rt482,rt482,(90423109,3018879),(90423109,3018879),(70794608,3890716),rt327,rt327,rt327,rt2,rt327,rt327,rt327,rt4,rt327,rt327,rt668,rt89,rt28,(152298909,1737304)],
quote90 11901 80408404319 6023825439 119723205 2247497 0 0 [rt4,rt2,rt3,rt2,rt2,rt4,(185722032,1403417),(91571246,2979101),(195600412,1321576),(102169287,2654128),(62945509,4393586),rt18,rt2,rt0,rt3,rt0,rt2,rt0,rt2,(157505567,1677828),(57595147,4813586),(301017077,814233),(216768934,1182694),(143275183,1853743),(152298181,1737313)] [rt197,rt197,rt197,rt197,rt197,rt197,(63395457,4361901),(63395457,4361901),(90386894,3020134),(90386894,3020134),(70766254,3892264),rt328,rt328,rt328,(249554601,997496),rt328,rt328,rt328,rt1,rt328,rt328,(126550109,2116381),(143275338,1853741),(143275183,1853743),(152298181,1737313)]]
private theorem success : checkAll p_23_23_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353979708643544,26933863431967864,24947290537768396,37618531106983072,20619945241772744,32764757436214664,34043582420448796,40279751460781072⟩,⟨8353978771626344,21358352915465976,20421841192808056,30418536028396904,17430793266141950,27102196197831920,27792794959082124,34456518582521312⟩,⟨8353978477988026,17651642652087144,15142151089902740,23230224520823208,13505684001902288,21450859825741528,19749249050239872,26484834130900488⟩,⟨8353978323008680,15489395014759166,15142150934923394,21349277056327476,13505683846922942,19603144362892596,19749248895260528,24918418840883792⟩,⟨8353977850507612,14979721921418778,14387909061098468,20247445042199904,13137704408427998,18868476062466912,18722118264955196,23686681829184400⟩,⟨5678978728620956,14979719512162270,13633665250518102,19588977242845756,11277390860530962,18369915429999104,17461192473233476,22636272102134044⟩,⟨57490624164,13099454019054404,11360884328028708,18272033117845980,9744570185648834,17533933469076690,14674732940685508,20677236981018216⟩,⟨53665408228,9954373638061512,10041229136267192,16612709186916338,9082544562505104,15663756174879240,14674729115469572,19236072512086036⟩,⟨32537676336,8481096408772298,7243676200768804,12426928691590136,6818661358821247,13835007256098986,12494098353533002,17898402123162924⟩,⟨25385234691,7440467922453848,7243669048327159,11790939638434220,6818654206379602,12974098766568048,12494091201091356,17235290213711472⟩,⟨25242441354,7440467779660511,7243668905533822,11790939495640882,5716066799826844,12893617563688762,12494091058298020,17235290070918136⟩,⟨23563700740,6373829233696172,5684691233241257,11139056368668138,5637242192115389,11790378881270504,11321909861655906,16555606016242472⟩,⟨6183039282,6373811853034714,4765233318011249,11139038988006680,5029399470695625,11532430565010268,9794626605667592,16297657699982236⟩]
private theorem credit : claim92 p_23_23_7_0_0 mn introIndices startCap (flat92 42302589713068560) qs92 = true := by decide +kernel
private theorem amount : price p_23_23_7_0_0 lg 42302589713068560 ≤ 81838334883163800 := by decide +kernel
theorem cert : Cert p_23_23_7_0_0 vx1 81838334883163800 := approve _ lg mn tickets _ success 42302589713068560 qs92 credit amount
theorem total : totalFee p_23_23_7_0_0 81838334883163800 ≤ 85236667699984560 := by decide +kernel
end p_23_23_7_0_0_v
namespace p_23_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![112371998364,45634216425,0,418635165],
vx0,
![0,0,7229466942,1017208898],
vx0,
![0,206342097226,19157196828,0],
![2316465423959,0,0,0],
vx0,
vx0,
vx0,
![0,0,5955658976,0],
vx0,
vx0,
![0,0,29697867286,410358952],
vx0,
![0,0,162845183914,0],
![18314362831562,719380476152,0,0],
![19677684022,307048349714,0,226363021],
![28542959342367,0,0,0],
![26360447061981,155781334129,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![720380592706,55813538370,13372966862,223248507]
    | 3 => ![1560584211706,72263589580,18271770516,181531927]
    | 4 => ![1256845328987,60460282477,14124992376,210824148]
    | 5 => ![1219057047745,92504012049,14324132360,512602426]
    | 7 => ![1164446068086,92504012049,14324132524,512602530]
    | 9 => ![1314022419916,94142422026,16172214926,490658947]
    | 10 => vx29
    | 12 => ![2274053035745,106986787458,23018043026,442994327]
    | 13 => vx29
    | 15 => ![2036419380886,106704267313,19995566566,454792587]
    | 16 => ![2444653191361,119111755169,27767711586,434524867]
    | 17 => ![1673939578745,93821095957,15894275216,491748348]
    | 18 => vx29
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt1,rt1,rt588,rt0,(102766700,2636805),rt1,rt2,(92828060,2935558),rt4,rt2,rt2,rt1,rt3,rt0,rt1,rt2,(181864748,1435374),(66502582,4150783),rt3,(248376895,1004148),rt670,rt671] [rt68,rt68,rt68,rt68,rt68,rt68,(63624533,4345769),(63624533,4345769),(98662887,2755803),(98662887,2755803),(63624533,4345769),rt329,rt329,rt329,rt0,rt329,rt329,rt329,rt0,rt329,rt329,(163937049,1604361),(164166885,1601736),rt670,rt671],
quote90 11901 72262804922 6337210453 240417971 1049106 180908555 1443296 [rt2,rt2,rt0,rt0,rt2,rt4,rt0,(136786168,1951489),rt1,rt2,rt4,rt2,rt2,rt9,rt4,rt9,rt0,rt2,rt4,(223938044,1142197),(81887547,3345846),rt1,rt1,(152865477,1730832),(158267799,1669121)] [rt486,rt486,rt486,rt486,rt486,rt486,rt16,rt16,(161684468,1630093),rt4,(104265131,2595044),rt330,rt330,rt330,rt2,rt330,rt330,rt330,rt9,rt330,rt330,(167522230,1563408),(167522230,1563408),(152865477,1730832),(158267799,1669121)],
quote90 11901 60459499747 6791333427 185855106 1402314 139851350 1905317 [rt0,rt0,rt0,rt2,rt0,rt0,rt0,(107989100,2506226),rt4,rt0,(130687266,2043359),rt4,rt2,rt2,rt3,rt0,rt0,rt1,rt0,(208728291,1228113),(76325788,3599879),(391589196,599986),(249156196,999746),(151961250,1741161),(157649186,1676188)] [rt487,rt487,rt487,rt487,rt487,rt487,rt194,rt194,(138901782,1919621),(138901782,1919621),(89573307,3048321),rt331,rt331,rt331,(201620585,1271700),rt331,rt331,rt331,(201620585,1271700),rt331,rt331,(164681971,1595852),(164681971,1595852),(151961250,1741161),(157649186,1676188)],
quote90 11901 92503130820 5437162720 131413989 2032412 0 0 [rt1,rt2,rt4,rt2,rt1,rt16,rt4,rt488,rt9,rt4,(93961101,2896303),rt9,rt0,rt4,rt2,rt1,rt1,rt0,rt0,(182668714,1428713),(66796568,4132478),rt3,rt0,(150411997,1758859),(156589289,1688295)] [rt15,rt15,rt15,rt15,rt15,rt15,(64401122,4291081),(64401122,4291081),(99867147,2720883),(99867147,2720883),(64401122,4291081),rt332,rt332,rt332,rt11,rt332,rt332,rt332,rt4,rt332,rt332,rt99,rt99,(150411997,1758859),(156589289,1688295)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt2,rt0,rt3,rt2,rt2,rt672,rt488,rt0,rt601,rt602,rt1,(284639058,871798),rt2,rt2,rt0,rt0,rt3,rt0,rt112,rt90,(389591955,603746),rt1,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt166,rt166,rt239,rt239,rt166,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt99,rt99,rt24,rt23],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt2,rt2,rt1,rt0,rt1,rt0,rt4,(112306990,2403244),rt3,(163389960,1610611),(100662974,2697806),rt0,rt1,rt1,rt2,rt4,rt18,rt1,rt18,(187424124,1389315),(68535482,4024211),rt18,(249800523,996106),rt673,rt674] [rt94,rt94,rt94,rt94,rt94,rt94,(68994599,3995625),(68994599,3995625),(106990275,2530049),(106990275,2530049),(68994599,3995625),rt333,rt333,rt333,(181041877,1442191),rt333,rt333,rt333,(181041877,1442191),rt333,rt333,(164290234,1600327),(165107845,1590987),rt673,rt674],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt0,rt0,rt1,rt122,rt4,rt488,rt3,rt601,rt602,rt2,rt0,rt3,rt1,rt1,rt2,rt1,rt1,rt112,rt90,rt3,rt599,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt166,rt166,rt239,rt239,rt166,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt0,rt13,rt13,rt99,rt99,rt24,rt23],
quote90 11901 106985924233 4400649183 211174637 1214295 0 0 [rt0,rt0,rt2,rt2,rt2,rt9,rt0,(159847463,1651077),rt0,rt11,(168413892,1553222),rt9,rt4,rt11,rt11,rt1,rt2,rt2,rt16,rt1,(86114595,3173397),rt3,rt1,(153552707,1722982),(158737957,1663751)] [rt489,rt489,rt489,rt489,rt489,rt489,(110663568,2442440),(110663568,2442440),rt0,rt0,rt11,rt334,rt334,rt334,rt4,rt334,rt334,rt334,rt11,rt334,rt334,(167803842,1560191),(169796768,1537426),(153552707,1722982),(158737957,1663751)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt3,rt2,rt3,rt1,rt2,rt672,rt488,rt1,rt601,rt602,rt18,rt2,rt1,rt1,rt3,rt2,rt1,rt0,rt112,rt90,rt3,rt599,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt166,rt166,rt239,rt239,rt166,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt202,rt13,rt13,rt99,rt99,rt24,rt23],
quote90 11901 106703478935 3977774003 183445489 1422278 0 0 [rt0,rt0,rt2,rt0,rt0,rt2,rt4,(138858038,1920280),rt2,rt11,(151643703,1744789),rt1,rt1,rt9,rt1,rt9,rt2,rt1,rt2,(223598232,1144117),(81763287,3350916),rt3,(253762545,980323),(152845275,1731063),(158253978,1669279)] [rt490,rt490,rt490,rt490,rt490,rt490,(96132428,2829178),(96132428,2829178),rt4,rt9,rt11,rt335,rt335,rt335,rt2,rt335,rt335,rt335,rt1,rt335,rt335,(167726579,1561073),(167726579,1561073),(152845275,1731063),(158253978,1669279)],
quote90 3938 119110968443 38721329 254749572 976853 0 0 [rt3,rt1,rt18,rt2,rt3,rt1,rt2,(192831268,1344518),rt4,rt1,rt0,rt4,rt0,rt1,rt0,rt1,rt4,rt2,rt2,(244040589,1028643),(89238456,3059922),rt3,rt3,(154060582,1717181),(159085411,1659782)] [rt491,rt491,rt491,rt491,rt491,rt491,(123683136,2171443),(123683136,2171443),(191796066,1353095),(191796066,1353095),(123683136,2171443),rt48,rt48,rt48,rt2,rt48,rt48,rt48,rt1,rt48,rt48,(171052291,1524953),(173049966,1508403),(154060582,1717181),(159085411,1659782)],
quote90 11901 93820056817 5271633269 145818969 1815425 0 0 [rt11,rt16,rt11,rt2,rt1,(182692743,1428514),rt2,rt48,rt1,rt2,rt11,rt2,rt9,rt4,rt11,rt2,rt16,rt9,rt11,rt0,(75125922,3656812),rt4,(249512503,997733),(151766177,1743390),(157515730,1677712)] [rt492,rt492,rt492,rt492,rt492,rt492,(76414684,3595661),(76414684,3595661),(133986758,1993658),(133986758,1993658),(86403766,3161600),rt336,rt336,rt336,(198451044,1297959),rt336,rt336,rt336,rt0,rt336,rt336,(164202284,1601332),(164917475,1593162),(151766177,1743390),(157515730,1677712)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt2,rt3,rt1,rt2,rt672,rt488,rt3,rt601,rt602,rt3,rt2,rt3,rt1,rt3,rt1,rt1,rt2,rt112,rt90,rt3,rt599,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt166,rt166,rt239,rt239,rt166,rt13,rt13,rt13,rt0,rt13,rt13,rt13,rt202,rt13,rt13,rt99,rt99,rt24,rt23],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt4,rt1,rt0,rt0,rt0,rt122,rt672,rt488,rt0,rt601,rt602,rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt112,rt90,rt3,rt599,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt166,rt166,rt239,rt239,rt166,rt13,rt13,rt13,rt202,rt13,rt13,rt13,rt0,rt13,rt13,rt99,rt99,rt24,rt23]]
private theorem success : checkAll p_23_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228597610546442,29808481333870760,27821908439671292,40493149008885976,23494563143675640,35639375338117560,36918200322351704,43154369362683976⟩,⟨11228596819871442,24232970963711072,23296459241053156,33293154076642008,20305411314387048,29976814246077020,30667413007327224,37331136630766416⟩,⟨11228596654523592,20526260828622712,18016769266438304,26104842697358776,16380302178437854,24325478002277104,22623867226775472,29359452307436064⟩,⟨11228595909961014,18364012601711500,18016768521875728,24223894643279812,16380301433875276,22477761949844932,22623866482212892,27793036427836136⟩,⟨10843185400303368,17854339839684040,17262526979363730,23122062960465164,15984793014659724,21743093980732180,21596736183220480,26561299747449668⟩,⟨8068687414777835,17854339403285148,15718626473908002,22463597133968632,12676696867881686,21244535321121988,20326635927011848,25510891993256924⟩,⟨4289925815721380,14934128333488840,13532919636669420,21146656390571960,10721550255377748,20141167379092664,17056691571395892,23551860253744200⟩,⟨1274328412543698,12378520927091084,12632211817667936,19318643328412168,9354724610861212,17447583441068756,17056685235697548,21992407824148712⟩,⟨60803383602799,9159491661999126,10360624890791898,17930608602296764,6839492304904861,15561767264132006,14524810177554632,20477120374876768⟩,⟨60803103923525,8043087912577972,10360624611112624,17001775965377628,6839492025225587,14491549198044496,14524809897875358,19746775285710112⟩,⟨60802962782465,8043087771436912,10360624469971564,17001775824236568,6839491884084527,14491549056903436,14524809756734298,19746775144569052⟩,⟨13527038920,6898755781847988,6732493090677190,16049704224962216,6550196317647915,13394557392731494,13282675881286186,18998153281740996⟩,⟨7841922516,6898750096731584,5772525281127480,12671267535936546,6046109069759076,13085227821382544,11818626508964040,18857745260587508⟩]
private theorem credit : claim92 p_23_3_1_0_0 mn introIndices startCap (flat92 45177210414096592) qs92 = true := by decide +kernel
private theorem amount : price p_23_3_1_0_0 lg 45177210414096592 ≤ 94979188896560285 := by decide +kernel
theorem cert : Cert p_23_3_1_0_0 vx1 94979188896560285 := approve _ lg mn tickets _ success 45177210414096592 qs92 credit amount
theorem total : totalFee p_23_3_1_0_0 94979188896560285 ≤ 98377521713381045 := by decide +kernel
end p_23_3_1_0_0_v
namespace p_24_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,22812131332,709000306],
vx0,
![0,133034571072,0,0],
vx47,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,382895333,1056950536,0],
![7489289272633,553740246788,110603050459,2441335997],
![36392978937528,128824736677,54039964812,0],
![0,403440034493,0,0],
![26577749408261,183399244462,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![720380439627,55813567280,13372966825,223247706]
    | 3 => ![1423272071353,69078160550,20933277525,154519344]
    | 4 => ![1101703805627,67254605641,16573242337,161862852]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![2371143485213,116040268426,23670233685,388234813]
    | 10 => vx8
    | 12 => ![2914891628386,126886245517,24869743405,310794030]
    | 13 => vx8
    | 15 => ![2669482164676,123238305451,22783076365,340317638]
    | 16 => ![3324723215315,134245612052,29079446857,269949338]
    | 17 => ![2560957003315,117805936732,21234198865,364146273]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt0,rt1,rt0,rt1,rt0,rt119,rt2,rt2,rt120,rt0,rt3,rt0,rt4,rt1,rt2,rt3,rt2,rt493,rt494,rt3,rt675,rt337,rt338] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt58,rt58,rt58,rt205,rt58,rt58,rt58,rt205,rt58,rt495,(106978309,2530334),rt676,rt337,rt338],
quote90 11901 69077374201 6459767419 202924386 1260898 170456489 1529890 [rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt1,rt0,rt9,rt0,rt4,rt2,rt9,rt4,rt2,rt0,rt0,rt11,rt496,rt497,rt0,rt0,rt498,rt499] [rt69,rt69,rt69,rt69,rt69,rt69,rt155,rt155,rt339,rt339,rt4,rt53,rt53,rt53,rt0,rt53,rt53,rt53,rt0,rt53,rt53,(112156604,2406830),(149170279,1773043),rt498,rt499],
quote90 11901 67253820193 6529927239 202924386 1260898 164091444 1602598 [rt0,rt4,rt4,rt2,rt4,rt1,rt0,(173031791,1508554),rt2,rt0,rt4,rt2,rt2,rt1,rt1,rt2,rt0,rt1,rt3,(130763554,2042210),rt48,rt3,(221169533,1157836),rt677,(153176155,1727284)] [rt129,rt129,rt129,rt129,rt129,rt129,rt262,rt262,rt500,rt500,rt262,rt172,rt172,rt172,rt678,rt172,rt172,rt172,rt678,rt172,rt240,(109170279,2478055),(146183953,1809927),rt677,(153176155,1727284)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt2,rt0,rt1,rt0,rt0,rt16,rt20,rt9,rt11,rt0,rt11,rt0,rt16,rt2,rt0,rt4,rt2,rt2,rt57,rt50,rt0,rt1,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt4,rt0,rt0,rt1,rt2,rt0,rt3,rt20,rt2,rt1,rt27,rt0,rt1,rt0,rt0,rt2,rt1,rt3,rt4,rt57,rt50,rt3,rt1,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 116039453354 4468892763 217158036 1180496 0 0 [rt2,rt1,rt0,rt1,rt1,rt3,rt1,rt501,rt1,rt1,rt502,rt1,rt18,rt3,rt2,rt0,rt1,(320456170,745909),rt3,rt503,rt504,(262507704,949585),rt0,rt505,rt506] [rt70,rt70,rt70,rt70,rt70,rt70,rt131,rt131,rt206,rt206,rt131,rt54,rt54,rt54,rt207,rt54,rt54,rt54,rt207,rt54,rt54,(107371425,2520958),(147812883,1788548),rt505,rt506],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt4,rt2,rt0,rt2,rt25,rt2,rt20,rt18,rt0,rt27,rt2,rt3,rt3,rt3,rt0,rt0,rt3,rt4,rt57,rt50,rt3,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 126885362616 3527970358 202924386 1260898 0 0 [rt1,rt0,rt1,rt0,rt1,rt1,rt2,rt0,rt0,rt9,rt0,rt11,rt4,rt16,rt9,rt1,rt2,rt2,rt11,(140565600,1894558),(91461296,2982911),rt2,rt0,rt679,rt680] [rt208,rt208,rt208,rt208,rt208,rt208,rt507,rt507,(163591085,1608313),(163591085,1608313),rt507,rt156,rt156,rt156,rt0,rt156,rt156,rt156,rt0,rt156,rt156,(111620790,2419610),(148634465,1779163),rt679,rt680],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt3,rt2,rt3,rt1,rt25,rt301,rt20,rt1,rt0,rt27,rt1,rt3,rt0,rt0,rt3,rt0,rt1,rt0,rt57,rt50,rt3,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 123237468826 3188055447 170456489 1529890 0 0 [rt0,rt0,rt0,rt0,rt1,rt1,rt16,(183386513,1422766),rt4,rt16,rt2,rt0,rt0,rt11,rt4,rt9,rt4,rt2,rt2,(134848705,1980674),rt48,rt2,(222714694,1149108),rt677,rt30] [rt129,rt129,rt129,rt129,rt129,rt129,rt262,rt262,rt500,rt500,rt262,rt240,rt240,rt240,rt4,rt240,rt240,rt240,rt0,rt240,rt240,(110191566,2453697),(147205241,1795489),rt677,rt30],
quote90 0 134244731917 0 202924386 1260898 0 0 [rt1,rt1,rt1,rt1,rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt3,rt0,rt0,rt4,rt0,rt3,rt4,rt508,rt509,rt3,rt0,rt510,rt511] [rt71,rt71,rt71,rt71,rt71,rt71,rt132,rt132,rt227,rt227,rt132,rt55,rt55,rt55,rt241,rt55,rt55,rt55,rt1,rt55,rt55,(114504149,2350841),(151517823,1746227),rt510,rt511],
quote90 11901 117805115312 4291297999 194809089 1328132 0 0 [rt11,rt4,rt11,rt1,rt1,rt1,rt0,rt0,rt1,rt1,rt9,rt1,rt16,rt1,rt4,rt4,rt9,rt4,rt4,(130605204,2044595),(84980399,3219669),rt3,(221109639,1158174),rt681,rt682] [rt209,rt209,rt209,rt209,rt209,rt209,rt512,rt512,rt683,rt683,rt512,rt157,rt157,rt157,rt684,rt157,rt157,rt157,rt684,rt157,rt157,(108063201,2504459),(146144366,1810523),rt681,rt682],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt2,rt1,rt0,rt25,rt3,rt20,rt0,rt1,rt27,rt1,rt3,rt1,rt3,rt3,rt2,rt3,rt4,rt57,rt50,rt1,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt0,rt1,rt1,rt25,rt1,rt20,rt2,rt2,rt27,rt2,rt1,rt0,rt1,rt1,rt0,rt1,rt1,rt57,rt50,rt3,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30]]
private theorem success : checkAll p_24_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484786131491292,48064669854815608,46078096960616152,58749337529830816,41750751664620496,53895563859062416,55174388843296544,61410557883628832⟩,⟨29484785856670796,42489160000510424,41552648277852512,51549343113441360,38561600351186400,48233003282876376,48923602044126584,55587325667565768⟩,⟨28628326932136228,36418864914185040,36272957955443392,44361031386363864,34636490867442948,42581666691282192,40880055915780552,47615640996441152⟩,⟨23592788326400408,34607097592430712,36272943652770184,42480069774174272,33465203298735116,40733937080739392,40880041613107344,46049211558730600⟩,⟨21980757550391236,33820347394652852,34864023683762932,41123762866972608,31945670011111828,39757986517941216,39628385588775480,44790653540872680⟩,⟨19191217985450384,32852475100751136,33253614965411612,40210835481252776,27299950281785152,37356220823499568,37973887904698440,43655065322855424⟩,⟨15636911851491776,28462648215903276,29235767394696644,38108426938954832,22928248419573472,35437443044245892,33585723535523096,40973740623792072⟩,⟨11728554874217896,25383275452530432,28384468657255028,35978161197670080,22928248256513880,32383224403831044,33585723372463504,39199927500145760⟩,⟨1304003715572603,11543282862022824,25053282946304328,33859181094298880,13470451825533620,25676953168269648,30223274924040696,37071698766493264⟩,⟨1304003456036955,10286929332984082,25053282686768680,32778702534395804,13470451565997972,24179222682631416,30223274664505048,36231401102975712⟩,⟨1304003199251339,10286929076198466,25053282429983064,32778702277610188,13470451309212356,24179222425845800,30223274407719432,36231400846190096⟩,⟨24732038400,8999166539398283,13199690746568650,31671211584174056,13470450873652844,22644048508531148,26670116888183104,35370095571549120⟩,⟨24625936528,8999166433296411,13199690640466778,22198832447826664,12829001903664568,21994292118184852,26028667918194824,35193958132715104⟩]
private theorem credit : claim92 p_24_16_0_0_0 mn introIndices startCap (flat92 63433398063748176) qs92 = true := by decide +kernel
private theorem amount : price p_24_16_0_0_0 lg 63433398063748176 ≤ 111316732559561953 := by decide +kernel
theorem cert : Cert p_24_16_0_0_0 vx1 111316732559561953 := approve _ lg mn tickets _ success 63433398063748176 qs92 credit amount
theorem total : totalFee p_24_16_0_0_0 111316732559561953 ≤ 114932472417185713 := by decide +kernel
end p_24_16_0_0_0_v
namespace p_24_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx9,
![0,0,2140269307,0],
vx0,
![1601678042976,133034571072,20514579151,709000306],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,382895333,340352188,0],
![3814075801913,457494691362,99149995047,2776748007],
![9167275903816,141099841776,53871065132,0],
![28062119596193,670809729280,0,0],
vx41] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![720380439627,55813541865,13372966673,223247336]
    | 3 => ![1423272071353,70675466467,20933277144,150133722]
    | 4 => ![1061133623149,69070655199,17213465862,167802231]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2371143488916,116040280529,23670233604,386759843]
    | 10 => vx4
    | 12 => ![2893785772315,132137427064,26687928896,313307822]
    | 13 => vx4
    | 15 => ![2687033037315,123907199122,22529224879,337932258]
    | 16 => ![3324723215315,137418348438,29079447124,269949338]
    | 17 => ![2560957369605,117805955638,21234202824,360075423]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt119,rt0,rt1,rt120,rt2,rt1,rt0,rt2,rt2,rt3,rt0,rt1,rt493,rt494,(179884521,1451780),(205067120,1248794),rt242,rt243] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt58,rt58,rt58,rt205,rt58,rt58,rt58,rt205,rt58,rt495,(98515783,2760068),rt603,rt242,rt243],
quote90 11901 70674664735 6398312910 250671290 991188 175697534 1486468 [rt1,rt0,rt0,rt4,rt1,rt0,rt2,rt0,rt2,rt9,rt2,rt11,rt0,rt16,rt9,rt2,rt0,rt4,rt4,rt496,rt497,rt0,(212901639,1204539),rt685,rt686] [rt69,rt69,rt69,rt69,rt69,rt69,rt155,rt155,rt339,rt339,rt4,rt53,rt53,rt53,rt0,rt53,rt53,rt53,rt2,rt53,rt53,(103821244,2606226),(140719234,1892244),rt685,rt686],
quote90 11901 69069869986 6460056138 226492917 1127765 170430296 1530189 [rt1,rt0,rt0,rt0,rt0,rt0,rt0,(177477791,1471719),rt0,rt1,rt1,rt2,rt2,rt2,rt0,rt2,rt2,rt1,rt3,(132517592,2015788),(86224726,3168904),(187375908,1389715),(209046912,1226314),(136204268,1960254),(147843567,1788198)] [rt133,rt133,rt133,rt133,rt133,rt133,rt263,rt263,rt513,rt513,rt263,rt100,rt100,rt100,rt514,rt100,rt100,rt100,rt514,rt100,rt100,(101273428,2680105),(138171418,1930623),(136204268,1960254),(147843567,1788198)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt1,rt2,rt2,rt2,rt0,rt9,rt20,rt2,rt9,rt0,rt9,rt1,rt11,rt1,rt2,rt0,rt0,rt4,rt57,rt50,rt0,rt0,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt4,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt1,rt0,rt1,rt1,rt1,rt25,rt1,rt20,rt1,rt0,rt27,rt0,rt18,rt1,rt2,rt2,rt0,rt3,rt0,rt57,rt50,rt244,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 116039453354 4468892763 217158036 1180496 0 0 [rt1,rt0,rt0,rt0,rt0,rt3,rt0,rt501,rt3,rt0,rt502,rt0,rt18,rt1,rt1,rt0,rt3,rt3,rt1,rt503,rt504,(181708921,1436665),(210847962,1216140),rt687,rt688] [rt70,rt70,rt70,rt70,rt70,rt70,rt131,rt131,rt206,rt206,rt131,rt54,rt54,rt54,rt207,rt54,rt54,rt54,rt207,rt54,rt54,(98873971,2749682),(139361838,1912691),rt687,rt688],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt0,rt2,rt0,rt0,rt1,rt20,rt18,rt0,rt27,rt1,rt3,rt3,rt3,rt1,rt2,rt3,rt1,rt57,rt50,rt244,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 132136588700 3297680753 244843310 1024108 0 0 [rt2,rt0,rt0,rt1,rt2,rt0,rt1,rt1,rt2,rt9,rt2,rt16,rt2,rt9,rt4,rt0,rt2,rt2,rt2,(145546930,1819523),(91074823,2996300),rt2,rt1,(136992793,1948377),(148383025,1782036)] [rt515,rt515,rt515,rt515,rt515,rt515,(127210661,2103694),(127210661,2103694),(162573532,1619937),rt2,(127210661,2103694),rt340,rt340,rt340,rt2,rt340,rt340,rt340,rt0,rt340,rt340,(104530763,2588709),(141428752,1881556),(136992793,1948377),(148383025,1782036)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt2,rt3,rt1,rt25,rt301,rt20,rt1,rt1,rt27,rt18,rt3,rt2,rt0,rt1,rt2,rt3,rt0,rt57,rt50,rt244,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 123906382743 3156105885 206690064 1239627 0 0 [rt1,rt0,rt3,rt1,rt2,rt0,rt11,rt689,rt4,rt9,rt0,rt0,rt0,rt4,rt0,rt2,rt2,rt1,rt2,rt604,rt605,(188653681,1379129),(209665570,1222819),rt690,rt691] [rt80,rt80,rt80,rt80,rt80,rt80,rt167,rt167,rt4,rt341,rt167,rt63,rt63,rt63,rt0,rt63,rt63,rt63,rt0,rt63,rt63,(101682335,2668248),(138580325,1924463),rt690,rt691],
quote90 0 137417559578 0 202924386 1260898 0 0 [rt1,rt0,rt1,rt1,rt3,rt2,rt0,(227111308,1124272),rt0,rt0,(268386570,928922),rt0,rt3,rt0,rt0,rt0,rt1,rt3,rt1,rt508,rt509,(202673163,1262980),rt1,rt692,rt693] [rt71,rt71,rt71,rt71,rt71,rt71,rt132,rt132,rt227,rt227,rt132,rt55,rt55,rt55,rt1,rt55,rt55,rt55,rt241,rt55,rt55,(106168789,2549641),(143066779,1856882),rt692,rt693],
quote90 11901 117805120153 4291297801 194809125 1328132 0 0 [rt4,rt11,rt9,rt1,rt0,rt0,rt1,(172630445,1511879),rt2,rt1,rt4,rt1,rt4,rt2,rt9,rt0,rt11,rt9,rt4,(130605215,2044595),(84980406,3219668),(185881936,1402092),rt1,rt694,(147705166,1789779)] [rt211,rt211,rt211,rt211,rt211,rt211,rt516,rt516,rt695,rt695,rt516,rt158,rt158,rt158,rt696,rt158,rt158,rt158,rt696,rt158,rt158,(99504285,2731405),(137693324,1937824),rt694,(147705166,1789779)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt3,rt1,rt4,rt1,rt0,rt25,rt1,rt20,rt4,rt2,rt27,rt3,rt1,rt3,rt3,rt1,rt0,rt3,rt1,rt57,rt50,rt244,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt0,rt0,rt0,rt1,rt25,rt2,rt20,rt0,rt2,rt27,rt2,rt3,rt2,rt2,rt0,rt2,rt0,rt0,rt57,rt50,rt244,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32]]
private theorem success : checkAll p_24_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484736792619308,48064620515943624,46078047621744168,58749288190958832,41750702325748512,53895514520190432,55174339504424560,61410508544756848⟩,⟨29484736614115612,42489110757955240,41552599035297328,51549293870886176,38561551108631216,48232954040321192,48923552801571400,55587276425010584⟩,⟨28628278102723152,36418816084771968,36272909126030312,44360982556950784,34636442038029868,42581617861869112,40880007086367472,47615592167028072⟩,⟨23592750399013156,34607059665043448,36272905725382912,42480031846787000,33465165371347848,40733899153352120,40880003685720072,46049173631343328⟩,⟨21980730185148828,33820320029410464,34863996318520532,41123735501730200,31945642645869416,39757959152698808,39628358223533072,44790626175630272⟩,⟨19822083857762900,32852443738246128,33001224708979592,40210804118747768,27299918919280144,37356189460994560,37973856542193432,43655033960350416⟩,⟨15636894092613496,28462630457025000,29235749635818372,38108409180076560,22928230660695208,35370515222655520,33585705776644824,40973722864913800⟩,⟨12323962162541394,25383256281972572,28235592871976832,35978142027112224,22928229085956032,32383205233273192,33585704201905648,39199908329587904⟩,⟨9026572488,11974377309018700,25053266288957640,33859164436952192,13470435168186932,25676936510922960,30223258266694012,37071682109146576⟩,⟨8637798600,10505129278226872,25053265900183752,32778685747810876,13470434779413044,24179205896046488,30223257877920124,36231384316390784⟩,⟨8372389416,10505129012817688,25053265634774568,32778685482401692,13470434514003860,24179205630637304,30223257612510940,36231384050981600⟩,⟨7921538804,8999149728898687,13199673936069054,31671194773674460,13470434063153248,22644031698031552,26670100077683508,35370078761049524⟩,⟨7819118580,8999149626478463,13199673833648830,22198815641008716,12828985096846620,21994275311366904,26028651111376876,35193941325897156⟩]
private theorem credit : claim92 p_24_16_16_0_0 mn introIndices startCap (flat92 63433341730918768) qs92 = true := by decide +kernel
private theorem amount : price p_24_16_16_0_0 lg 63433341730918768 ≤ 109321433598111090 := by decide +kernel
theorem cert : Cert p_24_16_16_0_0 vx1 109321433598111090 := approve _ lg mn tickets _ success 63433341730918768 qs92 credit amount
theorem total : totalFee p_24_16_16_0_0 109321433598111090 ≤ 112937173455734850 := by decide +kernel
end p_24_16_16_0_0_v
namespace p_24_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,76886018778,157282875,0],
vx0,
![0,0,17195399998,903306918],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,142995916052,165089576686,1342594886],
![12623713978328,574361906611,0,0],
![2810003780093,3117044104,0,0],
![28653708534786,421549938605,0,0],
![26707074473191,183910904676,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![720380439627,55813533913,13372966825,223247281]
    | 3 => vx48
    | 4 => vx30
    | 5 => vx10
    | 7 => vx10
    | 9 => ![2266483883566,121020773204,23807943805,406010626]
    | 10 => vx10
    | 12 => ![3029472208936,130320877421,26792485158,353388532]
    | 13 => vx10
    | 15 => ![2576501081315,125218759114,24127938345,383045512]
    | 16 => ![3057293954686,149706779673,35339167935,351567912]
    | 17 => ![2481605511315,126031944044,24573778045,389259272]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt0,rt2,rt2,rt2,rt0,rt119,rt2,rt0,rt120,rt4,rt380,rt2,rt2,rt0,rt0,(199170158,1292001),rt3,rt264,rt265,rt1,rt517,rt134,rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt40,rt40,rt40,rt36,rt40,rt40,rt40,rt36,rt40,rt266,(139532787,1910116),(139834561,1905570),rt134,rt173],
quote90 11901 70282606357 6413397050 250671290 991188 174411109 1497126 [rt4,rt4,rt1,rt1,rt0,rt1,rt1,rt2,rt2,rt4,rt0,rt11,rt0,rt9,rt11,rt0,rt2,rt2,rt4,rt381,rt382,rt0,rt2,rt174,rt175] [rt59,rt59,rt59,rt59,rt59,rt59,rt84,rt84,rt4,rt2,rt84,rt51,rt51,rt51,rt4,rt51,rt51,rt51,rt4,rt51,rt383,rt518,rt518,rt174,rt175],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt176,rt0,rt2,rt0,rt1,rt0,rt1,rt4,rt0,rt0,rt4,rt3,rt267,rt268,rt3,rt519,rt177,rt178] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt41,rt41,rt41,rt43,rt41,rt41,rt41,rt43,rt41,rt269,rt520,rt520,rt177,rt178],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt4,rt2,rt0,(249322298,998808),rt2,rt9,rt20,rt11,rt11,rt27,rt4,rt0,rt11,rt0,rt2,rt2,rt0,rt0,rt44,rt46,rt0,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt1,rt2,rt1,rt2,rt25,rt3,rt20,rt0,rt0,rt27,rt2,rt1,rt4,rt0,rt0,rt1,rt140,rt3,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 121019972268 4269676024 218421433 1173359 0 0 [rt1,rt4,rt4,rt0,rt0,rt3,rt1,rt606,rt3,rt2,rt607,rt1,rt697,rt3,rt1,rt0,rt3,(197609676,1304930),rt3,rt608,rt609,rt1,rt1,rt245,rt246] [rt81,rt81,rt81,rt81,rt81,rt81,rt93,rt93,rt247,rt247,rt93,rt16,rt16,rt16,rt93,rt16,rt16,rt16,rt93,rt16,rt610,(139336273,1913076),(143749782,1846594),rt245,rt246],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt2,rt2,rt1,rt25,rt0,rt20,rt3,rt3,rt27,rt0,rt82,rt3,rt3,rt0,rt0,rt0,rt1,rt44,rt46,rt1,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 130320067861 3377343266 245802546 1018690 0 0 [rt4,rt0,rt0,rt0,rt0,rt0,rt0,rt1,rt4,rt4,rt0,rt11,rt9,rt4,rt2,rt0,rt0,rt4,rt11,rt698,rt699,rt0,rt2,rt342,rt343] [rt101,rt101,rt101,rt101,rt101,rt101,rt141,rt141,rt611,rt611,rt141,rt86,rt86,rt86,rt141,rt86,rt86,rt86,rt141,rt86,rt700,(145793988,1815801),(145793988,1815801),rt342,rt343],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt4,rt1,rt1,rt25,rt3,rt20,rt4,rt0,rt27,rt3,rt82,rt0,rt0,rt3,rt0,rt2,rt1,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 125217972627 3093459973 202924386 1260898 0 0 [rt0,rt0,rt1,rt0,rt0,rt0,rt9,rt521,rt0,rt4,rt1,rt1,rt1,rt2,rt1,rt16,rt0,rt0,rt0,rt384,rt385,rt0,rt612,rt179,rt212] [rt61,rt61,rt61,rt61,rt61,rt61,rt73,rt73,rt228,rt4,rt73,rt52,rt52,rt52,rt73,rt52,rt52,rt52,rt73,rt52,rt386,(142146998,1870737),(143968956,1843292),rt179,rt212],
quote90 0 149705950134 0 250671290 991188 0 0 [rt3,rt0,rt3,rt0,rt18,rt0,rt4,rt1,rt0,rt0,rt1,rt0,(280070382,887856),rt2,rt2,rt0,rt0,rt1,rt0,(154291562,1714542),(64740505,4267181),rt3,(229436201,1111139),rt701,rt702] [rt137,rt137,rt137,rt137,rt137,rt137,rt168,rt168,rt0,rt0,rt168,rt116,rt116,rt116,rt168,rt116,rt116,rt116,rt168,rt116,(131337611,2033563),(146506033,1805075),(151647880,1744741),rt701,rt702],
quote90 11901 126031138730 3955077810 225447432 1133671 0 0 [rt4,rt9,rt4,rt1,rt2,rt1,rt2,(195821940,1319741),rt2,rt2,rt9,rt2,rt11,rt1,rt9,rt0,rt4,rt4,rt2,(124797343,2150044),(54199077,5124333),rt0,(218280356,1174156),rt703,rt704] [rt213,rt213,rt213,rt213,rt213,rt213,rt248,rt248,rt705,rt705,rt248,rt180,rt180,rt180,rt248,rt180,rt180,rt180,rt248,rt180,(109952452,2459400),(141286641,1883697),(144274326,1838692),rt703,rt704],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt2,rt3,rt0,rt0,rt3,rt20,rt2,rt2,rt27,rt3,rt1,rt3,rt18,rt1,rt2,rt140,rt1,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt2,rt2,rt2,rt25,rt0,rt20,rt2,rt0,rt27,rt2,rt82,rt1,rt4,rt2,rt2,rt0,rt0,rt44,rt46,rt1,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21]]
private theorem success : checkAll p_24_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484841352121868,48064725075446184,46078152181246728,58749392750461392,41750806885251072,53895619079692992,55174444063927120,61410613104259408⟩,⟨29484836011932732,42489210155772360,41552698433114448,51549393268703296,38561650506448336,48233053438138312,48923652199388520,55587375822827704⟩,⟨28628377454264280,36418915436313096,36273008477571440,44361081908491912,34636541389570996,42581717213410240,40880106437908600,47615691518569200⟩,⟨23592830726132716,34607139992163016,36272986052502480,42480112173906568,33465245698467416,40733979480471688,40880084012839640,46049253958462896⟩,⟨21980792126534188,33820381970795824,34864058259905892,41123797443115560,31945704587254780,39758021094084176,39628420164918432,44790688117015632⟩,⟨19864110077268856,33230302337804356,32984504294929468,40210868457142248,27299983257674616,37240009411338688,37973920880587904,43655098298744896⟩,⟨15636932386543416,28030903881054484,29235787929748280,38216388691481840,22928268954625100,35370553516585208,33585744070574732,40973761158843728⟩,⟨13102193975546724,25055194264406208,28041083700927048,36060206313705568,22928268111717248,32383244259034252,33585743227666880,39199947355349152⟩,⟨44266888864,11974412549335076,25053301529274012,33859199677268720,13470470408503308,25676971751239336,30223293507010372,37071717349462944⟩,⟨43411021224,10505164051449496,25053300673406372,32778720521033628,13470469552635668,24179240669269112,30223292651142732,36231419089613400⟩,⟨43203893752,10505163844322024,25053300466278900,32778720313906156,13470469345508196,24179240462141640,30223292444015260,36231418882485928⟩,⟨40217707164,8999182025067047,13199706232237414,31671227069842940,13470466359321608,22644063994199912,26670132373851868,35370111057217880⟩,⟨40111553288,8999181918913171,13199706126083538,22198847933443424,12829017389281328,21994307603801612,26028683403811584,35193973618331864⟩]
private theorem credit : claim92 p_24_24_8_0_0 mn introIndices startCap (flat92 63433444598584464) qs92 = true := by decide +kernel
private theorem amount : price p_24_24_8_0_0 lg 63433444598584464 ≤ 106699186914126824 := by decide +kernel
theorem cert : Cert p_24_24_8_0_0 vx1 106699186914126824 := approve _ lg mn tickets _ success 63433444598584464 qs92 credit amount
theorem total : totalFee p_24_24_8_0_0 106699186914126824 ≤ 110314926771750584 := by decide +kernel
end p_24_24_8_0_0_v
namespace p_24_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx9,
![0,0,17195399998,903306918],
![0,76886018778,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,142995916052,165089576686,218244938],
![15884143178054,619699326256,0,1124349948],
![28203283115153,0,0,0],
![0,379329563063,0,0],
![26707074473190,183910904676,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx31
  | some i => match i.val with
    | 1 => vx49
    | 3 => vx50
    | 4 => vx30
    | 5 => ![2144254643553,114491241601,16953919116,429532575]
    | 7 => vx31
    | 9 => ![2266483883566,121020813380,23807943860,406010626]
    | 10 => ![2144254643553,114491241601,16953919118,429532575]
    | 12 => ![3029472208936,130320860309,26792485158,353388532]
    | 13 => vx31
    | 15 => vx51
    | 16 => ![3239208410427,139457395469,31081090253,339657232]
    | 17 => ![2481605511316,126031944044,24573778099,389259272]
    | 18 => vx31
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt0,rt1,rt2,rt1,rt2,rt119,rt0,rt1,rt120,rt1,rt380,rt0,rt1,rt0,rt4,(199170158,1292001),rt1,rt264,rt265,rt1,rt517,rt134,rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt40,rt40,rt40,rt36,rt40,rt40,rt40,rt36,rt40,rt266,rt134,rt706,rt134,rt173],
quote90 11901 70282606357 6413397050 202924386 1260898 174411109 1497126 [rt2,rt1,rt2,rt1,rt0,rt4,rt0,rt2,rt2,rt4,rt0,rt2,rt1,rt4,rt2,rt0,rt1,rt2,rt4,rt381,rt382,rt0,rt4,rt174,rt175] [rt59,rt59,rt59,rt59,rt59,rt59,rt84,rt84,rt2,rt387,rt4,rt51,rt51,rt51,rt84,rt51,rt51,rt51,rt84,rt51,rt383,rt707,rt708,rt174,rt175],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt4,rt0,rt2,rt0,rt4,rt2,rt1,rt176,rt4,rt4,rt0,rt1,rt1,rt2,rt0,rt0,rt0,rt2,rt3,rt267,rt268,rt3,rt519,rt177,rt178] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt41,rt41,rt41,rt43,rt41,rt41,rt41,rt43,rt41,rt269,rt344,rt344,rt177,rt178],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt4,rt0,rt0,rt4,rt0,rt0,rt9,rt20,rt9,rt11,rt27,rt4,rt0,rt9,rt0,rt1,rt0,rt0,rt2,rt44,rt46,rt2,rt1,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt2,rt2,rt3,rt0,rt25,rt1,rt20,rt0,rt0,rt27,rt2,rt82,rt1,rt1,rt0,rt1,rt140,rt1,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 121019972268 4269676024 218421433 1173359 0 0 [rt0,rt0,rt1,rt0,rt3,rt3,rt4,rt606,rt3,rt0,rt607,rt1,rt697,rt0,rt1,rt1,rt1,rt0,rt3,rt608,rt609,rt3,(217486746,1178639),rt245,rt246] [rt81,rt81,rt81,rt81,rt81,rt81,rt93,rt93,rt247,rt247,rt93,rt16,rt16,rt16,rt93,rt16,rt16,rt16,rt93,rt16,rt610,(139321388,1913300),(143749766,1846594),rt245,rt246],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt1,rt1,rt0,rt25,rt1,rt20,rt1,rt0,rt27,rt0,rt82,rt3,rt3,rt2,rt0,rt140,rt0,rt44,rt46,rt1,rt1,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 130320067861 3377343266 245802546 1018690 0 0 [rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt2,rt1,rt11,rt1,rt2,rt4,rt2,rt4,rt2,rt2,rt1,rt9,rt698,rt699,rt0,rt2,rt342,rt343] [rt101,rt101,rt101,rt101,rt101,rt101,rt141,rt141,rt2,rt611,rt4,rt86,rt86,rt86,rt141,rt86,rt86,rt86,rt4,rt86,rt700,(145027596,1827346),(145793972,1815801),rt342,rt343],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt3,rt0,rt0,rt2,rt25,rt1,rt20,rt2,rt0,rt27,rt3,rt82,rt1,rt2,rt18,rt4,rt140,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 125217972627 3093459973 221357162 1156776 0 0 [rt0,rt0,rt0,rt2,rt1,rt0,rt16,rt521,rt4,rt4,rt2,rt0,rt0,rt2,rt0,rt9,rt0,rt2,rt0,rt384,rt385,rt0,rt612,rt179,rt212] [rt61,rt61,rt61,rt61,rt61,rt61,rt73,rt73,rt228,rt2,rt73,rt52,rt52,rt52,rt73,rt52,rt52,rt52,rt73,rt52,rt386,rt709,rt710,rt179,rt212],
quote90 0 139456599439 0 250671290 991188 0 0 [rt3,rt2,rt3,rt0,rt3,rt2,rt0,(241011610,1045753),rt1,rt0,rt3,rt1,rt3,rt1,rt0,rt0,rt0,rt0,rt2,(142625597,1863528),(68071541,4053096),rt1,(225023685,1136065),(142314754,1868210),(151755648,1743510)] [rt522,rt522,rt522,rt522,rt522,rt522,rt613,rt613,(179226836,1457229),(179226836,1457229),rt613,rt9,rt9,rt9,rt613,rt9,rt9,rt9,rt613,rt9,rt4,(146596163,1803718),(148731373,1778056),(142314754,1868210),(151755648,1743510)],
quote90 11901 126031138730 3955077810 225447432 1133671 0 0 [rt16,rt9,rt9,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt4,rt3,rt4,rt0,rt9,rt1,rt9,rt16,rt11,(124797343,2150044),(54199077,5124333),rt0,(218280356,1174156),rt703,rt704] [rt213,rt213,rt213,rt213,rt213,rt213,rt248,rt248,rt705,rt705,rt248,rt180,rt180,rt180,rt248,rt180,rt180,rt180,rt248,rt180,(109952452,2459400),(140930231,1889066),(144274310,1838693),rt703,rt704],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt3,rt1,rt25,rt301,rt20,rt1,rt1,rt27,rt3,rt0,rt0,rt0,rt1,rt2,rt2,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt3,rt2,rt2,rt1,rt1,rt25,rt0,rt20,rt0,rt0,rt27,rt0,rt1,rt2,rt0,rt2,rt0,rt2,rt1,rt44,rt46,rt18,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21]]
private theorem success : checkAll p_24_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484809827680252,48064693551004568,46078120656805112,58749361226019776,41750775360809456,53895587555251376,55174412539485504,61410581579817792⟩,⟨29484804487482412,42489178631322040,41552666908664128,51549361744252976,38561618981998016,48233021913687992,48923620674938200,55587344298377384⟩,⟨28628345929813956,36418883911862768,36272976953121120,44361050384041592,34636509865120676,42581685688959920,40880074913458280,47615659994118880⟩,⟨23592800733957024,34607109999987328,36272956060326800,42480082181730888,33465215706291732,40733949488296008,40880054020663960,46049223966287216⟩,⟨21980763504242156,33820353348503772,34864029637613852,41123768820823528,31945675964962748,39757992471792144,39628391542626400,44790659494723600⟩,⟨19864078904390896,33230271164926436,32984473122051612,40210837284264360,27299952084796716,37239978238460800,37973889707710016,43655067125867008⟩,⟨13102190449189900,28831752179008120,29235783560483608,38216384322217160,22928264585360420,35370549147320580,33585739701310060,40973756789579056⟩,⟨13102189885241880,25055190174101412,28041079610622204,36060202223400704,22928264021412400,32383240168729448,33585739137362040,39199943265044304⟩,⟨40296373160,11974408578819372,25053297558758304,33859195706753016,16640868213351736,24628794132542020,30223289536494668,37071713378947248⟩,⟨39395361576,10505160035789848,25053296657746720,32778716505373980,16640867312340152,23648679621813836,30223288635483084,36231415073953752⟩,⟨39252667140,10505159893095412,25053296515052284,32778716362679544,16640867169645716,23648679479119400,30223288492788648,36231414931259312⟩,⟨36256318400,8999178063678283,13199702270848650,31671223108454176,13470462397932844,22644060032811148,26670128412463104,35370107095829116⟩,⟨36153356452,8999177960716335,13199702167886702,22198843975246588,12829013431084492,21994303645604776,26028679445614748,35193969660135028⟩]
private theorem credit : claim92 p_24_8_8_0_0 mn introIndices startCap (flat92 63433413121541664) qs92 = true := by decide +kernel
private theorem amount : price p_24_8_8_0_0 lg 63433413121541664 ≤ 106590475301584626 := by decide +kernel
theorem cert : Cert p_24_8_8_0_0 vx1 106590475301584626 := approve _ lg mn tickets _ success 63433413121541664 qs92 credit amount
theorem total : totalFee p_24_8_8_0_0 106590475301584626 ≤ 110206215159208386 := by decide +kernel
end p_24_8_8_0_0_v
namespace p_25_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx9,
![0,133034571072,22654848458,709000306],
vx0,
vx47,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,554123142121,340352188,2441335997],
![7489289272633,0,111319648807,0],
![6549188776424,128824736677,54039964812,0],
![29843790161105,586839278954,0,0],
vx44] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![720380439626,55813567280,13372966824,223247706]
    | 3 => ![1423272071353,71606508849,20933277524,147577412]
    | 4 => ![1061133623149,69070655199,17213466164,167802231]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![2371143485213,116040268426,23670233684,388234813]
    | 10 => vx5
    | 12 => ![2914805635425,130383429017,26870197444,310804362]
    | 13 => vx5
    | 15 => ![2687033037314,122794537864,22529224741,337932258]
    | 16 => ![3324723215314,134245612052,29079446856,269949338]
    | 17 => ![2560957003314,117805936732,21234198864,364146273]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt4,rt2,rt1,rt2,rt0,rt0,rt119,rt0,rt0,rt120,rt0,rt3,rt1,rt0,rt0,rt1,rt3,rt2,rt493,rt494,rt1,rt675,rt337,rt338] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt58,rt58,rt58,rt205,rt58,rt58,rt58,rt205,rt58,rt495,(106978309,2530334),rt676,rt337,rt338],
quote90 11901 71605725690 6362491064 250671290 991188 178752540 1461158 [rt2,rt0,rt1,rt0,rt0,rt2,rt4,rt2,rt4,rt4,rt0,rt11,rt1,rt16,rt11,rt1,rt4,rt1,rt9,rt496,rt497,rt2,rt0,rt498,rt499] [rt69,rt69,rt69,rt69,rt69,rt69,rt155,rt155,rt339,rt339,rt155,rt53,rt53,rt53,(191302369,1357185),rt53,rt53,rt53,(191302369,1357185),rt53,rt53,(112156604,2406830),(149170279,1773043),rt498,rt499],
quote90 11901 69069869986 6460056138 226492917 1127765 170430296 1530189 [rt0,rt0,rt0,rt0,rt2,rt2,rt4,(177477791,1471719),rt0,rt0,rt1,rt0,rt2,rt2,rt0,rt0,rt0,rt0,rt3,(132517592,2015788),(86224726,3168904),rt3,rt1,rt711,rt712] [rt133,rt133,rt133,rt133,rt133,rt133,rt263,rt263,rt513,rt513,rt263,rt100,rt100,rt100,rt514,rt100,rt100,rt100,rt514,rt100,rt100,(109608788,2467596),(146622463,1803322),rt711,rt712],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt1,rt1,rt0,rt25,rt11,rt20,rt9,rt9,rt2,rt2,rt2,rt2,rt2,rt1,rt1,rt2,rt2,rt57,rt50,rt0,rt0,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt0,rt2,rt3,rt0,rt25,rt1,rt20,rt2,rt4,rt27,rt0,rt0,rt2,rt0,rt0,rt2,rt3,rt1,rt57,rt50,rt3,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 116039453354 4468892763 217158036 1180496 0 0 [rt2,rt1,rt0,rt2,rt2,rt3,rt0,rt501,rt1,rt2,rt502,rt4,rt3,rt18,rt4,rt0,rt3,rt1,rt3,rt503,rt504,(262507704,949585),(223634028,1143915),rt505,rt506] [rt70,rt70,rt70,rt70,rt70,rt70,rt131,rt131,rt206,rt206,rt131,rt54,rt54,rt54,rt207,rt54,rt54,rt54,rt207,rt54,rt54,(107371425,2520958),(147812883,1788548),rt505,rt506],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt2,rt1,rt2,rt0,rt25,rt0,rt20,rt3,rt1,rt27,rt2,rt1,rt1,rt1,rt4,rt2,rt523,rt0,rt57,rt50,rt1,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 130382539671 3374603599 246515498 1014663 0 0 [rt2,rt2,rt1,rt2,rt2,rt0,rt4,rt4,rt0,rt9,rt0,rt11,rt4,rt4,rt11,rt1,rt1,rt0,rt9,(146046296,1812001),(91459720,2982965),rt1,rt0,(145506434,1820133),(153675795,1721576)] [rt524,rt524,rt524,rt524,rt524,rt524,(128003630,2088465),(128003630,2088465),(163586937,1608361),(163586937,1608361),(128003630,2088465),rt345,rt345,rt345,rt4,rt345,rt345,rt345,rt4,rt345,rt345,(112990964,2386931),(150004639,1763512),(145506434,1820133),(153675795,1721576)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt3,rt0,rt0,rt2,rt25,rt301,rt20,rt1,rt0,rt27,rt1,rt1,rt2,rt4,rt3,rt0,rt1,rt0,rt57,rt50,rt3,rt1,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 122793687599 3209251920 206690064 1239627 0 0 [rt1,rt1,rt1,rt0,rt2,rt1,rt11,rt689,rt4,rt4,rt0,rt0,rt0,rt2,rt1,rt4,rt0,rt0,rt4,rt604,rt605,rt0,rt1,(144828357,1830347),(153211900,1726875)] [rt80,rt80,rt80,rt80,rt80,rt80,rt167,rt167,rt341,rt2,rt167,rt63,rt63,rt63,rt4,rt63,rt63,rt63,(179833467,1452203),rt63,rt63,(110017695,2457844),(147031370,1797476),(144828357,1830347),(153211900,1726875)],
quote90 0 134244731917 0 250671290 991188 0 0 [rt1,rt0,rt3,rt0,rt3,rt0,rt0,rt0,rt0,rt0,rt3,rt2,rt3,rt2,rt2,rt0,rt0,rt3,rt2,rt508,rt509,rt3,(229239430,1112251),rt510,rt511] [rt71,rt71,rt71,rt71,rt71,rt71,rt132,rt132,rt0,rt227,rt132,rt55,rt55,rt55,rt241,rt55,rt55,rt55,rt241,rt55,rt55,(114504149,2350841),(151517823,1746227),rt510,rt511],
quote90 11901 117805115312 4291297999 194809089 1328132 0 0 [rt11,rt4,rt16,rt2,rt0,rt2,rt4,rt0,rt0,rt1,rt9,rt0,rt11,rt0,rt4,rt1,rt9,rt9,rt16,(130605204,2044595),(84980399,3219669),(259496538,960169),(221109639,1158174),rt681,rt682] [rt209,rt209,rt209,rt209,rt209,rt209,rt512,rt512,rt683,rt683,rt512,rt157,rt157,rt157,rt684,rt157,rt157,rt157,rt684,rt157,rt157,(108063201,2504459),(146144366,1810523),rt681,rt682],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt0,rt270,rt0,rt25,rt1,rt20,rt0,rt0,rt27,rt1,rt3,rt1,rt3,rt3,rt0,rt3,rt4,rt57,rt50,rt1,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt1,rt0,rt4,rt0,rt25,rt2,rt20,rt1,rt0,rt27,rt0,rt3,rt2,rt4,rt2,rt0,rt1,rt2,rt57,rt50,rt1,rt1,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30]]
private theorem success : checkAll p_25_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686134559394672,44266018282718992,42279445388519528,54950685957734200,37952100092523872,50096912286965784,51375737271199928,57611906311532208⟩,⟨25686133767637408,38690507911477040,37753996188819120,47750691024407968,34762948262153016,44434351193842984,45124949955093192,51788673578532376⟩,⟨24829675225122744,32620213207171556,32474306248429912,40562379679350392,30837839160429464,38783014984268712,37081404208767072,43816989289427664⟩,⟨19794149021611640,30808458287641948,32474304347981424,38681430469385512,29666563993946356,36935297775950632,37081402308318584,42250572253941832⟩,⟨18182130228275368,30021720072537000,31065396361647072,37325135544856760,28147042688995972,35959359195825356,35829758266659628,40992026218756816⟩,⟨15392590663378604,29053847778679260,29454987643339832,36412208159181008,23501322959713368,33557593501427836,34175260582626660,39856438000783656⟩,⟨11838301595856230,24664037960267872,25437157139061096,34309816683319268,19129638163937920,31638832788610352,29787113279887548,37175130368156536⟩,⟨8676491906909509,21584663055821792,24399218903196184,32179548800961316,19129635859805124,28584612007122308,29787110975754752,35401315103437012⟩,⟨4092036220,11384856427028718,21254672924952664,30060571072947228,15191925984065696,22523818699571020,26424664902689032,33273088745141604⟩,⟨3714884528,9987941652945432,21254672547800972,28980092395428104,15191925606914004,21624199584320516,26424664525537340,32432790964008008⟩,⟨3458131960,9987941396192864,21254672291048404,28980092138675536,15191925350161436,21624199327567948,26424664268784772,32432790707255440⟩,⟨3022600932,8556103703806951,11271641721867944,27872601445267892,11971533176761196,20702089685485636,23243171876028208,31571485432642948⟩,⟨2916507808,8556103597713827,11271641615774820,19827742296980840,11401460206184248,20123709294550668,22673098905451260,31395347993817680⟩]
private theorem credit : claim92 p_25_16_0_0_0 mn introIndices startCap (flat92 59634746490759816) qs92 = true := by decide +kernel
private theorem amount : price p_25_16_0_0_0 lg 59634746490759816 ≤ 107518080986645854 := by decide +kernel
theorem cert : Cert p_25_16_0_0_0 vx1 107518080986645854 := approve _ lg mn tickets _ success 59634746490759816 qs92 credit amount
theorem total : totalFee p_25_16_0_0_0 107518080986645854 ≤ 110954353463528314 := by decide +kernel
end p_25_16_0_0_0_v
namespace p_25_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx9,
![0,0,0,709000306],
![0,133034571072,22654848458,0],
vx47,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,457877586695,1260731337,0],
![3814075801913,0,98229615898,2776748007],
![37229395500008,141099841776,53871065132,0],
![0,670809729280,0,0],
vx41] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![720380439628,55813536300,13372966673,223247336]
    | 3 => ![1423272071353,71606508849,20933277144,147577412]
    | 4 => ![1109525541506,66904467106,16449806636,163272812]
    | 5 => vx4
    | 7 => vx4
    | 9 => ![2371143488916,116040280529,23670233604,386759843]
    | 10 => vx4
    | 12 => ![2988093615316,132315925418,26768751844,302075626]
    | 13 => vx4
    | 15 => ![2687033037316,123907199122,22529224879,337932258]
    | 16 => ![3324723215316,137418348438,29079447124,269949338]
    | 17 => ![2560957369606,117805955638,21234202824,360075423]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt1,rt0,rt0,rt2,rt0,rt4,rt119,rt2,rt1,rt120,rt2,rt3,rt1,rt0,rt2,rt0,rt3,rt1,rt493,rt494,(179884521,1451780),rt1,rt242,rt243] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt58,rt58,rt58,rt205,rt58,rt58,rt58,rt205,rt58,rt495,(98515783,2760068),rt603,rt242,rt243],
quote90 11901 71605725690 6362491064 250671290 991188 178752540 1461158 [rt2,rt0,rt0,rt1,rt2,rt3,rt1,rt0,rt0,rt16,rt0,rt9,rt2,rt9,rt2,rt0,rt4,rt2,rt4,rt496,rt497,rt0,(212901639,1204539),rt685,rt686] [rt69,rt69,rt69,rt69,rt69,rt69,rt155,rt155,rt2,rt2,rt155,rt53,rt53,rt53,rt0,rt53,rt53,rt53,rt0,rt53,rt53,(103821244,2606226),(140719234,1892244),rt685,rt686],
quote90 11901 66903684524 6543398436 202924386 1260898 162869309 1616558 [rt4,rt1,rt1,rt2,rt1,rt0,rt0,rt176,rt0,rt0,rt2,rt1,rt1,rt4,rt0,rt2,rt0,rt2,rt3,(130425374,2047304),(87110830,3133635),(188439794,1380901),rt1,rt346,rt347] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt388,rt388,rt388,(179466451,1455243),rt388,rt388,rt388,(179466451,1455243),rt388,(108110550,2503330),(100750374,2695272),rt713,rt346,rt347],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt1,rt0,rt2,rt1,rt25,rt2,rt20,rt9,rt16,rt0,rt11,rt1,rt2,rt2,rt4,rt1,rt4,rt0,rt57,rt50,rt2,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt2,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt1,rt2,rt1,rt270,rt0,rt25,rt1,rt20,rt1,rt1,rt27,rt0,rt3,rt4,rt1,rt0,rt0,rt3,rt0,rt57,rt50,rt244,rt1,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 116039453354 4468892763 217158036 1180496 0 0 [rt1,rt0,rt0,rt0,rt0,rt3,rt2,rt501,rt1,rt0,rt502,rt2,rt1,rt1,rt0,rt0,rt1,rt3,rt3,rt503,rt504,(181708921,1436665),rt1,rt687,rt688] [rt70,rt70,rt70,rt70,rt70,rt70,rt131,rt131,rt206,rt206,rt131,rt54,rt54,rt54,rt207,rt54,rt54,rt54,rt207,rt54,rt54,(98873971,2749682),(139361838,1912691),rt687,rt688],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt0,rt1,rt0,rt25,rt2,rt20,rt3,rt0,rt27,rt0,rt1,rt3,rt3,rt0,rt0,rt3,rt1,rt57,rt50,rt244,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 132315062382 3289853888 245584804 1019920 0 0 [rt1,rt4,rt0,rt0,rt4,rt2,rt2,rt0,rt2,rt16,rt0,rt16,rt11,rt11,rt2,rt2,rt2,rt0,rt4,(145768362,1816187),(92801697,2936471),rt0,rt0,(137273547,1944148),(148575098,1779842)] [rt525,rt525,rt525,rt525,rt525,rt525,(130768382,2042137),(130768382,2042137),rt2,rt4,(130768382,2042137),rt9,rt9,rt9,rt2,rt9,rt9,rt9,rt2,rt9,rt9,(104586121,2587389),(141484111,1880722),(137273547,1944148),(148575098,1779842)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt3,rt2,rt3,rt1,rt25,rt3,rt20,rt0,rt0,rt27,rt3,rt3,rt4,rt1,rt1,rt0,rt0,rt0,rt57,rt50,rt244,rt1,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 123906382743 3156105885 206690064 1239627 0 0 [rt1,rt0,rt0,rt1,rt1,rt2,rt2,rt0,rt4,rt4,rt4,rt0,rt0,rt4,rt1,rt4,rt1,rt0,rt0,rt604,rt605,rt2,(209665570,1222819),rt690,rt691] [rt80,rt80,rt80,rt80,rt80,rt80,rt167,rt167,rt341,rt341,rt167,rt63,rt63,rt63,rt2,rt63,rt63,rt63,(179833467,1452203),rt63,rt63,(101682335,2668248),(138580325,1924463),rt690,rt691],
quote90 0 137417559578 0 250671290 991188 0 0 [rt18,rt0,rt3,rt0,rt3,rt1,rt2,(227111308,1124272),rt2,rt0,rt3,rt2,rt3,rt4,rt1,rt2,rt2,rt3,rt0,rt508,rt509,(202673163,1262980),(216453365,1184476),rt692,rt693] [rt71,rt71,rt71,rt71,rt71,rt71,rt132,rt132,rt227,rt227,rt132,rt55,rt55,rt55,rt241,rt55,rt55,rt55,rt241,rt55,rt55,(106168789,2549641),(143066779,1856882),rt692,rt693],
quote90 11901 117805120153 4291297801 194809125 1328132 0 0 [rt2,rt4,rt4,rt2,rt2,rt2,rt2,rt0,rt0,rt1,rt2,rt0,rt16,rt1,rt4,rt2,rt4,rt4,rt2,(130605215,2044595),(84980406,3219668),(185881936,1402092),rt0,rt694,rt2] [rt211,rt211,rt211,rt211,rt211,rt211,rt516,rt516,rt695,rt695,rt516,rt158,rt158,rt158,rt696,rt158,rt158,rt158,rt696,rt158,rt158,(99504285,2731405),(137693324,1937824),rt694,rt2],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt1,rt1,rt0,rt25,rt3,rt20,rt0,rt1,rt27,rt3,rt3,rt1,rt1,rt3,rt1,rt3,rt0,rt57,rt50,rt244,rt0,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt2,rt0,rt1,rt2,rt25,rt1,rt20,rt1,rt0,rt27,rt1,rt3,rt1,rt1,rt2,rt0,rt1,rt4,rt57,rt50,rt244,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt210,rt74,rt31,rt32]]
private theorem success : checkAll p_25_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23323978308844256,41903862032168584,39917289137969120,52588529707183792,35589943841973464,47734756036415384,49013581020649512,55249750060981800⟩,⟨23323977714636084,36328351858475712,35391840135817796,45388534971406656,32400792209151688,42072195140841664,42762793902091872,49426517525531072⟩,⟨22467519135922604,30258057117971420,30112150159229768,38200223590150248,28475683071229320,36420858895068560,34719248119566920,41454833200227528⟩,⟨17431991432212614,28446300698242916,30112146758582384,36319272879986472,27304406404547316,34573140186551588,34719244718919536,39888414664542792⟩,⟨15819971218348296,27659561062609952,28703237351720020,34962976534929696,25784883679068908,33597200185898300,33467599256732564,38629867208829760⟩,⟨13661324890962392,26691684771445584,26840465742179224,34050045151947372,21139159952479728,31195430494194200,31813097575393024,37494274993550008⟩,⟨6566091940204028,23221309735367676,23074996309573992,31947655853832152,17505523613113262,29276671959123236,27424952450400440,34812969538669424⟩,⟨6566090208572980,19222502798837196,21974119006548620,29817388543975956,16767475602819748,26222451750136752,27424950718769392,33039154846451652⟩,⟨6563961724,11018266796713410,18892512805821388,27698410953816100,13984333141935048,21316221087701336,24062504783557752,30910928626010324⟩,⟨6175186608,9666332637048518,18892512417046272,26617932264673536,13984332753159932,20416602546071464,24062504394782636,30070630833253300⟩,⟨5909776524,9666332371638434,18892512151636188,26617931999263452,13984332487749848,20416602280661380,24062504129372552,30070630567843216⟩,⟨5458924356,8280599805624244,10072695105611994,25510441290534644,11039443048914776,19494493223133084,21112132695602412,29209325277909584⟩,⟨5356504128,8280599703204016,10072695003191766,18353289349891656,10513755442209288,18960498196069576,20586445088896928,29033187842757216⟩]
private theorem credit : claim92 p_25_17_16_0_0 mn introIndices startCap (flat92 57272582173380080) qs92 = true := by decide +kernel
private theorem amount : price p_25_17_16_0_0 lg 57272582173380080 ≤ 103160674040572113 := by decide +kernel
theorem cert : Cert p_25_17_16_0_0 vx1 103160674040572113 := approve _ lg mn tickets _ success 57272582173380080 qs92 credit amount
theorem total : totalFee p_25_17_16_0_0 103160674040572113 ≤ 106559006857392873 := by decide +kernel
end p_25_17_16_0_0_v
namespace p_25_17_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2297552182,0],
vx0,
![0,0,0,709000306],
![1601678042976,133034571072,20514579151,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,554123142121,1001236570,0],
![7489289272633,0,110658764425,2441335997],
![36392978937528,128824736677,54039964812,0],
![0,586839278954,0,0],
vx44] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![720380439627,55813567280,13372966824,223247706]
    | 3 => ![1423272071353,71606508849,20933277524,147577412]
    | 4 => ![1061133623149,69070655199,17213466164,167802231]
    | 5 => vx5
    | 7 => vx5
    | 9 => ![2371143485213,116040268426,23670233684,388234813]
    | 10 => vx5
    | 12 => ![2914891628386,126886245517,24869743404,310794030]
    | 13 => vx5
    | 15 => ![2687032839305,122794537864,22529224741,337932258]
    | 16 => ![3324723215315,134245612052,29079446856,269949338]
    | 17 => ![2557117874315,116922343816,20193526924,376201493]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt4,rt0,rt0,rt1,rt1,rt0,rt119,rt0,rt0,rt120,rt1,rt3,rt0,rt1,rt0,rt2,rt1,rt0,rt493,rt494,rt3,rt675,rt337,rt338] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt58,rt58,rt58,rt205,rt58,rt58,rt58,rt205,rt58,rt495,(106978309,2530334),rt676,rt337,rt338],
quote90 11901 71605725690 6362491064 250671290 991188 178752540 1461158 [rt0,rt2,rt0,rt1,rt2,rt0,rt1,rt1,rt0,rt4,rt1,rt48,rt1,rt2,rt11,rt0,rt1,rt1,rt11,rt496,rt497,rt0,rt1,rt498,rt499] [rt69,rt69,rt69,rt69,rt69,rt69,rt155,rt155,rt339,rt2,rt155,rt53,rt53,rt53,rt4,rt53,rt53,rt53,rt2,rt53,rt53,(112156604,2406830),(149170279,1773043),rt498,rt499],
quote90 11901 69069869986 6460056138 226492917 1127765 170430296 1530189 [rt0,rt0,rt1,rt4,rt1,rt2,rt1,(177477791,1471719),rt0,rt0,rt0,rt0,rt0,rt1,rt0,rt0,rt2,rt1,rt3,(132517592,2015788),(86224726,3168904),rt1,(221832978,1154088),rt711,rt712] [rt133,rt133,rt133,rt133,rt133,rt133,rt263,rt263,rt513,rt513,rt263,rt100,rt100,rt100,rt514,rt100,rt100,rt100,rt514,rt100,rt100,(109608788,2467596),(146622463,1803322),rt711,rt712],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt4,rt1,rt4,rt1,rt2,rt4,rt20,rt11,rt4,rt2,rt2,rt0,rt9,rt1,rt0,rt2,rt0,rt1,rt57,rt50,rt2,rt1,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt2,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt0,rt0,rt3,rt2,rt25,rt3,rt20,rt1,rt0,rt27,rt0,rt3,rt1,rt1,rt2,rt1,rt1,rt0,rt57,rt50,rt3,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 116039453354 4468892763 217158036 1180496 0 0 [rt0,rt4,rt0,rt2,rt0,rt3,rt1,rt501,rt1,rt4,rt502,rt1,rt18,rt3,rt0,rt4,rt3,rt3,rt3,rt503,rt504,rt3,(223634028,1143915),rt505,rt506] [rt70,rt70,rt70,rt70,rt70,rt70,rt131,rt131,rt206,rt206,rt131,rt54,rt54,rt54,rt207,rt54,rt54,rt54,rt207,rt54,rt54,(107371425,2520958),(147812883,1788548),rt505,rt506],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt2,rt0,rt25,rt2,rt20,rt3,rt2,rt27,rt2,rt1,rt3,rt3,rt0,rt3,rt1,rt0,rt57,rt50,rt3,rt1,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 126885362616 3527970358 202924386 1260898 0 0 [rt0,rt2,rt0,rt0,rt0,rt1,rt1,rt0,rt0,rt9,rt0,rt2,rt16,rt16,rt11,rt0,rt0,rt4,rt2,(140565600,1894558),(91461296,2982911),rt0,rt0,rt679,rt680] [rt208,rt208,rt208,rt208,rt208,rt208,rt507,rt507,(163591085,1608313),rt2,rt507,rt156,rt156,rt156,(188429316,1380988),rt156,rt156,rt156,rt0,rt156,rt156,(111620790,2419610),(148634465,1779163),rt679,rt680],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt0,rt3,rt2,rt25,rt3,rt20,rt1,rt2,rt27,rt18,rt1,rt4,rt4,rt3,rt2,rt3,rt1,rt57,rt50,rt3,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 122793687599 3209251920 206690064 1239627 0 0 [rt2,rt0,rt1,rt2,rt0,rt0,rt4,rt689,rt11,rt4,rt1,rt1,rt1,rt16,rt1,rt0,rt1,rt1,rt0,rt604,rt605,rt0,(222451635,1150594),rt28,rt30] [rt80,rt80,rt80,rt80,rt80,rt80,rt167,rt167,rt341,rt341,rt167,rt63,rt63,rt63,rt0,rt63,rt63,rt63,(179833467,1452203),rt63,rt63,(110017695,2457844),(147031370,1797476),rt28,rt30],
quote90 0 134244731917 0 250671290 991188 0 0 [rt1,rt0,rt3,rt1,rt3,rt0,rt1,rt0,rt1,rt4,rt1,rt0,rt3,rt1,rt1,rt0,rt1,rt3,rt0,rt508,rt509,rt3,(229239430,1112251),rt510,rt511] [rt71,rt71,rt71,rt71,rt71,rt71,rt132,rt132,rt227,rt227,rt132,rt55,rt55,rt55,rt241,rt55,rt55,rt55,rt241,rt55,rt55,(114504149,2350841),(151517823,1746227),rt510,rt511],
quote90 11901 116921502531 4327413682 185261643 1407231 0 0 [rt2,rt16,rt16,rt4,rt2,rt1,rt2,rt2,rt2,rt4,rt2,rt0,rt2,rt0,rt4,rt0,rt11,rt9,rt4,(127754049,2093258),(84910100,3222537),rt1,(220031223,1164266),(144441601,1836173),(152947307,1729898)] [rt526,rt526,rt526,rt526,rt526,rt526,(114510048,2350700),(114510048,2350700),(146342319,1807542),(146342319,1807542),(114510048,2350700),rt389,rt389,rt389,(174932489,1492807),rt389,rt389,rt389,(174932489,1492807),rt389,(105379293,2568471),(107717007,2512716),(145431577,1821260),(144441601,1836173),(152947307,1729898)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt2,rt3,rt2,rt25,rt1,rt20,rt0,rt0,rt27,rt1,rt18,rt3,rt3,rt1,rt1,rt1,rt0,rt57,rt50,rt1,rt1,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt1,rt2,rt4,rt25,rt0,rt20,rt2,rt1,rt27,rt0,rt1,rt2,rt1,rt1,rt0,rt3,rt1,rt57,rt50,rt1,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt130,rt89,rt28,rt30]]
private theorem success : checkAll p_25_17_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20463751362337444,39043635085661768,37057062191462312,49728302760676984,32729716895466652,44874529089908568,46153354074142704,52389523114474992⟩,⟨20463750570580196,33468124714419832,32531612991761912,42528307827350768,29540565065095804,39211967996785776,39902566758035984,46566290381475176⟩,⟨19607292028065536,27397830010114348,27251923051372700,35339996482293184,25615455963372252,33560631787211496,31859021011709852,38594606092370456⟩,⟨14571765824554438,25586075090584748,27251921150924220,33459047272328308,24444180796889148,31712914578893428,31859019111261372,37028189056884624⟩,⟨12959747031218156,24799336875479792,25843013164589860,32102752347799540,22924659491938752,30736975998768144,30607375069602412,35769643021699616⟩,⟨10170207466321074,23831464581622060,24232604446282224,31189824962123396,18278939762655796,28335210304370108,28952877385569076,34634054803726036⟩,⟨2707563726971285,20676505837693640,20214776084389408,29087435628647668,13907257109266218,26416451733938628,24564732225215860,31952749313484812⟩,⟨2707563564005289,16362284142316450,19363477347041132,26957169887456496,13907256946300222,23362233093617396,24564732062249864,30178936189932100⟩,⟨7560898256,10574380488797622,16032294011447780,24838192159442304,10027139522598572,20678872997576388,21202285989184144,28050709831636692⟩,⟨7424921520,9276911281912988,16032293875471044,23757713723098144,10027139386621836,19371911699025688,21202285853207408,27210412291678048⟩,⟨7168168196,9276911025159664,16032293618717720,23757713466344820,10027139129868512,19371911442272364,21202285596454084,27210412034924724⟩,⟨3364544112,7947001423854986,9294459950725302,22650219404844128,9910818560180670,18032272447009968,19205275146361864,26349103392219184⟩,⟨2160137196,7947000219448070,8620946773716884,16567944833027758,9438873775029158,17552020241500432,18059818388608844,26172964855080120⟩]
private theorem credit : claim92 p_25_17_1_0_0 mn introIndices startCap (flat92 54412363293716832) qs92 = true := by decide +kernel
private theorem amount : price p_25_17_1_0_0 lg 54412363293716832 ≤ 102295697789602581 := by decide +kernel
theorem cert : Cert p_25_17_1_0_0 vx1 102295697789602581 := approve _ lg mn tickets _ success 54412363293716832 qs92 credit amount
theorem total : totalFee p_25_17_1_0_0 102295697789602581 ≤ 105694030606423341 := by decide +kernel
end p_25_17_1_0_0_v
namespace p_25_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,133034571072,157282875,0],
vx0,
![0,0,22654848458,0],
![1601678042976,0,0,709000306],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,382895333,1056950536,2155974362],
![11069789063577,629325727155,122567773583,0],
![35176246912864,640078535263,52349127369,0],
vx0,
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx11
  | some i => match i.val with
    | 1 => ![720380439627,55813600653,13372966888,223247961]
    | 3 => ![1423272071353,71606508849,20933277577,147577412]
    | 4 => ![1101703805627,67254605641,16573242009,161862852]
    | 5 => vx11
    | 7 => vx11
    | 9 => ![2371143485213,116040354906,23670233737,391165288]
    | 10 => vx11
    | 12 => ![2914796318561,128032830808,27085421937,310805346]
    | 13 => vx11
    | 15 => ![2687032839305,122984768969,22529224757,337932258]
    | 16 => ![3324723215315,134716631859,29079447146,269949338]
    | 17 => ![2560956104969,117806006669,21234190521,372232008]
    | 18 => vx11
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt2,rt1,rt0,rt1,rt0,rt119,rt0,rt0,rt120,rt0,rt3,rt0,rt0,rt1,rt2,rt3,rt0,rt493,rt494,rt1,(228499700,1116430),(150677822,1755822),(156771149,1686218)] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt58,rt58,rt58,rt205,rt58,rt58,rt58,rt205,rt58,rt495,rt9,(151028876,1751812),(150677822,1755822),(156771149,1686218)],
quote90 11901 71605725690 6362491064 202924386 1260898 178752540 1461158 [rt4,rt2,rt2,rt0,rt1,rt1,rt0,rt0,rt4,rt16,rt4,rt11,rt1,rt9,rt9,rt1,rt2,rt0,rt9,rt496,rt497,rt0,rt0,(152770322,1731919),(158202700,1669865)] [rt69,rt69,rt69,rt69,rt69,rt69,rt155,rt155,rt339,rt2,rt155,rt53,rt53,rt53,rt0,rt53,rt53,rt53,rt0,rt53,rt53,(120351604,2235428),(156207171,1692660),(152770322,1731919),(158202700,1669865)],
quote90 11901 67253820193 6529927239 218068916 1175350 164091444 1602598 [rt1,rt2,rt1,rt0,rt1,rt0,rt1,(173031791,1508554),rt2,rt2,rt2,rt2,rt0,rt1,rt0,rt4,rt1,rt2,rt3,(130763554,2042210),rt48,rt3,(231816047,1097696),(151813017,1742855),(157547775,1677346)] [rt129,rt129,rt129,rt129,rt129,rt129,rt262,rt262,rt500,rt500,rt262,rt172,rt172,rt172,rt678,rt172,rt172,rt172,rt678,rt172,rt240,(117365278,2292782),(153220845,1726773),(151813017,1742855),(157547775,1677346)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt4,rt4,rt1,rt0,rt0,rt25,rt9,rt20,rt4,rt11,rt27,rt9,rt4,rt9,rt0,rt1,rt0,rt2,rt1,rt57,rt50,rt2,rt1,rt24,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt103,rt124,rt24,rt23],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt2,rt0,rt1,rt4,rt25,rt1,rt20,rt0,rt0,rt27,rt0,rt1,rt2,rt2,rt1,rt1,rt1,rt0,rt57,rt50,rt1,rt249,rt24,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt103,rt124,rt24,rt23],
quote90 11901 116039453354 4468892763 217158036 1180496 0 0 [rt1,rt1,rt0,rt2,rt0,rt3,rt0,rt501,rt1,rt1,rt502,rt2,rt3,rt1,rt0,rt2,rt1,rt3,rt1,rt503,rt504,rt3,rt1,(150924866,1753000),(156940160,1684287)] [rt70,rt70,rt70,rt70,rt70,rt70,rt131,rt131,rt206,rt206,rt131,rt54,rt54,rt54,rt207,rt54,rt54,rt54,rt207,rt54,rt54,(115557014,2327512),(154849775,1708166),(150924866,1753000),(156940160,1684287)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt4,rt0,rt0,rt25,rt2,rt20,rt3,rt1,rt27,rt1,rt3,rt3,rt1,rt0,rt0,rt1,rt1,rt57,rt50,rt3,rt1,rt24,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt103,rt124,rt24,rt23],
quote90 11901 128031952110 3477687312 202924386 1260898 0 0 [rt1,rt0,rt2,rt1,rt0,rt1,rt1,rt0,rt1,rt9,rt2,rt4,rt2,rt2,rt2,rt0,rt2,rt0,rt11,(146635953,1803118),(91459551,2982971),rt2,rt1,(152543314,1734512),(158047396,1671639)] [rt527,rt527,rt527,rt527,rt527,rt527,(128003281,2088472),(128003281,2088472),rt2,rt2,(128003281,2088472),rt348,rt348,rt348,rt0,rt348,rt348,rt348,rt2,rt348,rt348,(120143128,2239432),(157188945,1681445),(152543314,1734512),(158047396,1671639)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt1,rt0,rt0,rt2,rt25,rt1,rt20,rt2,rt1,rt27,rt3,rt1,rt2,rt1,rt3,rt1,rt3,rt0,rt57,rt50,rt3,rt249,rt24,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt103,rt124,rt24,rt23],
quote90 11901 122983949166 3200164392 206690064 1239627 0 0 [rt2,rt2,rt1,rt0,rt1,rt0,rt2,rt689,rt9,rt9,rt0,rt0,rt0,rt11,rt0,rt16,rt0,rt1,rt2,rt604,rt605,rt0,(233098149,1090454),rt24,rt23] [rt80,rt80,rt80,rt80,rt80,rt80,rt167,rt167,rt341,rt341,rt167,rt63,rt63,rt63,rt0,rt63,rt63,rt63,rt2,rt63,rt63,(118212695,2276507),(154068262,1717093),rt24,rt23],
quote90 0 134715839563 0 250671290 991188 0 0 [rt1,rt1,rt3,rt0,rt1,rt1,rt1,(227111308,1124272),rt1,rt0,(268386570,928922),rt0,rt1,rt2,rt1,rt0,rt0,rt3,rt0,rt508,rt509,rt3,(239885944,1052111),(153763661,1720572),(158882278,1662102)] [rt71,rt71,rt71,rt71,rt71,rt71,rt132,rt132,rt227,rt227,rt132,rt55,rt55,rt55,rt241,rt55,rt55,rt55,rt241,rt55,rt55,(122699149,2190341),(158554715,1665844),(153763661,1720572),(158882278,1662102)],
quote90 11901 117805105699 4291298392 194809018 1328133 0 0 [rt2,rt11,rt9,rt0,rt0,rt0,rt0,(172630363,1511879),rt4,rt0,rt4,rt4,rt11,rt0,rt4,rt2,rt16,rt9,rt16,(130605182,2044595),(84980385,3219669),rt3,rt1,(151489936,1746545),(157326744,1679871)] [rt528,rt528,rt528,rt528,rt528,rt528,(114654850,2347246),(114654850,2347246),(146527373,1804754),(146527373,1804754),(114654850,2347246),rt349,rt349,rt349,(175077290,1491607),rt349,rt349,rt349,(175077290,1491607),rt349,rt349,(116232227,2314544),(153181252,1727225),(151489936,1746545),(157326744,1679871)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt2,rt270,rt2,rt25,rt1,rt20,rt0,rt2,rt27,rt18,rt1,rt3,rt3,rt1,rt0,rt1,rt0,rt57,rt50,(272011919,916180),rt1,rt24,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt103,rt124,rt24,rt23],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt2,rt0,rt2,rt25,rt1,rt20,rt0,rt0,rt27,rt1,rt1,rt1,rt4,rt1,rt0,rt1,rt0,rt57,rt50,(272011919,916180),rt249,rt24,rt23] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt103,rt124,rt24,rt23]]
private theorem success : checkAll p_25_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23323970733253112,41903854456577432,39917281562377968,52588522131592640,35589936266382316,47734748460824232,49013573445058368,55249742485390656⟩,⟨23323969913942960,36328344057782592,35391832335124676,45388527170713520,32400784408458568,42072187340148536,42762786101398744,49426509724837936⟩,⟨22467511027319952,30258049009368768,30112142050627112,38200215481547592,28475674962626664,36420850786465912,34719240010964272,41454825091624872⟩,⟨17431984653646534,28446293919676832,30112139980016296,36319266101420384,27304399625981236,34573133407985504,34719237940353456,39888407885976712⟩,⟨15819965693296498,27659555537558140,28703231826668208,34962971009877880,25784878154017104,33597194660846488,33467593731680756,38629861683777952⟩,⟨13030425345672628,26691682460973300,27092822325633856,34050042841475024,21139157642007396,31195428183721844,31813095264920684,37494272683077664⟩,⟨6394650848209822,23275473612909348,23074993958999516,31947653503257688,16767474983876330,29276669608548760,27424950099825972,34812967188094944⟩,⟨6394649093192914,19222500424876000,22016976317943224,29817386170015624,16767473228859422,26222449376176620,27424948344809064,33039152472491312⟩,⟨585428465369037,10824716012924620,18892510449949432,27698408597943972,11039441798080176,22289835091121676,24062502427685792,30910926270138356⟩,⟨585428328044937,9568361575286952,18892510312625332,26617930160252444,11039441660756076,20909418598823156,24062502290361692,30070628728832352⟩,⟨585428061925199,9568361309167214,18892510046505592,26617929894132704,11039441394636338,20909418332703416,24062502024241952,30070628462712616⟩,⟨2976074984,8280597322774872,10072692622762622,25510438807685164,11039440566065404,19494490740283712,21112130212753040,29209322795060220⟩,⟨2874248544,8280597220948432,10072692520936182,18353286867636072,10513752959953704,18960495713813992,20586442606641344,29033185360501632⟩]
private theorem credit : claim92 p_25_1_0_0_0 mn introIndices startCap (flat92 57272590508718032) qs92 = true := by decide +kernel
private theorem amount : price p_25_1_0_0_0 lg 57272590508718032 ≤ 106545944634493441 := by decide +kernel
theorem cert : Cert p_25_1_0_0_0 vx1 106545944634493441 := approve _ lg mn tickets _ success 57272590508718032 qs92 credit amount
theorem total : totalFee p_25_1_0_0_0 106545944634493441 ≤ 109944277451314201 := by decide +kernel
end p_25_1_0_0_0_v
namespace p_25_24_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,20340615622,0],
vx0,
![0,108873343828,0,791311171],
vx52,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,458678551050,88631369444,3130174236],
![4004878943553,0,0,0],
![9643741480015,163766937900,67201558633,0],
![28335612975544,487063566605,0,0],
![26838815956500,184439329441,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![720380439626,55813544323,13372966660,223247372]
    | 3 => ![1365029623366,70854979372,22062187304,149640842]
    | 4 => ![1109525541121,66904467106,16449806638,163272812]
    | 5 => vx12
    | 7 => vx12
    | 9 => ![2355401068752,116789457442,23690947745,389242938]
    | 10 => vx12
    | 12 => ![2935535649254,130108836643,26916695105,308335342]
    | 13 => vx12
    | 15 => ![2642880444044,123708858617,23167838505,344357122]
    | 16 => ![3252639505314,137495704741,30766709990,276459810]
    | 17 => ![2540856876204,121673480495,21896412105,359849874]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt2,rt0,rt0,rt0,rt119,rt3,rt2,rt120,rt2,(271497896,917987),rt1,rt2,rt2,rt2,rt714,rt2,rt715,rt716,(163396833,1610532),rt1,rt242,rt243] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt87,rt87,rt87,rt350,rt87,rt87,rt87,rt350,rt87,rt717,(89278979,3058518),rt603,rt242,rt243],
quote90 11901 70854195132 6391405617 250671290 991188 176286611 1481588 [rt0,rt2,rt0,rt0,rt2,rt1,rt1,rt0,rt0,rt9,rt0,rt2,rt0,rt11,rt9,rt1,rt0,rt2,rt4,rt718,rt719,rt2,(214071494,1197931),(137108963,1946627),(148462500,1781128)] [rt104,rt104,rt104,rt104,rt104,rt104,rt214,rt214,rt4,rt614,rt214,rt75,rt75,rt75,rt4,rt75,rt75,rt75,rt2,rt75,rt75,(95463995,2848561),(141492460,1880597),(137108963,1946627),(148462500,1781128)],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt2,rt2,rt1,rt2,rt4,rt4,rt0,rt176,rt0,rt1,rt0,rt4,rt0,rt1,rt1,rt1,rt1,rt0,rt1,rt720,rt721,(171952106,1517499),(208255555,1230784),rt346,rt347] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt88,rt88,rt88,rt351,rt88,rt88,rt88,rt351,rt88,rt722,(91619899,2977416),rt713,rt346,rt347],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt1,rt1,rt1,rt4,rt25,rt0,rt20,rt4,rt4,rt2,rt4,rt0,rt9,rt4,rt0,rt0,rt0,rt0,rt105,rt106,rt4,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt529,rt74,rt31,rt32],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt4,rt2,rt0,rt3,rt1,rt25,rt3,rt20,rt0,rt0,rt27,rt1,rt3,rt0,rt2,rt1,rt4,rt1,rt0,rt105,rt106,rt615,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt529,rt74,rt31,rt32],
quote90 11901 116788600077 4438927498 217348071 1179422 0 0 [rt4,rt1,rt0,rt1,rt0,rt3,rt0,rt723,rt3,rt0,rt724,rt0,rt1,rt3,rt0,rt1,rt3,rt1,rt3,rt725,rt726,(164875139,1593646),(207349622,1235901),(135390029,1972520),(147286518,1794561)] [rt107,rt107,rt107,rt107,rt107,rt107,rt215,rt215,rt352,rt352,rt215,rt76,rt76,rt76,rt353,rt76,rt76,rt76,rt353,rt76,rt76,(90028794,3032541),(139376026,1912477),(135390029,1972520),(147286518,1794561)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt4,rt1,rt0,rt25,rt2,rt20,rt1,rt0,rt27,rt2,rt1,rt1,rt1,rt1,rt0,rt4,rt0,rt105,rt106,rt615,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt529,rt74,rt31,rt32],
quote90 11901 130107988225 3386643900 202924386 1260898 0 0 [rt1,rt2,rt0,rt2,rt2,rt1,rt1,rt0,rt0,rt4,rt0,rt9,rt11,rt9,rt9,rt1,rt2,rt0,rt48,(139402411,1912080),(74613018,3682213),rt0,rt1,(137117083,1946504),(148468055,1781064)] [rt530,rt530,rt530,rt530,rt530,rt530,(128785659,2073445),(128785659,2073445),(164586359,1596944),rt2,(128785659,2073445),rt354,rt354,rt354,rt2,rt354,rt354,rt354,(153718356,1721090),rt354,rt354,(95556977,2845865),(141585442,1879196),(137117083,1946504),(148468055,1781064)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt3,rt2,rt3,rt1,rt25,rt3,rt20,rt1,rt4,rt27,rt3,rt1,rt1,rt2,rt3,rt1,rt355,rt0,rt105,rt106,rt615,rt1,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt529,rt74,rt31,rt32],
quote90 11901 123708031924 3165579782 202924386 1260898 0 0 [rt1,rt0,rt1,rt2,rt0,rt0,rt9,rt727,rt9,rt0,rt0,rt0,rt1,rt4,rt2,rt11,rt4,rt2,rt1,rt728,rt729,rt0,rt0,(136245852,1959628),(147872016,1787873)] [rt108,rt108,rt108,rt108,rt108,rt108,rt216,rt216,rt390,rt390,rt216,rt77,rt77,rt77,rt356,rt77,rt77,rt77,rt356,rt77,rt77,(92989267,2929973),(139017732,1917874),(136245852,1959628),(147872016,1787873)],
quote90 0 137494873656 0 250671290 991188 0 0 [rt3,rt4,rt1,rt1,rt1,rt2,rt1,(238828412,1058085),rt2,rt4,rt3,rt2,rt3,rt3,rt2,rt0,rt0,rt3,rt1,rt730,rt731,(184600733,1412707),(218201824,1174600),(138061097,1932284),(149113888,1773687)] [rt109,rt109,rt109,rt109,rt109,rt109,rt217,rt217,rt357,rt357,rt217,rt78,rt78,rt78,rt358,rt78,rt78,rt78,rt358,rt78,rt78,(98193973,2769400),(144222438,1839474),(138061097,1932284),(149113888,1773687)],
quote90 11901 121672641945 4133221554 170456489 1529890 0 0 [rt11,rt11,rt4,rt2,rt1,rt1,rt0,rt0,rt1,rt2,rt48,rt0,rt4,rt1,rt4,rt0,rt4,rt2,rt2,(125648212,2133702),(67386059,4095776),(168952346,1547071),rt1,(135942129,1964203),rt2] [rt531,rt531,rt531,rt531,rt531,rt531,(113896617,2365330),(113896617,2365330),(145558362,1819351),(145558362,1819351),(113896617,2365330),rt359,rt359,rt359,(138829315,1920713),rt359,rt359,rt359,(138829315,1920713),rt359,rt359,(92118427,2960144),(138146892,1930992),(135942129,1964203),rt2],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt4,rt1,rt2,rt25,rt3,rt20,rt0,rt0,rt27,rt1,(260098642,958053),rt3,rt18,rt18,rt2,rt1,rt2,rt105,rt106,rt615,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt529,rt74,rt31,rt32],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt2,rt0,rt0,rt2,rt25,rt1,rt20,rt4,rt4,rt27,rt0,rt3,rt0,rt2,rt0,rt4,rt1,rt0,rt105,rt106,rt615,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt529,rt74,rt31,rt32]]
private theorem success : checkAll p_25_24_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686161346088212,44266045069412528,42279472175213064,54950712744427736,37952126879217408,50096939073659320,51375764057893464,57611933098225744⟩,⟨25686159695988724,38690533839828352,37754022117170440,47750716952759280,34762974190504332,44434377122194296,45124975883444504,51788699506883688⟩,⟨24829701117746324,32620239099795140,32474332141053492,40562405571973960,30837865053053036,38783040876892280,37081430101390640,43817015182051240⟩,⟨19794167787392352,30808477053422660,32474323113762132,38681449235166208,29666582759727060,36935316541731328,37081421074099280,42250591019722528⟩,⟨18182142132308204,30021731976569856,31065408265679924,37325147448889600,28147054593028812,35959371099858204,35829770170692468,40992038122789664⟩,⟨15392602081702152,29111581746039208,29454999061663420,36412219577504584,23501334378036944,33539844135432536,34175272000950236,39856449419107232⟩,⟨8775790977301534,25565687375098600,25437168533184520,34326320234310228,19129649558061320,31638844182733776,29787124674010972,37175141762279960⟩,⟨8775789427058910,21534545197879056,24374409708175828,32192093450463996,19129648007818696,28584624155135904,29787123123768348,35401327251450608⟩,⟨613964427308426,11181888497671710,21254684104291872,30060582252286436,11971545425535692,23588530820818008,26424676082028240,33273099924480812⟩,⟨613964243693154,9885210514011864,21254683920676600,28980103768303732,11971545241920420,22163133656186500,26424675898412968,32432802336883636⟩,⟨613964046998654,9885210317317364,21254683723982100,28980103571609232,11971545045225920,22163133459492000,26424675701718468,32432802140189136⟩,⟨14435319660,8556115116525679,11271653134586672,27872612857986620,11971544589479924,20702101098204364,23243183288746936,31571496845361676⟩,⟨14332818396,8556115014024415,11271653032085408,19827753713291428,11401471622494836,20123720710861256,22673110321761848,31395359410128268⟩]
private theorem credit : claim92 p_25_24_16_0_0 mn introIndices startCap (flat92 59634766937624016) qs92 = true := by decide +kernel
private theorem amount : price p_25_24_16_0_0 lg 59634766937624016 ≤ 103863378656199188 := by decide +kernel
theorem cert : Cert p_25_24_16_0_0 vx1 103863378656199188 := approve _ lg mn tickets _ success 59634766937624016 qs92 credit amount
theorem total : totalFee p_25_24_16_0_0 103863378656199188 ≤ 107299651133081648 := by decide +kernel
end p_25_24_16_0_0_v
namespace p_25_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx9,
vx22,
vx0,
![0,76886018778,0,903306918],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,565438050983,129084121004,218244938],
![6772410665093,0,0,1743422813],
![35872738679804,87679637887,29736739823,0],
![0,488378691736,0,0],
![26838815956500,184439329441,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx53
  | some i => match i.val with
    | 1 => ![720380439628,55813571758,13372966688,223247960]
    | 3 => ![1397243088628,71270723395,21437796813,148499542]
    | 4 => ![1109525541121,66904467106,16449806233,164154460]
    | 5 => vx53
    | 7 => vx54
    | 9 => ![2200176745052,124176165979,23895190099,418514642]
    | 10 => vx54
    | 12 => ![3080560455713,135875246738,26529981173,292001762]
    | 13 => vx53
    | 15 => ![2592433049316,129374307279,23897503204,352017726]
    | 16 => ![3057293954686,149706757939,35339167924,294103094]
    | 17 => ![2522315303316,122733928280,22765550753,362665426]
    | 18 => vx54
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt2,rt0,rt1,rt0,rt1,rt119,rt0,rt4,rt120,rt3,rt380,rt0,rt0,rt4,rt4,rt0,rt1,rt264,rt265,rt1,(205067120,1248794),rt242,rt243] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt40,rt40,rt40,rt36,rt40,rt40,rt40,rt36,rt40,rt266,rt9,rt603,rt242,rt243],
quote90 11901 71269860204 6375413227 170456489 1529890 177650495 1470288 [rt2,rt2,rt2,rt0,rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt1,rt9,rt4,rt2,rt0,rt0,rt4,rt4,(63050905,4386164),rt0,(213424457,1201586),(137204862,1945182),(148528108,1780378)] [rt532,rt532,rt532,rt532,rt532,rt532,rt616,rt616,(166007910,1580706),(166007910,1580706),rt616,rt391,rt391,rt391,rt616,rt391,rt391,rt391,rt616,rt391,(127909958,2090264),(119460430,2252544),(141064795,1887039),(137204862,1945182),(148528108,1780378)],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt1,rt1,rt1,rt1,rt2,rt1,rt2,rt176,rt1,rt1,rt0,rt3,rt2,rt1,rt4,rt0,rt0,rt2,rt3,rt267,rt268,(218265604,1174239),(208255555,1230784),rt346,rt347] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt41,rt41,rt41,rt43,rt41,rt41,rt41,rt43,rt41,rt269,(117280733,2294406),rt713,rt346,rt347],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt2,rt2,rt0,rt2,rt0,rt25,rt2,rt20,rt11,rt9,rt2,rt9,rt2,rt16,rt0,rt0,rt4,rt2,rt0,rt44,rt46,rt2,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt0,rt2,rt1,rt0,rt25,rt3,rt20,rt0,rt2,rt27,rt2,rt1,rt4,rt0,rt2,rt0,rt140,rt1,rt44,rt46,rt392,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 124175371669 4143462593 219221855 1168838 0 0 [rt0,rt3,rt4,rt2,rt1,rt3,rt0,(191109525,1358782),rt3,rt2,(189025504,1376048),rt1,rt1,rt3,rt0,rt1,rt3,rt0,rt3,(122938198,2185750),(49045839,5676749),(207776064,1233492),(211081078,1214823),(134927928,1979480),(146970379,1798172)] [rt533,rt533,rt533,rt533,rt533,rt533,rt617,rt617,rt4,rt4,rt617,rt393,rt393,rt393,rt617,rt393,rt393,rt393,rt617,rt393,(99498194,2731581),(115061263,2337553),(139515918,1910370),(134927928,1979480),(146970379,1798172)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt1,rt2,rt0,rt0,rt25,rt2,rt20,rt1,rt1,rt27,rt2,rt1,rt3,rt1,rt2,rt1,rt2,rt2,rt44,rt46,rt392,rt0,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 135874403275 3133760969 243394253 1032294 0 0 [rt1,rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt2,rt11,rt0,rt2,rt48,rt9,rt4,rt1,rt0,rt1,rt9,(130156805,2051350),(65166540,4237179),rt4,rt0,rt732,rt733] [rt218,rt218,rt218,rt218,rt218,rt218,rt250,rt250,rt2,rt2,rt250,rt181,rt181,rt181,rt250,rt181,rt181,rt181,rt250,rt181,(132201899,2020544),(120952939,2223879),(141320569,1883186),rt732,rt733],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,(297437123,826816),rt1,rt3,rt2,rt25,rt3,rt20,rt4,rt1,rt27,rt3,rt82,rt2,rt1,rt1,rt1,rt2,rt2,rt44,rt46,rt1,rt1,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 129373486264 2894978769 219243078 1168718 0 0 [rt2,rt0,rt3,rt2,rt0,rt0,rt11,(191125589,1358649),rt9,rt9,rt0,rt0,rt1,rt4,rt2,rt4,rt0,rt0,rt0,(122944536,2185629),(56228439,4934193),rt0,(211083475,1214810),(136095670,1961890),(147769272,1789047)] [rt534,rt534,rt534,rt534,rt534,rt534,rt618,rt618,rt4,(148044911,1785898),rt618,rt394,rt394,rt394,rt618,rt394,rt394,rt394,rt618,rt394,(114069374,2361210),(119149872,2258508),(139517502,1910346),(136095670,1961890),(147769272,1789047)],
quote90 0 149705950134 0 324212477 732706 0 0 [rt3,rt1,rt3,rt1,rt3,rt1,rt2,rt3,rt0,rt0,(249513656,997727),rt1,rt3,rt0,rt2,rt1,rt1,rt2,rt2,(154291562,1714542),(64740505,4267181),rt1,(222940122,1147834),(137479556,1941044),(148716035,1778232)] [rt137,rt137,rt137,rt137,rt137,rt137,rt168,rt168,rt0,rt0,rt168,rt116,rt116,rt116,rt168,rt116,rt116,rt116,rt168,rt116,(131337611,2033563),(124789199,2150200),(147354259,1793787),(137479556,1941044),(148716035,1778232)],
quote90 11901 122733115211 4089877097 208858194 1227380 0 0 [rt0,rt9,rt9,rt0,rt0,rt1,rt0,rt0,rt0,rt2,rt4,rt0,rt2,rt0,rt4,rt2,rt2,rt2,rt16,(119843297,2245190),(54944512,5051346),rt2,rt1,(135886930,1965035),(147626466,1790678)] [rt535,rt535,rt535,rt535,rt535,rt535,rt619,rt619,rt4,(144664436,1832816),rt619,rt395,rt395,rt395,rt619,rt395,rt395,rt395,rt619,rt395,(111464700,2423332),(117308127,2293880),(138742192,1922025),(135886930,1965035),(147626466,1790678)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt270,rt0,rt25,rt3,rt20,rt0,rt0,rt27,rt1,rt82,rt0,rt3,rt1,rt0,rt0,rt2,rt44,rt46,rt392,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt2,rt1,rt1,rt1,rt25,rt2,rt20,rt0,rt1,rt27,rt1,rt82,rt0,rt0,rt4,rt0,rt0,rt2,rt44,rt46,rt1,rt1,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32]]
private theorem success : checkAll p_25_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686174619956780,44266058343281096,42279485449081640,54950726018296304,37952140153085984,50096952347527904,51375777331762032,57611946372094320⟩,⟨25686163949072784,38690538092912416,37754026370254496,47750721205843344,34762978443588388,44434381375278352,45124980136528560,51788703759967760⟩,⟨24829705417641888,32620243399690700,32474336440949060,40562409871869536,30837869352948612,38783045176787848,37081434401286208,43817019481946808⟩,⟨19794173311413424,30808482577443732,32474328637783212,38681454759187296,29666588283748140,36935322065752408,37081426598120360,42250596543743608⟩,⟨18182148782771728,30021738627033364,31065414916143436,37325154099353112,28147061243492328,35959377750321716,35829776821155984,40992044773253184⟩,⟨15392609479151902,29588153077950772,29455006459113148,36412226974954320,23501341775486660,33393216476124776,34175279398399964,39856456816556960⟩,⟨11838312097614552,24053435338028156,25437167640819416,34462480466077080,19129648665696252,31571933227656588,29787123781645868,37175140869914856⟩,⟨9204543736656402,21120665492881004,24267220292850840,32295562538787884,19129647337478240,28584623484795416,29787122453427856,35401326581110120⟩,⟨14599061184,11384866934053682,21254683431977628,30060581579972188,11971544753221448,23588530148503764,26424675409713996,33273099252166572⟩,⟨13487333284,9987951425394188,21254682320249728,28980102167876860,11971543641493548,22163132055759628,26424674297986096,32432800736456764⟩,⟨13280561220,9987951218622124,21254682113477664,28980101961104796,11971543434721484,22163131848987564,26424674091214032,32432800529684700⟩,⟨11720036976,8556112401242995,11271650419303988,27872610142703936,11971541874197240,20702098382921680,23243180573464252,31571494130078992⟩,⟨11617418540,8556112298624559,11271650316685552,19827750997891572,11401468907094980,20123717995461400,22673107606361992,31395356694728412⟩]
private theorem credit : claim92 p_25_24_24_0_0 mn introIndices startCap (flat92 59634788639301120) qs92 = true := by decide +kernel
private theorem amount : price p_25_24_24_0_0 lg 59634788639301120 ≤ 102039354355466564 := by decide +kernel
theorem cert : Cert p_25_24_24_0_0 vx1 102039354355466564 := approve _ lg mn tickets _ success 59634788639301120 qs92 credit amount
theorem total : totalFee p_25_24_24_0_0 102039354355466564 ≤ 105475626832349024 := by decide +kernel
end p_25_24_24_0_0_v
namespace p_25_24_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,76886018778,157282875,0],
![0,0,0,903306918],
vx22,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,717334277509,11521401489,218244938],
![12623713978328,0,153568175198,1124349948],
![2675465857169,2847210823,0,0],
![28788246457710,605754221713,0,0],
vx32] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380439628,55813533913,13372966824,223247281]
    | 3 => vx50
    | 4 => ![1109525541121,66904467106,16449806459,197770245]
    | 5 => vx13
    | 7 => vx13
    | 9 => ![2266483883566,121020773204,23807943859,406010626]
    | 10 => vx13
    | 12 => ![3047938659316,130142784522,26708871905,352179652]
    | 13 => vx13
    | 15 => ![2576501081316,125218759114,24127938345,383045512]
    | 16 => ![3102058692288,147184650855,34291355544,348636232]
    | 17 => ![2525137080316,122505041649,22640075204,386409352]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt0,rt1,rt2,rt0,rt0,rt119,rt2,rt2,rt120,rt0,rt380,rt1,rt0,rt2,rt2,rt4,rt2,rt264,rt265,rt3,rt517,rt134,rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt40,rt40,rt40,rt36,rt40,rt40,rt40,rt36,rt40,rt266,(139532787,1910116),(139834561,1905570),rt134,rt173],
quote90 11901 70282606357 6413397050 250671290 991188 174411109 1497126 [rt0,rt4,rt2,rt2,rt4,rt2,rt1,rt0,rt1,rt0,rt1,rt2,rt4,rt9,rt4,rt1,rt0,rt0,rt4,rt381,rt382,rt3,rt0,rt174,rt175] [rt59,rt59,rt59,rt59,rt59,rt59,rt84,rt84,rt2,rt4,rt84,rt51,rt51,rt51,rt84,rt51,rt51,rt51,rt84,rt51,rt383,rt518,rt518,rt174,rt175],
quote90 11901 66903684524 6543398436 202924386 1260898 162869309 1616558 [rt2,rt2,rt0,rt2,rt1,rt1,rt0,rt176,rt1,rt2,rt4,rt0,rt0,rt1,rt0,rt0,rt0,rt1,rt18,rt267,rt268,rt3,rt519,rt177,rt178] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt41,rt41,rt41,rt43,rt41,rt41,rt41,rt43,rt41,rt269,rt520,rt520,rt177,rt178],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt4,rt2,rt2,rt2,rt4,rt20,rt9,rt9,rt0,rt9,rt82,rt9,rt1,rt1,rt2,rt140,rt2,rt44,rt46,rt0,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt2,rt0,rt3,rt2,rt25,rt3,rt20,rt4,rt4,rt27,rt0,rt82,rt0,rt2,rt0,rt4,rt140,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 121019972268 4269676024 218421433 1173359 0 0 [rt0,rt0,rt1,rt2,rt0,rt3,rt2,rt606,rt3,rt1,rt607,rt2,rt697,rt1,rt1,rt0,rt1,rt0,rt3,rt608,rt609,rt3,(217486746,1178639),rt245,rt246] [rt81,rt81,rt81,rt81,rt81,rt81,rt93,rt93,rt247,rt247,rt93,rt16,rt16,rt16,rt93,rt16,rt16,rt16,rt93,rt16,rt610,(139336273,1913076),(143749782,1846594),rt245,rt246],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt1,rt2,rt1,rt25,rt0,rt20,rt1,rt2,rt27,rt0,rt82,rt3,rt18,rt0,rt0,rt2,rt0,rt44,rt46,rt1,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 130141936139 3385155133 245035451 1023023 0 0 [rt0,rt0,rt0,rt0,rt2,rt1,rt2,rt1,rt2,rt2,rt1,rt2,rt9,rt16,rt11,rt0,rt1,rt1,rt4,(130646916,2043967),(64569199,4279244),rt0,rt0,rt734,rt735] [rt2,rt2,rt2,rt2,rt2,rt2,rt169,rt169,rt536,rt536,rt169,rt396,rt396,rt396,rt169,rt396,rt396,rt396,rt169,rt396,(130990086,2038798),(145736719,1816664),(145736719,1816664),rt734,rt735],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt3,rt0,rt1,rt4,rt25,rt1,rt20,rt1,rt0,rt27,rt3,rt1,rt2,rt3,rt3,rt0,rt2,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 125217972627 3093459973 221357162 1156776 0 0 [rt0,rt4,rt0,rt1,rt2,rt1,rt9,rt0,rt11,rt4,rt2,rt2,rt2,rt11,rt2,rt4,rt0,rt1,rt1,rt384,rt385,rt0,rt612,rt179,rt212] [rt61,rt61,rt61,rt61,rt61,rt61,rt73,rt73,rt228,rt228,rt73,rt52,rt52,rt52,rt73,rt52,rt52,rt52,rt73,rt52,rt386,(142146998,1870737),(143968956,1843292),rt179,rt212],
quote90 0 147183827563 0 202924386 1260898 0 0 [rt1,rt0,rt1,rt0,rt1,rt0,rt0,(263305120,946782),rt1,rt0,(252672785,984153),rt2,(283616395,875393),rt0,rt0,rt0,rt0,rt4,rt1,(151420844,1747334),(65560194,4209457),rt3,(228350385,1117273),(141906461,1874360),(151476321,1746701)] [rt537,rt537,rt537,rt537,rt537,rt537,rt620,rt620,(172614664,1512009),(172614664,1512009),rt620,rt397,rt397,rt397,rt620,rt397,rt397,rt397,rt620,rt397,(133000496,2008514),(146911886,1798962),(150930201,1752939),(141906461,1874360),(151476321,1746701)],
quote90 11901 122504260216 4099231030 202924386 1260898 0 0 [rt16,rt11,rt16,rt0,rt2,rt2,rt0,(182393450,1430994),rt1,rt1,rt4,rt0,rt16,rt1,rt9,rt2,rt11,rt4,rt4,(119499528,2251793),(54996185,5046287),rt2,(216276519,1185475),rt736,rt737] [rt219,rt219,rt219,rt219,rt219,rt219,rt251,rt251,(144800487,1830767),(144800487,1830767),rt251,rt182,rt182,rt182,rt251,rt182,rt182,rt182,rt251,rt182,(111569528,2420832),(141681314,1877752),(142949872,1858643),rt736,rt737],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt1,rt270,rt1,rt25,rt3,rt20,rt2,rt1,rt27,rt3,rt82,rt1,rt3,rt18,rt4,rt0,rt1,rt44,rt46,rt3,rt1,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt1,rt0,rt0,rt25,rt2,rt20,rt1,rt1,rt27,rt0,rt1,rt0,rt1,rt2,rt2,rt2,rt1,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21]]
private theorem success : checkAll p_25_24_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686150256092088,44266033979416416,42279461085216952,54950701654431624,37952115789221296,50096927983663208,51375752967897352,57611922008229632⟩,⟨25686144915894256,38690519059733896,37754007337075968,47750702172664824,34762959410409864,44434362342099832,45124961103350048,51788684726789232⟩,⟨24829686358341384,32620224340390200,32474317381648552,40562390812569032,30837850293648104,38783026117487352,37081415341985704,43817000422646304⟩,⟨19794158660954220,30808467926984520,32474313987323992,38681440108728080,29666573633288928,36935307415293200,37081411947661144,42250581893284400⟩,⟨18182138448312844,30021728292574480,31065404581684556,37325143764894224,28147050909033440,35959367415862832,35829766486697100,40992034438794304⟩,⟨15392598842690634,29431650219155116,29454995822651944,36412216338493112,23501331139025460,33441357292689540,34175268761938748,39856446180095744⟩,⟨11838306455684378,24232277950194472,25437161998889240,34417762760622788,19129643023766056,31630675436290940,29787118139715696,37175135227984688⟩,⟨9266719931165170,21256567328580916,24251668542241740,32261579377880992,19129641175892688,28584617323209868,29787116291842328,35401320419524584⟩,⟨9405283792,11384861740276290,21254678238200244,30060576386194796,11971539559444056,23588524954726372,26424670215936608,33273094058389176⟩,⟨8549414932,9987946487475836,21254677382331384,28980097229958508,11971538703575196,22163127117841276,26424669360067748,32432795798538404⟩,⟨8445264988,9987946383325892,21254677278181440,28980097125808564,11971538599425252,22163127013691332,26424669255917804,32432795694388468⟩,⟨6289725180,8556106970931199,11271644988992192,27872604712392140,11971536443885444,20702092952609884,23243175143152456,31571488699767196⟩,⟨6183580056,8556106864786075,11271644882847068,19827745564053088,11401463473256496,20123712561622916,22673102172523508,31395351260889928⟩]
private theorem credit : claim92 p_25_24_8_0_0 mn introIndices startCap (flat92 59634753501691440) qs92 = true := by decide +kernel
private theorem amount : price p_25_24_8_0_0 lg 59634753501691440 ≤ 102900495817238419 := by decide +kernel
theorem cert : Cert p_25_24_8_0_0 vx1 102900495817238419 := approve _ lg mn tickets _ success 59634753501691440 qs92 credit amount
theorem total : totalFee p_25_24_8_0_0 102900495817238419 ≤ 106336768294120879 := by decide +kernel
end p_25_24_8_0_0_v
namespace p_25_25_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,108873343828,157282875,791311171],
![0,0,20183332748,0],
vx0,
vx52,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,599200959116,2428267390,0],
![9332447707082,0,123667949024,2073663498],
![35490582600269,108342475911,42075265103,0],
![0,403005705507,0,0],
![26577749408261,183399244462,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![720380439626,55813587535,13372966824,223247960]
    | 3 => ![1365029623367,70855042141,22062187484,149640842]
    | 4 => ![1109525541121,66904467106,16449806239,164154460]
    | 5 => vx14
    | 7 => vx14
    | 9 => ![2355401053906,116789423300,23690947298,389242938]
    | 10 => vx14
    | 12 => ![2935540016085,131219638730,26814987945,308334850]
    | 13 => vx14
    | 15 => ![2642880444045,125691991670,23167838527,344357122]
    | 16 => ![3252639505314,134674445642,30766709684,276459810]
    | 17 => ![2547004446766,119495937329,21796342901,361124327]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt2,rt2,rt0,rt4,rt2,rt119,rt0,rt4,rt120,rt1,rt3,rt0,rt1,rt2,rt1,rt714,rt0,rt715,rt716,rt3,rt675,rt337,rt338] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt87,rt87,rt87,rt350,rt87,rt87,rt87,rt350,rt87,rt717,rt9,rt676,rt337,rt338],
quote90 11901 70854195132 6391405617 202924386 1260898 176286611 1481588 [rt0,rt1,rt1,rt2,rt2,rt2,rt0,rt2,rt2,rt2,rt1,rt2,rt0,rt11,rt2,rt0,rt1,rt1,rt4,rt718,rt719,rt2,rt1,(145560027,1819325),(153712460,1721157)] [rt104,rt104,rt104,rt104,rt104,rt104,rt214,rt214,rt2,rt614,rt214,rt75,rt75,rt75,rt2,rt75,rt75,rt75,rt2,rt75,rt75,(120081369,2240618),(149943505,1764210),(145560027,1819325),(153712460,1721157)],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt1,rt0,rt2,rt0,rt2,rt1,rt1,rt176,rt4,rt1,rt4,rt0,rt2,rt2,rt2,rt0,rt1,rt0,rt18,rt720,rt721,rt3,rt1,(144799394,1830783),(153192085,1727102)] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt88,rt88,rt88,rt351,rt88,rt88,rt88,rt351,rt88,rt722,(117280733,2294406),(146099408,1811201),(144799394,1830783),(153192085,1727102)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt1,rt1,rt0,rt0,rt0,rt48,rt20,rt4,rt4,rt0,rt9,rt2,rt9,rt2,rt4,rt1,rt0,rt0,rt105,rt106,rt1,rt0,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt103,rt89,rt28,rt30],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt4,rt0,rt270,rt2,rt25,rt1,rt20,rt0,rt2,rt27,rt0,(260098642,958053),rt0,rt2,rt2,rt1,rt355,rt0,rt105,rt106,rt0,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt103,rt89,rt28,rt30],
quote90 11901 116788600077 4438927498 217348071 1179422 0 0 [rt1,rt0,rt0,rt1,rt0,rt1,rt0,rt723,rt3,rt0,rt724,rt1,rt0,rt1,rt0,rt0,rt1,rt0,rt3,rt725,rt726,rt3,(223655493,1143793),(143841093,1845218),(152536478,1734591)] [rt107,rt107,rt107,rt107,rt107,rt107,rt215,rt215,rt352,rt352,rt215,rt76,rt76,rt76,rt353,rt76,rt76,rt76,rt353,rt76,rt76,(115745160,2323898),(147827070,1788386),(143841093,1845218),(152536478,1734591)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt4,rt0,rt4,rt25,rt2,rt20,rt1,rt2,rt27,rt0,rt1,rt18,rt3,rt0,rt1,rt2,rt2,rt105,rt106,rt1,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt103,rt89,rt28,rt30],
quote90 11901 131218780539 3337930720 246008994 1017524 0 0 [rt1,rt0,rt0,rt4,rt0,rt0,rt4,rt1,rt2,rt4,rt4,rt9,rt4,rt2,rt9,rt2,rt1,rt0,rt0,(139123762,1916277),(74613099,3682208),rt0,rt2,(145568160,1819203),(153718024,1721094)] [rt220,rt220,rt220,rt220,rt220,rt220,rt538,rt538,rt738,rt738,rt538,rt159,rt159,rt159,rt2,rt159,rt159,rt159,(153718521,1721088),rt159,rt159,(120453762,2233466),(149966824,1763944),(145568160,1819203),(153718024,1721094)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt3,rt0,rt1,rt0,rt25,rt3,rt20,rt0,rt1,rt27,rt1,rt3,rt1,rt2,rt3,rt2,rt355,rt4,rt105,rt106,rt1,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt103,rt89,rt28,rt30],
quote90 11901 125691206648 3070856736 212548905 1206532 0 0 [rt1,rt2,rt0,rt0,rt2,rt1,rt16,rt727,rt11,rt9,rt0,rt0,rt1,rt2,rt0,rt4,rt0,rt2,rt0,rt728,rt729,rt0,(223113411,1146855),(144696916,1832327),rt30] [rt108,rt108,rt108,rt108,rt108,rt108,rt216,rt216,rt390,rt390,rt216,rt77,rt77,rt77,rt356,rt77,rt77,rt77,rt356,rt77,rt77,(118650102,2268106),(147468776,1792479),(144696916,1832327),rt30],
quote90 0 134673558691 0 202924386 1260898 0 0 [rt1,rt2,rt3,rt1,rt3,rt4,rt1,(238828412,1058085),rt2,rt1,rt3,rt1,rt18,rt2,rt0,rt0,rt3,rt3,rt4,rt730,rt731,rt3,rt1,(146512161,1804983),(154363848,1713716)] [rt109,rt109,rt109,rt109,rt109,rt109,rt217,rt217,rt357,rt357,rt217,rt78,rt78,rt78,rt358,rt78,rt78,rt78,rt358,rt78,rt78,(121581064,2211815),(152673483,1733026),(146512161,1804983),(154363848,1713716)],
quote90 11901 119495145767 4222221809 199966378 1285405 0 0 [rt9,rt4,rt2,rt2,rt0,rt0,rt4,rt2,rt0,rt1,rt2,rt0,rt11,rt3,rt11,rt4,rt16,rt9,rt9,(125374050,2138968),(67498627,4088767),rt0,rt1,(144411494,1836626),(152926709,1730133)] [rt539,rt539,rt539,rt539,rt539,rt539,(114128531,2359799),(114128531,2359799),(145854744,1814886),(145854744,1814886),(114128531,2359799),rt398,rt398,rt398,(139061229,1917219),rt398,rt398,rt398,(139061229,1917219),rt398,(101633169,2669674),(116628313,2306936),(146529396,1804724),(144411494,1836626),(152926709,1730133)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt0,rt1,rt1,rt25,rt3,rt20,rt2,rt0,rt27,rt1,rt1,rt18,rt1,rt18,rt2,rt4,rt0,rt105,rt106,rt3,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt103,rt89,rt28,rt30],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt0,rt1,rt1,rt25,rt2,rt20,rt0,rt2,rt27,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt3,rt105,rt106,rt3,rt128,rt28,rt30] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt103,rt89,rt28,rt30]]
private theorem success : checkAll p_25_25_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23324027823779404,41903911547103728,39917338652904264,52588579222118936,35589993356908608,47734805551350528,49013630535584656,55249799575916944⟩,⟨23324018889090380,36328393032930008,35391881310272096,45388576145860944,32400833383605988,42072236315295960,42762835076546160,49426558699985360⟩,⟨22467560356965996,30258098339014812,30112191380273160,38200264811193632,28475724292272708,36420900116111952,34719289340610308,41454874421270912⟩,⟨17432021451177532,28446330717207836,30112176777547304,36319302898951392,27304436423512236,34573170205516508,34719274737884452,39888444683507704⟩,⟨15819990383609078,27659580227870720,28703256516980788,34962995700190460,25784902844329680,33597219351159064,33467618421993332,38629886374090528⟩,⟨13668463207693252,26749428075491712,26837639472500392,34050065906957016,21139180707489380,31177690464884924,31813118330402676,37494295748559648⟩,⟨6375678859919543,23215523342042296,23075012302726200,31964164003851924,16767493327603006,29276687952275436,27424968443552648,34812985531821620⟩,⟨6375677266173799,19172388923917432,22021742405945304,29829937176502568,16767491733857262,26222467881174476,27424966849806904,33039170977489152⟩,⟨20171932904,11018280404684590,18892526413792580,27698424561787120,11039457761923324,22289851054964824,24062518391528944,30910942233981512⟩,⟨19986463788,9666346448325698,18892526228323464,26617946075950576,11039457576454208,20909434514521288,24062518206059856,30070644644530480⟩,⟨19799652474,9666346261514384,18892526041512152,26617945889139264,11039457389642894,20909434327709976,24062518019248520,30070644457719168⟩,⟨19190311196,8280613537011084,10072708836998834,25510455021921376,11039456780301616,19494506954519924,21112146426989252,29209339009296432⟩,⟨19084031848,8280613430731736,10072708730719486,18353303077419376,10513769169737008,18960511923597296,20586458816424648,29033201570284936⟩]
private theorem credit : claim92 p_25_25_0_0_0 mn introIndices startCap (flat92 57272645006637856) qs92 = true := by decide +kernel
private theorem amount : price p_25_25_0_0_0 lg 57272645006637856 ≤ 103418180627057690 := by decide +kernel
theorem cert : Cert p_25_25_0_0_0 vx1 103418180627057690 := approve _ lg mn tickets _ success 57272645006637856 qs92 credit amount
theorem total : totalFee p_25_25_0_0_0 103418180627057690 ≤ 106816513443878450 := by decide +kernel
end p_25_25_0_0_0_v
namespace p_25_25_24_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,157282875,903306918],
vx0,
![0,76886018778,2140269307,0],
![0,0,15055130691,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,142995916052,12248031475,218244938],
![6772410665093,422442134931,116836089529,1743422813],
![7994125605516,87789197748,29736739823,0],
![27878613074288,672708461315,0,0],
![26838815956501,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![2144254648374,114490978433,16953919364,429532627]
  | some i => match i.val with
    | 1 => ![720380439627,55813571758,13372966688,223247960]
    | 3 => ![1369050869797,70906885916,21984242044,149498331]
    | 4 => ![1109525541121,66904467106,16449806233,164154460]
    | 5 => ![2144254648374,114490978433,16953919364,429532627]
    | 7 => vx33
    | 9 => ![2206228347766,123888181664,23887227224,417373366]
    | 10 => vx33
    | 12 => ![3080560456565,135875246738,26529981258,292001762]
    | 13 => vx33
    | 15 => ![2564371480086,125538762259,24303378731,356279102]
    | 16 => ![3047938659315,150233898752,35558149228,294948022]
    | 17 => ![2549255982315,120626358590,21561098284,358574446]
    | 18 => vx33
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt2,rt0,rt2,rt0,rt119,rt0,rt1,rt120,rt0,rt380,rt4,rt0,rt0,rt0,rt0,rt0,rt264,rt265,(209710331,1222566),(205067120,1248794),rt242,rt243] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt40,rt40,rt40,rt36,rt40,rt40,rt40,rt36,rt40,rt266,rt9,rt603,rt242,rt243],
quote90 11901 70906084225 6389409225 250671290 991188 176456870 1480177 [rt1,rt0,rt0,rt2,rt0,rt0,rt2,rt2,rt4,rt11,rt2,rt11,rt0,rt16,rt2,rt1,rt1,rt0,rt4,(130630819,2044209),(62534680,4422518),rt1,rt1,(137120934,1946446),(148470690,1781034)] [rt540,rt540,rt540,rt540,rt540,rt540,rt621,rt621,rt2,(164648730,1596232),rt621,rt399,rt399,rt399,rt621,rt399,rt399,rt399,rt621,rt399,(126862702,2110377),(119359535,2254481),(141439073,1881401),(137120934,1946446),(148470690,1781034)],
quote90 11901 66903684524 6543398436 202924386 1260898 162869309 1616558 [rt0,rt0,rt2,rt0,rt0,rt1,rt2,rt176,rt4,rt0,rt0,rt1,rt0,rt3,rt0,rt4,rt1,rt0,rt3,rt267,rt268,(218265604,1174239),rt0,rt346,rt347] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt41,rt41,rt41,rt43,rt41,rt41,rt41,rt43,rt41,rt269,(117280733,2294406),rt713,rt346,rt347],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt1,rt0,rt1,rt2,rt2,rt0,rt20,rt4,rt4,rt0,rt2,rt1,rt4,rt1,rt1,rt2,rt2,rt0,rt44,rt46,rt0,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt0,rt0,rt3,(249322298,998808),rt25,rt3,rt20,rt0,rt0,rt27,rt0,rt82,rt1,rt1,rt0,rt2,rt140,rt2,rt44,rt46,rt392,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 123887392566 4154981525 219148804 1169250 0 0 [rt0,rt0,rt1,rt4,rt0,rt1,rt2,(191054229,1359241),rt3,rt1,(189452571,1372510),rt0,rt0,rt1,rt0,rt4,rt3,rt2,rt3,(122916383,2186169),(49156649,5663590),(207909105,1232741),(211072826,1214870),(134945944,1979209),(146982704,1798032)] [rt541,rt541,rt541,rt541,rt541,rt541,rt622,rt622,(129425462,2062366),(129425462,2062366),rt622,rt400,rt400,rt400,rt622,rt400,rt400,rt400,rt622,rt400,(99722991,2725063),(115134938,2335796),(139510464,1910452),(134945944,1979209),(146982704,1798032)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt4,rt0,rt25,rt0,rt20,rt3,rt0,rt27,rt0,rt1,rt18,rt3,rt2,rt0,rt0,rt0,rt44,rt46,rt392,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 135874403275 3133760969 202924386 1260898 0 0 [rt0,rt0,rt1,rt3,rt1,rt1,rt1,rt1,rt1,rt4,rt2,rt9,rt9,rt9,rt11,rt0,rt0,rt1,rt9,(130156805,2051350),(65166540,4237179),rt1,rt1,rt732,rt733] [rt218,rt218,rt218,rt218,rt218,rt218,rt250,rt250,rt0,(171578205,1520596),rt250,rt181,rt181,rt181,rt250,rt181,rt181,rt181,rt250,rt181,(132201899,2020544),(120952939,2223879),(141320569,1883186),rt732,rt733],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt3,rt0,rt25,rt3,rt20,rt2,rt2,rt27,rt3,rt82,rt0,rt0,rt3,rt0,rt0,rt0,rt44,rt46,rt392,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 125537958449 3078176382 222966708 1147684 0 0 [rt1,rt2,rt1,rt2,rt2,rt0,rt11,(193944170,1335298),rt2,rt9,rt0,rt0,rt1,rt2,rt0,rt2,rt0,rt1,rt1,(124056524,2164272),(55714607,4979536),rt4,rt0,rt31,(147712120,1789699)] [rt542,rt542,rt542,rt542,rt542,rt542,rt623,rt623,(146692033,1802274),(146692033,1802274),rt623,rt401,rt401,rt401,rt623,rt401,rt401,rt401,rt623,rt401,(113026974,2386072),(118086066,2278939),(139795499,1906159),rt31,(147712120,1789699)],
quote90 0 150233047101 0 202924386 1260898 0 0 [rt0,rt0,rt1,rt2,rt1,rt0,rt1,rt1,rt0,rt3,rt1,rt2,rt3,rt1,rt2,rt0,rt0,rt0,rt0,(154891512,1707689),(64569199,4279244),rt1,rt1,(137451705,1941464),(148696982,1778449)] [rt2,rt2,rt2,rt2,rt2,rt2,rt169,rt169,rt536,rt536,rt169,rt183,rt183,rt183,rt169,rt183,rt183,rt183,rt169,rt183,(130990086,2038798),(124935393,2147393),(147504246,1792074),(137451705,1941464),(148696982,1778449)],
quote90 11901 120625527178 4176020013 197808167 1303285 0 0 [rt11,rt4,rt2,rt2,rt0,rt4,rt2,(174900552,1493071),rt1,rt4,rt11,rt2,rt9,rt0,rt16,rt0,rt11,rt4,rt9,(116543426,2308567),(55437826,5003961),rt4,rt1,(135967133,1963827),(147681335,1790051)] [rt543,rt543,rt543,rt543,rt543,rt543,rt624,rt624,(145963291,1813251),(145963291,1813251),rt624,rt402,rt402,rt402,rt624,rt402,rt402,rt402,rt624,rt402,(112465475,2399464),(116723575,2305107),(137917225,1934452),(135967133,1963827),(147681335,1790051)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt2,rt1,rt1,rt25,rt1,rt20,rt0,rt0,rt27,rt18,rt82,rt0,rt3,rt3,rt0,rt0,rt4,rt44,rt46,rt392,rt92,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt4,rt4,rt2,rt25,rt0,rt20,rt0,rt1,rt27,rt0,rt82,rt0,rt0,rt2,rt2,rt0,rt2,rt44,rt46,rt1,rt1,rt31,rt32] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt103,rt74,rt31,rt32]]
private theorem success : checkAll p_25_25_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23323984564903356,41903868288227672,39917295394028208,52588535963242880,35589950098032552,47734762292474472,49013587276708600,55249756317040888⟩,⟨23323981866683492,36328356010523112,35391844287865204,45388539123454056,32400796361199096,42072199292889064,42762798054139264,49426521677578464⟩,⟨22467523335252604,30258061317301420,30112154358559776,38200227789480248,28475687270559320,36420863094398568,34719252318896928,41454837399557520⟩,⟨17431995302220932,28446304568251236,30112150628590712,36319276749994792,27304410274555644,34573144056559908,34719248588927864,39888418534551104⟩,⟨15819974708984330,27659564553245976,28703240842356048,34962980025565720,25784887169704944,33597203676534320,33467602747368596,38629870699465784⟩,⟨13726906243156244,27211695877401308,26814242949954804,34050052115271032,21139166915803388,31035436182861848,31813104538716684,37494281956873648⟩,⟨9476142842963926,21707588758653116,23074998386168820,32096230542607572,16767479411045640,29209763973005972,27424954526995268,34812971615264240⟩,⟨6842374458097161,18770899925603392,21905051014291572,29930292332408180,16767478058918960,26222454206236132,27424953174868588,33039157302550836⟩,⟨8687033184,11018268919784870,18892514928892860,27698413076887392,13863007500968894,21356335655209724,24062506906629224,30910930749081784⟩,⟨7943915320,9666334405777230,18892514185774996,26617934033402108,13863006757851030,20436908144700348,24062506163511360,30070632601982012⟩,⟨7682287142,9666334144149052,18892513924146816,26617933771773928,13863006496222852,20436907883072168,24062505901883184,30070632340353832⟩,⟨5136091516,8280599482791404,10072694782779154,25510440967701696,11039442726081936,19494492900300244,21112132372769572,29209324955076752⟩,⟨5033473084,8280599380172972,10072694680160722,18353289026860612,10513755119178244,18960497873038532,20586444765865884,29033187519726172⟩]
private theorem credit : claim92 p_25_25_24_0_0 mn introIndices startCap (flat92 57272598584233440) qs92 = true := by decide +kernel
private theorem amount : price p_25_25_24_0_0 lg 57272598584233440 ≤ 99677164300394744 := by decide +kernel
theorem cert : Cert p_25_25_24_0_0 vx1 99677164300394744 := approve _ lg mn tickets _ success 57272598584233440 qs92 credit amount
theorem total : totalFee p_25_25_24_0_0 99677164300394744 ≤ 103075497117215504 := by decide +kernel
end p_25_25_24_0_0_v
namespace p_25_25_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
vx9,
![0,76886018778,0,903306918],
vx22,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,719724096781,12425211569,1342594886],
![12623713978328,0,152664365118,0],
![2698046813019,0,0,0],
![28765665501860,422300708589,0,0],
![26707074473191,183910904676,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![720380439627,55813533913,13372966824,223247281]
    | 3 => vx48
    | 4 => ![1109525541121,66904467106,16449806459,197770245]
    | 5 => vx15
    | 7 => vx15
    | 9 => ![2189924620006,124664054569,23908679653,420447874]
    | 10 => vx15
    | 12 => ![3094378421315,129878422789,26584811244,349139932]
    | 13 => vx15
    | 15 => ![2576501081315,125218759114,24127938345,383045512]
    | 16 => ![3171849383315,143252512810,32657764894,344067892]
    | 17 => ![2552431973806,120409961779,21415640750,384622312]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt0,rt4,rt1,rt1,rt119,rt1,rt2,rt120,rt2,rt1,rt2,rt1,rt2,rt1,rt0,rt4,rt264,rt265,rt1,rt517,rt134,rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt40,rt40,rt40,rt36,rt40,rt40,rt40,rt36,rt40,rt266,(139532787,1910116),(139834561,1905570),rt134,rt173],
quote90 11901 70282606357 6413397050 250864577 990508 174411109 1497126 [rt1,rt0,rt1,rt0,rt1,rt2,rt1,rt4,rt2,rt9,rt4,rt4,rt0,rt16,rt9,rt2,rt0,rt4,rt11,rt381,rt382,rt4,rt4,rt174,rt175] [rt59,rt59,rt59,rt59,rt59,rt59,rt84,rt84,rt387,rt2,rt84,rt51,rt51,rt51,rt84,rt51,rt51,rt51,rt84,rt51,rt383,rt518,rt518,rt174,rt175],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt1,rt2,rt0,rt0,rt0,rt2,rt0,rt176,rt2,rt0,rt0,rt0,rt4,rt2,rt0,rt0,rt0,rt0,rt1,rt267,rt268,rt0,rt519,rt177,rt178] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt41,rt41,rt41,rt43,rt41,rt41,rt41,rt43,rt41,rt269,rt520,rt520,rt177,rt178],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt11,rt20,rt4,rt16,rt2,rt48,rt2,rt11,rt2,rt0,rt4,rt140,rt1,rt44,rt46,rt0,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt1,rt1,rt3,rt1,rt25,rt301,rt20,rt0,rt1,rt27,rt0,rt82,rt2,rt2,rt1,rt0,rt140,rt4,rt44,rt46,rt1,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 124663251750 4123947783 219345615 1168139 0 0 [rt0,rt4,rt1,rt1,rt2,rt3,rt1,(191203204,1358006),rt0,rt0,(188301988,1382042),rt0,(211362418,1213234),rt3,rt4,rt1,(303283429,806267),rt2,rt3,(122975157,2185040),(48858110,5699041),rt3,(217591135,1178049),(139191049,1915264),(149618614,1767921)] [rt544,rt544,rt544,rt544,rt544,rt544,rt625,rt625,(128639435,2076254),(128639435,2076254),rt625,rt360,rt360,rt360,rt625,rt360,rt360,rt360,rt625,rt360,rt360,(138642161,1923532),(143818779,1845554),(139191049,1915264),(149618614,1767921)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt2,rt0,rt25,rt0,rt20,rt1,rt2,rt27,rt2,rt82,rt3,rt3,rt0,rt3,rt2,rt0,rt44,rt46,rt1,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 129877634594 3396745931 243897279 1029452 0 0 [rt1,rt1,rt0,rt2,rt2,rt1,rt2,rt1,rt0,rt9,rt2,rt4,rt4,rt4,rt48,rt1,rt0,rt0,rt11,(130307024,2049087),(65419560,4219361),rt0,rt1,(141883597,1874705),(151460679,1746879)] [rt545,rt545,rt545,rt545,rt545,rt545,rt739,rt739,rt0,rt2,rt739,rt403,rt403,rt403,rt739,rt403,rt403,rt403,rt4,rt403,(132715195,2012812),(145651746,1817944),(145651746,1817944),(141883597,1874705),(151460679,1746879)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt3,rt2,rt270,rt4,rt25,rt3,rt20,rt1,rt1,rt27,rt18,rt82,rt4,rt2,rt18,rt2,rt0,rt1,rt44,rt46,rt3,rt1,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 125217972627 3093459973 221357162 1156776 0 0 [rt0,rt1,rt0,rt2,rt0,rt2,rt4,rt521,rt16,rt9,rt1,rt0,rt0,rt4,rt0,rt2,rt4,rt2,rt2,rt384,rt385,rt0,rt612,rt179,rt212] [rt61,rt61,rt61,rt61,rt61,rt61,rt73,rt73,rt228,rt228,rt73,rt52,rt52,rt52,rt73,rt52,rt52,rt52,rt73,rt52,rt386,(142146998,1870737),(143968956,1843292),rt179,rt212],
quote90 0 143251713193 0 250671290 991188 0 0 [rt3,rt1,rt3,rt0,rt3,rt0,rt2,rt1,rt1,rt2,rt3,rt0,rt3,rt0,rt4,rt2,rt1,rt2,rt1,rt2,(66838130,4129891),rt18,(226657545,1126835),(142114227,1871231),(151618461,1745077)] [rt546,rt546,rt546,rt546,rt546,rt546,rt626,rt626,(175979366,1484133),(175979366,1484133),rt626,rt404,rt404,rt404,rt626,rt404,rt404,rt404,rt626,rt404,(135593016,1969462),(147544633,1791613),(149811303,1765720),(142114227,1871231),(151618461,1745077)],
quote90 11901 120409163738 4184863382 196473699 1314341 0 0 [rt4,rt4,rt9,rt1,rt0,rt4,rt2,rt2,rt0,rt0,rt2,rt1,rt9,rt2,rt9,rt2,rt16,rt4,rt11,(116144913,2316221),(55495981,4998829),rt4,(215007675,1192643),rt740,(150356918,1759488)] [rt221,rt221,rt221,rt221,rt221,rt221,rt252,rt252,rt741,rt741,rt252,rt184,rt184,rt184,rt252,rt184,rt184,rt184,rt252,rt184,(112583453,2396650),(141928779,1874024),(142111218,1871276),rt740,(150356918,1759488)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt4,rt4,rt1,rt0,rt25,rt3,rt20,rt2,rt0,rt27,rt3,rt82,rt1,rt0,rt3,rt0,rt2,rt4,rt44,rt46,rt18,rt0,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt2,rt0,rt2,rt0,rt25,rt1,rt20,rt4,rt1,rt27,rt0,rt82,rt1,rt0,rt0,rt1,rt2,rt1,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt135,rt136,rt22,rt21]]
private theorem success : checkAll p_25_25_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23324079284908120,41903963008232448,39917390114032984,52588630683247656,35590044818037328,47734857012479248,49013681996713376,55249851037045664⟩,⟨23324073944718996,36328448088558624,35391936365900708,45388631201489568,32400888439234600,42072291370924576,42762890132174784,49426613755613984⟩,⟨22467615387166124,30258153369214940,30112246410473288,38200319841393768,28475779322472840,36420955146312080,34719344370810440,41454929451471048⟩,⟨17432068659202326,28446377925232628,30112223985572096,36319350106976184,27304483631537028,34573217413541300,34719321945909248,39888491891532504⟩,⟨15820030059767472,27659619904029112,28703296193139180,34963035376348856,25784942520488068,33597259027317460,33467658098151724,38629926050248920⟩,⟨13030490520249504,27250230560848176,27092887500210772,34050108016051940,21139222816584364,31023652458207080,31813160439497592,37494337857654576⟩,⟨9476171945703202,21663642109774188,23075027488908072,32107253583251380,16881117842815474,29173898103689604,27424983629734536,34813000718003504⟩,⟨6917482762149533,18737511013993944,21886309637424988,29938675259457028,16767506618236100,26222482765553352,27424981734185784,33039185861868028⟩,⟨33794236196,11018294026987882,18892540036095888,27698438184090404,13879334019617110,21350971316179828,24062532013832236,30910955856284796⟩,⟨32938368532,9666359400230442,18892539180228224,26617959027855312,13879333163749446,20434205147850484,24062531157964572,30070657596435224⟩,⟨32782615890,9666359244477800,18892539024475584,26617958872102672,13879333007996804,20434204992097840,24062531002211928,30070657440682584⟩,⟨29964873560,8280624311573448,10072719611561198,25510465796483740,11039467554863980,19494517729082288,21112157201551616,29209349783858796⟩,⟨29858728440,8280624205428328,10072719505416078,18353313852115968,10513779944433600,18960522698293888,20586469591121240,29033212344981528⟩]
private theorem credit : claim92 p_25_25_8_0_0 mn introIndices startCap (flat92 57272682530493232) qs92 = true := by decide +kernel
private theorem amount : price p_25_25_8_0_0 lg 57272682530493232 ≤ 100538424846045304 := by decide +kernel
theorem cert : Cert p_25_25_8_0_0 vx1 100538424846045304 := approve _ lg mn tickets _ success 57272682530493232 qs92 credit amount
theorem total : totalFee p_25_25_8_0_0 100538424846045304 ≤ 103936757662866064 := by decide +kernel
end p_25_25_8_0_0_v
namespace p_25_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,157282875,791311171],
vx0,
![0,108873343828,20183332748,0],
vx52,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,58285365367,2428267390,0],
![16674167031740,700923015490,175516173807,1233959621],
![492494972362,13550346397,0,0],
![29904885348529,342265723391,0,0],
![26371851282980,178923934351,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![720380439627,55813594357,13372966878,223247437]
    | 3 => ![1365029623367,69750665254,22062187538,191241317]
    | 4 => ![1109525541121,66904467106,16449806239,203927257]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![2355401053906,116789465200,23690947298,398585944]
    | 10 => vx16
    | 12 => ![2983319518575,128183601601,27410419629,367409104]
    | 13 => vx16
    | 15 => ![2642880444045,124734746619,23167838624,384312984]
    | 16 => ![3252639505315,141405283930,30766709894,354038424]
    | 17 => ![2544023492854,119666803402,21935874918,389220044]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt2,rt2,rt0,rt0,rt119,rt0,rt0,rt120,rt0,rt1,rt2,rt4,rt0,rt0,rt714,rt1,rt715,rt716,rt1,(227980605,1119362),rt547,rt742] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt87,rt87,rt87,rt350,rt87,rt87,rt87,rt350,rt87,rt717,rt547,(150685776,1755731),rt547,rt742],
quote90 11901 69749880967 6433893245 248659953 1002549 172663125 1511608 [rt0,rt0,rt0,rt0,rt0,rt4,rt2,rt2,rt0,rt2,rt4,rt4,rt4,rt4,rt11,rt1,rt0,rt2,rt4,rt718,rt719,rt0,(236984979,1068498),rt743,rt744] [rt104,rt104,rt104,rt104,rt104,rt104,rt214,rt214,rt614,rt614,rt214,rt75,rt75,rt75,rt2,rt75,rt75,rt75,(153615458,1722265),rt75,rt75,(154147263,1716190),(156637297,1687747),rt743,rt744],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt2,rt0,rt1,rt1,rt0,rt2,rt1,rt176,rt0,rt2,rt1,rt0,rt0,rt2,rt0,rt2,rt4,rt1,rt3,rt720,rt721,rt3,(231169040,1101351),rt745,rt746] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt88,rt88,rt88,rt351,rt88,rt88,rt88,rt351,rt88,rt722,rt747,rt747,rt745,rt746],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt2,rt0,rt2,rt2,rt0,rt2,rt20,rt2,rt4,rt2,rt11,rt1,rt4,rt0,rt2,rt2,rt1,rt2,rt105,rt106,rt4,rt0,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt0,rt0,rt3,rt1,rt25,rt301,rt20,rt2,rt1,rt27,rt0,rt3,rt0,rt2,rt0,rt1,rt355,rt2,rt105,rt106,rt1,rt1,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 116788600077 4438927498 217348071 1179422 0 0 [rt3,rt2,rt0,rt2,rt3,rt3,rt2,rt723,rt1,rt1,rt724,rt2,rt3,rt1,rt4,rt0,rt3,rt0,rt1,rt725,rt726,rt1,(233782912,1086586),rt748,rt749] [rt107,rt107,rt107,rt107,rt107,rt107,rt215,rt215,rt352,rt352,rt215,rt76,rt76,rt76,rt353,rt76,rt76,rt76,rt353,rt76,rt76,(150814129,1754265),(154520862,1711923),rt748,rt749],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt4,rt1,rt0,rt0,rt25,rt0,rt20,rt3,rt0,rt0,rt2,rt1,rt18,rt3,rt1,rt0,rt0,rt2,rt105,rt106,rt1,rt627,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 128182709988 3471075909 202924386 1260898 0 0 [rt2,rt0,rt1,rt0,rt4,rt0,rt1,rt1,rt1,rt2,rt0,rt16,rt4,rt11,rt2,rt0,rt1,rt0,rt9,(140755081,1891704),(75487987,3639633),rt1,(237637288,1064814),(152404207,1736101),(157975454,1672461)] [rt548,rt548,rt548,rt548,rt548,rt548,(130588276,2044850),(130588276,2044850),rt2,(166890080,1570629),(130588276,2044850),rt361,rt361,rt361,(155520974,1700499),rt361,rt361,rt361,(155520974,1700499),rt361,rt361,(153931018,1718661),(157068446,1682822),(152404207,1736101),(157975454,1672461)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt3,rt0,rt1,rt0,rt25,rt3,rt20,rt0,rt0,rt27,rt3,rt3,rt0,rt4,rt3,rt0,rt355,rt2,rt105,rt106,rt1,rt1,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 124733947331 3116578637 212548905 1206532 0 0 [rt1,rt0,rt0,rt2,rt1,rt1,rt4,rt727,rt4,rt16,rt2,rt0,rt2,rt48,rt0,rt9,rt1,rt0,rt0,rt728,rt729,rt0,(233240831,1089648),rt750,rt751] [rt108,rt108,rt108,rt108,rt108,rt108,rt216,rt216,rt390,rt4,rt216,rt77,rt77,rt77,rt356,rt77,rt77,rt77,rt356,rt77,rt77,(152987600,1729437),(154162568,1716016),rt750,rt751],
quote90 0 141404378420 0 202924386 1260898 0 0 [rt1,rt0,rt3,rt2,rt3,rt2,rt0,(238828412,1058085),rt1,rt0,(263299511,946802),rt0,rt3,rt2,rt2,rt0,rt0,rt3,rt2,rt730,rt731,rt3,(241115309,1045167),rt752,rt753] [rt109,rt109,rt109,rt109,rt109,rt109,rt217,rt217,rt357,rt357,rt217,rt78,rt78,rt78,rt358,rt78,rt78,rt78,rt358,rt78,rt78,(157547841,1677346),(159367275,1656562),rt752,rt753],
quote90 11901 119665942810 4215240864 201246485 1274799 0 0 [rt2,rt11,rt9,rt2,rt2,rt2,rt2,rt2,rt1,rt0,rt16,rt0,rt9,rt2,rt11,rt1,rt4,rt9,rt4,(125756328,2131626),(67444043,4092166),rt4,rt1,(151096428,1751040),(157080758,1682681)] [rt549,rt549,rt549,rt549,rt549,rt549,(114016076,2362481),(114016076,2362481),(145711029,1817051),(145711029,1817051),(114016076,2362481),rt362,rt362,rt362,(138948774,1918913),rt362,rt362,rt362,(138948774,1918913),rt362,rt362,(151601233,1745274),(153318758,1725655),(151096428,1751040),(157080758,1682681)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt1,rt3,rt0,rt25,rt3,rt20,rt1,rt2,rt27,rt0,rt3,rt3,rt3,rt18,rt1,rt2,rt1,rt105,rt106,rt3,rt627,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt4,rt0,rt0,rt25,rt1,rt20,rt0,rt1,rt27,rt0,rt1,rt2,rt2,rt2,rt4,rt1,rt0,rt105,rt106,rt18,rt1,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111]]
private theorem success : checkAll p_25_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686146357766520,44266030081090840,42279457186891376,54950697756106048,37952111890895720,50096924085337632,51375749069571776,57611918109904056⟩,⟨25686143425347720,38690517569187352,37754005846529432,47750700682118280,34762957919863328,44434360851553296,45124959612803504,51788683236242688⟩,⟨24829684893223336,32620222875272148,32474315916530496,40562389347450976,30837848828530048,38783024652369296,37081413876867656,43816998957528248⟩,⟨19794157017838592,30808466283868900,32474312344208368,38681438465612456,29666571990173308,36935305772177576,37081410304545528,42250580250168776⟩,⟨18182136608246616,30021726452508260,31065402741618320,37325141924828008,28147049068967220,35959365575796612,35829764646630876,40992032598728064⟩,⟨15392596568967306,29111576233304120,29454993548928592,36412214064769768,23501328865302120,33539838622697808,34175266488215404,39856443906372416⟩,⟨9738943992713842,25261373030871368,25437164534045288,34326316235170936,19611094122343164,31638840183594552,29787120674871744,37175137763140744⟩,⟨9738936778526282,21534535534795172,24133610791453784,32192083787379784,19129638344734552,28584614492051736,29787113460684184,35401317588366456⟩,⟨680327926017127,11159936121586502,21254675243109436,30060573391104012,11971536564353264,23588521959635580,26424667220845800,33273091063298384⟩,⟨680327732379639,9874094431560134,21254675049471948,28980094897099092,11971536370715776,22163124784981856,26424667027208312,32432793465678992⟩,⟨680327538784985,9874094237965480,21254674855877296,28980094703504440,11971536177121122,22163124591387200,26424666833613656,32432793272084336⟩,⟨5428091104,8556106109297123,11271644127358116,27872603850758064,11971535582251368,20702092090975808,23243174281518380,31571487838133120⟩,⟨5326700456,8556106007906475,11271644025967468,19827744707173488,11401462616376896,20123711704743316,22673101315643908,31395350404010328⟩]
private theorem credit : claim92 p_25_8_0_0_0 mn introIndices startCap (flat92 59634762138515408) qs92 = true := by decide +kernel
private theorem amount : price p_25_8_0_0_0 lg 59634762138515408 ≤ 106930739032173055 := by decide +kernel
theorem cert : Cert p_25_8_0_0_0 vx1 106930739032173055 := approve _ lg mn tickets _ success 59634762138515408 qs92 credit amount
theorem total : totalFee p_25_8_0_0_0 106930739032173055 ≤ 110367011509055515 := by decide +kernel
end p_25_8_0_0_0_v
namespace p_25_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,157282875,903306918],
vx22,
![0,76886018778,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,762695242307,165089576686,218244938],
![15884143178054,0,0,1124349948],
![857387685425,0,0,0],
![27345895429729,379329563063,0,0],
![26707074473190,183910904676,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![720380439627,55813533913,13372966879,223247281]
    | 3 => vx48
    | 4 => ![1109525541121,66904467106,16449806233,197770245]
    | 5 => vx23
    | 7 => vx23
    | 9 => ![2266483883565,121020813381,23807943859,406010626]
    | 10 => vx23
    | 12 => ![3029472208935,130320860309,26792485158,353388532]
    | 13 => ![2144254643553,114491241602,16953919118,429532575]
    | 15 => vx51
    | 16 => ![3057293954685,149706757939,35339167805,351567912]
    | 17 => ![2525137080315,122505041649,22640075259,386409352]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt1,rt1,rt0,rt2,rt119,rt2,rt2,rt120,rt2,rt380,rt2,rt0,rt3,rt2,rt2,rt0,rt264,rt265,rt18,rt517,rt134,rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt40,rt40,rt40,rt36,rt40,rt40,rt40,rt36,rt40,rt266,rt134,rt706,rt134,rt173],
quote90 11901 70282606357 6413397050 250671290 991188 174411109 1497126 [rt2,rt1,rt4,rt2,rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt4,rt4,rt11,rt2,rt4,rt2,rt1,rt4,rt381,rt382,rt1,rt2,rt174,rt175] [rt59,rt59,rt59,rt59,rt59,rt59,rt84,rt84,rt4,rt387,rt84,rt51,rt51,rt51,rt4,rt51,rt51,rt51,rt84,rt51,rt383,rt707,rt708,rt174,rt175],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt2,rt0,rt0,rt0,rt1,rt4,rt2,rt176,rt0,rt0,rt4,rt2,rt1,rt1,rt2,rt2,rt0,rt1,rt3,rt267,rt268,rt3,rt0,rt177,rt178] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt41,rt41,rt41,rt43,rt41,rt41,rt41,rt43,rt41,rt269,rt344,rt344,rt177,rt178],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt0,rt1,rt1,rt25,rt11,rt20,rt2,rt11,rt2,rt2,rt1,rt2,rt2,rt1,rt0,rt0,rt0,rt44,rt46,rt1,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt1,rt1,rt2,rt3,rt2,rt25,rt3,rt20,rt0,rt1,rt27,rt0,rt82,rt1,rt1,rt0,rt1,rt140,rt2,rt44,rt46,rt18,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 121019972268 4269676024 218421433 1173359 0 0 [rt2,rt0,rt4,rt2,rt0,(273654451,910407),rt2,rt606,rt3,rt2,rt607,rt1,rt697,rt1,rt2,rt2,rt3,rt2,rt3,rt608,rt609,rt3,rt1,rt245,rt246] [rt81,rt81,rt81,rt81,rt81,rt81,rt93,rt93,rt247,rt247,rt93,rt16,rt16,rt16,rt93,rt16,rt16,rt16,rt93,rt16,rt610,(139321388,1913300),(143749766,1846594),rt245,rt246],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt2,rt0,rt0,rt25,rt3,rt20,rt3,rt0,rt27,rt2,rt1,rt3,rt3,rt0,rt2,rt2,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 130320067861 3377343266 202924386 1260898 0 0 [rt1,rt0,rt0,rt2,rt0,rt0,rt0,rt4,rt1,rt16,rt0,rt16,rt16,rt11,rt4,rt3,rt4,rt2,rt4,rt698,rt699,rt0,rt0,rt342,rt343] [rt101,rt101,rt101,rt101,rt101,rt101,rt141,rt141,rt4,rt611,rt141,rt86,rt86,rt86,rt141,rt86,rt86,rt86,rt141,rt86,rt700,(145027596,1827346),(145793972,1815801),rt342,rt343],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt3,rt1,rt3,rt0,rt25,rt3,rt20,rt0,rt0,rt27,rt3,rt82,rt1,rt2,rt18,rt2,rt0,rt0,rt44,rt46,rt1,rt1,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 125217972627 3093459973 221357162 1156776 0 0 [rt3,rt0,rt0,rt2,rt0,rt1,rt16,rt521,rt9,rt2,rt0,rt1,rt2,rt16,rt1,rt2,rt0,rt0,rt0,rt384,rt385,rt2,rt1,rt179,rt21] [rt61,rt61,rt61,rt61,rt61,rt61,rt73,rt73,rt228,rt228,rt73,rt52,rt52,rt52,rt73,rt52,rt52,rt52,rt73,rt52,rt386,rt709,rt710,rt179,rt21],
quote90 0 149705950134 0 250671290 991188 0 0 [rt1,rt0,rt3,rt1,rt3,rt0,rt0,rt1,rt0,rt4,rt1,rt0,rt0,rt1,rt0,rt1,rt1,rt0,rt2,(154291562,1714542),(64740505,4267181),rt1,rt0,rt701,rt702] [rt137,rt137,rt137,rt137,rt137,rt137,rt168,rt168,rt0,rt0,rt168,rt116,rt116,rt116,rt168,rt116,rt116,rt116,rt168,rt116,(131337611,2033563),(145235667,1824211),(151647864,1744741),rt701,rt702],
quote90 11901 122504260216 4099231030 207707041 1233882 0 0 [rt9,rt4,rt9,rt4,rt1,rt4,rt2,rt0,rt0,rt2,rt11,rt0,rt4,rt2,rt9,rt0,rt0,rt11,rt9,(119499528,2251793),(54996185,5046287),rt0,rt1,rt736,rt737] [rt219,rt219,rt219,rt219,rt219,rt219,rt251,rt251,rt4,(144800487,1830767),rt251,rt182,rt182,rt182,rt251,rt182,rt182,rt182,rt251,rt182,(111569528,2420832),(141255794,1884162),(142949856,1858643),rt736,rt737],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt2,rt3,rt0,rt25,rt1,rt20,rt0,rt0,rt0,rt3,rt82,rt3,rt3,rt18,rt0,rt140,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt4,rt0,rt1,rt25,rt1,rt20,rt2,rt1,rt27,rt0,rt82,rt2,rt3,rt0,rt0,rt0,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21]]
private theorem success : checkAll p_25_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686211104689012,44266094828013328,42279521933813864,54950762503028536,37952176637818208,50096988832260120,51375813816494264,57611982856826544⟩,⟨25686205764499876,38690579908339504,37754068185681584,47750763021270432,34763020259015480,44434423190705448,45125021951955656,51788745575394840⟩,⟨24829747233068992,32620285215117804,32474378256376156,40562451687296632,30837911168375704,38783086992214952,37081476216713312,43817061297373904⟩,⟨19794201946067724,30808511212098028,32474357272437500,38681483393841584,29666616918402440,36935350700406704,37081455232774656,42250625178397904⟩,⟨18182164716289164,30021754560550808,31065430849660876,37325170032870560,28147077177009776,35959393683839152,35829792754673428,40992060706770608⟩,⟨15392625110669242,29431676487133856,29455022090630452,36412242606471624,23501357407004060,33441383560667968,34175295029917288,39856472448074240⟩,⟨9303595681739202,25033157411557280,25437188793033780,34417789554767368,19129669817910612,31571954379870908,29787144933860248,37175162022129184⟩,⟨9303595117791890,21256595406651320,24242484843173320,32261607455951620,19129669253963300,28584645401280448,29787144369912936,35401348497595160⟩,⟨34057503752,11384886392496250,21254702890420224,30060601038414756,11971564211664016,23588549606946332,26424694868156580,33273118710609132⟩,⟨33156492136,9987971094553040,21254701989408608,28980121837035712,11971563310652400,22163151724918480,26424693967144964,32432820405615608⟩,⟨32953564284,9987970891625188,21254701786480756,28980121634107860,11971563107724548,22163151521990628,26424693764217112,32432820202687756⟩,⟨30787674136,8556131468880155,11271669486941148,27872629210341096,11971560941834400,20702117450558840,23243199641101412,31571513197716152⟩,⟨30684712192,8556131365918211,11271669383979204,19827770065185224,11401487974388632,20123737062755052,22673126673655644,31395375762022064⟩]
private theorem credit : claim92 p_25_8_8_0_0 mn introIndices startCap (flat92 59634814398536176) qs92 = true := by decide +kernel
private theorem amount : price p_25_8_8_0_0 lg 59634814398536176 ≤ 102791876578574584 := by decide +kernel
theorem cert : Cert p_25_8_8_0_0 vx1 102791876578574584 := approve _ lg mn tickets _ success 59634814398536176 qs92 credit amount
theorem total : totalFee p_25_8_8_0_0 102791876578574584 ≤ 106228149055457044 := by decide +kernel
end p_25_8_8_0_0_v
namespace p_25_9_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,108873343828,157282875,0],
![0,0,20183332748,0],
vx0,
![660915945787,0,0,791311171],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,759208380856,177944441196,1233959621],
![16674167031740,0,0,0],
![492494972362,355816069788,0,0],
![29904885348529,0,0,0],
![26371851282981,178923934351,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380439626,55813594358,13372966879,223247437]
    | 3 => ![1365029623367,69750665254,22062187539,191241317]
    | 4 => ![1109525541121,66904467106,16449806233,203927257]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![2355401053906,116789447963,23690947298,398585944]
    | 10 => vx17
    | 12 => ![2935540016085,127208856953,26814987945,369781604]
    | 13 => vx17
    | 15 => ![2642880444045,124734746620,23167838625,384312984]
    | 16 => ![3252639505314,134674398893,30766709895,354038424]
    | 17 => ![2550465315314,119297242079,21634024299,388900304]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt1,rt0,rt0,rt2,rt4,rt119,rt0,rt0,rt120,rt0,rt3,rt1,rt1,rt0,rt0,rt714,rt1,rt715,rt716,rt1,(227980605,1119362),rt547,rt742] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt87,rt87,rt87,rt350,rt87,rt87,rt87,rt350,rt87,rt717,rt547,(150685776,1755731),rt547,rt742],
quote90 11901 69749880967 6433893245 202924386 1260898 172663125 1511608 [rt3,rt4,rt1,rt2,rt1,rt1,rt0,rt2,rt0,rt4,rt0,rt4,rt4,rt2,rt9,rt2,rt0,rt2,rt9,rt718,rt719,rt0,rt1,rt743,rt744] [rt104,rt104,rt104,rt104,rt104,rt104,rt214,rt214,rt2,rt614,rt214,rt75,rt75,rt75,rt2,rt75,rt75,rt75,(153615458,1722265),rt75,rt75,(154147263,1716190),(156637297,1687747),rt743,rt744],
quote90 11901 66903684524 6543398436 202924386 1260898 162869309 1616558 [rt0,rt4,rt0,rt1,rt0,rt0,rt1,rt176,rt1,rt1,rt0,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt3,rt720,rt721,rt1,rt1,rt745,rt746] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt88,rt88,rt88,rt351,rt88,rt88,rt88,rt351,rt88,rt722,rt747,rt747,rt745,rt746],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt2,rt0,rt2,rt0,rt4,rt4,rt20,rt16,rt2,rt27,rt11,rt2,rt11,rt0,rt0,rt2,rt1,rt0,rt105,rt106,rt1,rt2,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt4,rt1,rt0,rt0,rt25,rt1,rt20,rt0,rt1,rt27,rt1,rt1,rt1,rt0,rt2,rt0,rt355,rt0,rt105,rt106,rt18,rt627,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 116788600077 4438927498 217348071 1179422 0 0 [rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt723,rt1,rt1,rt724,rt0,rt3,rt3,rt1,rt0,rt3,rt1,rt3,rt725,rt726,rt18,rt1,rt748,rt749] [rt107,rt107,rt107,rt107,rt107,rt107,rt215,rt215,rt352,rt352,rt215,rt76,rt76,rt76,rt353,rt76,rt76,rt76,rt353,rt76,rt76,(150814129,1754265),(154520862,1711923),rt748,rt749],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt2,rt0,rt0,rt25,rt0,rt20,rt1,rt1,rt27,rt0,rt1,rt3,rt0,rt1,rt0,rt1,rt0,rt105,rt106,rt3,rt627,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 127207954964 3513823249 246008994 1017524 0 0 [rt0,rt0,rt0,rt0,rt1,rt4,rt4,rt0,rt0,rt11,rt0,rt4,rt2,rt11,rt9,rt1,rt1,rt2,rt9,(139123762,1916277),(74613099,3682208),rt1,(237020260,1068299),(152261968,1737726),(157878144,1673573)] [rt220,rt220,rt220,rt220,rt220,rt220,rt538,rt538,rt738,rt738,rt538,rt159,rt159,rt159,rt4,rt159,rt159,rt159,rt2,rt159,rt159,(153664371,1721707),(156660616,1687480),(152261968,1737726),(157878144,1673573)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt2,rt3,rt0,rt25,rt301,rt20,rt0,rt1,rt27,rt1,rt3,rt1,rt4,rt18,rt0,rt355,rt1,rt105,rt106,rt3,rt1,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 124733947331 3116578637 202924386 1260898 0 0 [rt1,rt2,rt0,rt4,rt0,rt0,rt2,rt727,rt9,rt2,rt0,rt3,rt1,rt11,rt0,rt11,rt0,rt1,rt0,rt728,rt729,rt0,(233240831,1089648),rt750,rt751] [rt108,rt108,rt108,rt108,rt108,rt108,rt216,rt216,rt390,rt390,rt216,rt77,rt77,rt77,rt356,rt77,rt77,rt77,rt356,rt77,rt77,(152987600,1729437),(154162568,1716016),rt750,rt751],
quote90 0 134673558691 0 282263322 880149 0 0 [rt18,rt0,rt3,rt0,rt1,rt0,rt1,rt1,rt0,rt2,rt3,rt4,rt18,rt1,rt2,rt0,rt0,rt3,rt0,rt730,rt731,rt3,(241115309,1045167),rt752,rt753] [rt109,rt109,rt109,rt109,rt109,rt109,rt217,rt217,rt357,rt357,rt217,rt78,rt78,rt78,rt358,rt78,rt78,rt78,rt358,rt78,rt78,(155706607,1698378),(159367275,1656562),rt752,rt753],
quote90 11901 119296456056 4230342803 198477217 1297742 0 0 [rt2,rt11,rt9,rt0,rt0,rt1,rt1,rt0,rt0,rt0,rt11,rt0,rt2,rt0,rt9,rt1,rt4,rt9,rt2,(124929341,2147509),(67561998,4084821),rt1,rt1,(151115605,1750821),(157093878,1682531)] [rt550,rt550,rt550,rt550,rt550,rt550,(114259089,2356685),(114259089,2356685),(146021595,1812373),(146021595,1812373),(114259089,2356685),rt405,rt405,rt405,(139191786,1915252),rt405,rt405,rt405,(139191786,1915252),rt405,(101728587,2666907),(151500159,1746428),(153112011,1728016),(151115605,1750821),(157093878,1682531)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt1,rt3,rt1,rt25,rt1,rt20,rt0,rt3,rt27,rt1,rt1,rt3,rt3,rt1,rt0,rt4,rt2,rt105,rt106,rt1,rt627,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt1,rt1,rt0,rt25,rt3,rt20,rt4,rt4,rt27,rt0,rt3,rt1,rt0,rt2,rt2,rt355,rt2,rt105,rt106,rt3,rt1,rt110,rt111] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt14,rt14,rt14,rt56,rt14,rt14,rt14,rt56,rt14,rt14,rt222,rt223,rt110,rt111]]
private theorem success : checkAll p_25_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23323971812518440,41903855535842768,39917282641643304,52588523210857976,35589937345647648,47734749540089568,49013574524323696,55249743564655984⟩,⟨23323968879579780,36328343023419408,35391831300761492,45388526136350352,32400783374095384,42072186305785360,42762785067035568,49426508690474768⟩,⟨22467510348148892,30258048330197708,30112141371456056,38200214802376536,28475674283455608,36420850107294848,34719239331793208,41454824412453816⟩,⟨17431984258800638,28446293524830940,30112139585170408,36319265706574496,27304399231135340,34573133013139612,34719237545507560,39888407491130816⟩,⟨15819965574825512,27659555419087152,28703231708197220,34962970891406896,25784878035546108,33597194542375500,33467593613209764,38629861565306960⟩,⟨13030425691092632,26749405355429712,27092822671053900,34050043186895068,21139157987427416,31177667744823012,31813095610340720,37494273028497712⟩,⟨6492660840266658,23178539133745388,23074994335525556,31964146036651268,16767475360402366,29276669985074808,27424950476352004,34812967564620992⟩,⟨6492658237633586,19172369947829544,21992473442970392,29829918200414588,16767472757769294,26222448905086500,27424947873718932,33039152001401192⟩,⟨3756319176,11018263989070862,18892509998178840,27698408146173384,13906912626510060,21341813522223596,24062501975915204,30910925818367776⟩,⟨3562597480,9666330024459390,18892509804457144,26617929652084268,13906912432788364,20429555549886744,24062501782193508,30070628220664176⟩,⟨3368971290,9666329830833200,18892509610830952,26617929458458080,13906912239162174,20429555356260552,24062501588567320,30070628027037984⟩,⟨2515359700,8280596862059588,10072692162047338,25510438346969880,11039440105350120,19494490279568428,21112129752037756,29209322334344936⟩,⟨2413969056,8280596760668944,10072692060656694,18353286407356584,10513752499674216,18960495253534504,20586442146361856,29033184900222144⟩]
private theorem credit : claim92 p_25_9_0_0_0 mn introIndices startCap (flat92 57272587594323528) qs92 = true := by decide +kernel
private theorem amount : price p_25_9_0_0_0 lg 57272587594323528 ≤ 104568564487952373 := by decide +kernel
theorem cert : Cert p_25_9_0_0_0 vx1 104568564487952373 := approve _ lg mn tickets _ success 57272587594323528 qs92 credit amount
theorem total : totalFee p_25_9_0_0_0 104568564487952373 ≤ 107966897304773133 := by decide +kernel
end p_25_9_0_0_0_v
namespace p_25_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,76886018778,157282875,903306918],
vx22,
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
![0,762388123076,165089576686,1342594886],
![15884143178054,0,0,0],
![599820379598,0,0,0],
![27603462735555,563547586970,0,0],
vx32] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx34
  | some i => match i.val with
    | 1 => vx49
    | 3 => vx50
    | 4 => vx30
    | 5 => ![2144254643553,114490952910,16953919118,429532490]
    | 7 => ![2144254643553,114490952910,16953919118,429532490]
    | 9 => ![2259618028316,121347569800,23816978339,407305406]
    | 10 => vx34
    | 12 => ![3035293213349,130264715269,26766128101,353007472]
    | 13 => vx34
    | 15 => vx51
    | 16 => ![3336837252605,134588947609,28795888404,333265352]
    | 17 => ![2552431973806,120409961779,21415640750,384622312]
    | 18 => vx34
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt2,rt4,rt4,rt0,rt0,rt0,rt119,rt0,rt2,rt120,rt0,rt1,rt2,rt2,rt0,rt2,rt2,rt0,rt264,rt265,rt3,rt1,rt134,rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt40,rt40,rt40,rt36,rt40,rt40,rt40,rt36,rt40,rt266,rt134,rt706,rt134,rt173],
quote90 11901 70282606357 6413397050 250671290 991188 174411109 1497126 [rt0,rt3,rt3,rt1,rt0,rt2,rt0,rt2,rt0,rt16,rt4,rt2,rt1,rt9,rt2,rt1,rt2,rt2,rt4,rt381,rt382,rt0,rt0,rt174,rt175] [rt59,rt59,rt59,rt59,rt59,rt59,rt84,rt84,rt387,rt387,rt84,rt51,rt51,rt51,rt84,rt51,rt51,rt51,rt84,rt51,rt383,rt707,rt708,rt174,rt175],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt2,rt2,rt0,rt2,rt3,rt0,rt2,rt176,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt2,rt0,rt1,rt267,rt268,rt3,rt519,rt177,rt178] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt41,rt41,rt41,rt43,rt41,rt41,rt41,rt43,rt41,rt269,rt344,rt344,rt177,rt178],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt0,rt0,rt2,rt25,rt16,rt4,rt4,rt4,rt4,rt11,rt0,rt0,rt2,rt2,rt1,rt2,rt2,rt44,rt46,rt0,rt1,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt0,rt4,rt270,rt1,rt25,rt3,rt20,rt0,rt0,rt27,rt2,rt1,rt2,rt0,rt0,rt2,rt140,rt0,rt44,rt46,rt1,rt1,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 121346699133 4256607213 218504313 1172891 0 0 [rt2,rt1,rt0,rt1,rt4,(273758289,910042),rt0,(190566385,1363282),rt3,rt1,(193220368,1341294),rt4,(216883129,1182049),rt3,rt0,rt1,rt3,(197115379,1309025),rt1,(122723919,2189866),(50134267,5547499),rt3,(217496107,1178586),(139398525,1912138),(149760556,1766300)] [rt551,rt551,rt551,rt551,rt551,rt551,rt628,rt628,(131999451,2023593),(131999451,2023593),rt628,rt406,rt406,rt406,rt628,rt406,rt406,rt406,rt628,rt406,(101706263,2667554),(139270041,1914074),(143755954,1846501),(139398525,1912138),(149760556,1766300)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt1,rt1,rt2,rt0,rt25,rt0,rt20,rt3,rt0,rt27,rt2,rt1,rt3,rt1,rt0,rt0,rt0,rt3,rt44,rt46,rt18,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 130263915956 3379805776 245560737 1020056 0 0 [rt0,rt0,rt3,rt2,rt0,rt0,rt0,rt2,rt3,rt48,rt0,rt4,rt4,rt9,rt9,rt0,rt1,rt4,rt4,(130803782,2041604),(64337652,4295550),rt0,rt0,(141707701,1877354),(151340342,1748254)] [rt552,rt552,rt552,rt552,rt552,rt552,rt629,rt629,(169395809,1542006),(169395809,1542006),rt629,rt407,rt407,rt407,rt629,rt407,rt407,rt407,rt629,rt407,(130520352,2045873),(145071130,1826690),(145775919,1816073),(141707701,1877354),(151340342,1748254)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,(297437123,826816),rt0,rt3,rt2,rt25,rt3,rt20,rt1,rt0,rt27,rt1,rt1,rt1,rt0,rt3,rt0,rt4,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 125217972627 3093459973 221357162 1156776 0 0 [rt2,rt1,rt2,rt0,rt1,rt0,rt4,rt521,rt11,rt4,rt0,rt1,rt0,rt9,rt0,rt9,rt1,(219929139,1164843),rt1,rt384,rt385,rt1,rt612,rt179,rt212] [rt61,rt61,rt61,rt61,rt61,rt61,rt73,rt73,rt2,rt228,rt73,rt52,rt52,rt52,rt73,rt52,rt52,rt52,rt73,rt52,rt386,rt709,rt710,rt179,rt212],
quote90 0 134588159259 0 202924386 1260898 0 0 [rt3,rt1,rt0,rt2,rt1,rt2,rt0,(225142154,1135395),rt1,rt0,rt3,rt0,rt3,rt1,rt0,rt4,rt0,rt0,rt0,(136364770,1957837),(69859223,3941792),rt18,rt1,(142605394,1863832),(151954485,1741239)] [rt553,rt553,rt553,rt553,rt553,rt553,rt630,rt630,(183933657,1418233),(183933657,1418233),rt630,rt408,rt408,rt408,rt630,rt408,rt408,rt408,rt630,rt408,(141721839,1877141),(147166166,1795936),(147166166,1795936),(142605394,1863832),(151954485,1741239)],
quote90 11901 120409163738 4184863382 196473699 1314341 0 0 [rt48,rt11,rt4,rt2,rt1,rt0,rt0,(173890434,1501440),rt0,rt0,rt9,rt1,rt2,rt2,rt4,rt2,rt2,rt9,rt16,(116144913,2316221),(55495981,4998829),rt2,(215007675,1192643),rt740,rt21] [rt221,rt221,rt221,rt221,rt221,rt221,rt252,rt252,rt741,rt741,rt252,rt184,rt184,rt184,rt252,rt184,rt184,rt184,rt252,rt184,(112583453,2396650),(141459926,1881087),(142111202,1871276),rt740,rt21],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt4,rt3,rt2,rt25,rt3,rt20,rt0,rt1,rt27,rt1,rt82,rt3,rt0,rt3,rt2,rt2,rt2,rt44,rt46,rt1,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt0,rt0,rt2,rt4,rt25,rt2,rt20,rt4,rt4,rt27,rt2,rt1,rt2,rt2,rt0,rt1,rt2,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21]]
private theorem success : checkAll p_25_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23323982592627816,41903866315952144,39917293421752680,52588533990967352,35589948125757024,47734760320198944,49013585304433072,55249754344765360⟩,⟨23323977252429980,36328351396269616,35391839673611692,45388534509200544,32400791746945584,42072194678635552,42762793439885760,49426517063324960⟩,⟨22467518694761520,30258056676810336,30112149718068688,38200223148989168,28475682630068240,36420858453907480,34719247678405840,41454832759066448⟩,⟨17431992670864030,28446301936894328,30112147997233800,36319274118637888,27304407643198732,34573141425203004,34719245957570952,39888415903194208⟩,⟨15819974050553704,27659563894815340,28703240183925412,34962979367135088,25784886511274300,33597203018103692,33467602088937956,38629870041035152⟩,⟨13705978133951638,27085683916761188,26822605628999540,34050045997673100,21139160798205456,31074201093892272,31813098421118752,37494275839275736⟩,⟨9476139575179778,21851592168631520,23074995118384648,32060225605382772,16767476143261452,29209760705221868,27424951259211096,34812968347480080⟩,⟨6929786089506048,18880328938967600,21883194813265232,29902931785893040,16767475424379652,26222451571696892,27424950540329296,33039154668011560⟩,⟨6364301084,11018266597052770,18892512606160748,27698410754155304,13879306589681998,21350943886244716,24062504583897112,30910928426349692⟩,⟨5463289504,9666331925151414,18892511705149168,26617931552776292,13879305688670418,20434177672771456,24062503682885532,30070630121356200⟩,⟨5363289502,9666331825151412,18892511605149168,26617931452776288,13879305588670416,20434177572771456,24062503582885528,30070630021356200⟩,⟨2545547172,8280596892247060,10072692192234810,25510438377157352,11039440135537592,19494490309755900,21112129782225228,29209322364532408⟩,⟨2442585232,8280596789285120,10072692089272870,18353286435972760,10513752528290392,18960495282150680,20586442174978032,29033184928838320⟩]
private theorem credit : claim92 p_25_9_8_0_0 mn introIndices startCap (flat92 57272585886489232) qs92 = true := by decide +kernel
private theorem amount : price p_25_9_8_0_0 lg 57272585886489232 ≤ 100429648066527354 := by decide +kernel
theorem cert : Cert p_25_9_8_0_0 vx1 100429648066527354 := approve _ lg mn tickets _ success 57272585886489232 qs92 credit amount
theorem total : totalFee p_25_9_8_0_0 100429648066527354 ≤ 103827980883348114 := by decide +kernel
end p_25_9_8_0_0_v
namespace p_25_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,76886018778,17352682872,903306918],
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
![0,757444396935,11127729350,218244938],
![15884143178054,0,153961847337,1124349948],
![28203283115153,5250845372,0,0],
![0,563240467738,0,0],
vx32] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx35
  | some i => match i.val with
    | 1 => vx49
    | 3 => ![1384149591628,70283392973,21691587406,179790345]
    | 4 => vx30
    | 5 => vx35
    | 7 => vx35
    | 9 => ![2266483883566,121020813381,23807943859,406010626]
    | 10 => vx35
    | 12 => ![3029472208936,130320963067,26792485159,353388532]
    | 13 => ![2144254643553,114490952910,16953919118,429532575]
    | 15 => ![2576501118379,125218759114,24127938346,383045512]
    | 16 => ![3047938659316,150233844899,35558149595,352179652]
    | 17 => ![2586051190246,118121835309,19877373454,382420632]
    | 18 => ![2144254643553,114490952910,16953919118,429532575]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt2,rt0,rt1,rt0,rt119,rt1,rt1,rt120,rt0,rt380,rt2,rt0,rt0,rt0,rt2,rt2,rt264,rt265,rt3,rt517,rt134,rt173] [rt19,rt19,rt19,rt19,rt19,rt19,rt36,rt36,rt62,rt62,rt36,rt40,rt40,rt40,rt36,rt40,rt40,rt40,rt36,rt40,rt266,rt134,rt706,rt134,rt173],
quote90 11901 70282606357 6413397050 202924386 1260898 174411109 1497126 [rt2,rt4,rt2,rt1,rt0,rt0,rt0,rt4,rt0,rt4,rt4,rt11,rt2,rt16,rt11,rt1,rt0,rt1,rt0,rt381,rt382,rt4,rt0,rt174,rt175] [rt59,rt59,rt59,rt59,rt59,rt59,rt84,rt84,rt387,rt387,rt4,rt51,rt51,rt51,rt84,rt51,rt51,rt51,rt4,rt51,rt383,rt707,rt708,rt174,rt175],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt0,rt0,rt0,rt0,rt0,(243316713,1032732),rt0,rt176,rt4,rt2,rt2,rt0,rt2,rt1,rt1,rt0,rt0,rt1,rt1,rt267,rt268,rt3,rt519,rt177,rt178] [rt33,rt33,rt33,rt33,rt33,rt33,rt43,rt43,rt85,rt85,rt43,rt41,rt41,rt41,rt43,rt41,rt41,rt41,rt43,rt41,rt269,rt344,rt344,rt177,rt178],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt4,rt4,rt0,rt25,rt4,rt20,rt11,rt4,rt0,rt48,rt2,rt9,rt2,rt0,rt1,rt0,rt0,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt1,rt0,rt2,rt1,rt2,rt25,rt1,rt20,rt1,rt2,rt27,rt0,rt82,rt2,rt4,rt1,rt2,rt140,rt4,rt44,rt46,rt3,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 121019972268 4269676024 218421433 1173359 0 0 [rt2,rt1,rt4,rt0,rt0,rt1,rt0,rt606,rt1,rt0,rt607,rt1,rt1,rt3,rt0,rt2,rt1,(197609676,1304930),rt3,rt608,rt609,rt3,rt1,rt245,rt246] [rt81,rt81,rt81,rt81,rt81,rt81,rt93,rt93,rt247,rt247,rt93,rt16,rt16,rt16,rt93,rt16,rt16,rt16,rt93,rt16,rt610,(139321388,1913300),(143749766,1846594),rt245,rt246],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt4,rt0,rt0,rt4,rt25,rt0,rt20,rt18,rt2,rt27,rt1,rt1,rt18,rt3,rt0,rt0,rt2,rt2,rt44,rt46,rt18,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 130320067861 3377343266 245802546 1018690 0 0 [rt2,rt4,rt0,rt2,rt0,rt0,rt1,rt4,rt0,rt4,rt0,rt9,rt4,rt9,rt2,rt2,rt1,rt2,rt2,rt698,rt699,rt2,rt4,rt342,rt343] [rt101,rt101,rt101,rt101,rt101,rt101,rt141,rt141,rt611,rt2,rt141,rt86,rt86,rt86,rt4,rt86,rt86,rt86,rt141,rt86,rt700,(145027596,1827346),(145793972,1815801),rt342,rt343],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt3,rt0,rt270,rt1,rt25,rt3,rt20,rt0,rt0,rt27,rt3,rt1,rt4,rt1,rt1,rt1,rt140,rt0,rt44,rt46,rt1,rt1,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 125217972627 3093459973 221357162 1156776 0 0 [rt2,rt0,rt2,rt2,rt1,rt2,rt11,rt521,rt4,rt9,rt4,rt0,rt1,rt11,rt1,rt9,rt4,rt2,rt0,rt384,rt385,rt2,rt1,rt179,rt212] [rt61,rt61,rt61,rt61,rt61,rt61,rt73,rt73,rt228,rt228,rt73,rt52,rt52,rt52,rt73,rt52,rt52,rt52,rt73,rt52,rt386,rt709,rt710,rt179,rt212],
quote90 0 150233047101 0 250671290 991188 0 0 [rt0,rt0,rt3,rt1,rt3,rt1,rt0,rt1,rt0,rt4,(248853431,1001456),rt2,rt3,rt2,rt0,rt0,rt1,rt1,rt0,(154891512,1707689),(64569199,4279244),rt18,(229663125,1109858),rt734,rt735] [rt2,rt2,rt2,rt2,rt2,rt2,rt169,rt169,rt536,rt536,rt169,rt183,rt183,rt183,rt169,rt183,rt183,rt183,rt169,rt183,rt4,(145165701,1825265),(151797852,1743028),rt734,rt735],
quote90 11901 118121032187 4278385608 182361155 1431261 0 0 [rt2,rt9,rt2,rt2,rt1,rt2,rt2,rt4,rt0,rt2,rt11,rt2,rt9,rt2,rt9,rt0,rt0,rt2,rt2,(111930482,2412223),(56111583,4944505),rt4,(213413616,1201647),(140370313,1897500),(150425389,1758706)] [rt554,rt554,rt554,rt554,rt554,rt554,(112990081,2386952),(112990081,2386952),rt2,(147737239,1789412),(115601547,2326656),rt409,rt409,rt409,(115601547,2326656),rt409,rt409,rt409,(115601547,2326656),rt409,(113832310,2366864),(141057594,1887147),(141057594,1887147),(140370313,1897500),(150425389,1758706)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt2,rt3,rt0,rt25,rt3,rt20,rt0,rt0,rt27,rt18,rt82,rt3,rt3,rt3,rt0,rt2,rt1,rt44,rt46,rt3,rt1,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt2,rt1,rt1,rt25,rt2,rt20,rt0,rt2,rt27,rt1,rt82,rt0,rt0,rt2,rt2,rt140,rt1,rt44,rt46,rt1,rt60,rt22,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt6,rt6,rt12,rt12,rt6,rt7,rt7,rt7,rt6,rt7,rt7,rt7,rt6,rt7,rt47,rt102,rt65,rt22,rt21]]
private theorem success : checkAll p_25_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20463759524201532,39043643247525848,37057070353326392,49728310922541064,32729725057330732,44874537251772648,46153362236006784,52389531276339072⟩,⟨20463754183483828,33468128327323456,32531616604665540,42528311440254392,29540568677999440,39211971609689400,39902570370939616,46566293994378800⟩,⟨19607295625815376,27397833607864192,27251926649122536,35340000080043016,25615459561122096,33560635384961336,31859024609459696,38594609690120296⟩,⟨14571769369390754,25586078635421056,27251924695760520,33459050817164612,24444184341725464,31712918123729728,31859022656097680,37028192601720936⟩,⟨12959750526405672,24799340370667308,25843016659777376,32102755842987048,22924662987126272,30736979493955656,30607378564789924,35769646516887124⟩,⟨10170210920783482,24209262297247940,24232607900744780,31189828416585944,18278943217118316,28218969370782392,28952880840031588,34634058258188576⟩,⟨6615921675753165,19009893170264244,20214777218958040,29195377980691572,13907258243834850,26349542805794984,24564733359784496,31952750448053480⟩,⟨4081181868283989,16034182157143496,19020071593664336,27039194206442836,13907256004454522,23362232151771548,24564731120404168,30178935248086428⟩,⟨6834809768,10574379762709134,16032293285359266,24838191433353972,10084505174337350,20659906244532768,21202285263095636,28050709105548204⟩,⟨5933549016,9276909790540484,16032292384098514,23757712231725768,10084504273076598,19362310119935152,21202284361834884,27210410800305536⟩,⟨5660066580,9276909517058048,16032292110616078,23757711958243332,10084503999594162,19362309846452716,21202284088352448,27210410526823100⟩,⟨3453649536,7947001512960410,9294460039830726,22650219493949660,9910818649286094,18032272536115392,19205275235467288,26349103481324600⟩,⟨2243770620,7947000303081494,8620946857350308,16567944916661182,9438873858662582,17552020325133856,18059818472242268,26172964938713544⟩]
private theorem credit : claim92 p_25_9_9_0_0 mn introIndices startCap (flat92 54412362818062944) qs92 = true := by decide +kernel
private theorem amount : price p_25_9_9_0_0 lg 54412362818062944 ≤ 97569424998038445 := by decide +kernel
theorem cert : Cert p_25_9_9_0_0 vx1 97569424998038445 := approve _ lg mn tickets _ success 54412362818062944 qs92 credit amount
theorem total : totalFee p_25_9_9_0_0 97569424998038445 ≤ 100967757814859205 := by decide +kernel
end p_25_9_9_0_0_v
namespace p_26_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx20,
vx0,
![0,0,4982393018,0],
![0,114458924817,0,348415397],
vx0,
![2590319191608,0,23066980397,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7729287,1260599303,0],
![11103615158175,629861927026,122771012751,2149559504],
![35142420818266,125045720342,51942239433,0],
![0,336389031584,0,0],
vx25] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229169410,101591266257,15408134436,477363124]
  | some i => match i.val with
    | 1 => ![720380497283,55813600652,13372966653,223247959]
    | 3 => ![1438310386283,71800552193,20641795427,147044637]
    | 4 => ![1076206724283,68395936109,16975603554,157266645]
    | 5 => vx36
    | 7 => ![1515229169410,101591266257,15854077506,477363124]
    | 9 => ![1515229169410,101591266257,23178657895,477363124]
    | 10 => vx36
    | 12 => ![2565338239593,117738427154,24867170730,286186024]
    | 13 => vx36
    | 15 => ![2190649109643,113102928453,22279040883,335893184]
    | 16 => ![2774900955172,124369615444,28280353526,249741094]
    | 17 => ![2178589940643,110446206683,22155171090,364380704]
    | 18 => vx36
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt0,rt4,rt2,rt1,rt290,rt4,rt2,rt593,rt0,rt3,rt2,rt0,rt2,rt1,rt3,rt0,(120880915,2225262),(78672058,3488550),(273865017,909667),(228078054,1118811),rt235,rt236] [rt45,rt45,rt45,rt45,rt45,rt45,rt165,rt165,rt237,rt237,rt165,rt185,rt185,rt185,rt754,rt185,rt185,rt185,rt754,rt185,(97637452,2785537),rt9,(150750185,1754995),rt235,rt236],
quote90 11901 71799769135 6355025394 202924386 1260898 179389238 1455883 [rt2,rt4,rt0,rt1,rt2,rt9,rt4,(162090286,1625457),rt1,rt2,rt2,rt2,rt1,rt4,rt9,rt0,rt1,rt0,rt2,(140795514,1891095),(91818066,2970550),rt2,rt1,(152601601,1733847),(158087273,1671184)] [rt555,rt555,rt555,rt555,rt555,rt555,(91445942,2983443),(91445942,2983443),(149651133,1767550),(149651133,1767550),(91445942,2983443),rt410,rt410,rt410,rt0,rt410,rt410,rt410,rt0,rt410,(113952555,2363996),(120151959,2239262),(155728835,1698124),(152601601,1733847),(158087273,1671184)],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt4,rt4,rt2,rt1,rt0,(226147252,1129718),rt0,(136630618,1953832),rt0,rt0,(145514857,1820006),rt0,rt0,rt2,rt2,rt0,rt2,rt0,rt3,(130751152,2042397),(85187590,3211216),rt1,rt1,rt755,rt756] [rt138,rt138,rt138,rt138,rt138,rt138,rt271,rt271,rt556,rt556,rt271,rt186,rt186,rt186,rt757,rt186,rt186,rt186,rt757,rt186,(105723677,2560257),(117640868,2287490),(153217745,1726808),rt755,rt756],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt1,rt0,rt0,rt4,rt11,rt2,rt67,rt2,rt2,rt72,rt16,rt0,rt11,rt0,rt2,rt1,rt2,rt0,rt57,rt50,rt0,rt4,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,rt124,rt24,rt23],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt1,rt1,rt0,(182230701,1432342),rt594,rt291,rt0,rt0,rt72,rt1,rt3,rt2,rt0,rt1,rt2,rt523,rt2,(120283371,2236738),rt50,rt3,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,(150600799,1756702),rt24,rt23],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt0,rt2,rt2,rt464,rt1,rt292,rt1,rt0,rt72,rt0,rt3,rt18,rt2,rt0,rt3,rt1,rt1,(140350715,1897795),rt50,rt1,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,(155617635,1699394),rt24,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt2,rt0,rt1,rt1,rt0,rt0,rt67,rt18,rt0,rt72,rt1,rt3,rt3,rt3,rt2,rt0,rt523,rt2,rt57,rt50,rt3,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,rt124,rt24,rt23],
quote90 11901 117737591436 3929140785 228139109 1118466 0 0 [rt1,rt2,rt0,rt0,rt1,rt2,rt0,rt4,rt2,rt2,rt2,rt4,rt11,rt4,rt4,rt0,rt0,rt0,rt9,(144976777,1828111),(96578706,2816238),rt0,(237192033,1067329),(153375583,1725005),(158616780,1665135)] [(151628988,1744957),(151628988,1744957),(151622680,1745029),(151622680,1745029),(151622680,1745029),(151628988,1744957),(101253853,2680673),(101253853,2680673),(165701762,1584203),(165701762,1584203),(101253853,2680673),rt411,rt411,rt411,rt0,rt411,rt411,rt411,rt2,rt411,(119860838,2244853),(121197274,2219186),(156774151,1686183),(153375583,1725005),(158616780,1665135)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt0,rt1,rt595,rt0,rt192,rt67,rt0,rt377,rt72,rt3,rt3,rt2,rt1,rt1,rt2,rt3,rt4,rt57,rt50,rt1,rt249,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,rt124,rt24,rt23],
quote90 11901 113102075423 3672155673 204394795 1252592 0 0 [rt1,rt4,rt0,rt0,rt0,rt11,rt16,rt2,rt4,rt9,(162974453,1615357),rt0,rt1,rt9,rt0,rt9,rt2,rt0,rt2,(137886009,1934922),(89717775,3043316),rt2,(234510033,1082479),(152260138,1737747),rt758] [rt224,rt224,rt224,rt224,rt224,rt224,rt557,rt557,(142569947,1864366),(142569947,1864366),rt557,rt160,rt160,rt160,(184837301,1410747),rt160,rt160,rt160,(184837301,1410747),rt160,rt160,(119424583,2253232),(155001459,1706433),(152260138,1737747),rt758],
quote90 0 124368834049 0 250671290 991188 0 0 [rt3,rt4,rt3,rt0,rt18,rt0,rt1,(196391286,1315024),rt2,rt1,(204206052,1253658),rt0,rt3,rt2,rt2,rt1,rt1,rt3,rt1,(154327963,1714126),(100416006,2704968),(293748034,839782),(240729010,1047349),rt759,rt760] [rt225,rt225,rt225,rt225,rt225,rt225,rt558,rt558,rt761,rt761,rt558,rt161,rt161,rt161,rt1,rt161,rt161,rt161,rt1,rt161,rt161,(123535071,2174287),(159111947,1659479),rt759,rt760],
quote90 11901 110445387935 4592110287 202924386 1260898 0 0 [rt9,rt2,rt9,rt1,rt2,rt1,rt0,(153855292,1719526),rt2,rt0,rt16,rt4,rt16,rt2,rt4,rt1,rt9,rt9,rt4,(137546640,1940034),(89496959,3050966),(283772166,874845),(234381670,1083204),(152224238,1738157),(157829105,1674133)] [rt631,rt631,rt631,rt631,rt4,rt631,(86663979,3150984),(86663979,3150984),(141825458,1875581),(141825458,1875581),(86663979,3150984),rt363,rt363,rt363,(184382374,1414516),rt363,rt363,rt363,(184382374,1414516),rt363,rt363,(118408625,2272744),(154916617,1707402),(152224238,1738157),(157829105,1674133)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt0,rt2,rt3,rt1,rt2,rt192,rt67,rt2,rt0,rt72,rt3,rt1,rt3,rt18,rt1,rt2,rt1,rt1,rt57,rt50,rt3,rt249,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,rt124,rt24,rt23],
quote90 11901 101590214412 5208874427 141358960 1882608 0 0 [rt2,rt1,rt0,rt0,rt2,rt0,rt1,(107000874,2529796),rt0,rt0,rt72,rt1,rt3,rt2,rt1,rt2,rt1,rt523,rt1,(119061609,2260203),rt50,rt3,(227389923,1122698),rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,(150295359,1760191),rt24,rt23]]
private theorem success : checkAll p_26_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22932576964920324,41512460688244648,39525887794045184,52197128363259856,35198542498049528,47343354692491448,48622179676725576,54858348717057864⟩,⟨22932574314408416,35936948458248048,35000436735590132,44997131571178976,32009388808924024,41680791740614000,42371390501864208,49035114125303392⟩,⟨22932573623156780,31948363061126372,29720746235071500,37808819665991968,28084279147071044,36029454970910288,34327844195408648,41063429276069248⟩,⟨21426701618267164,29851649752160552,29720728144238140,35927854265642216,28084261056237684,34181721572207340,34327826104575288,39496996050198536⟩,⟨19768493245010380,29227757870598128,28799152195343964,34791735071269660,27335534167334772,33423427420657932,33275808333041480,38262794193081872⟩,⟨16141327098103576,28739926452946748,27670318489536732,34096236584170180,23102973302828624,32120079753977104,31909817054059288,37201252083187264⟩,⟨13424499208763644,24376101181048932,24376296058329932,32565837370166156,19376230196808504,30692405707943292,28213020495446044,35000375128677916⟩,⟨10667291389743484,21746690879979948,23357360028391712,30599579162398456,19376225497477012,27975463764679672,28213015796114552,33370772463791916⟩,⟨922020626337310,11003763832003680,20819342722329884,28828997927582572,10885793854623772,22405314630903316,25363671189646212,31625801526780612⟩,⟨922020345351034,9766739844800672,20819342441343608,27846217866810688,10885793573637496,20991876217858200,25363670908659936,30857441695225704⟩,⟨922020093473270,9766739592922908,20819342189465844,27846217614932924,10885793321759732,20991875965980436,25363670656782172,30857441443347940⟩,⟨30980849888,8498789838802570,10898864243445180,26838867885404496,10885792866511544,19543101425371936,21784626129106836,30069872448766896⟩,⟨30879269172,8498789737221854,10898864141864464,19397622999817144,10367423151327890,19017181724430772,21266256413923184,29916014987026064⟩]
private theorem credit : claim92 p_26_0_0_0_0 mn introIndices startCap (flat92 56881197344887584) qs92 = true := by decide +kernel
private theorem amount : price p_26_0_0_0_0 lg 56881197344887584 ≤ 103095878698282708 := by decide +kernel
theorem cert : Cert p_26_0_0_0_0 vx1 103095878698282708 := approve _ lg mn tickets _ success 56881197344887584 qs92 credit amount
theorem total : totalFee p_26_0_0_0_0 103095878698282708 ≤ 106711618555906468 := by decide +kernel
end p_26_0_0_0_0_v
namespace p_26_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx20,
vx0,
![0,0,22589924954,0],
vx0,
![0,0,0,541653093],
![625158032468,58324492804,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,565584964526,8744973516,497654107],
![7148503976310,0,120746035424,1458667702],
![8120947831398,94116027234,29329851887,0],
![27739180653353,653330722610,0,0],
![26838815956501,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229174706,101591000125,15408134221,477364263]
  | some i => match i.val with
    | 1 => ![720380497283,55813571758,13372966941,223247958]
    | 3 => ![1384212744314,71102532883,21690362616,148961213]
    | 4 => ![1076206724283,68395936109,16975603251,157266645]
    | 5 => vx37
    | 7 => ![1515229174706,101591000125,15854077797,477364263]
    | 9 => ![1515229174706,101591007175,23178658357,477364263]
    | 10 => vx37
    | 12 => ![2574953022866,121125702000,24389576698,306247883]
    | 13 => vx37
    | 15 => ![2191572190323,111719775416,22189041538,379399723]
    | 16 => ![2780426451243,128450936876,28151017190,249278683]
    | 17 => ![2138713863166,114697094842,23821443797,356244123]
    | 18 => vx37
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt0,rt4,rt4,rt1,rt290,rt1,rt4,rt593,rt0,(184670256,1412131),rt0,rt4,rt0,rt0,rt2,rt2,(105923522,2555491),(42688004,6541485),(208410967,1229906),(204645475,1251176),(134976361,1978751),(147003514,1797794)] [rt45,rt45,rt45,rt45,rt45,rt45,rt165,rt165,rt237,rt237,rt165,rt412,rt412,rt412,(87946178,3104694),rt412,rt412,rt412,(87946178,3104694),rt412,(86600197,3153587),rt9,(135262249,1974444),(134976361,1978751),(147003514,1797794)],
quote90 11901 71101723985 6381882137 202924386 1260898 177098805 1474859 [rt0,rt0,rt0,rt1,rt0,rt4,rt2,(169372002,1542278),rt0,rt11,(167251345,1566502),rt9,rt2,rt2,rt2,rt0,rt1,rt1,rt4,(128710907,2074881),(54843433,5061243),rt2,(213264538,1202489),(136952582,1948982),(148355514,1782350)] [rt559,rt559,rt559,rt559,rt559,rt559,(89405143,3054147),(89405143,3054147),(146311369,1808008),(146311369,1808008),(89405143,3054147),rt11,rt11,rt11,(112988893,2386980),rt11,rt11,rt11,(112988893,2386980),rt11,(111259642,2428223),(119413796,2253439),(140959095,1888631),(136952582,1948982),(148355514,1782350)],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt1,rt4,rt1,rt1,rt1,(226147252,1129718),rt0,(136630618,1953832),rt1,rt0,(145514857,1820006),rt4,rt4,rt1,rt0,rt0,rt2,rt2,rt3,(115793759,2322965),(49203536,5658022),(216233731,1185717),(208378777,1230088),(136035651,1962794),(147728211,1789516)] [rt138,rt138,rt138,rt138,rt138,rt138,rt271,rt271,rt556,rt556,rt271,rt413,rt413,rt413,(101369532,2677318),rt413,rt413,rt413,(101369532,2677318),rt413,(99818111,2722305),(117640868,2287490),(137729808,1937275),(136035651,1962794),(147728211,1789516)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt1,rt2,rt2,rt1,rt9,rt4,rt67,rt9,rt16,rt72,rt4,rt560,rt9,rt0,rt1,rt2,rt632,rt0,rt44,rt414,rt0,rt92,rt31,rt32] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt7,rt7,rt7,rt188,rt7,rt7,rt7,rt188,rt7,rt7,rt415,rt74,rt31,rt32],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt594,rt291,rt2,rt377,rt72,rt1,rt560,rt0,rt0,rt1,rt1,rt632,rt1,(105325978,2569743),rt414,rt633,(204419461,1252453),rt31,rt32] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt7,rt7,rt7,rt188,rt7,rt7,rt7,rt188,rt7,rt7,rt415,(135112863,1976695),rt31,rt32],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt1,rt0,rt0,rt1,rt464,rt0,rt292,rt0,rt4,rt72,rt4,rt560,rt3,rt0,rt2,rt0,rt2,rt18,(113123995,2383758),rt414,rt633,(212009699,1209578),rt31,rt32] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt7,rt7,rt7,rt188,rt7,rt7,rt7,rt188,rt7,rt7,rt415,(140129699,1901124),rt31,rt32],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt0,rt1,rt4,rt0,rt1,rt67,rt3,rt0,rt72,rt4,rt560,rt3,rt3,rt0,rt1,rt632,rt2,rt44,rt414,rt633,rt92,rt31,rt32] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt7,rt7,rt7,rt188,rt7,rt7,rt7,rt188,rt7,rt7,rt415,rt74,rt31,rt32],
quote90 11901 121124876381 3780593284 223757514 1143217 0 0 [rt2,rt0,rt0,rt1,rt2,rt9,rt1,rt2,rt0,rt4,(190095413,1367184),rt2,rt9,rt4,rt4,rt2,rt1,rt0,rt11,(128710907,2074881),(60770710,4555304),rt0,rt1,(137916234,1934467),(149014782,1774819)] [rt634,rt634,rt634,rt634,rt634,rt2,(101616568,2670155),(101616568,2670155),(166295345,1577422),rt4,(101616568,2670155),rt11,rt11,rt11,(125200318,2142305),rt11,rt11,rt11,(125200318,2142305),rt11,(123284176,2179106),(120481818,2232927),(140959095,1888631),(137916234,1934467),(149014782,1774819)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt4,rt3,rt595,rt379,rt1,rt67,rt0,rt2,rt72,rt1,rt560,rt1,rt1,rt1,rt2,rt2,rt0,rt44,rt414,rt1,rt92,rt31,rt32] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt7,rt7,rt7,rt188,rt7,rt7,rt7,rt188,rt7,rt7,rt415,rt74,rt31,rt32],
quote90 11901 111718939410 3738218866 203569118 1257256 0 0 [rt1,rt2,rt0,rt2,rt0,rt16,rt11,(154090508,1716839),rt4,rt16,rt2,rt0,rt1,rt9,rt2,rt11,rt1,rt4,rt0,(122682044,2190670),(53750625,5168242),rt4,rt1,(136774914,1951659),rt32] [rt561,rt561,rt561,rt561,rt561,rt561,(87153732,3132149),(87153732,3132149),(142626938,1863508),(142626938,1863508),(87153732,3132149),rt416,rt416,rt416,(110737482,2440677),rt416,rt416,rt416,(110737482,2440677),rt416,(109042688,2481098),(117873026,2283031),(139451879,1911335),(136774914,1951659),rt32],
quote90 0 128450096854 0 258266142 964493 0 0 [rt3,rt9,rt3,rt2,rt3,rt0,rt0,(195493116,1322465),rt2,rt0,rt1,rt2,rt3,rt1,rt2,rt0,rt2,rt0,rt2,(139016224,1917897),(64533130,4281784),(234638950,1081750),rt1,(138527926,1925252),(149433261,1770039)] [rt125,rt125,rt125,rt125,rt125,rt125,rt260,rt260,rt462,rt462,rt260,rt417,rt417,rt417,(132951687,2009249),rt417,rt417,rt417,(132951687,2009249),rt417,(130916914,2039900),(122513510,2193907),(143535424,1849823),(138527926,1925252),(149433261,1770039)],
quote90 11901 114696275864 4418364813 202924386 1260898 0 0 [rt9,rt9,rt4,rt4,rt0,rt4,rt1,rt11,rt1,rt0,rt4,rt0,rt9,rt1,rt9,rt1,rt9,rt9,rt4,(127154378,2104775),(52782737,5263009),rt0,rt0,(136617555,1954029),(148126311,1784968)] [rt562,rt562,rt562,rt562,rt562,rt562,(85159682,3212355),(85159682,3212355),(139363678,1912663),(139363678,1912663),(85159682,3212355),rt418,rt418,rt418,(108743431,2488235),rt418,rt418,rt418,(108743431,2488235),rt418,(107079156,2527929),(118698808,2267171),(140569963,1894493),(136617555,1954029),(148126311,1784968)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt3,rt2,rt379,rt192,rt67,rt4,rt0,rt72,rt1,rt0,rt18,rt3,rt3,rt1,rt632,rt0,rt44,rt414,rt633,rt92,rt31,rt32] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt7,rt7,rt7,rt188,rt7,rt7,rt7,rt188,rt7,rt7,rt415,rt74,rt31,rt32],
quote90 11901 101590214412 5208874427 141358960 1882608 0 0 [rt4,rt0,rt0,rt0,rt0,rt0,rt2,(107000874,2529796),rt0,rt377,rt72,rt1,rt560,rt1,rt1,rt4,rt0,rt632,rt4,(104104216,2598882),rt414,rt633,(203957343,1255063),rt31,rt32] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt7,rt7,rt7,rt188,rt7,rt7,rt7,rt188,rt7,rt7,rt415,(134807422,1981296),rt31,rt32]]
private theorem success : checkAll p_26_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22932502917983436,41512386641307760,39525813747108296,52197054316322968,35198468451112640,47343280645554560,48622105629788688,54858274670120976⟩,⟨22932498434122520,35936872577962152,35000360855304236,44997055690893088,32009312928638128,41680715860328096,42371314621578304,49035038245017504⟩,⟨22932497823859148,31948287261828740,29720670435773868,37808743866694336,28084203347773412,36029379171612656,34327768396111016,41063353476771616⟩,⟨21426641403513556,29851589537406944,29720667929484532,35927794050888608,28084200841484076,34181661357453732,34327765889821680,39496935835444928⟩,⟨19768448061959532,29227712687546648,28799107012292484,34791689888218188,27335488984283312,33423382237606452,33275763149990000,38262749010030392⟩,⟨16141283084624146,28739882439467492,27670274476057528,34096192570690904,23102929289349364,32120035740497796,31909773040580020,37201208069707984⟩,⟨13424475007270516,24376076979555696,24376271856836816,32565813168673040,19376205995315408,30692381506450220,28212996293952928,35000350927184788⟩,⟨10531304763979660,21746667407424068,23391327344137932,30599555689842668,19376202024921244,27975440292123924,28212992323558764,33370748991236124⟩,⟨499251383222989,11143509710698284,20819322573826576,28828977779079240,10885773706120452,22405294482399996,25363651041142904,31625781378277296⟩,⟨499248840548277,9837463201462186,20819320031151864,27846195456618932,10885771163445740,20991853807666444,25363648498468192,30857419285033944⟩,⟨499248618620963,9837462979534872,20819319809224552,27846195234691616,10885770941518426,20991853585739128,25363648276540880,30857419063106632⟩,⟨6326543948,8498765184496630,10898839589139240,26838843231098556,10885768212205604,19543076771065996,21784601474800896,30069847794460956⟩,⟨6224046120,8498765081998802,10898839486641412,19397598344594092,10367398496104838,19017157069207720,21266231758700132,29915990331803012⟩]
private theorem credit : claim92 p_26_24_24_0_0 mn introIndices startCap (flat92 56881117970224912) qs92 = true := by decide +kernel
private theorem amount : price p_26_24_24_0_0 lg 56881117970224912 ≤ 96096733283730005 := by decide +kernel
theorem cert : Cert p_26_24_24_0_0 vx1 96096733283730005 := approve _ lg mn tickets _ success 56881117970224912 qs92 credit amount
theorem total : totalFee p_26_24_24_0_0 96096733283730005 ≤ 99712473141353765 := by decide +kernel
end p_26_24_24_0_0_v
namespace p_26_2_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,3473532769,798712360],
![0,0,12080797175,0],
![0,108768006428,0,0],
![0,0,12622434354,0],
vx0,
![2600798836056,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,630535580666,0,2114049183],
![11223870831439,0,125177989078,0],
![4827947899474,112831316332,51685606329,0],
![30280837359369,505061603975,0,0],
![26360447061980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1164446127030,92503921381,15408134887,512602426]
  | some i => match i.val with
    | 1 => ![720380592706,55813600653,13372966611,223247960]
    | 3 => ![1437387892706,71788653518,20659673126,147077361]
    | 4 => ![1077201109740,68351420313,16959909432,157445920]
    | 5 => ![1200800426231,92831418588,14771335776,497108690]
    | 7 => ![1164446067851,92503921381,14324132546,512602426]
    | 9 => ![1314022419915,94142373820,16172214968,482326180]
    | 10 => ![1164446067851,92503921381,14324132360,512602426]
    | 12 => ![2135083341745,110010880977,24294318307,313795460]
    | 13 => ![1164446067851,92503921381,14324132546,512602426]
    | 15 => ![1870100952745,104984151520,21572471367,366070760]
    | 16 => ![2436657014745,119602170660,27954877762,250902706]
    | 17 => ![1956860161745,105698236818,22463644864,358413060]
    | 18 => ![1164446067851,92503921381,14324132360,512602426]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt0,rt2,rt588,rt0,rt589,rt1,rt2,rt590,rt1,rt18,rt0,rt1,rt0,rt1,rt3,rt2,(117740156,2285583),(76470057,3593034),rt3,(227812113,1120314),rt670,rt671] [rt68,rt68,rt68,rt68,rt68,rt68,rt163,rt163,rt230,rt230,rt163,rt364,rt364,rt364,(157544243,1677387),rt364,rt364,rt364,(157544243,1677387),rt364,rt364,rt9,(150574409,1757003),rt670,rt671],
quote90 11901 71787867688 6355483293 250671290 991188 179350187 1456207 [rt0,rt1,rt0,rt2,rt0,rt9,rt3,rt0,rt3,rt4,rt2,rt16,rt4,rt4,rt4,rt2,rt0,rt2,rt9,(137703735,1937668),(89599176,3047425),rt2,rt0,(152498723,1735022),(158016890,1671988)] [rt563,rt563,rt563,rt563,rt563,rt563,(86479228,3158522),(86479228,3158522),(171946549,1517545),rt0,(86479228,3158522),rt365,rt365,rt365,rt0,rt365,rt365,rt365,rt4,rt365,rt365,(120164204,2239027),(155565304,1699992),(152498723,1735022),(158016890,1671988)],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt2,rt0,rt0,rt4,rt4,(211325855,1213440),rt0,(235692205,1075801),rt0,rt2,rt4,rt2,rt2,rt0,rt0,rt1,rt0,rt0,rt1,(127567397,2096843),(83003799,3300307),rt3,(231529152,1099317),(151426451,1747270),(157283312,1680367)] [rt564,rt564,rt564,rt564,rt564,rt564,(72891379,3776222),(72891379,3776222),(144929845,1828818),(144929845,1828818),(72891379,3776222),rt366,rt366,rt366,(171005112,1525344),rt366,rt366,rt366,rt0,rt366,rt366,(117630119,2287696),(153031219,1728939),(151426451,1747270),(157283312,1680367)],
quote90 11901 92830635241 5424153274 135516770 1970611 0 0 [rt2,rt1,rt0,rt2,rt0,rt2,rt16,(191898360,1352247),rt16,rt48,rt591,rt4,rt1,rt4,rt1,rt0,rt1,rt2,rt0,(117665971,2287007),(76429751,3594946),rt1,rt0,(150357647,1759479),(156552106,1688720)] [rt79,rt79,rt79,rt79,rt79,rt79,rt164,rt164,rt231,rt231,rt164,rt367,rt367,rt367,(157461203,1678335),rt367,rt367,rt367,rt2,rt367,rt367,(115154763,2335323),(150555863,1757215),(150357647,1759479),(156552106,1688720)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt2,rt2,rt0,rt3,rt1,rt2,rt3,rt2,rt1,rt0,rt91,rt0,rt1,rt0,rt1,rt0,rt1,rt3,rt0,rt762,rt635,(273092573,912382),rt249,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt64,rt64,rt64,rt253,rt64,rt64,rt64,rt253,rt64,rt64,rt763,rt124,rt24,rt23],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt0,rt0,rt1,rt4,rt0,(185887452,1402047),rt0,rt0,rt3,(193173506,1341683),(119012329,2261150),rt4,rt0,rt1,rt0,rt0,rt0,rt3,rt3,(121503997,2213295),(78502957,3496574),rt3,(229235742,1112272),rt673,rt674] [rt94,rt94,rt94,rt94,rt94,rt94,rt258,rt258,rt439,rt439,rt258,rt368,rt368,rt368,(161732440,1629545),rt368,rt368,rt368,(161732440,1629545),rt368,rt368,(115667047,2325398),(151515369,1746255),rt673,rt674],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt4,rt2,rt0,rt1,rt122,rt4,rt0,rt1,rt455,rt91,rt3,rt3,rt1,rt3,rt1,rt1,rt3,rt0,rt762,rt635,rt1,rt1,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt64,rt64,rt64,rt253,rt64,rt64,rt64,rt253,rt64,rt64,rt763,rt124,rt24,rt23],
quote90 11901 110010083995 4268026335 222883580 1148154 0 0 [rt0,rt0,rt2,rt2,rt2,rt16,rt1,rt1,rt0,rt9,rt0,rt4,rt9,rt4,rt9,rt1,rt2,rt1,rt4,(143756333,1846495),(93537399,2910983),rt0,rt1,(153138996,1727708),(158454923,1666984)] [rt636,rt636,(139316319,1913377),rt636,rt636,rt636,(94592789,2874418),(94592789,2874418),rt2,rt2,(94592789,2874418),rt369,rt369,rt369,(192706522,1345552),rt369,rt369,rt369,rt2,rt369,rt369,(121677353,2209966),(157078454,1682707),(153138996,1727708),(158454923,1666984)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt4,rt3,rt1,(251300503,988976),rt1,rt122,rt3,rt196,rt4,rt0,rt91,rt1,rt1,rt0,rt0,rt3,rt0,rt1,rt2,rt762,rt635,(273092573,912382),rt1,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt64,rt64,rt64,rt253,rt64,rt64,rt64,rt253,rt64,rt64,rt763,rt124,rt24,rt23],
quote90 11901 104983261496 4059937330 197912512 1302421 0 0 [rt0,rt0,rt2,rt2,rt1,rt4,rt9,rt0,rt9,rt9,rt2,rt4,rt1,rt0,rt0,rt2,rt1,rt0,rt1,(136299220,1958824),(88685305,3079087),rt1,rt1,(152350146,1736719),(157915244,1673149)] [rt565,rt565,rt565,rt565,rt565,rt565,(84596464,3235332),(84596464,3235332),(168203051,1555631),(168203051,1555631),(84596464,3235332),rt370,rt370,rt370,(182710197,1428370),rt370,rt370,rt370,rt0,rt370,rt370,(119813075,2245771),(155214175,1704003),(152350146,1736719),(157915244,1673149)],
quote90 3310 119601377538 27356140 250671290 991188 0 0 [rt3,rt1,rt1,rt3,rt3,rt0,rt0,rt3,rt0,rt1,(198238484,1299720),rt0,rt1,rt1,rt1,rt2,rt2,rt3,rt0,(153785265,1720326),(99059513,2744302),rt1,(241445755,1043300),(154036777,1717453),(159069126,1659968)] [rt0,rt0,rt0,rt0,rt0,rt0,rt441,rt441,(210699019,1216981),rt1,rt441,rt371,rt371,rt371,(204083226,1254352),rt371,rt371,rt371,rt1,rt371,rt371,(124184586,2161812),(159585686,1654067),(154036777,1717453),(159069126,1659968)],
quote90 11901 105697369413 4786174855 206088415 1243025 0 0 [rt4,rt2,rt4,rt0,rt1,rt0,rt2,rt2,rt1,rt2,rt11,rt0,rt16,rt1,rt4,rt1,rt16,rt9,rt9,(138740791,1922046),(90273954,3024047),rt0,rt1,(152608428,1733769),(158091943,1671130)] [rt566,rt566,rt566,rt566,rt566,rt566,(87869411,3107354),(87869411,3107354),(174710648,1494645),(174710648,1494645),(87869411,3107354),rt372,rt372,rt372,(185983144,1401254),rt372,rt372,rt372,rt0,rt372,rt372,(120086161,2240526),(155824568,1697031),(152608428,1733769),(158091943,1671130)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt4,rt1,rt1,rt122,rt3,rt196,rt1,rt2,rt91,rt1,rt1,rt0,rt3,rt0,rt1,rt3,rt1,rt762,rt635,rt3,rt249,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt64,rt64,rt64,rt253,rt64,rt64,rt64,rt253,rt64,rt64,rt763,rt124,rt24,rt23],
quote90 11901 92503130820 5558491761 141358960 1882608 0 0 [rt1,rt0,rt1,rt0,rt2,rt0,rt1,rt196,rt0,rt0,rt91,rt1,rt3,rt0,rt0,rt1,rt2,rt1,rt2,(119410625,2253500),rt635,rt1,rt1,rt24,rt23] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt64,rt64,rt64,rt253,rt64,rt64,rt64,rt253,rt64,rt64,(114884961,2341758),(150992027,1752233),rt24,rt23]]
private theorem success : checkAll p_26_2_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19648906775136732,38228790498461056,36242217604261592,48913458173476264,31914872308265936,44059684502707856,45338509486941984,51574678527274272⟩,⟨19648904974036660,32653279117876292,31716767395218376,41713462230807232,28725719468552280,38397122400242232,39087721161492440,45751444784931640⟩,⟨19648904815408544,28946568989507664,26437077427323260,34525150858243736,24800610339322812,32745786163162048,31044175387660416,37779760468321008⟩,⟨19648904641211684,26784321332962168,26437077253126400,32644203374530484,24800610165125952,30898070681095604,31044175213463556,36213345159086800⟩,⟨19263494129083644,26274648568464308,25682835708144000,31542371689245440,24405101743439996,30163402709512440,30017044912000744,34981608476229916⟩,⟨14635290399592656,26274648317285712,24880417759582860,30883906047969204,21097005781882252,29664844235122548,28746944841012408,33931200907257484⟩,⟨9932116332995260,24232199057688360,21953238236595552,29566974990498096,17775049546485690,28551311604660920,25477010171322024,31972178853670332⟩,⟨9932113464782228,20798842994502396,20993168138872620,27738965395823616,17775046678272658,25867905508480236,25477007303108992,30412729891560148⟩,⟨878779214827471,10797602475332954,18780956910642736,26350940622147568,13136999538501764,19980100550117280,22945142197405464,28897452394727596⟩,⟨878775239181239,9580564970790344,18780952934996504,25422104289261480,13136995562855532,19140452278567304,22945138221759232,28167103609593992⟩,⟨878775114409455,9580564846018560,18780952810224720,25422104164489696,13136995438083748,19140452153795520,22945138096987448,28167103484822208⟩,⟨2419719848,8333104854124104,9471936305981194,24470050373543172,9788163990406548,18279816125718512,19260097876667892,27418499430321976⟩,⟨2319386672,8333104753790928,9471936205648018,17805038640052274,9322060958135910,17806163107690366,18793994844397256,27278096993951712⟩]
private theorem credit : claim92 p_26_2_0_0_0 mn introIndices startCap (flat92 53597528483317568) qs92 = true := by decide +kernel
private theorem amount : price p_26_2_0_0_0 lg 53597528483317568 ≤ 98239858039202029 := by decide +kernel
theorem cert : Cert p_26_2_0_0_0 vx1 98239858039202029 := approve _ lg mn tickets _ success 53597528483317568 qs92 credit amount
theorem total : totalFee p_26_2_0_0_0 98239858039202029 ≤ 101855597896825789 := by decide +kernel
end p_26_2_0_0_0_v
namespace p_27_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx6,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx20,
vx0,
![0,0,1238891577,0],
![0,114458924817,0,0],
vx0,
![2590319191608,0,26810481838,348415397],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,629869656312,124031612054,2149559504],
![11103615158175,0,0,0],
![35142420818266,125045720342,51942239433,0],
![0,336389031584,0,0],
![26360447061980,165592874120,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380497284,55813600653,13372966653,223247959]
    | 3 => ![1434391316024,71749985565,20717756365,147183512]
    | 4 => ![1076206724284,68395936109,16975603554,157266645]
    | 5 => vx24
    | 7 => ![1515229169410,101591266258,15854077506,477363124]
    | 9 => ![1515229169410,101591266258,23178657895,477363124]
    | 10 => vx24
    | 12 => ![2484150886173,118502679050,25293830910,282927806]
    | 13 => vx24
    | 15 => ![2190649022398,113102928454,22279040883,335893184]
    | 16 => ![2774900955173,124369615444,28280353526,249741094]
    | 17 => ![2180781417483,110415520163,22042689770,364710664]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt1,rt2,rt0,rt4,rt290,rt1,rt2,rt593,rt2,rt18,rt2,rt0,rt0,rt1,rt3,rt0,(120880915,2225262),(78672058,3488550),(273865017,909667),(228078054,1118811),rt235,rt236] [rt45,rt45,rt45,rt45,rt45,rt45,rt165,rt165,rt237,rt237,rt165,rt185,rt185,rt185,rt754,rt185,rt185,rt185,rt754,rt185,(97637452,2785537),rt9,(150750185,1754995),rt235,rt236],
quote90 11901 71749200679 6356970976 250671290 991188 179223312 1457258 [rt1,rt0,rt2,rt1,rt2,rt9,rt0,rt2,rt2,rt4,rt4,rt2,rt2,rt4,rt9,rt2,rt3,rt0,rt4,(141003627,1887960),(91746305,2973036),rt1,(235689235,1075818),(152589935,1733980),(158079291,1671275)] [rt567,rt567,rt567,rt567,rt567,rt567,(91298101,2988565),(91298101,2988565),rt4,(149409191,1770314),(91298101,2988565),rt373,rt373,rt373,rt0,rt373,rt373,rt373,rt0,rt373,rt373,(120203987,2238263),(155780863,1697530),(152589935,1733980),(158079291,1671275)],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt0,rt1,rt2,rt1,rt0,rt1,rt4,(136630618,1953832),rt2,rt1,(145514857,1820006),rt0,rt0,rt0,rt1,rt1,rt1,rt1,rt3,(130751152,2042397),(85187590,3211216),(279732503,889044),(231811356,1097723),rt755,rt756] [rt138,rt138,rt138,rt138,rt138,rt138,rt271,rt271,rt556,rt556,rt271,rt186,rt186,rt186,rt757,rt186,rt186,rt186,rt757,rt186,(105723677,2560257),(117640868,2287490),(153217745,1726808),rt755,rt756],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt1,rt0,rt0,rt1,rt16,rt4,rt67,rt48,rt11,rt72,rt11,rt0,rt9,rt0,rt0,rt0,rt2,rt0,rt57,rt50,rt0,rt2,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,rt124,rt24,rt23],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt1,rt3,rt4,rt0,rt594,rt291,rt2,rt0,rt72,rt0,rt3,rt1,rt2,rt0,rt2,rt523,rt0,(120283371,2236738),rt50,rt1,(227852040,1120088),rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,(150600799,1756702),rt24,rt23],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt2,rt2,rt1,rt2,rt464,rt2,rt292,rt3,rt377,rt72,rt4,rt3,rt1,rt4,rt0,rt3,rt523,rt3,(140350715,1897795),rt50,rt3,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,(155617635,1699394),rt24,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt0,rt1,rt0,rt0,rt67,rt3,rt2,rt72,rt0,rt1,rt3,rt18,rt0,rt2,rt3,rt2,rt57,rt50,rt3,rt249,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,rt124,rt24,rt23],
quote90 11901 118501768391 3895628229 232053421 1096355 0 0 [rt1,rt0,rt1,rt0,rt0,rt9,rt1,rt0,rt4,rt11,rt2,rt9,rt4,rt2,rt4,rt1,rt1,rt0,rt4,(146145708,1810503),(95092086,2859345),rt0,(237634168,1064831),(153133889,1727766),(158451429,1667024)] [rt568,rt568,rt568,rt568,rt568,rt568,(98191105,2769483),(98191105,2769483),rt4,(160689581,1641457),(98191105,2769483),rt374,rt374,rt374,rt0,rt374,rt374,rt374,rt4,rt374,rt374,(121489507,2213574),(157066384,1682845),(153133889,1727766),(158451429,1667024)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt3,rt1,rt3,rt595,rt2,rt192,rt67,rt4,rt377,rt72,rt1,rt1,rt0,rt1,rt3,rt2,rt3,rt4,rt57,rt50,rt3,rt1,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,rt124,rt24,rt23],
quote90 11901 113102075423 3672155673 204394795 1252592 0 0 [rt1,rt2,rt1,rt0,rt0,rt4,rt4,rt2,rt9,rt9,(162974453,1615357),rt2,rt1,rt16,rt1,rt9,rt0,rt0,rt0,(137886009,1934922),(89717775,3043316),rt0,(234510033,1082479),rt24,rt758] [rt224,rt224,rt224,rt224,rt224,rt224,rt557,rt557,rt4,(142569947,1864366),rt557,rt160,rt160,rt160,rt0,rt160,rt160,rt160,rt2,rt160,rt160,(119424583,2253232),(155001459,1706433),rt24,rt758],
quote90 0 124368834049 0 202924386 1260898 0 0 [rt3,rt1,rt3,rt2,rt3,rt4,rt2,(196391286,1315024),rt0,rt0,(204206052,1253658),rt0,rt3,rt2,rt0,rt0,rt2,rt0,rt1,(154327963,1714126),(100416006,2704968),rt1,(240729010,1047349),rt759,rt760] [rt225,rt225,rt225,rt225,rt225,rt225,rt558,rt558,rt761,rt761,rt558,rt161,rt161,rt161,rt1,rt161,rt161,rt161,(206877883,1238566),rt161,rt161,(123535071,2174287),(159111947,1659479),rt759,rt760],
quote90 11901 110414659050 4593366261 202226437 1266681 0 0 [rt9,rt4,rt9,rt0,rt0,rt1,rt2,rt2,rt0,rt0,rt4,rt1,rt9,rt1,rt11,rt1,rt2,rt16,rt2,(137238472,1944676),(89537089,3049576),rt3,rt1,(152230762,1738083),(157833568,1674082)] [rt637,rt637,rt637,rt637,rt4,rt637,(86746656,3147612),(86746656,3147612),(141960758,1873542),(141960758,1873542),(86746656,3147612),rt419,rt419,rt419,(184465050,1413831),rt419,rt419,rt419,(184465050,1413831),rt419,(111121705,2431513),(118396874,2272970),(154839575,1708282),(152230762,1738083),(157833568,1674082)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt2,rt1,rt1,rt379,rt192,rt67,rt0,rt0,rt72,rt3,rt3,rt1,rt3,rt3,rt0,rt1,rt2,rt57,rt50,rt3,rt249,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,rt124,rt24,rt23],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt1,rt0,rt0,rt1,rt67,rt4,rt0,rt72,rt2,rt3,rt2,rt2,rt2,rt4,rt3,rt0,rt57,rt50,rt3,rt249,rt24,rt23] [rt10,rt10,rt10,rt10,rt10,rt10,rt26,rt26,rt38,rt38,rt26,rt8,rt8,rt8,rt29,rt8,rt8,rt8,rt29,rt8,rt8,rt187,rt124,rt24,rt23]]
private theorem success : checkAll p_27_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400579170338820,37980462893663136,35993889999463676,48665130568678352,31666544703468020,43811356897909936,45090181882144072,51326350922476360⟩,⟨19400577156683024,32404951300522652,31468439577864736,41465134413453584,28477391651198636,38148794582888592,38839393344138816,45503116967578000⟩,⟨19400576465427172,28416365903396768,26188749077341880,34276822508262364,24552281989341436,32497457813180680,30795847037679040,37531432118339640⟩,⟨17894704460471632,26319652594365020,26188730986442596,32395857107846688,24552263898442152,30649724414411804,30795828946779756,35964998892403008⟩,⟨16236496087151160,25695760712738616,25267155037484444,31259737913410156,23803537009475272,29891430262798420,29743811175181976,34730797035222364⟩,⟨12609329940239444,25207929295082684,24138321331672692,30564239426306124,19570976144964560,28588082596113052,28377819896195228,33669254925323216⟩,⟨7307368289761906,21660905743557020,20844318908494188,29033860220330424,15844253046972786,27160428558107592,24681043345610308,31468397978842192⟩,⟨7307360327832086,18214710467545860,19782367278326976,27067598749964396,15844245085042966,24443483352245636,24681035383680488,29838792051357864⟩,⟨31558582084,10638751915416636,17287362309883194,25297017515135888,9502806098833932,20351579085212444,21831690777199528,28093821114333936⟩,⟨31383860224,9333387279733482,17287362135161334,24314237560628416,9502805924112072,19020441120750888,21831690602477668,27325461389043432⟩,⟨31131981706,9333387027854964,17287361883282816,24314237308749896,9502805672233554,19020440868872368,21831690350599152,27325461137164912⟩,⟨26334429524,7995383657817454,9188067231951312,23306883236917476,9502800874681372,17656019836837002,18690841772203160,26537887800279880⟩,⟨26232848808,7995383556236738,9188067130370596,17183424453758526,9050287699755330,17195989441017260,18238328597277120,26384030338539048⟩]
private theorem credit : claim92 p_27_0_0_0_0 mn introIndices startCap (flat92 53349199550513280) qs92 = true := by decide +kernel
private theorem amount : price p_27_0_0_0_0 lg 53349199550513280 ≤ 99563880903901358 := by decide +kernel
theorem cert : Cert p_27_0_0_0_0 vx1 99563880903901358 := approve _ lg mn tickets _ success 53349199550513280 qs92 credit amount
theorem total : totalFee p_27_0_0_0_0 99563880903901358 ≤ 103000153380783818 := by decide +kernel
end p_27_0_0_0_0_v
namespace p_27_10_10_0_0_v
private def lg : Ledger := ⟨vx1,vx40,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97729874899,14092925026,534748284],
vx0,
vx0,
vx0,
![0,0,5954385727,605766587],
![569129253180,40629272753,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1146061642365,9007447412,566756742],
![16564175922125,0,160871241487,545421355],
![636773002582,0,0,0],
![27535188141184,0,0,0],
![26707074473190,149765683629,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![936699246056,80976403036,13704734531,537494855]
  | some i => match i.val with
    | 1 => ![720380422160,55813530657,13372967020,223247388]
    | 3 => ![1410458780100,70885304626,21181638320,168971793]
    | 4 => ![1167781083901,64296752550,15530491351,184860973]
    | 5 => ![1077512583939,87752592950,17791357720,528274955]
    | 7 => ![1011933332300,82381525662,14805475220,532568815]
    | 9 => ![1268083431939,89667331216,18697232240,515797795]
    | 10 => ![834646798939,80346020556,13094769441,562986998]
    | 12 => ![1524415642339,100462150762,23036672292,499015095]
    | 13 => ![860211695939,80346020556,13094769441,562986998]
    | 15 => ![1697076069619,90785231898,19186684547,487711775]
    | 16 => ![1882774187939,124477323254,31290538276,475552895]
    | 17 => ![1670463700676,90071472128,20719995107,489453555]
    | 18 => ![797795331999,80346020556,13094769441,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,(234613395,1081895),rt3,rt0,rt0,rt592,rt2,(171350243,1522485),rt0,rt2,rt640,rt0,rt4,rt2,rt2,rt4,rt1,(142106446,1871348),rt0,(91562348,2979410),(36143311,7749842),rt1,(210672417,1217131),rt22,rt21] [rt117,rt117,rt117,rt117,rt117,rt117,rt198,rt198,rt276,rt276,rt198,rt83,rt83,rt83,rt764,rt83,rt83,rt83,rt764,rt83,rt83,(138641516,1923541),(139245775,1914439),rt22,rt21],
quote90 11901 70884518100 6390238965 202924386 1260898 176386107 1480764 [rt1,rt0,rt2,rt0,rt2,rt2,rt0,rt0,rt1,rt2,(147833985,1788307),rt4,rt0,rt2,rt16,rt1,rt0,(191788108,1353161),rt9,(112955969,2387765),(48779330,5708396),rt0,rt0,(141109445,1886366),(150931055,1752929)] [rt569,rt569,rt569,rt569,rt569,rt569,(79025485,3471780),(79025485,3471780),rt0,rt4,(79025485,3471780),rt420,rt420,rt420,(100495579,2702660),rt420,rt420,rt420,(100495579,2702660),rt420,(98957534,2747259),(143802446,1845801),(144594180,1833874),(141109445,1886366),(150931055,1752929)],
quote90 11901 64295969572 6643728238 204348513 1252854 153767181 1720532 [rt0,rt2,rt0,rt2,rt0,(178511318,1463157),rt0,rt2,rt4,rt1,(130707832,2043049),rt0,(191798102,1353078),rt1,rt0,rt0,rt0,rt0,rt1,(97473374,2790295),(44335662,6293035),rt1,(212908194,1204502),(140386996,1897249),(150436803,1758575)] [rt16,rt16,rt16,rt16,rt16,rt16,(69870604,3941171),(69870604,3941171),rt2,rt4,(69870604,3941171),rt421,rt421,rt421,(91340698,2987089),rt421,rt421,rt421,(91340698,2987089),rt421,(89942765,3035521),(140723531,1892179),(140723531,1892179),(140386996,1897249),(150436803,1758575)],
quote90 11901 87751807892 5625899349 144632543 1833296 0 0 [rt2,rt4,rt2,rt0,rt4,rt4,rt9,rt2,rt16,rt9,(118874132,2263804),rt11,rt4,rt4,rt0,rt4,rt1,(162244471,1623696),rt0,(103667529,2610684),(41265210,6772023),rt1,rt0,(139887805,1904768),(150095289,1762476)] [rt570,rt570,rt570,rt570,rt570,rt570,(63544833,4351381),(63544833,4351381),rt2,rt4,(63544833,4351381),rt375,rt375,rt375,(85014927,3218260),rt375,rt375,rt375,(85014927,3218260),rt375,rt375,(140733453,1892030),(142272070,1868853),(139887805,1904768),(150095289,1762476)],
quote90 11901 82380735268 5737821007 135829975 1965893 0 0 [rt1,rt0,rt4,rt3,rt1,(158164007,1670307),rt3,(197471008,1306079),rt1,rt2,(114246106,2356995),rt0,rt0,rt2,rt0,rt3,rt1,(157523151,1677628),rt1,(95487028,2847893),(40064391,6978759),rt3,rt1,(139692576,1907709),(149961726,1764002)] [rt571,rt571,rt571,rt571,rt571,rt571,(61070896,4531564),(61070896,4531564),(164052222,1603046),(164052222,1603046),(61070896,4531564),rt422,rt422,rt422,(82540990,3319188),rt422,rt422,rt422,(82540990,3319188),rt422,(81277733,3370725),(140226945,1899660),(140226945,1899660),(139692576,1907709),(149961726,1764002)],
quote90 11901 89666545779 5523787792 170212528 1532676 0 0 [rt3,rt0,rt1,rt2,rt1,rt0,rt1,rt2,rt1,rt1,(132323031,2018719),rt4,rt0,rt3,rt0,rt0,rt1,rt0,rt18,(106149376,2550104),(44754753,6233694),rt3,(216189790,1185965),(140455132,1896222),(150483417,1758043)] [rt572,rt572,rt572,rt572,rt572,rt572,(70734017,3894024),(70734017,3894024),rt0,rt0,(70734017,3894024),rt423,rt423,rt423,(92204111,2957175),rt423,rt423,rt423,(92204111,2957175),rt423,(90792964,3006065),(142158687,1870561),(142892532,1859507),(140455132,1896222),(150483417,1758043)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt0,rt1,rt2,rt0,rt0,(130454294,2046868),rt2,rt2,rt1,(165129506,1590740),(101734692,2666730),rt2,(159276761,1657596),rt3,rt0,rt2,rt0,rt4,rt0,(90800163,3005816),(36818095,7605728),rt3,rt60,rt22,(149600654,1768127)] [rt42,rt42,rt42,rt42,rt42,rt42,rt448,rt448,rt643,rt643,rt448,rt83,rt83,rt83,(75852943,3622316),rt83,rt83,rt83,(75852943,3622316),rt83,(74692044,3677898),(138917118,1919390),rt65,rt22,(149600654,1768127)],
quote90 11901 100461361779 4686780248 204619533 1251323 0 0 [rt0,rt0,rt0,rt0,rt1,rt11,rt1,rt1,rt0,rt9,(150412811,1758849),rt9,rt11,rt9,rt4,rt2,rt2,rt0,rt9,(118038254,2279857),(49448450,5628939),rt2,rt0,(141218230,1884727),(151005478,1752079)] [rt573,rt573,rt573,rt573,rt573,rt573,rt197,rt197,rt0,rt4,rt197,rt424,rt424,rt424,(101874105,2662687),rt424,rt424,rt424,(101874105,2662687),rt424,(100314962,2707898),(144075734,1841684),(145864751,1814735),(141218230,1884727),(151005478,1752079)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt2,(229732738,1109464),rt2,rt1,rt645,(134450059,1986679),rt3,(178963832,1459408),rt2,(168057903,1557289),(103538849,2614415),rt1,(161301865,1634463),rt0,rt1,rt3,rt0,(146600053,1803659),rt2,(90800163,3005816),(37286214,7508594),rt18,rt60,rt22,(149652721,1767532)] [rt42,rt42,rt42,rt42,rt42,rt42,rt450,rt450,rt644,rt644,rt450,rt83,rt83,rt83,(76817366,3576554),rt83,rt83,rt83,(76817366,3576554),rt83,(75641706,3632339),rt65,rt65,rt22,(149652721,1767532)],
quote90 11901 90784448015 4738120065 176024558 1483759 0 0 [rt1,rt4,rt2,rt0,rt2,rt1,rt2,rt1,rt2,rt11,(162597735,1619660),rt0,rt4,rt4,rt0,rt2,rt0,rt0,rt2,(107490342,2518122),(52610033,5279919),rt1,(216696995,1183100),(141732238,1876985),(151357129,1748062)] [rt574,rt574,rt574,rt574,rt574,rt574,(86917530,3140640),(86917530,3140640),rt1,rt0,(86917530,3140640),rt425,rt425,rt425,(108387624,2496722),rt425,rt425,rt425,(108387624,2496722),rt425,(106728795,2536285),(143227773,1854457),(143227773,1854457),(141732238,1876985),(151357129,1748062)],
quote90 0 124476535063 0 202924386 1260898 0 0 [rt3,rt0,rt3,rt0,rt3,rt1,rt1,rt3,rt4,rt4,(175702750,1486425),rt2,rt1,rt2,rt4,rt1,rt1,rt0,rt4,(140651585,1893263),(56010349,4953438),rt3,(229239849,1112249),(142285058,1868657),(151735333,1743742)] [rt575,rt575,rt575,rt575,rt575,rt575,(93922890,2897627),(93922890,2897627),rt3,rt3,(93922890,2897627),rt426,rt426,rt426,(115392984,2330662),rt426,rt426,rt426,(115392984,2330662),rt426,(113626939,2371762),(146755811,1801313),(151518084,1746224),(142285058,1868657),(151735333,1743742)],
quote90 11901 90070685530 5424880379 190091627 1367216 0 0 [rt9,rt4,rt16,rt2,rt2,rt11,rt0,rt0,rt1,rt4,rt11,rt0,rt4,rt1,rt4,rt2,rt9,rt4,rt11,(111691193,2417930),(52122737,5332586),rt0,(218285918,1174125),(141653013,1878178),rt21] [rt9,rt9,rt9,rt9,rt9,rt9,(85913599,3181597),(85913599,3181597),rt2,rt1,(85913599,3181597),rt427,rt427,rt427,(107383693,2520666),rt427,rt427,rt427,(107383693,2520666),rt427,(105740228,2559863),(144277986,1838637),(144277986,1838637),(141653013,1878178),rt21],
quote90 11901 80344931026 6026267517 107086614 2527751 0 0 [rt0,rt0,rt0,(220873555,1159508),rt645,rt592,rt1,rt2,rt3,rt4,rt640,rt0,(156357616,1690942),rt3,rt3,rt0,rt1,(142106446,1871348),rt0,(90800163,3005816),(36143311,7749842),rt3,rt60,rt22,rt21] [rt42,rt42,rt42,rt42,rt42,rt42,rt198,rt198,rt276,rt276,rt198,rt83,rt83,rt83,rt764,rt83,rt83,rt83,rt764,rt83,rt83,(138641516,1923541),rt65,rt22,rt21],
quote90 11901 80975618204 6002002397 125731440 2132104 0 0 [rt1,rt2,(279688407,889199),rt2,rt2,rt4,rt2,(188293882,1382110),rt2,rt0,(108936714,2483626),rt2,(167360780,1565252),rt0,rt0,rt1,rt0,(152106731,1739500),rt2,(92471301,2947918),(38686780,7231813),rt3,(211016218,1215189),(139468605,1911083),(149808500,1765752)] [rt576,rt576,rt576,rt576,rt576,rt576,(58232731,4757322),(58232731,4757322),(156428176,1690136),(156428176,1690136),(58232731,4757322),rt428,rt428,rt428,(79702825,3439641),rt428,rt428,rt428,(79702825,3439641),rt428,(78483004,3497521),(139473013,1911016),(139473013,1911016),(139468605,1911083),(149808500,1765752)]]
private theorem success : checkAll p_27_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨12812680289501904,31392564012826224,29405991118626764,42077231687841440,25078645822631108,37223458017073024,38502283001307160,44738452041639440⟩,⟨12812676748032372,25817050891872000,24880539169214080,34877234004802936,21889491242547976,31560894174237944,32251492935488152,38915216558927344⟩,⟨12812676558427472,22110340732526588,19600849170342196,27688922601262652,17964382082341732,25909557906180976,24207947130679332,30943532211339932⟩,⟨12812676063321708,19948092755072192,19600848675236432,25807974796640504,17964381587235968,24061842103205624,24207946635573568,29377116581196824⟩,⟨12812675870205688,19438419941116852,18846607080796556,24706143061897980,17596402428126072,23327174082164992,23180816284653280,28145379848882512⟩,⟨10649694770074818,19438418390420860,18092364128776704,24047676121104344,15578545996267912,22828614308257696,21919891351492064,27094970980392664⟩,⟨8657986866149442,18773158519594684,15965857526765030,22730715698526500,13830748168815706,21992616049757216,19133415521366032,25135919561698752⟩,⟨6164024138025894,16344573072274646,14971947072146086,21106517870351980,12685654680938310,19926374253355276,19133414410420956,23694757807037428⟩,⟨8274134328,9572871646691734,13210358237802538,20154124663217008,7325637400065112,16898500772622514,16952800528696768,22405124505403704⟩,⟨6508346538,8398285418013465,13203283051056074,19302127017010264,7325635634277322,15723914543944244,16952798762908978,21736125932658008⟩,⟨6218679718,8398285128346645,13203282761389254,19302126727343448,7325635344610502,15723914254277424,16952798473242158,21736125642991192⟩,⟨5138203108,7194334973407294,6754398261776318,18427815847551720,7184612545933378,14519964099338076,13939005669506586,21050402835382724⟩,⟨5034784196,7194334869988382,6754398158357406,13948727993561592,6842488280241595,14171124513731982,13596881403814804,20925517637305192⟩]
private theorem credit : claim92 p_27_10_10_0_0 mn introIndices startCap (flat92 46761283395811432) qs92 = true := by decide +kernel
private theorem amount : price p_27_10_10_0_0 lg 46761283395811432 ≤ 82850017155887566 := by decide +kernel
theorem cert : Cert p_27_10_10_0_0 vx1 82850017155887566 := approve _ lg mn tickets _ success 46761283395811432 qs92 credit amount
theorem total : totalFee p_27_10_10_0_0 82850017155887566 ≤ 86286289632770026 := by decide +kernel
end p_27_10_10_0_0_v
namespace p_27_10_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,3473532769,481633385],
![0,0,11127995950,516936234],
vx0,
![0,0,8115787118,0],
vx0,
![669266847556,52141714139,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,760085801155,165979320606,1302016377],
![16364030891931,0,0,0],
![28139869460640,0,0,0],
![0,544968992107,0,0],
![26707074473191,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx38
  | some i => match i.val with
    | 1 => ![720380592706,55813534866,13372966602,223248427]
    | 3 => ![1388992477706,70349740968,21597716978,179473247]
    | 4 => ![1048627921592,69665670846,17410815194,201757227]
    | 5 => ![1200800420027,92901069150,14771335703,497108690]
    | 7 => vx38
    | 9 => ![1297865208577,94911259800,17060285567,489960987]
    | 10 => vx38
    | 12 => ![2138305774745,108607031874,23715183029,434935047]
    | 13 => ![1164446109952,92503919838,14324132360,512602682]
    | 15 => ![1977042320099,102066807228,20854385115,445493767]
    | 16 => ![2380115102866,123407541234,29278356809,419104267]
    | 17 => ![1955535276076,102286819962,20965080857,446901207]
    | 18 => vx38
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt1,rt2,rt0,rt2,rt1,rt589,rt1,rt0,rt590,rt0,(177808207,1468982),rt0,rt1,rt0,rt0,(161601930,1631036),rt1,(102782763,2636339),(41101787,6799224),rt3,rt0,rt577,rt765] [rt68,rt68,rt68,rt68,rt68,rt68,rt163,rt163,rt230,rt230,rt163,rt189,rt189,rt189,rt766,rt189,rt189,rt189,rt766,rt189,(83382273,3284867),rt577,(139380078,1912416),rt577,rt765],
quote90 11901 70348959484 6410844165 202924386 1260898 174628827 1495322 [rt2,rt2,rt2,rt0,rt1,rt9,rt2,rt1,rt0,rt2,(158362454,1668040),rt11,rt2,rt2,rt4,rt0,rt0,rt0,rt4,(125316326,2140077),(53344737,5207983),rt2,rt2,rt767,rt768] [rt229,rt229,rt229,rt229,rt229,rt229,rt578,rt578,rt769,rt769,rt578,rt190,rt190,rt190,rt770,rt190,rt190,rt190,rt770,rt190,(108219272,2500737),(144170258,1840260),(145013469,1827558),rt767,rt768],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt2,rt2,rt1,rt1,rt1,rt1,rt1,(232206819,1095489),rt0,rt0,(134342378,1988301),rt2,rt0,rt1,rt2,rt0,rt1,rt0,rt1,(113845362,2366553),(47112325,5914940),rt1,rt1,(140147058,1900863),(150272653,1760450)] [rt579,rt579,rt579,rt579,rt579,rt579,(71813471,3835081),(71813471,3835081),(142786641,1861102),(142786641,1861102),(71813471,3835081),rt429,rt429,rt429,(97061202,2802247),rt429,rt429,rt429,(97061202,2802247),rt429,(95575718,2845321),(141624754,1878604),(142145728,1870756),(140147058,1900863),(150272653,1760450)],
quote90 11901 92900276882 5421386901 135516770 1970611 0 0 [rt0,rt4,rt0,rt0,rt0,rt9,rt2,rt0,rt9,rt9,rt591,rt9,rt0,rt4,rt4,rt0,rt1,(161443456,1632846),rt2,(102708578,2638490),(41061480,6805934),rt4,rt1,rt771,rt772] [rt79,rt79,rt79,rt79,rt79,rt79,rt164,rt164,rt231,rt231,rt164,rt191,rt191,rt191,rt773,rt191,rt191,rt191,rt773,rt191,(83300505,3288203),(139153407,1915831),(139361532,1912696),rt771,rt772],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt4,rt0,rt0,rt3,rt1,rt2,rt1,rt196,rt4,rt455,rt91,rt0,rt254,rt0,rt0,rt0,rt0,rt272,rt2,rt255,rt256,rt3,rt60,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21],
quote90 11901 94910452274 5314035763 156516312 1689129 0 0 [rt2,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt0,(117872092,2283049),rt0,rt0,rt18,rt0,rt3,rt3,(168431562,1553020),rt18,(108979674,2482601),(42838833,6518291),rt3,rt1,rt774,rt775] [rt226,rt226,rt226,rt226,rt226,rt226,rt580,rt580,rt776,rt776,rt580,rt162,rt162,rt162,rt777,rt162,rt162,rt162,rt777,rt162,rt162,(139879331,1904896),(140929306,1889080),rt774,rt775],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt4,rt2,rt0,rt2,rt1,rt2,rt4,rt2,rt18,rt2,rt91,rt0,rt254,rt1,rt3,rt2,rt0,rt272,rt0,rt255,rt256,rt3,rt60,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21],
quote90 11901 108606244737 4329590927 202924386 1260898 0 0 [rt1,rt2,rt0,rt0,rt4,rt9,rt1,rt2,rt0,rt9,rt0,rt9,rt4,rt2,rt9,rt0,rt2,rt0,rt4,(127212269,2103664),(58228134,4757727),rt0,rt2,(141954258,1873640),(151509021,1746327)] [rt581,rt581,rt581,rt581,rt581,rt581,(94714353,2870298),(94714353,2870298),rt0,rt4,(94714353,2870298),rt430,rt430,rt430,(119962083,2242909),rt430,rt430,rt430,(119962083,2242909),rt430,(118126111,2278170),(145487455,1820419),(145487455,1820419),(141954258,1873640),(151509021,1746327)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt3,rt2,rt3,rt1,rt122,rt3,rt0,rt0,rt2,rt91,rt1,rt254,rt1,rt1,rt3,rt0,rt272,rt2,rt255,rt256,rt1,rt0,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21],
quote90 11901 102066019091 4199274567 191324562 1357001 0 0 [rt0,rt2,rt1,rt0,rt0,rt0,rt4,rt1,rt4,rt9,(165802728,1583050),rt2,rt0,rt9,rt2,rt16,rt0,rt4,rt0,(119374467,2254194),(55275241,5018964),rt1,(217151231,1180534),(141474179,1880872),(151180582,1750079)] [rt582,rt582,rt582,rt582,rt582,rt582,(88630777,3080976),(88630777,3080976),rt0,(176224472,1482103),(88630777,3080976),rt431,rt431,rt431,(113878508,2365762),rt431,rt431,rt431,(113878508,2365762),rt431,(112135642,2407330),(143528004,1849935),(143528004,1849935),(141474179,1880872),(151180582,1750079)],
quote90 0 123406753364 0 202924386 1260898 0 0 [rt1,rt0,rt18,rt2,rt3,rt0,rt0,(304721365,801213),rt1,rt1,(194248227,1332779),rt1,rt3,rt2,rt0,rt2,rt1,rt1,rt2,(142453840,1866115),(62655903,4413981),rt3,(225880735,1131223),(142674122,1862797),(152001504,1740702)] [rt199,rt199,rt199,rt199,rt199,rt199,rt457,rt457,(206457950,1240938),(206457950,1240938),rt457,rt432,rt432,rt432,(129084209,2067711),rt432,rt432,rt432,(129084209,2067711),rt432,(127108626,2105654),(147973219,1786717),(149297848,1771586),(142674122,1862797),(152001504,1740702)],
quote90 11901 102286026547 4925605815 192340122 1348587 0 0 [rt11,rt9,rt9,rt0,rt1,rt2,rt2,rt4,rt0,rt4,rt4,rt2,rt11,rt1,rt48,rt2,rt9,rt2,rt4,(119677743,2248370),(54881424,5057523),rt0,rt1,(141410153,1881836),rt21] [rt583,rt583,rt583,rt583,rt583,rt583,(87819432,3109085),(87819432,3109085),rt2,rt0,(87819432,3109085),rt433,rt433,rt433,(113067163,2385113),rt433,rt433,rt433,(113067163,2385113),rt433,(111336715,2426385),(143603823,1848792),(143603823,1848792),(141410153,1881836),rt21],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt4,rt0,rt0,rt1,rt0,rt122,rt3,rt0,rt0,rt2,rt91,rt1,rt254,rt3,rt3,rt18,rt1,rt272,rt2,rt255,rt256,rt3,rt60,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt4,rt0,rt2,rt1,rt2,rt4,rt0,rt196,rt2,rt2,rt91,rt4,rt254,rt4,rt0,rt1,rt2,rt272,rt2,rt255,rt256,rt3,rt60,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21]]
private theorem success : checkAll p_27_10_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨15755262998218274,34335146721542592,32348573827343132,45019814396557808,28021228531347476,40166040725789392,41444865710023528,47681034750355808⟩,⟨15755258863240990,28759633007080624,27823121284422708,37819816120011552,24832073357756600,34503476289446572,35194075050696776,41857798674135968⟩,⟨15755258712907670,25052922887006792,22543431324822384,30631504755742864,20906964236821944,28852140060661184,27150529285159540,33886114365820136⟩,⟨15755258564940658,22890675256691148,22543431176855372,28750557298259460,20906964088854932,27004424604824580,27150529137192528,32319699082815772⟩,⟨15369847912276468,22381002351657136,21789189491336828,27648725472438264,20511455526632828,26269756492705280,26123398695193572,31087962259422748⟩,⟨10741644212176322,22381002129869360,20986771572166504,26990259860552848,17203359594465902,25771198047706204,24853298653596060,30037554719841128⟩,⟨8816596042431400,19460798560199808,18059589863379448,25673326617281988,13881401173269578,24667837605802684,21583361798105916,28078530480454228⟩,⟨6077288137236044,16905196585121204,17089816459031606,23845318986441572,13881400268890614,21974259099098004,21583360893726952,26519083482178116⟩,⟨5055339148,10146779157488916,14887310551897482,22457294263402488,8236876302426403,18383650404576168,19051495838660216,25003806035982352⟩,⟨3799063900,8901774943894678,14887309295622234,21528460649887360,8236875046151155,17138646190981930,19051494582384968,24273459970219728⟩,⟨3633412494,8901774778243272,14887309129970828,21528460484235952,8236874880499749,17138646025330524,19051494416733560,24273459804568320⟩,⟨2642169768,7625645755748581,7914170651044900,20576406326822312,8089478567601899,15862517002835834,16003646576477030,23524855383601032⟩,⟨2538753224,7625645652332037,7914170547628356,15539813661207168,7704265324879063,15470284935272276,15618433333754194,23384452944147408⟩]
private theorem credit : claim92 p_27_10_8_0_0 mn introIndices startCap (flat92 49703874474445656) qs92 = true := by decide +kernel
private theorem amount : price p_27_10_8_0_0 lg 49703874474445656 ≤ 88111209054332573 := by decide +kernel
theorem cert : Cert p_27_10_8_0_0 vx1 88111209054332573 := approve _ lg mn tickets _ success 49703874474445656 qs92 credit amount
theorem total : totalFee p_27_10_8_0_0 88111209054332573 ≤ 91547481531215033 := by decide +kernel
end p_27_10_8_0_0_v
namespace p_27_11_8_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx39,
vx0,
![0,0,0,516936234],
![0,52141714139,0,0],
![0,0,9843691913,0],
![669266847556,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197521809003,165979320606,509244035],
![16364030891931,562575593838,0,792772342],
![185538565787,0,0,0],
![27954330894854,544957390421,0,0],
vx32] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1164446109952,92503949294,14324132360,512602682]
  | some i => match i.val with
    | 1 => ![720380592706,55813534866,13372966612,223248427]
    | 3 => ![1388992477706,70349740968,21597716978,179473247]
    | 4 => ![1126777585996,66132212157,16177556645,196639927]
    | 5 => ![1200800420027,92901069150,14771335845,497108690]
    | 7 => vx55
    | 9 => ![1297865207359,94911259800,17060285930,489960987]
    | 10 => vx55
    | 12 => ![2095358149485,109061262774,23910613256,437747007]
    | 13 => vx55
    | 15 => ![1932954898687,102412883244,21028494333,448380187]
    | 16 => ![2377436892435,123312805956,29341047749,419279467]
    | 17 => ![1751138575147,99348587478,19486720839,460283567]
    | 18 => ![1164446109952,92503949294,14324132360,512602682]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt9,rt1,rt1,rt0,rt588,rt1,rt589,rt1,rt0,rt590,rt0,(177808207,1468982),rt2,rt2,rt2,rt2,(161601930,1631036),rt2,(102782763,2636339),(41101787,6799224),rt18,(210875612,1215984),rt577,rt765] [rt68,rt68,rt68,rt68,rt68,rt68,rt163,rt163,rt230,rt230,rt163,rt189,rt189,rt189,rt766,rt189,rt189,rt189,rt766,rt189,(83382273,3284867),rt577,(139380078,1912416),rt577,rt765],
quote90 11901 70348959484 6410844165 250671290 991188 174628827 1495322 [rt1,rt0,rt2,rt2,rt1,rt9,rt0,rt0,rt0,rt9,(158362454,1668040),rt4,rt2,rt16,rt4,rt2,rt0,rt2,rt11,(125316326,2140077),(53344737,5207983),rt2,rt0,rt767,rt768] [rt229,rt229,rt229,rt4,rt229,rt229,rt578,rt578,rt769,rt769,rt578,rt190,rt190,rt190,rt770,rt190,rt190,rt190,rt770,rt190,(108219272,2500737),(144170258,1840260),(145013469,1827558),rt767,rt768],
quote90 11901 66131425280 6573110509 202924386 1260898 160173768 1647350 [rt1,rt0,rt1,rt1,rt0,(202333294,1265795),rt1,rt0,rt1,rt0,(139857527,1905224),rt0,rt4,rt1,rt2,rt4,rt1,rt2,rt3,(110466571,2447138),(48543323,5736422),rt18,rt0,(140379709,1897358),(150431817,1758632)] [rt584,rt584,rt584,rt584,rt584,rt584,rt194,rt194,(148648451,1779004),(148648451,1779004),rt194,rt434,rt434,rt434,(100009355,2716759),rt434,rt434,rt434,(100009355,2716759),rt434,(98478751,2761142),(141301030,1883480),(141301030,1883480),(140379709,1897358),(150431817,1758632)],
quote90 11901 92900276882 5421386901 135516770 1970611 0 0 [rt1,rt2,rt1,rt2,rt0,rt9,rt11,rt0,rt2,rt4,rt591,rt11,rt2,rt4,rt0,rt0,rt4,(161443456,1632846),rt0,(102708578,2638490),(41061480,6805934),rt1,(210847553,1216142),rt771,rt772] [rt79,rt79,rt79,rt79,rt79,rt79,rt164,rt164,rt231,rt231,rt164,rt191,rt191,rt191,rt773,rt191,rt191,rt191,rt773,rt191,(83300505,3288203),(139153407,1915831),(139361532,1912696),rt771,rt772],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt4,rt2,rt0,rt3,rt1,rt122,rt3,rt196,rt4,rt0,rt91,rt1,rt254,rt0,rt0,rt0,rt1,rt272,rt0,rt255,rt256,rt3,rt60,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21],
quote90 11901 94910452274 5314035763 156516312 1689129 0 0 [rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt1,rt3,(191322743,1357016),(117872092,2283049),rt1,rt9,rt3,rt0,rt0,rt3,rt4,rt3,(108979674,2482601),(42838833,6518291),rt18,(213219522,1202744),rt774,rt775] [rt226,rt226,rt226,rt226,rt226,rt226,rt580,rt580,rt776,rt776,rt580,rt162,rt162,rt162,rt777,rt162,rt162,rt162,rt777,rt162,rt162,(139879331,1904896),(140929306,1889080),rt774,rt775],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt1,rt0,rt0,rt122,rt2,rt4,rt3,rt455,rt91,rt0,rt254,rt1,rt3,rt1,rt0,rt272,rt4,rt255,rt256,rt1,rt60,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21],
quote90 11901 109060472132 4309671036 219363354 1168039 0 0 [rt0,rt1,rt2,rt0,rt2,rt4,rt1,rt4,rt2,rt9,rt4,rt11,rt16,rt4,rt11,rt0,rt1,rt1,rt11,(127747695,2093380),(57441720,4827125),rt1,rt0,(141826404,1875566),(151421551,1747326)] [rt139,rt139,rt4,rt139,rt139,rt139,rt259,rt259,rt638,rt638,rt259,rt435,rt435,rt435,(118341906,2274026),rt435,rt435,rt435,(118341906,2274026),rt435,(116530730,2308811),(145621311,1818402),(145621311,1818402),(141826404,1875566),(151421551,1747326)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt1,rt1,rt3,rt639,rt122,rt1,rt0,rt0,rt2,rt91,rt3,rt254,rt0,rt2,rt1,rt0,rt272,rt0,rt255,rt256,rt3,rt60,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21],
quote90 11901 102412060449 4182746476 192921897 1343767 0 0 [rt3,rt2,rt0,rt0,rt1,rt4,rt4,rt0,rt4,rt11,rt2,rt2,(235630868,1076147),rt11,rt0,rt9,rt0,rt1,rt0,(119851479,2245033),(54467956,5098007),rt1,(217331655,1179515),(141342931,1882849),(151090791,1751105)] [rt585,rt585,rt585,rt585,rt585,rt585,rt48,rt48,rt2,(172917584,1509500),rt48,rt436,rt436,rt436,(112215334,2405430),rt436,rt436,rt436,(112215334,2405430),rt436,(110497922,2446390),(143647257,1848138),(143647257,1848138),(141342931,1882849),(151090791,1751105)],
quote90 0 123312023104 0 250671290 991188 0 0 [rt18,rt0,rt3,rt0,rt3,rt2,rt2,rt3,rt2,rt1,(194059215,1334345),rt1,rt3,rt0,rt0,rt0,rt0,rt0,rt2,(142625597,1863528),(62606861,4417434),rt1,rt1,(142666149,1862917),(151996049,1740764)] [rt586,rt586,rt586,rt586,rt586,rt586,(103735441,2608714),(103735441,2608714),rt1,(206257057,1242073),(103735441,2608714),rt9,rt9,rt9,(128983172,2069652),rt9,rt9,rt9,(128983172,2069652),rt9,(127009135,2107565),(147953188,1786946),(149340787,1771095),(142666149,1862917),(151996049,1740764)],
quote90 11901 99347797337 5045699319 178777185 1460954 0 0 [rt11,rt16,rt16,rt0,rt0,rt0,rt0,rt9,rt1,rt2,rt4,rt0,rt48,rt1,rt2,rt0,rt9,rt9,rt2,(115627442,2326159),(51138719,5438938),rt0,rt1,(140801666,1891002),(150720493,1755335)] [rt587,rt587,rt587,rt587,rt587,rt587,(80108680,3420383),(80108680,3420383),(159279996,1657559),(159279996,1657559),(80108680,3420383),rt437,rt437,rt437,(105356411,2569017),rt437,rt437,rt437,(105356411,2569017),rt437,(103743972,2608467),(142591248,1864045),(142591248,1864045),(140801666,1891002),(150720493,1755335)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt1,rt2,rt3,rt2,rt122,rt1,rt2,rt2,rt4,rt91,rt1,rt254,rt1,rt3,rt3,rt2,rt2,rt2,rt255,rt256,rt3,rt1,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt0,rt4,rt1,rt0,rt2,rt1,rt196,rt0,rt4,rt91,rt2,rt254,rt0,rt0,rt1,rt1,rt272,rt2,rt255,rt256,rt3,rt1,rt22,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt37,rt37,rt49,rt49,rt37,rt35,rt35,rt35,rt121,rt35,rt35,rt35,rt121,rt35,rt35,rt257,rt65,rt22,rt21]]
private theorem success : checkAll p_27_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707768537627060,32287652260951380,30301079366751912,42972319935966592,25973734070756256,38118546265198184,39397371249432320,45633540289764592⟩,⟨13707764402649772,26712138546489404,25775626823831484,35772321659420340,22784578897165416,32455981828855344,33146580590105560,39810304213544752⟩,⟨13707764178905528,23005428353004648,20495936790820244,28584010221740712,18859469702819812,26804645526659044,25103034751157400,31838619831818000⟩,⟨13707764014382460,20843180706132948,20495936626297176,26703062747701256,18859469538296744,24956930054266388,25103034586634332,30272204532257584⟩,⟨13322353361718282,20333507801098932,19741694940778620,25601230921880056,18463960976074636,24222261942147080,24075904144635368,29040467708864564⟩,⟨8694149661882413,20333507579575460,18939277021872608,24942765310258944,15155865044171996,23723703497412308,22805804103302160,27990060169547248⟩,⟨6769098820154305,17413301337921802,16012092641102334,23625829395004876,11833903950992468,22483708976020192,19535864575828808,26031033258177120⟩,⟨4119142449066190,14857698876390186,15019980745161148,21797821277711236,11833902560160276,19926761390367824,19535863184996616,24471585773447780⟩,⟨7674190688,9709292091748480,12839812376129642,20409796087634512,7449366774149154,17158651191706946,17003997662892380,22956307860214512⟩,⟨5893063340,8517967069202997,12839810595002294,19480961949267300,7449364993021806,15967326169161466,17003995881765032,22225961269599784⟩,⟨5662517758,8517966838657415,12839810364456712,19480961718721720,7449364762476224,15967325938615884,17003995651219450,22225961039054200⟩,⟨4700962468,7296859554648538,6945471743805032,18528907590995572,7301968479265815,14746218654607006,14247435522108380,21477356647774348⟩,⟨4600081976,7296859453768046,6945471642924540,14242326496610612,6954255817513735,14391487168014204,13899722860356300,21336954210856772⟩]
private theorem credit : claim92 p_27_11_8_0_0 mn introIndices startCap (flat92 47656380022629360) qs92 = true := by decide +kernel
private theorem amount : price p_27_11_8_0_0 lg 47656380022629360 ≤ 86063714602516312 := by decide +kernel
theorem cert : Cert p_27_11_8_0_0 vx1 86063714602516312 := approve _ lg mn tickets _ success 47656380022629360 qs92 credit amount
theorem total : totalFee p_27_11_8_0_0 86063714602516312 ≤ 89462047419337072 := by decide +kernel
end p_27_11_8_0_0_v

end
end Band78A1.Early80

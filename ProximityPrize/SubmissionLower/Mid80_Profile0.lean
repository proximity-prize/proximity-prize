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

section Prof_pk2_28_28_28_0
def pk2_28_28_28_0 : Profile := ⟨HS97, ML253, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk2_28_28_28_0_seedTab (i : ℕ) : Mass := ML233.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 0) i k = pk2_28_28_28_0_seedTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0_seedTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_seedLimit_eq : pk2_28_28_28_0.seedLimit = (11705751296 / 3 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 0) pk2_28_28_28_0.history pk2_28_28_28_0_seedTab pk2_28_28_28_0_seedRun]; decide +kernel
private def pk2_28_28_28_0_pointTab (i : ℕ) : Mass := ML234.getD i (fun _ => 0)
private theorem pk2_28_28_28_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk2_28_28_28_0.cutWeight 2) i k = pk2_28_28_28_0_pointTab i k := running_eq_table_fast 25 (pk2_28_28_28_0.cutWeight 2) pk2_28_28_28_0_pointTab (by decide) (by decide +kernel)
theorem pk2_28_28_28_0_pointLimit_eq : pk2_28_28_28_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk2_28_28_28_0.cutWeight 2) (fun _ => pk2_28_28_28_0.initialMass) pk2_28_28_28_0_pointTab pk2_28_28_28_0_pointRun]; decide +kernel
theorem pk2_28_28_28_0_valid : pk2_28_28_28_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk2_28_28_28_0 W44 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk2_28_28_28_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk2_28_28_28_0
section Prof_p_24_24_24_0_0
def p_24_24_24_0_0 : Profile := ⟨HS191, ML413, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_24_24_24_0_0_seedTab (i : ℕ) : Mass := ML414.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 0) i k = p_24_24_24_0_0_seedTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0_seedTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_seedLimit_eq : p_24_24_24_0_0.seedLimit = (49197369572 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 0) p_24_24_24_0_0.history p_24_24_24_0_0_seedTab p_24_24_24_0_0_seedRun]; decide +kernel
private def p_24_24_24_0_0_pointTab (i : ℕ) : Mass := ML415.getD i (fun _ => 0)
private theorem p_24_24_24_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_24_24_24_0_0.cutWeight 2) i k = p_24_24_24_0_0_pointTab i k := running_eq_table_fast 25 (p_24_24_24_0_0.cutWeight 2) p_24_24_24_0_0_pointTab (by decide) (by decide +kernel)
theorem p_24_24_24_0_0_pointLimit_eq : p_24_24_24_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_24_24_24_0_0.cutWeight 2) (fun _ => p_24_24_24_0_0.initialMass) p_24_24_24_0_0_pointTab p_24_24_24_0_0_pointRun]; decide +kernel
theorem p_24_24_24_0_0_valid : p_24_24_24_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_24_24_24_0_0 W16 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_24_24_24_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_24_24_24_0_0
section Prof_p_31_31_31_0_0
def p_31_31_31_0_0 : Profile := ⟨HS0, ML0, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_31_31_31_0_0_seedTab (i : ℕ) : Mass := ML1.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 0) i k = p_31_31_31_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_seedLimit_eq : p_31_31_31_0_0.seedLimit = 1245364436 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 0) p_31_31_31_0_0.history p_31_31_31_0_0_seedTab p_31_31_31_0_0_seedRun]; decide +kernel
private def p_31_31_31_0_0_pointTab (i : ℕ) : Mass := ML2.getD i (fun _ => 0)
private theorem p_31_31_31_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_31_0_0.cutWeight 2) i k = p_31_31_31_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_31_0_0.cutWeight 2) p_31_31_31_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_31_0_0_pointLimit_eq : p_31_31_31_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_31_0_0.cutWeight 2) (fun _ => p_31_31_31_0_0.initialMass) p_31_31_31_0_0_pointTab p_31_31_31_0_0_pointRun]; decide +kernel
theorem p_31_31_31_0_0_valid : p_31_31_31_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_31_0_0 W0 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_31_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_31_0_0
section Prof_p_31_27_9_0_0
def p_31_27_9_0_0 : Profile := ⟨HS284, ML536, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_27_9_0_0_seedTab (i : ℕ) : Mass := ML349.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 0) i k = p_31_27_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_seedLimit_eq : p_31_27_9_0_0.seedLimit = 1428939491 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 0) p_31_27_9_0_0.history p_31_27_9_0_0_seedTab p_31_27_9_0_0_seedRun]; decide +kernel
private def p_31_27_9_0_0_pointTab (i : ℕ) : Mass := ML350.getD i (fun _ => 0)
private theorem p_31_27_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_27_9_0_0.cutWeight 2) i k = p_31_27_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_27_9_0_0.cutWeight 2) p_31_27_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_27_9_0_0_pointLimit_eq : p_31_27_9_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_27_9_0_0.cutWeight 2) (fun _ => p_31_27_9_0_0.initialMass) p_31_27_9_0_0_pointTab p_31_27_9_0_0_pointRun]; decide +kernel
theorem p_31_27_9_0_0_valid : p_31_27_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_27_9_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_27_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_27_9_0_0
section Prof_p_15_15_15_0_0
def p_15_15_15_0_0 : Profile := ⟨HS4, ML12, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_15_15_15_0_0_seedTab (i : ℕ) : Mass := ML13.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 0) i k = p_15_15_15_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_seedLimit_eq : p_15_15_15_0_0.seedLimit = 1283113201 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 0) p_15_15_15_0_0.history p_15_15_15_0_0_seedTab p_15_15_15_0_0_seedRun]; decide +kernel
private def p_15_15_15_0_0_pointTab (i : ℕ) : Mass := ML14.getD i (fun _ => 0)
private theorem p_15_15_15_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_15_0_0.cutWeight 2) i k = p_15_15_15_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_15_0_0.cutWeight 2) p_15_15_15_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_15_0_0_pointLimit_eq : p_15_15_15_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_15_0_0.cutWeight 2) (fun _ => p_15_15_15_0_0.initialMass) p_15_15_15_0_0_pointTab p_15_15_15_0_0_pointRun]; decide +kernel
theorem p_15_15_15_0_0_valid : p_15_15_15_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_15_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_15_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_15_0_0
section Prof_p_0_0_0_0_0
def p_0_0_0_0_0 : Profile := ⟨HS94, ML250, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_0_0_0_0_0_seedTab (i : ℕ) : Mass := ML7.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 0) i k = p_0_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_seedLimit_eq : p_0_0_0_0_0.seedLimit = 2159323981 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 0) p_0_0_0_0_0.history p_0_0_0_0_0_seedTab p_0_0_0_0_0_seedRun]; decide +kernel
private def p_0_0_0_0_0_pointTab (i : ℕ) : Mass := ML8.getD i (fun _ => 0)
private theorem p_0_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_0_0_0_0_0.cutWeight 2) i k = p_0_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_0_0_0_0_0.cutWeight 2) p_0_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_0_0_0_0_0_pointLimit_eq : p_0_0_0_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_0_0_0_0_0.cutWeight 2) (fun _ => p_0_0_0_0_0.initialMass) p_0_0_0_0_0_pointTab p_0_0_0_0_0_pointRun]; decide +kernel
theorem p_0_0_0_0_0_valid : p_0_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_0_0_0_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_0_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_0_0_0_0_0
section Prof_p_10_0_0_0_0
def p_10_0_0_0_0 : Profile := ⟨HS98, ML254, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_10_0_0_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 0) i k = p_10_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_seedLimit_eq : p_10_0_0_0_0.seedLimit = 1700051024 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 0) p_10_0_0_0_0.history p_10_0_0_0_0_seedTab p_10_0_0_0_0_seedRun]; decide +kernel
private def p_10_0_0_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_10_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_10_0_0_0_0.cutWeight 2) i k = p_10_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_10_0_0_0_0.cutWeight 2) p_10_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_10_0_0_0_0_pointLimit_eq : p_10_0_0_0_0.pointLimit = 1146264737163 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_10_0_0_0_0.cutWeight 2) (fun _ => p_10_0_0_0_0.initialMass) p_10_0_0_0_0_pointTab p_10_0_0_0_0_pointRun]; decide +kernel
theorem p_10_0_0_0_0_valid : p_10_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_10_0_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_10_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_10_0_0_0_0
section Prof_p_11_0_0_0_0
def p_11_0_0_0_0 : Profile := ⟨HS192, ML416, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_11_0_0_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 0) i k = p_11_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_seedLimit_eq : p_11_0_0_0_0.seedLimit = 1676441344 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 0) p_11_0_0_0_0.history p_11_0_0_0_0_seedTab p_11_0_0_0_0_seedRun]; decide +kernel
private def p_11_0_0_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_0_0_0_0.cutWeight 2) i k = p_11_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_0_0_0_0.cutWeight 2) p_11_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_0_0_0_0_pointLimit_eq : p_11_0_0_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_0_0_0_0.cutWeight 2) (fun _ => p_11_0_0_0_0.initialMass) p_11_0_0_0_0_pointTab p_11_0_0_0_0_pointRun]; decide +kernel
theorem p_11_0_0_0_0_valid : p_11_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_0_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_0_0_0_0
section Prof_p_11_11_10_0_0
def p_11_11_10_0_0 : Profile := ⟨HS285, ML537, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_11_11_10_0_0_seedTab (i : ℕ) : Mass := ML463.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 0) i k = p_11_11_10_0_0_seedTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_seedLimit_eq : p_11_11_10_0_0.seedLimit = (34181823597 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 0) p_11_11_10_0_0.history p_11_11_10_0_0_seedTab p_11_11_10_0_0_seedRun]; decide +kernel
private def p_11_11_10_0_0_pointTab (i : ℕ) : Mass := ML464.getD i (fun _ => 0)
private theorem p_11_11_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_11_10_0_0.cutWeight 2) i k = p_11_11_10_0_0_pointTab i k := running_eq_table_fast 25 (p_11_11_10_0_0.cutWeight 2) p_11_11_10_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_11_10_0_0_pointLimit_eq : p_11_11_10_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_11_10_0_0.cutWeight 2) (fun _ => p_11_11_10_0_0.initialMass) p_11_11_10_0_0_pointTab p_11_11_10_0_0_pointRun]; decide +kernel
theorem p_11_11_10_0_0_valid : p_11_11_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_11_10_0_0 W77 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_11_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_11_10_0_0
section Prof_p_11_1_0_0_0
def p_11_1_0_0_0 : Profile := ⟨HS5, ML15, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_11_1_0_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 0) i k = p_11_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_seedLimit_eq : p_11_1_0_0_0.seedLimit = 1671450224 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 0) p_11_1_0_0_0.history p_11_1_0_0_0_seedTab p_11_1_0_0_0_seedRun]; decide +kernel
private def p_11_1_0_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_0_0_0.cutWeight 2) i k = p_11_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_0_0_0.cutWeight 2) p_11_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_0_0_0_pointLimit_eq : p_11_1_0_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_0_0_0.cutWeight 2) (fun _ => p_11_1_0_0_0.initialMass) p_11_1_0_0_0_pointTab p_11_1_0_0_0_pointRun]; decide +kernel
theorem p_11_1_0_0_0_valid : p_11_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_0_0_0
section Prof_p_11_1_1_0_0
def p_11_1_1_0_0 : Profile := ⟨HS99, ML15, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_11_1_1_0_0_seedTab (i : ℕ) : Mass := ML16.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 0) i k = p_11_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_seedLimit_eq : p_11_1_1_0_0.seedLimit = 1671450224 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 0) p_11_1_1_0_0.history p_11_1_1_0_0_seedTab p_11_1_1_0_0_seedRun]; decide +kernel
private def p_11_1_1_0_0_pointTab (i : ℕ) : Mass := ML17.getD i (fun _ => 0)
private theorem p_11_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_1_1_0_0.cutWeight 2) i k = p_11_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_1_1_0_0.cutWeight 2) p_11_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_1_1_0_0_pointLimit_eq : p_11_1_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_1_1_0_0.cutWeight 2) (fun _ => p_11_1_1_0_0.initialMass) p_11_1_1_0_0_pointTab p_11_1_1_0_0_pointRun]; decide +kernel
theorem p_11_1_1_0_0_valid : p_11_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_1_1_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_1_1_0_0
section Prof_p_11_3_1_0_0
def p_11_3_1_0_0 : Profile := ⟨HS193, ML417, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_11_3_1_0_0_seedTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 0) i k = p_11_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_seedLimit_eq : p_11_3_1_0_0.seedLimit = 1559295722 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 0) p_11_3_1_0_0.history p_11_3_1_0_0_seedTab p_11_3_1_0_0_seedRun]; decide +kernel
private def p_11_3_1_0_0_pointTab (i : ℕ) : Mass := ML122.getD i (fun _ => 0)
private theorem p_11_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_3_1_0_0.cutWeight 2) i k = p_11_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_3_1_0_0.cutWeight 2) p_11_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_3_1_0_0_pointLimit_eq : p_11_3_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_3_1_0_0.cutWeight 2) (fun _ => p_11_3_1_0_0.initialMass) p_11_3_1_0_0_pointTab p_11_3_1_0_0_pointRun]; decide +kernel
theorem p_11_3_1_0_0_valid : p_11_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_3_1_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_3_1_0_0
section Prof_p_11_8_8_0_0
def p_11_8_8_0_0 : Profile := ⟨HS286, ML538, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_11_8_8_0_0_seedTab (i : ℕ) : Mass := ML19.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 0) i k = p_11_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_seedLimit_eq : p_11_8_8_0_0.seedLimit = (40729284797 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 0) p_11_8_8_0_0.history p_11_8_8_0_0_seedTab p_11_8_8_0_0_seedRun]; decide +kernel
private def p_11_8_8_0_0_pointTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem p_11_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_8_8_0_0.cutWeight 2) i k = p_11_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_8_8_0_0.cutWeight 2) p_11_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_8_8_0_0_pointLimit_eq : p_11_8_8_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_8_8_0_0.cutWeight 2) (fun _ => p_11_8_8_0_0.initialMass) p_11_8_8_0_0_pointTab p_11_8_8_0_0_pointRun]; decide +kernel
theorem p_11_8_8_0_0_valid : p_11_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_8_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_8_8_0_0
section Prof_p_11_9_1_0_0
def p_11_9_1_0_0 : Profile := ⟨HS6, ML18, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_11_9_1_0_0_seedTab (i : ℕ) : Mass := ML19.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 0) i k = p_11_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_seedLimit_eq : p_11_9_1_0_0.seedLimit = 1648393147 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 0) p_11_9_1_0_0.history p_11_9_1_0_0_seedTab p_11_9_1_0_0_seedRun]; decide +kernel
private def p_11_9_1_0_0_pointTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem p_11_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_1_0_0.cutWeight 2) i k = p_11_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_1_0_0.cutWeight 2) p_11_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_1_0_0_pointLimit_eq : p_11_9_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_1_0_0.cutWeight 2) (fun _ => p_11_9_1_0_0.initialMass) p_11_9_1_0_0_pointTab p_11_9_1_0_0_pointRun]; decide +kernel
theorem p_11_9_1_0_0_valid : p_11_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_1_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_1_0_0
section Prof_p_11_9_8_0_0
def p_11_9_8_0_0 : Profile := ⟨HS100, ML255, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_11_9_8_0_0_seedTab (i : ℕ) : Mass := ML19.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 0) i k = p_11_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_seedLimit_eq : p_11_9_8_0_0.seedLimit = (40604506797 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 0) p_11_9_8_0_0.history p_11_9_8_0_0_seedTab p_11_9_8_0_0_seedRun]; decide +kernel
private def p_11_9_8_0_0_pointTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem p_11_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_8_0_0.cutWeight 2) i k = p_11_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_8_0_0.cutWeight 2) p_11_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_8_0_0_pointLimit_eq : p_11_9_8_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_8_0_0.cutWeight 2) (fun _ => p_11_9_8_0_0.initialMass) p_11_9_8_0_0_pointTab p_11_9_8_0_0_pointRun]; decide +kernel
theorem p_11_9_8_0_0_valid : p_11_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_8_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_8_0_0
section Prof_p_11_9_9_0_0
def p_11_9_9_0_0 : Profile := ⟨HS194, ML255, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_11_9_9_0_0_seedTab (i : ℕ) : Mass := ML19.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 0) i k = p_11_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_seedLimit_eq : p_11_9_9_0_0.seedLimit = (40604506797 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 0) p_11_9_9_0_0.history p_11_9_9_0_0_seedTab p_11_9_9_0_0_seedRun]; decide +kernel
private def p_11_9_9_0_0_pointTab (i : ℕ) : Mass := ML20.getD i (fun _ => 0)
private theorem p_11_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_11_9_9_0_0.cutWeight 2) i k = p_11_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_11_9_9_0_0.cutWeight 2) p_11_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_11_9_9_0_0_pointLimit_eq : p_11_9_9_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_11_9_9_0_0.cutWeight 2) (fun _ => p_11_9_9_0_0.initialMass) p_11_9_9_0_0_pointTab p_11_9_9_0_0_pointRun]; decide +kernel
theorem p_11_9_9_0_0_valid : p_11_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_11_9_9_0_0 W21 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_11_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_11_9_9_0_0
section Prof_p_15_0_0_0_0
def p_15_0_0_0_0 : Profile := ⟨HS287, ML539, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_15_0_0_0_0_seedTab (i : ℕ) : Mass := ML540.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 0) i k = p_15_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_seedLimit_eq : p_15_0_0_0_0.seedLimit = 1625503000 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 0) p_15_0_0_0_0.history p_15_0_0_0_0_seedTab p_15_0_0_0_0_seedRun]; decide +kernel
private def p_15_0_0_0_0_pointTab (i : ℕ) : Mass := ML541.getD i (fun _ => 0)
private theorem p_15_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_0_0_0_0.cutWeight 2) i k = p_15_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_0_0_0_0.cutWeight 2) p_15_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_0_0_0_0_pointLimit_eq : p_15_0_0_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_0_0_0_0.cutWeight 2) (fun _ => p_15_0_0_0_0.initialMass) p_15_0_0_0_0_pointTab p_15_0_0_0_0_pointRun]; decide +kernel
theorem p_15_0_0_0_0_valid : p_15_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_0_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_0_0_0_0
section Prof_p_15_11_11_0_0
def p_15_11_11_0_0 : Profile := ⟨HS7, ML21, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_15_11_11_0_0_seedTab (i : ℕ) : Mass := ML22.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 0) i k = p_15_11_11_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_seedLimit_eq : p_15_11_11_0_0.seedLimit = 1322703997 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 0) p_15_11_11_0_0.history p_15_11_11_0_0_seedTab p_15_11_11_0_0_seedRun]; decide +kernel
private def p_15_11_11_0_0_pointTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem p_15_11_11_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_11_0_0.cutWeight 2) i k = p_15_11_11_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_11_0_0.cutWeight 2) p_15_11_11_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_11_0_0_pointLimit_eq : p_15_11_11_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_11_0_0.cutWeight 2) (fun _ => p_15_11_11_0_0.initialMass) p_15_11_11_0_0_pointTab p_15_11_11_0_0_pointRun]; decide +kernel
theorem p_15_11_11_0_0_valid : p_15_11_11_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_11_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_11_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_11_0_0
section Prof_p_15_11_1_0_0
def p_15_11_1_0_0 : Profile := ⟨HS101, ML256, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_15_11_1_0_0_seedTab (i : ℕ) : Mass := ML257.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 0) i k = p_15_11_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_seedLimit_eq : p_15_11_1_0_0.seedLimit = 1484608737 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 0) p_15_11_1_0_0.history p_15_11_1_0_0_seedTab p_15_11_1_0_0_seedRun]; decide +kernel
private def p_15_11_1_0_0_pointTab (i : ℕ) : Mass := ML258.getD i (fun _ => 0)
private theorem p_15_11_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_1_0_0.cutWeight 2) i k = p_15_11_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_1_0_0.cutWeight 2) p_15_11_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_1_0_0_pointLimit_eq : p_15_11_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_1_0_0.cutWeight 2) (fun _ => p_15_11_1_0_0.initialMass) p_15_11_1_0_0_pointTab p_15_11_1_0_0_pointRun]; decide +kernel
theorem p_15_11_1_0_0_valid : p_15_11_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_1_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_1_0_0
section Prof_p_15_11_8_0_0
def p_15_11_8_0_0 : Profile := ⟨HS195, ML418, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_15_11_8_0_0_seedTab (i : ℕ) : Mass := ML419.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 0) i k = p_15_11_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_seedLimit_eq : p_15_11_8_0_0.seedLimit = 1461887735 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 0) p_15_11_8_0_0.history p_15_11_8_0_0_seedTab p_15_11_8_0_0_seedRun]; decide +kernel
private def p_15_11_8_0_0_pointTab (i : ℕ) : Mass := ML420.getD i (fun _ => 0)
private theorem p_15_11_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_11_8_0_0.cutWeight 2) i k = p_15_11_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_11_8_0_0.cutWeight 2) p_15_11_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_11_8_0_0_pointLimit_eq : p_15_11_8_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_11_8_0_0.cutWeight 2) (fun _ => p_15_11_8_0_0.initialMass) p_15_11_8_0_0_pointTab p_15_11_8_0_0_pointRun]; decide +kernel
theorem p_15_11_8_0_0_valid : p_15_11_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_11_8_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_11_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_11_8_0_0
section Prof_p_15_15_6_0_0
def p_15_15_6_0_0 : Profile := ⟨HS288, ML542, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_15_15_6_0_0_seedTab (i : ℕ) : Mass := ML543.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 0) i k = p_15_15_6_0_0_seedTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_seedLimit_eq : p_15_15_6_0_0.seedLimit = 1309560475 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 0) p_15_15_6_0_0.history p_15_15_6_0_0_seedTab p_15_15_6_0_0_seedRun]; decide +kernel
private def p_15_15_6_0_0_pointTab (i : ℕ) : Mass := ML544.getD i (fun _ => 0)
private theorem p_15_15_6_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_15_6_0_0.cutWeight 2) i k = p_15_15_6_0_0_pointTab i k := running_eq_table_fast 25 (p_15_15_6_0_0.cutWeight 2) p_15_15_6_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_15_6_0_0_pointLimit_eq : p_15_15_6_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_15_6_0_0.cutWeight 2) (fun _ => p_15_15_6_0_0.initialMass) p_15_15_6_0_0_pointTab p_15_15_6_0_0_pointRun]; decide +kernel
theorem p_15_15_6_0_0_valid : p_15_15_6_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_15_6_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_15_6_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_15_6_0_0
section Prof_p_15_3_0_0_0
def p_15_3_0_0_0 : Profile := ⟨HS8, ML24, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_15_3_0_0_0_seedTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 0) i k = p_15_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_seedLimit_eq : p_15_3_0_0_0.seedLimit = 1506879166 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 0) p_15_3_0_0_0.history p_15_3_0_0_0_seedTab p_15_3_0_0_0_seedRun]; decide +kernel
private def p_15_3_0_0_0_pointTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem p_15_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_0_0_0.cutWeight 2) i k = p_15_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_0_0_0.cutWeight 2) p_15_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_0_0_0_pointLimit_eq : p_15_3_0_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_0_0_0.cutWeight 2) (fun _ => p_15_3_0_0_0.initialMass) p_15_3_0_0_0_pointTab p_15_3_0_0_0_pointRun]; decide +kernel
theorem p_15_3_0_0_0_valid : p_15_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_0_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_0_0_0
section Prof_p_15_3_1_0_0
def p_15_3_1_0_0 : Profile := ⟨HS102, ML24, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_15_3_1_0_0_seedTab (i : ℕ) : Mass := ML25.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 0) i k = p_15_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_seedLimit_eq : p_15_3_1_0_0.seedLimit = 1506879166 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 0) p_15_3_1_0_0.history p_15_3_1_0_0_seedTab p_15_3_1_0_0_seedRun]; decide +kernel
private def p_15_3_1_0_0_pointTab (i : ℕ) : Mass := ML26.getD i (fun _ => 0)
private theorem p_15_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_1_0_0.cutWeight 2) i k = p_15_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_1_0_0.cutWeight 2) p_15_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_1_0_0_pointLimit_eq : p_15_3_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_1_0_0.cutWeight 2) (fun _ => p_15_3_1_0_0.initialMass) p_15_3_1_0_0_pointTab p_15_3_1_0_0_pointRun]; decide +kernel
theorem p_15_3_1_0_0_valid : p_15_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_1_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_1_0_0
section Prof_p_15_3_2_0_0
def p_15_3_2_0_0 : Profile := ⟨HS196, ML421, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_15_3_2_0_0_seedTab (i : ℕ) : Mass := ML422.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 0) i k = p_15_3_2_0_0_seedTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_seedLimit_eq : p_15_3_2_0_0.seedLimit = 1367695428 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 0) p_15_3_2_0_0.history p_15_3_2_0_0_seedTab p_15_3_2_0_0_seedRun]; decide +kernel
private def p_15_3_2_0_0_pointTab (i : ℕ) : Mass := ML423.getD i (fun _ => 0)
private theorem p_15_3_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_3_2_0_0.cutWeight 2) i k = p_15_3_2_0_0_pointTab i k := running_eq_table_fast 25 (p_15_3_2_0_0.cutWeight 2) p_15_3_2_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_3_2_0_0_pointLimit_eq : p_15_3_2_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_3_2_0_0.cutWeight 2) (fun _ => p_15_3_2_0_0.initialMass) p_15_3_2_0_0_pointTab p_15_3_2_0_0_pointRun]; decide +kernel
theorem p_15_3_2_0_0_valid : p_15_3_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_3_2_0_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_3_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_3_2_0_0
section Prof_p_15_8_8_0_0
def p_15_8_8_0_0 : Profile := ⟨HS289, ML545, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_15_8_8_0_0_seedTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 0) i k = p_15_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_seedLimit_eq : p_15_8_8_0_0.seedLimit = 1581608489 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 0) p_15_8_8_0_0.history p_15_8_8_0_0_seedTab p_15_8_8_0_0_seedRun]; decide +kernel
private def p_15_8_8_0_0_pointTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_15_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_8_8_0_0.cutWeight 2) i k = p_15_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_8_8_0_0.cutWeight 2) p_15_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_8_8_0_0_pointLimit_eq : p_15_8_8_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_8_8_0_0.cutWeight 2) (fun _ => p_15_8_8_0_0.initialMass) p_15_8_8_0_0_pointTab p_15_8_8_0_0_pointRun]; decide +kernel
theorem p_15_8_8_0_0_valid : p_15_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_8_8_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_8_8_0_0
section Prof_p_15_9_8_0_0
def p_15_9_8_0_0 : Profile := ⟨HS9, ML27, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_15_9_8_0_0_seedTab (i : ℕ) : Mass := ML28.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 0) i k = p_15_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_seedLimit_eq : p_15_9_8_0_0.seedLimit = 1576617369 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 0) p_15_9_8_0_0.history p_15_9_8_0_0_seedTab p_15_9_8_0_0_seedRun]; decide +kernel
private def p_15_9_8_0_0_pointTab (i : ℕ) : Mass := ML29.getD i (fun _ => 0)
private theorem p_15_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_15_9_8_0_0.cutWeight 2) i k = p_15_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_15_9_8_0_0.cutWeight 2) p_15_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_15_9_8_0_0_pointLimit_eq : p_15_9_8_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_15_9_8_0_0.cutWeight 2) (fun _ => p_15_9_8_0_0.initialMass) p_15_9_8_0_0_pointTab p_15_9_8_0_0_pointRun]; decide +kernel
theorem p_15_9_8_0_0_valid : p_15_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_15_9_8_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_15_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_15_9_8_0_0
section Prof_p_16_0_0_0_0
def p_16_0_0_0_0 : Profile := ⟨HS103, ML259, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_16_0_0_0_0_seedTab (i : ℕ) : Mass := ML260.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 0) i k = p_16_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_seedLimit_eq : p_16_0_0_0_0.seedLimit = 2067338254 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 0) p_16_0_0_0_0.history p_16_0_0_0_0_seedTab p_16_0_0_0_0_seedRun]; decide +kernel
private def p_16_0_0_0_0_pointTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem p_16_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_0_0_0_0.cutWeight 2) i k = p_16_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_0_0_0_0.cutWeight 2) p_16_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_0_0_0_0_pointLimit_eq : p_16_0_0_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_0_0_0_0.cutWeight 2) (fun _ => p_16_0_0_0_0.initialMass) p_16_0_0_0_0_pointTab p_16_0_0_0_0_pointRun]; decide +kernel
theorem p_16_0_0_0_0_valid : p_16_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_0_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_0_0_0_0
section Prof_p_16_16_0_0_0
def p_16_16_0_0_0 : Profile := ⟨HS281, ML531, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_16_16_0_0_0_seedTab (i : ℕ) : Mass := ML532.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 0) i k = p_16_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_seedLimit_eq : p_16_16_0_0_0.seedLimit = 2054250146 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 0) p_16_16_0_0_0.history p_16_16_0_0_0_seedTab p_16_16_0_0_0_seedRun]; decide +kernel
private def p_16_16_0_0_0_pointTab (i : ℕ) : Mass := ML533.getD i (fun _ => 0)
private theorem p_16_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_16_16_0_0_0.cutWeight 2) i k = p_16_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_16_16_0_0_0.cutWeight 2) p_16_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_16_16_0_0_0_pointLimit_eq : p_16_16_0_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_16_16_0_0_0.cutWeight 2) (fun _ => p_16_16_0_0_0.initialMass) p_16_16_0_0_0_pointTab p_16_16_0_0_0_pointRun]; decide +kernel
theorem p_16_16_0_0_0_valid : p_16_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_16_16_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_16_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_16_16_0_0_0
section Prof_p_17_0_0_0_0
def p_17_0_0_0_0 : Profile := ⟨HS197, ML424, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_17_0_0_0_0_seedTab (i : ℕ) : Mass := ML260.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 0) i k = p_17_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_seedLimit_eq : p_17_0_0_0_0.seedLimit = 2043728574 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 0) p_17_0_0_0_0.history p_17_0_0_0_0_seedTab p_17_0_0_0_0_seedRun]; decide +kernel
private def p_17_0_0_0_0_pointTab (i : ℕ) : Mass := ML261.getD i (fun _ => 0)
private theorem p_17_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_0_0_0_0.cutWeight 2) i k = p_17_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_0_0_0_0.cutWeight 2) p_17_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_0_0_0_0_pointLimit_eq : p_17_0_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_0_0_0_0.cutWeight 2) (fun _ => p_17_0_0_0_0.initialMass) p_17_0_0_0_0_pointTab p_17_0_0_0_0_pointRun]; decide +kernel
theorem p_17_0_0_0_0_valid : p_17_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_0_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_0_0_0_0
section Prof_p_17_16_0_0_0
def p_17_16_0_0_0 : Profile := ⟨HS290, ML546, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_17_16_0_0_0_seedTab (i : ℕ) : Mass := ML532.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 0) i k = p_17_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_seedLimit_eq : p_17_16_0_0_0.seedLimit = 2030640466 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 0) p_17_16_0_0_0.history p_17_16_0_0_0_seedTab p_17_16_0_0_0_seedRun]; decide +kernel
private def p_17_16_0_0_0_pointTab (i : ℕ) : Mass := ML533.getD i (fun _ => 0)
private theorem p_17_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_0_0_0.cutWeight 2) i k = p_17_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_0_0_0.cutWeight 2) p_17_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_0_0_0_pointLimit_eq : p_17_16_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_0_0_0.cutWeight 2) (fun _ => p_17_16_0_0_0.initialMass) p_17_16_0_0_0_pointTab p_17_16_0_0_0_pointRun]; decide +kernel
theorem p_17_16_0_0_0_valid : p_17_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_0_0_0
section Prof_p_17_16_16_0_0
def p_17_16_16_0_0 : Profile := ⟨HS10, ML30, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_17_16_16_0_0_seedTab (i : ℕ) : Mass := ML31.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 0) i k = p_17_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_seedLimit_eq : p_17_16_16_0_0.seedLimit = 2022189402 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 0) p_17_16_16_0_0.history p_17_16_16_0_0_seedTab p_17_16_16_0_0_seedRun]; decide +kernel
private def p_17_16_16_0_0_pointTab (i : ℕ) : Mass := ML32.getD i (fun _ => 0)
private theorem p_17_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_17_16_16_0_0.cutWeight 2) i k = p_17_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_17_16_16_0_0.cutWeight 2) p_17_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_17_16_16_0_0_pointLimit_eq : p_17_16_16_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_17_16_16_0_0.cutWeight 2) (fun _ => p_17_16_16_0_0.initialMass) p_17_16_16_0_0_pointTab p_17_16_16_0_0_pointRun]; decide +kernel
theorem p_17_16_16_0_0_valid : p_17_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_17_16_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_17_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_17_16_16_0_0
section Prof_p_18_16_16_0_0
def p_18_16_16_0_0 : Profile := ⟨HS104, ML262, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_18_16_16_0_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 0) i k = p_18_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_seedLimit_eq : p_18_16_16_0_0.seedLimit = 1695768738 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 0) p_18_16_16_0_0.history p_18_16_16_0_0_seedTab p_18_16_16_0_0_seedRun]; decide +kernel
private def p_18_16_16_0_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_18_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_18_16_16_0_0.cutWeight 2) i k = p_18_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_18_16_16_0_0.cutWeight 2) p_18_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_18_16_16_0_0_pointLimit_eq : p_18_16_16_0_0.pointLimit = 1012171416347 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_18_16_16_0_0.cutWeight 2) (fun _ => p_18_16_16_0_0.initialMass) p_18_16_16_0_0_pointTab p_18_16_16_0_0_pointRun]; decide +kernel
theorem p_18_16_16_0_0_valid : p_18_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_18_16_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_18_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_18_16_16_0_0
section Prof_p_19_0_0_0_0
def p_19_0_0_0_0 : Profile := ⟨HS198, ML425, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_19_0_0_0_0_seedTab (i : ℕ) : Mass := ML426.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 0) i k = p_19_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_seedLimit_eq : p_19_0_0_0_0.seedLimit = 1693698230 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 0) p_19_0_0_0_0.history p_19_0_0_0_0_seedTab p_19_0_0_0_0_seedRun]; decide +kernel
private def p_19_0_0_0_0_pointTab (i : ℕ) : Mass := ML427.getD i (fun _ => 0)
private theorem p_19_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_0_0_0_0.cutWeight 2) i k = p_19_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_0_0_0_0.cutWeight 2) p_19_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_0_0_0_0_pointLimit_eq : p_19_0_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_0_0_0_0.cutWeight 2) (fun _ => p_19_0_0_0_0.initialMass) p_19_0_0_0_0_pointTab p_19_0_0_0_0_pointRun]; decide +kernel
theorem p_19_0_0_0_0_valid : p_19_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_0_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_0_0_0_0
section Prof_p_19_16_0_0_0
def p_19_16_0_0_0 : Profile := ⟨HS291, ML547, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_19_16_0_0_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 0) i k = p_19_16_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_seedLimit_eq : p_19_16_0_0_0.seedLimit = 1680610122 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 0) p_19_16_0_0_0.history p_19_16_0_0_0_seedTab p_19_16_0_0_0_seedRun]; decide +kernel
private def p_19_16_0_0_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem p_19_16_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_0_0_0.cutWeight 2) i k = p_19_16_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_0_0_0.cutWeight 2) p_19_16_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_0_0_0_pointLimit_eq : p_19_16_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_0_0_0.cutWeight 2) (fun _ => p_19_16_0_0_0.initialMass) p_19_16_0_0_0_pointTab p_19_16_0_0_0_pointRun]; decide +kernel
theorem p_19_16_0_0_0_valid : p_19_16_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_0_0_0
section Prof_p_19_16_16_0_0
def p_19_16_16_0_0 : Profile := ⟨HS11, ML33, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_19_16_16_0_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 0) i k = p_19_16_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_seedLimit_eq : p_19_16_16_0_0.seedLimit = 1672159058 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 0) p_19_16_16_0_0.history p_19_16_16_0_0_seedTab p_19_16_16_0_0_seedRun]; decide +kernel
private def p_19_16_16_0_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_19_16_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_16_16_0_0.cutWeight 2) i k = p_19_16_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_16_16_0_0.cutWeight 2) p_19_16_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_16_16_0_0_pointLimit_eq : p_19_16_16_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_16_16_0_0.cutWeight 2) (fun _ => p_19_16_16_0_0.initialMass) p_19_16_16_0_0_pointTab p_19_16_16_0_0_pointRun]; decide +kernel
theorem p_19_16_16_0_0_valid : p_19_16_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_16_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_16_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_16_16_0_0
section Prof_p_19_17_0_0_0
def p_19_17_0_0_0 : Profile := ⟨HS105, ML263, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_19_17_0_0_0_seedTab (i : ℕ) : Mass := ML264.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 0) i k = p_19_17_0_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_seedLimit_eq : p_19_17_0_0_0.seedLimit = 1675619002 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 0) p_19_17_0_0_0.history p_19_17_0_0_0_seedTab p_19_17_0_0_0_seedRun]; decide +kernel
private def p_19_17_0_0_0_pointTab (i : ℕ) : Mass := ML265.getD i (fun _ => 0)
private theorem p_19_17_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_0_0_0.cutWeight 2) i k = p_19_17_0_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_0_0_0.cutWeight 2) p_19_17_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_0_0_0_pointLimit_eq : p_19_17_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_0_0_0.cutWeight 2) (fun _ => p_19_17_0_0_0.initialMass) p_19_17_0_0_0_pointTab p_19_17_0_0_0_pointRun]; decide +kernel
theorem p_19_17_0_0_0_valid : p_19_17_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_0_0_0
section Prof_p_19_17_16_0_0
def p_19_17_16_0_0 : Profile := ⟨HS199, ML428, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def p_19_17_16_0_0_seedTab (i : ℕ) : Mass := ML34.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 0) i k = p_19_17_16_0_0_seedTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0_seedTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_seedLimit_eq : p_19_17_16_0_0.seedLimit = 1667167938 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 0) p_19_17_16_0_0.history p_19_17_16_0_0_seedTab p_19_17_16_0_0_seedRun]; decide +kernel
private def p_19_17_16_0_0_pointTab (i : ℕ) : Mass := ML35.getD i (fun _ => 0)
private theorem p_19_17_16_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_19_17_16_0_0.cutWeight 2) i k = p_19_17_16_0_0_pointTab i k := running_eq_table_fast 25 (p_19_17_16_0_0.cutWeight 2) p_19_17_16_0_0_pointTab (by decide) (by decide +kernel)
theorem p_19_17_16_0_0_pointLimit_eq : p_19_17_16_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_19_17_16_0_0.cutWeight 2) (fun _ => p_19_17_16_0_0.initialMass) p_19_17_16_0_0_pointTab p_19_17_16_0_0_pointRun]; decide +kernel
theorem p_19_17_16_0_0_valid : p_19_17_16_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_19_17_16_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_19_17_16_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_19_17_16_0_0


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
private def vx2:Vec:=![867039903889,46172425747,2699214416,231852765]
private def vx3:Vec:=![118699013798,62830266473,0,455857278]
private def vx4:Vec:=![1164446074752,92503952590,14324132604,512602741]
private def vx5:Vec:=![1515229169410,101591000125,15341267406,477363124]
private def vx6:Vec:=![2144254638523,114490952910,16953919168,429532490]
private def vx7:Vec:=![1567778436688,59223334966,4718754320,178676067]
private def vx8:Vec:=![478314692287,31364744823,3624590114,142034207]
private def vx9:Vec:=![1278710298670,108586649079,21102182166,556381642]
private def vx10:Vec:=![77414909839,24675086942,0,332436242]
private def vx11:Vec:=![482621246039,37037720009,1425446510,272923400]
private def vx12:Vec:=![112371998364,45634216425,0,418635165]
private def vx13:Vec:=![1164446070480,92503960328,14324133015,512602741]
private def vx14:Vec:=![2144254638523,114491107650,16953919169,429532490]
private def vx15:Vec:=![1515229169409,101591000125,15341267407,477363124]
private def vx16:Vec:=![1515229169410,101591000125,15341267407,477363124]
private def vx17:Vec:=![1164446067851,92503921381,14324132604,512602426]
private def vx18:Vec:=![1515229174706,101591001898,15341267406,477363166]
private def vx19:Vec:=![1515229174706,101591001898,15341267451,477363166]
private def vx20:Vec:=![1515229174971,101591000125,15341267408,477363257]
private def vx21:Vec:=![1515229173178,101591036182,15341267407,477363501]
private def vx22:Vec:=![1164446072818,92503946808,14324132604,512602741]
private def vx23:Vec:=![2144254638523,114491041386,16953919168,429532490]
private def vx24:Vec:=![2144254638523,114491041386,16953919169,429532490]
private def vx25:Vec:=![2144254670442,114491040224,16953919541,429532490]
private def vx26:Vec:=![1515229174706,101591000125,15341267452,477363166]
private def vx27:Vec:=![1515229162174,101591029388,15341267200,477363124]
private def vx28:Vec:=![1515229162174,101591103726,15341267200,477363124]
private def vx29:Vec:=![2144254648374,114490978433,16953919364,429532627]
private def vx30:Vec:=![2144254654800,114490978433,16953919364,429532627]
private def vx31:Vec:=![0,21483328443,0,353035080]
private def vx32:Vec:=![0,0,0,1648]
private def vx33:Vec:=![1076206724284,68395936109,16975603165,168980430]
private def vx34:Vec:=![0,30116033668,0,303547141]
private def vx35:Vec:=![1164446070480,92503960328,14324132649,512602741]
private def vx36:Vec:=![1515229168906,101591020563,15341267451,477363501]
private def vx37:Vec:=![1515229168906,101591043920,15341267451,477363501]
private def vx38:Vec:=![0,167105198654,0,0]
private def vx39:Vec:=![26577749408261,0,0,0]
private def vx40:Vec:=![26838815956501,0,0,0]
private def vx41:Vec:=![1515229200299,101591074124,15341267573,477363124]
private def vx42:Vec:=![0,148409715954,0,0]
private def vx43:Vec:=![4222319259482,0,0,0]
private def vx44:Vec:=![1515229162174,101591203388,15341267200,477363124]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(129133709,2066761)
private def rt4:Nat×Nat:=(250671290,991188)
private def rt5:Nat×Nat:=(93544212,2910746)
private def rt6:Nat×Nat:=(104504932,2589325)
private def rt7:Nat×Nat:=(115173309,2334881)
private def rt8:Nat×Nat:=(58375516,4744722)
private def rt9:Nat×Nat:=(61639058,4486632)
private def rt10:Nat×Nat:=(103377428,2619096)
private def rt11:Nat×Nat:=(103936890,2602873)
private def rt12:Nat×Nat:=(95996894,2833108)
private def rt13:Nat×Nat:=(83918506,3262990)
private def rt14:Nat×Nat:=(100872216,2691739)
private def rt15:Nat×Nat:=(87342188,3125620)
private def rt16:Nat×Nat:=(327800896,720094)
private def rt17:Nat×Nat:=(94698056,2870771)
private def rt18:Nat×Nat:=(98935012,2747912)
private def rt19:Nat×Nat:=(79846092,3432843)
private def rt20:Nat×Nat:=(149525600,1768984)
private def rt21:Nat×Nat:=(162046275,1625960)
private def rt22:Nat×Nat:=(98001004,2774995)
private def rt23:Nat×Nat:=(115308974,2332275)
private def rt24:Nat×Nat:=(220923774,1159224)
private def rt25:Nat×Nat:=(139055090,1917312)
private def rt26:Nat×Nat:=(159207835,1658383)
private def rt27:Nat×Nat:=(159207934,1658382)
private def rt28:Nat×Nat:=(134761449,1981988)
private def rt29:Nat×Nat:=(146856485,1799796)
private def rt30:Nat×Nat:=(126437629,2118541)
private def rt31:Nat×Nat:=(106536519,2540871)
private def rt32:Nat×Nat:=(47881041,5815068)
private def rt33:Nat×Nat:=(139055189,1917310)
private def rt34:Nat×Nat:=(107233710,2524243)
private def rt35:Nat×Nat:=(61759603,4477099)
private def rt36:Nat×Nat:=(101452736,2674906)
private def rt37:Nat×Nat:=(129414426,2062532)
private def rt38:Nat×Nat:=(73291532,3754372)
private def rt39:Nat×Nat:=(90528956,3015212)
private def rt40:Nat×Nat:=(152106445,1739503)
private def rt41:Nat×Nat:=(159357452,1656674)
private def rt42:Nat×Nat:=(143212513,1854687)
private def rt43:Nat×Nat:=(95770931,2839661)
private def rt44:Nat×Nat:=(76011845,3614776)
private def rt45:Nat×Nat:=(120830387,2226232)
private def rt46:Nat×Nat:=(108755522,2487947)
private def rt47:Nat×Nat:=(127046842,2106841)
private def rt48:Nat×Nat:=(119968299,2242789)
private def rt49:Nat×Nat:=(159149083,1659055)
private def rt50:Nat×Nat:=(105793185,2558600)
private def rt51:Nat×Nat:=(119662190,2248669)
private def rt52:Nat×Nat:=(112802325,2391430)
private def rt53:Nat×Nat:=(148223003,1783864)
private def rt54:Nat×Nat:=(80846704,3388309)
private def rt55:Nat×Nat:=(110315244,2450747)
private def rt56:Nat×Nat:=(142906256,1859300)
private def rt57:Nat×Nat:=(107022193,2529287)
private def rt58:Nat×Nat:=(64362429,4293805)
private def rt59:Nat×Nat:=(85222808,3209779)
private def rt60:Nat×Nat:=(150249421,1760716)
private def rt61:Nat×Nat:=(156478065,1689566)
private def rt62:Nat×Nat:=(113953675,2363970)
private def rt63:Nat×Nat:=(115139150,2335696)
private def rt64:Nat×Nat:=(94028434,2893970)
private def rt65:Nat×Nat:=(127082417,2106157)
private def rt66:Nat×Nat:=(73323125,3752647)
private def rt67:Nat×Nat:=(90234144,3025426)
private def rt68:Nat×Nat:=(147483389,1792312)
private def rt69:Nat×Nat:=(114861112,2342327)
private def rt70:Nat×Nat:=(164278188,1600465)
private def rt71:Nat×Nat:=(168233715,1555280)
private def rt72:Nat×Nat:=(116412636,2311079)
private def rt73:Nat×Nat:=(185078992,1408744)
private def rt74:Nat×Nat:=(124250567,2160545)
private def rt75:Nat×Nat:=(135319095,1973588)
private def rt76:Nat×Nat:=(29668532,9470750)
private def rt77:Nat×Nat:=(60187886,4601395)
private def rt78:Nat×Nat:=(194872559,1327606)
private def rt79:Nat×Nat:=(142081186,1871728)
private def rt80:Nat×Nat:=(113863495,2366120)
private def rt81:Nat×Nat:=(171311318,1522807)
private def rt82:Nat×Nat:=(124623191,2153389)
private def rt83:Nat×Nat:=(156373650,1690758)
private def rt84:Nat×Nat:=(128904795,2071157)
private def rt85:Nat×Nat:=(132107555,2021965)
private def rt86:Nat×Nat:=(187162448,1391483)
private def rt87:Nat×Nat:=(171652443,1519981)
private def rt88:Nat×Nat:=(240874293,1046528)
private def rt89:Nat×Nat:=(105329008,2569670)
private def rt90:Nat×Nat:=(97613960,2786218)
private def rt91:Nat×Nat:=(105584395,2563579)
private def rt92:Nat×Nat:=(77350167,3551273)
private def rt93:Nat×Nat:=(216074136,1186619)
private def rt94:Nat×Nat:=(150077360,1762681)
private def rt95:Nat×Nat:=(150077459,1762680)
private def rt96:Nat×Nat:=(86967603,3138598)
private def rt97:Nat×Nat:=(99473083,2732310)
private def rt98:Nat×Nat:=(90107131,3029827)
private def rt99:Nat×Nat:=(124482644,2156088)
private def rt100:Nat×Nat:=(113136710,2383454)
private def rt101:Nat×Nat:=(210384130,1218760)
private def rt102:Nat×Nat:=(77785782,3530603)
private def rt103:Nat×Nat:=(104363720,2592693)
private def rt104:Nat×Nat:=(146256364,1808836)
private def rt105:Nat×Nat:=(72289699,3809077)
private def rt106:Nat×Nat:=(80404011,3406370)
private def rt107:Nat×Nat:=(164645125,1596273)
private def rt108:Nat×Nat:=(176336329,1481176)
private def rt109:Nat×Nat:=(103921018,2603333)
private def rt110:Nat×Nat:=(59424810,4661741)
private def rt111:Nat×Nat:=(85125834,3213736)
private def rt112:Nat×Nat:=(93506007,2912070)
private def rt113:Nat×Nat:=(41366113,6755227)
private def rt114:Nat×Nat:=(104646671,2585944)
private def rt115:Nat×Nat:=(59992582,4616840)
private def rt116:Nat×Nat:=(106932191,2531434)
private def rt117:Nat×Nat:=(49015813,5680314)
private def rt118:Nat×Nat:=(135115157,1976660)
private def rt119:Nat×Nat:=(118878412,2263722)
private def rt120:Nat×Nat:=(72289746,3809074)
private def rt121:Nat×Nat:=(201748293,1270642)
private def rt122:Nat×Nat:=(133447078,2001787)
private def rt123:Nat×Nat:=(107920774,2507856)
private def rt124:Nat×Nat:=(146588685,1803830)
private def rt125:Nat×Nat:=(135474643,1971245)
private def rt126:Nat×Nat:=(134665279,1983437)
private def rt127:Nat×Nat:=(112105746,2408043)
private def rt128:Nat×Nat:=(98561532,2758742)
private def rt129:Nat×Nat:=(178951695,1459508)
private def rt130:Nat×Nat:=(93681553,2905988)
private def rt131:Nat×Nat:=(79179774,3464459)
private def rt132:Nat×Nat:=(111612310,2419812)
private def rt133:Nat×Nat:=(110097702,2455936)
private def rt134:Nat×Nat:=(160962844,1638336)
private def rt135:Nat×Nat:=(162641195,1619164)
private def rt136:Nat×Nat:=(47036479,5924794)
private def rt137:Nat×Nat:=(62955559,4392879)
private def rt138:Nat×Nat:=(181103710,1441679)
private def rt139:Nat×Nat:=(117617562,2287937)
private def rt140:Nat×Nat:=(127296303,2102050)
private def rt141:Nat×Nat:=(111299279,2427278)
private def rt142:Nat×Nat:=(117680636,2286726)
private def rt143:Nat×Nat:=(150673057,1755876)
private def rt144:Nat×Nat:=(48962926,5686594)
private def rt145:Nat×Nat:=(59251699,4675431)
private def rt146:Nat×Nat:=(75545841,3636888)
private def rt147:Nat×Nat:=(67360524,4097366)
private def rt148:Nat×Nat:=(59249900,4675573)
private def rt149:Nat×Nat:=(61774668,4476038)
private def rt150:Nat×Nat:=(87286772,3127540)
private def rt151:Nat×Nat:=(58312790,4750257)
private def rt152:Nat×Nat:=(133334488,2003483)
private def rt153:Nat×Nat:=(117992675,2280733)
private def rt154:Nat×Nat:=(112231069,2405054)
private def rt155:Nat×Nat:=(112231068,2405054)
private def rt156:Nat×Nat:=(123415949,2176575)
private def rt157:Nat×Nat:=(116434526,2310658)
private def rt158:Nat×Nat:=(116418541,2310965)
private def rt159:Nat×Nat:=(90935839,3001115)
private def rt160:Nat×Nat:=(63624533,4345769)
private def rt161:Nat×Nat:=(118909686,2263121)
private def rt162:Nat×Nat:=(121415784,2214989)
private def rt163:Nat×Nat:=(236828565,1069382)
private def rt164:Nat×Nat:=(57976022,4779975)
private def rt165:Nat×Nat:=(65560194,4209457)
private def rt166:Nat×Nat:=(224254492,1140410)
private def rt167:Nat×Nat:=(147051942,1797241)
private def rt168:Nat×Nat:=(109367937,2473341)
private def rt169:Nat×Nat:=(134761623,1981986)
private def rt170:Nat×Nat:=(133375445,2002866)
private def rt171:Nat×Nat:=(47805532,5824878)
private def rt172:Nat×Nat:=(69880897,3940609)
private def rt173:Nat×Nat:=(58667912,4721598)
private def rt174:Nat×Nat:=(58226923,4757834)
private def rt175:Nat×Nat:=(53925839,5151086)
private def rt176:Nat×Nat:=(64105500,4311899)
private def rt177:Nat×Nat:=(116239413,2314406)
private def rt178:Nat×Nat:=(81384629,3366364)
private def rt179:Nat×Nat:=(68358103,4035254)
private def rt180:Nat×Nat:=(59579132,4649537)
private def rt181:Nat×Nat:=(63588416,4348312)
private def rt182:Nat×Nat:=(73538811,3740870)
private def rt183:Nat×Nat:=(189931564,1368542)
private def rt184:Nat×Nat:=(120403619,2234429)
private def rt185:Nat×Nat:=(111210590,2429393)
private def rt186:Nat×Nat:=(99253512,2738676)
private def rt187:Nat×Nat:=(123867710,2167898)
private def rt188:Nat×Nat:=(82317674,3328299)
private def rt189:Nat×Nat:=(75467999,3640581)
private def rt190:Nat×Nat:=(223296816,1145819)
private def rt191:Nat×Nat:=(225606828,1132771)
private def rt192:Nat×Nat:=(102265761,2651330)
private def rt193:Nat×Nat:=(129076461,2067860)
private def rt194:Nat×Nat:=(127425008,2099578)
private def rt195:Nat×Nat:=(109575759,2468384)
private def rt196:Nat×Nat:=(108360350,2497372)
private def rt197:Nat×Nat:=(96506143,2818342)
private def rt198:Nat×Nat:=(124562283,2154559)
private def rt199:Nat×Nat:=(114855172,2342469)
private def rt200:Nat×Nat:=(89772532,3041419)
private def rt201:Nat×Nat:=(97868086,2778850)
private def rt202:Nat×Nat:=(190712883,1362069)
private def rt203:Nat×Nat:=(137921313,1934390)
private def rt204:Nat×Nat:=(138803402,1921103)
private def rt205:Nat×Nat:=(91298101,2988565)
private def rt206:Nat×Nat:=(109159489,2478312)
private def rt207:Nat×Nat:=(130612778,2044481)
private def rt208:Nat×Nat:=(130874570,2040538)
private def rt209:Nat×Nat:=(135269048,1974342)
private def rt210:Nat×Nat:=(168177746,1555920)
private def rt211:Nat×Nat:=(89752077,3042128)
private def rt212:Nat×Nat:=(136735011,1952260)
private def rt213:Nat×Nat:=(139816833,1905837)
private def rt214:Nat×Nat:=(124250887,2160539)
private def rt215:Nat×Nat:=(240785170,1047032)
private def rt216:Nat×Nat:=(124250884,2160539)
private def rt217:Nat×Nat:=(129577569,2060075)
private def rt218:Nat×Nat:=(238464490,1060141)
private def rt219:Nat×Nat:=(147242635,1795062)
private def rt220:Nat×Nat:=(134815394,1981176)
private def rt221:Nat×Nat:=(134760093,1982009)
private def rt222:Nat×Nat:=(102771088,2636678)
private def rt223:Nat×Nat:=(125424878,2137992)
private def rt224:Nat×Nat:=(133802233,1996437)
private def rt225:Nat×Nat:=(187338389,1390026)
private def rt226:Nat×Nat:=(152450952,1735568)
private def rt227:Nat×Nat:=(153309706,1725758)
private def rt228:Nat×Nat:=(59293802,4672101)
private def rt229:Nat×Nat:=(203888051,1255455)
private def rt230:Nat×Nat:=(133025996,2008130)
private def rt231:Nat×Nat:=(63296991,4368835)
private def rt232:Nat×Nat:=(184433319,1414094)
private def rt233:Nat×Nat:=(98662887,2755803)
private def rt234:Nat×Nat:=(151964996,1741119)
private def rt235:Nat×Nat:=(240898448,1046392)
private def rt236:Nat×Nat:=(159708461,1652665)
private def rt237:Nat×Nat:=(162193304,1624280)
private def rt238:Nat×Nat:=(159708560,1652664)
private def rt239:Nat×Nat:=(164739139,1595199)
private def rt240:Nat×Nat:=(163647501,1607669)
private def rt241:Nat×Nat:=(164739238,1595198)
private def rt242:Nat×Nat:=(159559075,1654371)
private def rt243:Nat×Nat:=(159559174,1654370)
private def rt244:Nat×Nat:=(164575911,1597064)
private def rt245:Nat×Nat:=(164576010,1597063)
private def rt246:Nat×Nat:=(168070223,1557148)
private def rt247:Nat×Nat:=(164611798,1596654)
private def rt248:Nat×Nat:=(168070322,1557147)
private def rt249:Nat×Nat:=(115273658,2332954)
private def rt250:Nat×Nat:=(156089755,1694001)
private def rt251:Nat×Nat:=(139555716,1909770)
private def rt252:Nat×Nat:=(149672629,1767304)
private def rt253:Nat×Nat:=(139555815,1909769)
private def rt254:Nat×Nat:=(139406330,1912021)
private def rt255:Nat×Nat:=(139406429,1912019)
private def rt256:Nat×Nat:=(144423166,1836450)
private def rt257:Nat×Nat:=(144423265,1836449)
private def rt258:Nat×Nat:=(227060310,1124560)
private def rt259:Nat×Nat:=(69859223,3941792)
private def rt260:Nat×Nat:=(102412691,2647070)
private def rt261:Nat×Nat:=(178980448,1459270)
private def rt262:Nat×Nat:=(146231440,1809212)
private def rt263:Nat×Nat:=(189844333,1369264)
private def rt264:Nat×Nat:=(238074299,1062345)
private def rt265:Nat×Nat:=(124694479,2152020)
private def rt266:Nat×Nat:=(87261101,3128429)
private def rt267:Nat×Nat:=(101616048,2670170)
private def rt268:Nat×Nat:=(76783412,3578165)
private def rt269:Nat×Nat:=(132793110,2011638)
private def rt270:Nat×Nat:=(148270872,1783317)
private def rt271:Nat×Nat:=(119044011,2260541)
private def rt272:Nat×Nat:=(104049256,2600193)
private def rt273:Nat×Nat:=(192570092,1346682)
private def rt274:Nat×Nat:=(229909536,1108466)
private def rt275:Nat×Nat:=(112231053,2405055)
private def rt276:Nat×Nat:=(162080823,1625565)
private def rt277:Nat×Nat:=(136630618,1953832)
private def rt278:Nat×Nat:=(162176020,1624478)
private def rt279:Nat×Nat:=(162918001,1616002)
private def rt280:Nat×Nat:=(175504176,1488070)
private def rt281:Nat×Nat:=(162176119,1624477)
private def rt282:Nat×Nat:=(111071281,2432716)
private def rt283:Nat×Nat:=(117971485,2281140)
private def rt284:Nat×Nat:=(111120620,2431539)
private def rt285:Nat×Nat:=(83713807,3271341)
private def rt286:Nat×Nat:=(79409603,3453554)
private def rt287:Nat×Nat:=(94904617,2864781)
private def rt288:Nat×Nat:=(111198759,2429675)
private def rt289:Nat×Nat:=(103013442,2629650)
private def rt290:Nat×Nat:=(94854594,2866232)
private def rt291:Nat×Nat:=(97427586,2791623)
private def rt292:Nat×Nat:=(115350670,2331475)
private def rt293:Nat×Nat:=(109823369,2462479)
private def rt294:Nat×Nat:=(122939690,2185722)
private def rt295:Nat×Nat:=(110714426,2441227)
private def rt296:Nat×Nat:=(123138593,2181902)
private def rt297:Nat×Nat:=(76242117,3603850)
private def rt298:Nat×Nat:=(119819115,2245655)
private def rt299:Nat×Nat:=(68047384,4054600)
private def rt300:Nat×Nat:=(81151272,3375884)
private def rt301:Nat×Nat:=(73677901,3733275)
private def rt302:Nat×Nat:=(87001813,3137412)
private def rt303:Nat×Nat:=(73499242,3743030)
private def rt304:Nat×Nat:=(231454003,1099741)
private def rt305:Nat×Nat:=(77774342,3531146)
private def rt306:Nat×Nat:=(68431042,4030713)
private def rt307:Nat×Nat:=(59373479,4665800)
private def rt308:Nat×Nat:=(62492961,4425455)
private def rt309:Nat×Nat:=(82392560,3325244)
private def rt310:Nat×Nat:=(91742407,2973171)
private def rt311:Nat×Nat:=(67565663,4084593)
private def rt312:Nat×Nat:=(58256408,4755232)
private def rt313:Nat×Nat:=(57596060,4813506)
private def rt314:Nat×Nat:=(54090109,5135002)
private def rt315:Nat×Nat:=(61833387,4471903)
private def rt316:Nat×Nat:=(106515246,2541378)
private def rt317:Nat×Nat:=(69681807,3952838)
private def rt318:Nat×Nat:=(82516623,3320182)
private def rt319:Nat×Nat:=(74249129,3702083)
private def rt320:Nat×Nat:=(71222950,3867326)
private def rt321:Nat×Nat:=(74170451,3706379)
private def rt322:Nat×Nat:=(74781887,3673137)
private def rt323:Nat×Nat:=(66620760,4143425)
private def rt324:Nat×Nat:=(65879783,4189559)
private def rt325:Nat×Nat:=(62841082,4400940)
private def rt326:Nat×Nat:=(68949329,3998444)
private def rt327:Nat×Nat:=(75730445,3628128)
private def rt328:Nat×Nat:=(74198344,3704856)
private def rt329:Nat×Nat:=(87770829,3110769)
private def rt330:Nat×Nat:=(71178151,3869772)
private def rt331:Nat×Nat:=(116810705,2303433)
private def rt332:Nat×Nat:=(162136243,1624932)
private def rt333:Nat×Nat:=(116615283,2307187)
private def rt334:Nat×Nat:=(141634187,1878462)
private def rt335:Nat×Nat:=(158700086,1664183)
private def rt336:Nat×Nat:=(114038405,2361949)
private def rt337:Nat×Nat:=(117617200,2287944)
private def rt338:Nat×Nat:=(117992443,2280737)
private def rt339:Nat×Nat:=(112231067,2405054)
private def rt340:Nat×Nat:=(116934402,2301058)
private def rt341:Nat×Nat:=(116369299,2311911)
private def rt342:Nat×Nat:=(123415767,2176578)
private def rt343:Nat×Nat:=(116395463,2311409)
private def rt344:Nat×Nat:=(116508083,2309246)
private def rt345:Nat×Nat:=(123415925,2176575)
private def rt346:Nat×Nat:=(116656169,2306401)
private def rt347:Nat×Nat:=(123903215,2167216)
private def rt348:Nat×Nat:=(127231948,2103286)
private def rt349:Nat×Nat:=(116506321,2309279)
private def rt350:Nat×Nat:=(123903191,2167217)
private def rt351:Nat×Nat:=(48487717,5743025)
private def rt352:Nat×Nat:=(70248016,3920562)
private def rt353:Nat×Nat:=(58912470,4702258)
private def rt354:Nat×Nat:=(49734458,5594976)
private def rt355:Nat×Nat:=(78987808,3473568)
private def rt356:Nat×Nat:=(70629562,3899728)
private def rt357:Nat×Nat:=(111847542,2414201)
private def rt358:Nat×Nat:=(73527495,3741487)
private def rt359:Nat×Nat:=(150807658,1754339)
private def rt360:Nat×Nat:=(85415743,3201908)
private def rt361:Nat×Nat:=(105487261,2565896)
private def rt362:Nat×Nat:=(93242934,2921184)
private def rt363:Nat×Nat:=(105417635,2567557)
private def rt364:Nat×Nat:=(100178372,2711858)
private def rt365:Nat×Nat:=(125078307,2144648)
private def rt366:Nat×Nat:=(101011014,2687714)
private def rt367:Nat×Nat:=(78037014,3518683)
private def rt368:Nat×Nat:=(74563345,3684925)
private def rt369:Nat×Nat:=(57323601,4837549)
private def rt370:Nat×Nat:=(49034990,5678037)
private def rt371:Nat×Nat:=(49481569,5625006)
private def rt372:Nat×Nat:=(97031632,2803104)
private def rt373:Nat×Nat:=(64745928,4266799)
private def rt374:Nat×Nat:=(79680174,3440715)
private def rt375:Nat×Nat:=(74922753,3666453)
private def rt376:Nat×Nat:=(59251521,4675445)
private def rt377:Nat×Nat:=(49013493,5680590)
private def rt378:Nat×Nat:=(49469557,5626432)
private def rt379:Nat×Nat:=(149409191,1770314)
private def rt380:Nat×Nat:=(116432300,2310701)
private def rt381:Nat×Nat:=(178639323,1462096)
private def rt382:Nat×Nat:=(91586180,2978584)
private def rt383:Nat×Nat:=(80377632,3407621)
private def rt384:Nat×Nat:=(86247707,3167967)
private def rt385:Nat×Nat:=(96465509,2819520)
private def rt386:Nat×Nat:=(87007168,3137227)
private def rt387:Nat×Nat:=(113579251,2372900)
private def rt388:Nat×Nat:=(85505760,3198236)
private def rt389:Nat×Nat:=(107409058,2520061)
private def rt390:Nat×Nat:=(103419817,2617866)
private def rt391:Nat×Nat:=(101487733,2673891)
private def rt392:Nat×Nat:=(113261852,2380470)
private def rt393:Nat×Nat:=(98341190,2765131)
private def rt394:Nat×Nat:=(91950628,2965957)
private def rt395:Nat×Nat:=(100116457,2713654)
private def rt396:Nat×Nat:=(60123878,4606457)
private def rt397:Nat×Nat:=(111213205,2429331)
private def rt398:Nat×Nat:=(105742652,2559805)
private def rt399:Nat×Nat:=(97901176,2777890)
private def rt400:Nat×Nat:=(101989297,2659347)
private def rt401:Nat×Nat:=(99138273,2742018)
private def rt402:Nat×Nat:=(94236048,2886777)
private def rt403:Nat×Nat:=(101617051,2670141)
private def rt404:Nat×Nat:=(90966369,3000058)
private def rt405:Nat×Nat:=(173565768,1504130)
private def rt406:Nat×Nat:=(184935653,1409932)
private def rt407:Nat×Nat:=(58579835,4728563)
private def rt408:Nat×Nat:=(80525314,3401421)
private def rt409:Nat×Nat:=(69304624,3976322)
private def rt410:Nat×Nat:=(68887424,4002298)
private def rt411:Nat×Nat:=(64574777,4278852)
private def rt412:Nat×Nat:=(74814325,3671598)
private def rt413:Nat×Nat:=(83931322,3262467)
private def rt414:Nat×Nat:=(86853322,3143260)
private def rt415:Nat×Nat:=(126878973,2110065)
private def rt416:Nat×Nat:=(66027169,4180383)
private def rt417:Nat×Nat:=(58590807,4727696)
private def rt418:Nat×Nat:=(74989633,3663279)
private def rt419:Nat×Nat:=(84729768,3229894)
private def rt420:Nat×Nat:=(97228671,2797391)
private def rt421:Nat×Nat:=(71108865,3873556)
private def rt422:Nat×Nat:=(63403008,4361369)
private def rt423:Nat×Nat:=(65743427,4198049)
private def rt424:Nat×Nat:=(69748707,3948673)
private def rt425:Nat×Nat:=(82270906,3330207)
private def rt426:Nat×Nat:=(74898975,3667581)
private def rt427:Nat×Nat:=(83682902,3272602)
private def rt428:Nat×Nat:=(97580376,2787192)
private def rt429:Nat×Nat:=(71335379,3861187)
private def rt430:Nat×Nat:=(155167756,1704533)
private def rt431:Nat×Nat:=(113829360,2366935)
private def rt432:Nat×Nat:=(223647145,1143840)
private def rt433:Nat×Nat:=(115578632,2327096)
private def rt434:Nat×Nat:=(146542872,1804521)
private def rt435:Nat×Nat:=(90240669,3025200)
private def rt436:Nat×Nat:=(102103743,2656029)
private def rt437:Nat×Nat:=(92797527,2936616)
private def rt438:Nat×Nat:=(114971009,2339706)
private def rt439:Nat×Nat:=(141588529,1879150)
private def rt440:Nat×Nat:=(48021850,5798347)
private def rt441:Nat×Nat:=(97420851,2791818)
private def rt442:Nat×Nat:=(114380432,2353791)
private def rt443:Nat×Nat:=(109270259,2475670)
private def rt444:Nat×Nat:=(123631832,2172429)
private def rt445:Nat×Nat:=(119526679,2251271)
private def rt446:Nat×Nat:=(110446217,2447623)
private def rt447:Nat×Nat:=(98110951,2771807)
private def rt448:Nat×Nat:=(84581128,3235958)
private def rt449:Nat×Nat:=(162958894,1615535)
private def rt450:Nat×Nat:=(229732727,1109464)
private def rt451:Nat×Nat:=(134450059,1986679)
private def rt452:Nat×Nat:=(87171816,3131523)
private def rt453:Nat×Nat:=(83026486,3299382)
private def rt454:Nat×Nat:=(84257303,3249169)
private def rt455:Nat×Nat:=(91720197,2973941)
private def rt456:Nat×Nat:=(79501845,3449177)
private def rt457:Nat×Nat:=(63326855,4366732)
private def rt458:Nat×Nat:=(68547418,4023467)
private def rt459:Nat×Nat:=(142852647,1860108)
private def rt460:Nat×Nat:=(104899665,2579910)
private def rt461:Nat×Nat:=(139245636,1914441)
private def rt462:Nat×Nat:=(139245735,1914440)
private def rt463:Nat×Nat:=(149600654,1768127)
private def rt464:Nat×Nat:=(149652721,1767532)
private def rt465:Nat×Nat:=(82967238,3301799)
private def rt466:Nat×Nat:=(84224197,3250519)
private def rt467:Nat×Nat:=(132531691,2015576)
private def rt468:Nat×Nat:=(109868739,2461397)
private def rt469:Nat×Nat:=(226352482,1128559)
private def rt470:Nat×Nat:=(107072907,2528078)
private def rt471:Nat×Nat:=(149631154,1767778)
private def rt472:Nat×Nat:=(123985447,2165637)
private def rt473:Nat×Nat:=(170543590,1529168)
private def rt474:Nat×Nat:=(189444023,1372581)
private def rt475:Nat×Nat:=(201888771,1269478)
private def rt476:Nat×Nat:=(147774531,1788986)
private def rt477:Nat×Nat:=(111595290,2420218)
private def rt478:Nat×Nat:=(126655155,2114363)
private def rt479:Nat×Nat:=(157329339,1679842)
private def rt480:Nat×Nat:=(130364223,2048225)
private def rt481:Nat×Nat:=(124250842,2160540)
private def rt482:Nat×Nat:=(145514857,1820006)
private def rt483:Nat×Nat:=(304121480,803322)
private def rt484:Nat×Nat:=(149866185,1765093)
private def rt485:Nat×Nat:=(163945286,1604267)
private def rt486:Nat×Nat:=(87041433,3136040)
private def rt487:Nat×Nat:=(163945385,1604266)
private def rt488:Nat×Nat:=(206877883,1238566)
private def rt489:Nat×Nat:=(142802647,1860861)
private def rt490:Nat×Nat:=(52992654,5242456)
private def rt491:Nat×Nat:=(130180855,2050987)
private def rt492:Nat×Nat:=(99289000,2737647)
private def rt493:Nat×Nat:=(108483826,2494427)
private def rt494:Nat×Nat:=(96621020,2815011)
private def rt495:Nat×Nat:=(115467502,2329231)
private def rt496:Nat×Nat:=(143628761,1848417)
private def rt497:Nat×Nat:=(117560649,2289030)
private def rt498:Nat×Nat:=(190795902,1361381)
private def rt499:Nat×Nat:=(112447830,2399884)
private def rt500:Nat×Nat:=(97634658,2785618)
private def rt501:Nat×Nat:=(124997249,2146205)
private def rt502:Nat×Nat:=(114002513,2362805)
private def rt503:Nat×Nat:=(159532685,1654673)
private def rt504:Nat×Nat:=(162124800,1625063)
private def rt505:Nat×Nat:=(159532784,1654671)
private def rt506:Nat×Nat:=(164523580,1597661)
private def rt507:Nat×Nat:=(163585100,1608382)
private def rt508:Nat×Nat:=(164523678,1597660)
private def rt509:Nat×Nat:=(161989495,1626608)
private def rt510:Nat×Nat:=(162851522,1616761)
private def rt511:Nat×Nat:=(161989594,1626607)
private def rt512:Nat×Nat:=(90069037,3031146)
private def rt513:Nat×Nat:=(160473645,1643924)
private def rt514:Nat×Nat:=(162350911,1622480)
private def rt515:Nat×Nat:=(160473744,1643923)
private def rt516:Nat×Nat:=(168543962,1551736)
private def rt517:Nat×Nat:=(164637336,1596362)
private def rt518:Nat×Nat:=(168544061,1551735)
private def rt519:Nat×Nat:=(107900744,2508334)
private def rt520:Nat×Nat:=(87946178,3104694)
private def rt521:Nat×Nat:=(138983364,1918392)
private def rt522:Nat×Nat:=(142023275,1872601)
private def rt523:Nat×Nat:=(150397326,1759026)
private def rt524:Nat×Nat:=(101369532,2677318)
private def rt525:Nat×Nat:=(142023374,1872599)
private def rt526:Nat×Nat:=(145472303,1820647)
private def rt527:Nat×Nat:=(151683869,1744330)
private def rt528:Nat×Nat:=(125199797,2142315)
private def rt529:Nat×Nat:=(145472402,1820645)
private def rt530:Nat×Nat:=(87135470,3132782)
private def rt531:Nat×Nat:=(133294535,2004085)
private def rt532:Nat×Nat:=(138742817,1922015)
private def rt533:Nat×Nat:=(166562581,1574370)
private def rt534:Nat×Nat:=(113862770,2366138)
private def rt535:Nat×Nat:=(135491375,1970993)
private def rt536:Nat×Nat:=(107244686,2523981)
private def rt537:Nat×Nat:=(121980364,2204146)
private def rt538:Nat×Nat:=(142323129,1868084)
private def rt539:Nat×Nat:=(112968810,2387459)
private def rt540:Nat×Nat:=(100313403,2707943)
private def rt541:Nat×Nat:=(127310051,2101786)
private def rt542:Nat×Nat:=(109967780,2459034)
private def rt543:Nat×Nat:=(108817936,2486458)
private def rt544:Nat×Nat:=(96931861,2805997)
private def rt545:Nat×Nat:=(125134549,2143568)
private def rt546:Nat×Nat:=(49663536,5603398)
private def rt547:Nat×Nat:=(50900109,5464727)
private def rt548:Nat×Nat:=(100934794,2689924)
private def rt549:Nat×Nat:=(80439457,3404924)
private def rt550:Nat×Nat:=(114698469,2346206)
private def rt551:Nat×Nat:=(90057168,3031558)
private def rt552:Nat×Nat:=(98543788,2759256)
private def rt553:Nat×Nat:=(133132317,2006528)
private def rt554:Nat×Nat:=(178117552,1466419)
private def rt555:Nat×Nat:=(107143863,2526386)
private def rt556:Nat×Nat:=(134656030,1983576)
private def rt557:Nat×Nat:=(170171092,1533150)
private def rt558:Nat×Nat:=(129981717,2053987)
private def rt559:Nat×Nat:=(105314073,2570027)
private def rt560:Nat×Nat:=(103494090,2615713)
private def rt561:Nat×Nat:=(93831349,2900798)
private def rt562:Nat×Nat:=(114135925,2359623)
private def rt563:Nat×Nat:=(136803588,1951227)
private def rt564:Nat×Nat:=(120807010,2226681)
private def rt565:Nat×Nat:=(172177594,1515631)
private def rt566:Nat×Nat:=(98077912,2772765)
private def rt567:Nat×Nat:=(98306135,2766148)
private def rt568:Nat×Nat:=(80883928,3386791)
private def rt569:Nat×Nat:=(63620705,4346038)
private def rt570:Nat×Nat:=(68994599,3995625)
private def rt571:Nat×Nat:=(123296361,2178872)
private def rt572:Nat×Nat:=(111966180,2411372)
private def rt573:Nat×Nat:=(107648869,2514341)
private def rt574:Nat×Nat:=(125063652,2144929)
private def rt575:Nat×Nat:=(102570790,2642486)
private def rt576:Nat×Nat:=(100528585,2701703)
private def rt577:Nat×Nat:=(92153628,2958924)
private def rt578:Nat×Nat:=(114757441,2344800)
private def rt579:Nat×Nat:=(133564598,2000017)
private def rt580:Nat×Nat:=(160862443,1639483)
private def rt581:Nat×Nat:=(107340261,2521701)
private def rt582:Nat×Nat:=(143517859,1850087)
private def rt583:Nat×Nat:=(101175767,2682937)
private def rt584:Nat×Nat:=(124479896,2156141)
private def rt585:Nat×Nat:=(116776665,2304087)
private def rt586:Nat×Nat:=(127448145,2099133)
private def rt587:Nat×Nat:=(115268092,2333061)
private def rt588:Nat×Nat:=(115268089,2333061)
private def rt589:Nat×Nat:=(138802424,1921118)
private def rt590:Nat×Nat:=(139816206,1905847)
private def rt591:Nat×Nat:=(124250880,2160539)
private def rt592:Nat×Nat:=(131416930,2032368)
private def rt593:Nat×Nat:=(108555601,2492715)
private def rt594:Nat×Nat:=(134976361,1978751)
private def rt595:Nat×Nat:=(147003514,1797794)
private def rt596:Nat×Nat:=(148184510,1784303)
private def rt597:Nat×Nat:=(122786747,2188659)
private def rt598:Nat×Nat:=(137290050,1943899)
private def rt599:Nat×Nat:=(148586388,1779713)
private def rt600:Nat×Nat:=(132581114,2014831)
private def rt601:Nat×Nat:=(148122616,1785010)
private def rt602:Nat×Nat:=(139689553,1907754)
private def rt603:Nat×Nat:=(115747760,2323848)
private def rt604:Nat×Nat:=(136145657,1961137)
private def rt605:Nat×Nat:=(147803469,1788656)
private def rt606:Nat×Nat:=(150791785,1754520)
private def rt607:Nat×Nat:=(130819386,2041369)
private def rt608:Nat×Nat:=(150886729,1753436)
private def rt609:Nat×Nat:=(101617011,2670142)
private def rt610:Nat×Nat:=(133986561,1993661)
private def rt611:Nat×Nat:=(134589736,1984575)
private def rt612:Nat×Nat:=(148500088,1780698)
private def rt613:Nat×Nat:=(134680251,1983211)
private def rt614:Nat×Nat:=(132525546,2015668)
private def rt615:Nat×Nat:=(86858260,3143058)
private def rt616:Nat×Nat:=(86824468,3144437)
private def rt617:Nat×Nat:=(132551785,2015273)
private def rt618:Nat×Nat:=(124064410,2164121)
private def rt619:Nat×Nat:=(122947300,2185575)
private def rt620:Nat×Nat:=(199860939,1286278)
private def rt621:Nat×Nat:=(128834463,2072508)
private def rt622:Nat×Nat:=(103546039,2614206)
private def rt623:Nat×Nat:=(114783693,2344173)
private def rt624:Nat×Nat:=(111571490,2420785)
private def rt625:Nat×Nat:=(92867766,2934182)
private def rt626:Nat×Nat:=(102766700,2636805)
private def rt627:Nat×Nat:=(92828060,2935558)
private def rt628:Nat×Nat:=(138820311,1920848)
private def rt629:Nat×Nat:=(139055245,1917309)
private def rt630:Nat×Nat:=(172564810,1512422)
private def rt631:Nat×Nat:=(141115335,1886277)
private def rt632:Nat×Nat:=(116929174,2301158)
private def rt633:Nat×Nat:=(142583375,1864164)
private def rt634:Nat×Nat:=(118145603,2277796)
private def rt635:Nat×Nat:=(289838109,853525)
private def rt636:Nat×Nat:=(196391286,1315024)
private def rt637:Nat×Nat:=(134495770,1985990)
private def rt638:Nat×Nat:=(163889975,1604899)
private def rt639:Nat×Nat:=(269144973,926257)
private def rt640:Nat×Nat:=(108456486,2495079)
private def rt641:Nat×Nat:=(116440757,2310539)
private def rt642:Nat×Nat:=(75764066,3626533)
private def rt643:Nat×Nat:=(112107136,2408010)
private def rt644:Nat×Nat:=(140117123,1901314)
private def rt645:Nat×Nat:=(72289725,3809075)
private def rt646:Nat×Nat:=(38769500,7215822)
private def rt647:Nat×Nat:=(108646606,2490545)
private def rt648:Nat×Nat:=(195493116,1322465)
private def rt649:Nat×Nat:=(164509631,1597821)
private def rt650:Nat×Nat:=(130400727,2047675)
private def rt651:Nat×Nat:=(130323133,2048844)
private def rt652:Nat×Nat:=(146473114,1805571)
private def rt653:Nat×Nat:=(195234544,1324607)
private def rt654:Nat×Nat:=(135189850,1975535)
private def rt655:Nat×Nat:=(147149569,1796125)
private def rt656:Nat×Nat:=(136348330,1958084)
private def rt657:Nat×Nat:=(147942125,1787072)
private def rt658:Nat×Nat:=(152136662,1739158)
private def rt659:Nat×Nat:=(137451705,1941464)
private def rt660:Nat×Nat:=(148696982,1778449)
private def rt661:Nat×Nat:=(170005454,1535042)
private def rt662:Nat×Nat:=(91385484,2985537)
private def rt663:Nat×Nat:=(56301713,4927727)
private def rt664:Nat×Nat:=(102104485,2656007)
private def rt665:Nat×Nat:=(86396258,3161907)
private def rt666:Nat×Nat:=(110516884,2445938)
private def rt667:Nat×Nat:=(125334042,2139736)
private def rt668:Nat×Nat:=(85437955,3201002)
private def rt669:Nat×Nat:=(109276360,2475525)
private def rt670:Nat×Nat:=(76091369,3611002)
private def rt671:Nat×Nat:=(97542962,2788277)
private def rt672:Nat×Nat:=(115176420,2334821)
private def rt673:Nat×Nat:=(125313177,2140137)
private def rt674:Nat×Nat:=(136918445,1949497)
private def rt675:Nat×Nat:=(130454294,2046868)
private def rt676:Nat×Nat:=(229732738,1109464)
private def rt677:Nat×Nat:=(120430501,2233913)
private def rt678:Nat×Nat:=(149604125,1768087)
private def rt679:Nat×Nat:=(77876775,3526286)
private def rt680:Nat×Nat:=(150787118,1754574)
private def rt681:Nat×Nat:=(150272653,1760450)
private def rt682:Nat×Nat:=(123283914,2179111)
private def rt683:Nat×Nat:=(93754087,2903475)
private def rt684:Nat×Nat:=(149591591,1768230)
private def rt685:Nat×Nat:=(98201275,2769188)
private def rt686:Nat×Nat:=(77579096,3540411)
private def rt687:Nat×Nat:=(149811407,1765719)
private def rt688:Nat×Nat:=(106296829,2546588)
private def rt689:Nat×Nat:=(82799660,3308635)
private def rt690:Nat×Nat:=(151322247,1748461)
private def rt691:Nat×Nat:=(176285884,1481594)
private def rt692:Nat×Nat:=(195431762,1322973)
private def rt693:Nat×Nat:=(120880915,2225262)
private def rt694:Nat×Nat:=(78672058,3488550)
private def rt695:Nat×Nat:=(97637452,2785537)
private def rt696:Nat×Nat:=(141003627,1887960)
private def rt697:Nat×Nat:=(91746305,2973036)
private def rt698:Nat×Nat:=(249242898,999256)
private def rt699:Nat×Nat:=(226147252,1129718)
private def rt700:Nat×Nat:=(130751152,2042397)
private def rt701:Nat×Nat:=(85187590,3211216)
private def rt702:Nat×Nat:=(245365019,1021161)
private def rt703:Nat×Nat:=(105723677,2560257)
private def rt704:Nat×Nat:=(120283371,2236738)
private def rt705:Nat×Nat:=(140350715,1897795)
private def rt706:Nat×Nat:=(248995942,1000651)
private def rt707:Nat×Nat:=(163417693,1610294)
private def rt708:Nat×Nat:=(142443161,1866276)
private def rt709:Nat×Nat:=(154327963,1714126)
private def rt710:Nat×Nat:=(100416006,2704968)
private def rt711:Nat×Nat:=(163917829,1604581)
private def rt712:Nat×Nat:=(163429552,1610159)
private def rt713:Nat×Nat:=(163917927,1604580)
private def rt714:Nat×Nat:=(142351975,1867649)
private def rt715:Nat×Nat:=(74462748,3690418)
private def rt716:Nat×Nat:=(90800163,3005816)
private def rt717:Nat×Nat:=(165920884,1581700)
private def rt718:Nat×Nat:=(163989598,1603761)
private def rt719:Nat×Nat:=(165920983,1581699)
private def rt720:Nat×Nat:=(184737638,1411573)
private def rt721:Nat×Nat:=(182230701,1432342)
private def rt722:Nat×Nat:=(170096628,1534000)
private def rt723:Nat×Nat:=(210648963,1217264)
private def rt724:Nat×Nat:=(164097774,1602525)
private def rt725:Nat×Nat:=(163461836,1609790)
private def rt726:Nat×Nat:=(164097873,1602524)
private def rt727:Nat×Nat:=(211141553,1214481)
private def rt728:Nat×Nat:=(166294493,1577432)
private def rt729:Nat×Nat:=(143802640,1845798)
private def rt730:Nat×Nat:=(150902095,1753260)
private def rt731:Nat×Nat:=(110719219,2441112)
private def rt732:Nat×Nat:=(143802739,1845796)
private def rt733:Nat×Nat:=(152359719,1736610)
private def rt734:Nat×Nat:=(141787223,1876157)
private def rt735:Nat×Nat:=(148731235,1778058)
private def rt736:Nat×Nat:=(151987747,1740859)
private def rt737:Nat×Nat:=(130828435,2041233)
private def rt738:Nat×Nat:=(148731333,1778057)
private def rt739:Nat×Nat:=(231454153,1099741)
private def rt740:Nat×Nat:=(104047827,2600227)
private def rt741:Nat×Nat:=(106638515,2538438)
private def rt742:Nat×Nat:=(152301658,1737273)
private def rt743:Nat×Nat:=(178282131,1465055)
private def rt744:Nat×Nat:=(194343683,1331988)
private def rt745:Nat×Nat:=(60699079,4560968)
private def rt746:Nat×Nat:=(126115497,2124728)
private def rt747:Nat×Nat:=(125427118,2137949)
private def rt748:Nat×Nat:=(143374891,1852241)
private def rt749:Nat×Nat:=(159478535,1655291)
private def rt750:Nat×Nat:=(162124638,1625065)
private def rt751:Nat×Nat:=(159478634,1655290)
private def rt752:Nat×Nat:=(106990275,2530049)
private def rt753:Nat×Nat:=(131485562,2031334)
private def rt754:Nat×Nat:=(166027616,1580481)
private def rt755:Nat×Nat:=(164020495,1603408)
private def rt756:Nat×Nat:=(168478843,1552480)
private def rt757:Nat×Nat:=(166027714,1580480)
private def rt758:Nat×Nat:=(191196292,1358064)
private def rt759:Nat×Nat:=(163185260,1612949)
private def rt760:Nat×Nat:=(124117056,2163109)
private def rt761:Nat×Nat:=(126854599,2110533)
private def rt762:Nat×Nat:=(79503725,3449088)
private def rt763:Nat×Nat:=(146467320,1805659)
private def rt764:Nat×Nat:=(150838274,1753989)
private def rt765:Nat×Nat:=(104467062,2590228)
private def rt766:Nat×Nat:=(146467419,1805657)
private def rt767:Nat×Nat:=(144346736,1837602)
private def rt768:Nat×Nat:=(150699691,1755572)
private def rt769:Nat×Nat:=(103896080,2604056)
private def rt770:Nat×Nat:=(144346834,1837600)
private def rt771:Nat×Nat:=(150677822,1755822)
private def rt772:Nat×Nat:=(156771149,1686218)
private def rt773:Nat×Nat:=(152972906,1729605)
private def rt774:Nat×Nat:=(158341295,1668282)
private def rt775:Nat×Nat:=(151825702,1742710)
private def rt776:Nat×Nat:=(157556453,1677247)
private def rt777:Nat×Nat:=(171158942,1524070)
private def rt778:Nat×Nat:=(150958523,1752616)
private def rt779:Nat×Nat:=(156963186,1684024)
private def rt780:Nat×Nat:=(162877034,1616470)
private def rt781:Nat×Nat:=(157691752,1675702)
private def rt782:Nat×Nat:=(213662807,1200240)
private def rt783:Nat×Nat:=(154009963,1717759)
private def rt784:Nat×Nat:=(159050781,1660177)
private def rt785:Nat×Nat:=(151538330,1745992)
private def rt786:Nat×Nat:=(143640914,1848234)
private def rt787:Nat×Nat:=(152399529,1736155)
private def rt788:Nat×Nat:=(145935998,1813662)
private def rt789:Nat×Nat:=(153969675,1718219)
private def rt790:Nat×Nat:=(144788794,1830943)
private def rt791:Nat×Nat:=(153184833,1727184)
private def rt792:Nat×Nat:=(162074310,1625640)
private def rt793:Nat×Nat:=(143921615,1844005)
private def rt794:Nat×Nat:=(152591566,1733961)
private def rt795:Nat×Nat:=(146973055,1798142)
private def rt796:Nat×Nat:=(154679161,1710115)
private def rt797:Nat×Nat:=(144501421,1835272)
private def rt798:Nat×Nat:=(152988232,1729430)
private def rt799:Nat×Nat:=(147311085,1794280)
private def rt800:Nat×Nat:=(267659083,931479)
private def rt801:Nat×Nat:=(219444624,1167579)
private def rt802:Nat×Nat:=(137916269,1934466)
private def rt803:Nat×Nat:=(149014806,1774819)
private def rt804:Nat×Nat:=(204595998,1251456)
private def rt805:Nat×Nat:=(138527926,1925252)
private def rt806:Nat×Nat:=(149433261,1770039)
private def rt807:Nat×Nat:=(268652654,927987)
private def rt808:Nat×Nat:=(143427425,1851450)
private def rt809:Nat×Nat:=(152253474,1737823)
private def rt810:Nat×Nat:=(145741114,1816598)
private def rt811:Nat×Nat:=(153836348,1719742)
private def rt812:Nat×Nat:=(144596721,1833836)
private def rt813:Nat×Nat:=(153053429,1728685)
private def rt814:Nat×Nat:=(161717865,1629711)
private def rt815:Nat×Nat:=(145202661,1824709)
private def rt816:Nat×Nat:=(153467974,1723950)
private def rt817:Nat×Nat:=(146978990,1798074)
private def rt818:Nat×Nat:=(154683221,1710068)
private def rt819:Nat×Nat:=(167922884,1558831)
private def rt820:Nat×Nat:=(136748930,1952050)
private def rt821:Nat×Nat:=(142088097,1871624)

namespace pk2_28_28_28_0_v
private def lg : Ledger := ⟨vx1,![574946430655,53264214917,8003432515,325182630],fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,124804053891,540076208,114725355],
![0,0,0,49618188],
![0,0,0,1907687608],
![10247365586,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,554843880742,13745046517,788471162],
![7823230913713,0,132491593072,0],
![35824229831592,98519637491,28873155215,0],
![0,477502160183,0,0],
![26838815956500,178516741340,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![720380394525,55813571758,13372966851,223247960]
    | 3 => ![1305883058491,70091813485,23208621907,151736289]
    | 4 => ![1005908865111,69785424526,18084955089,152577417]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![1328604353086,108586873175,24158995941,556381394]
    | 10 => vx9
    | 12 => ![2116104452694,131113426348,35162440606,377055790]
    | 13 => vx9
    | 15 => ![1891100718146,131900845370,31384513946,370931090]
    | 16 => ![3000688541146,189088629780,50015040621,220968706]
    | 17 => ![2456433699146,114426803761,32694379226,506830810]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt0,rt1,(202458081,1264761),rt0,(148447158,1781303),rt2,(148376495,1782110),(91413323,2984573),(235660985,1075977),(103420006,2617861),rt2,(192249747,1349336),rt0,(148084259,1785448),(93993820,2895170),rt3,(60045082,4612688),(29972797,9373126),(207978396,1232349),rt1,(134810916,1981243),(146890327,1799287)] [rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt222,rt351,rt351,rt351,(103584113,2613102),rt351,rt351,rt351,(103584113,2613102),rt351,(60805141,4552581),rt7,(134949443,1979156),(134810916,1981243),(146890327,1799287)],
quote90 11901 70090998062 6420769030 250076117 994550 173782402 1502335 [rt0,rt2,rt1,rt1,rt2,rt0,rt0,rt1,rt2,rt2,(132733186,2012541),rt3,(149800112,1765848),rt3,rt3,rt0,rt0,(136146624,1961123),rt7,(86992083,3137750),(40693929,6867112),rt0,rt1,(136553950,1954987),(148082797,1785465)] [rt269,rt269,rt269,rt269,rt269,rt269,rt269,rt269,(149224790,1772420),rt7,rt3,rt352,rt352,rt352,rt17,rt352,rt352,rt352,rt7,rt352,(82554861,3318622),(119133466,2258823),(141686193,1877678),(136553950,1954987),(148082797,1785465)],
quote90 11901 69784640740 6432555890 237959878 1062991 172777179 1510663 [rt2,rt1,rt2,rt3,rt1,(247085834,1011441),rt4,(181169299,1441136),rt0,(181083066,1441850),(111563526,2420975),rt0,(126037906,2126218),rt2,rt0,rt2,rt2,(114550218,2349742),rt4,(72954639,3772768),(35201105,7959446),(214255676,1196891),rt1,(135660931,1968439),(147471851,1792444)] [rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt223,rt353,rt353,rt353,(126237903,2122377),rt353,rt353,rt353,(126237903,2122377),rt353,(71411693,3857020),(118400698,2272896),(138176832,1930541),(135660931,1968439),(147471851,1792444)],
quote90 11901 108585844240 4798309674 171638965 1520093 0 0 [rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt434,rt7,rt11,rt435,rt3,rt436,rt3,rt0,rt1,rt262,rt437,rt1,rt228,rt76,rt0,rt1,rt28,rt29] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt32,rt32,rt32,rt192,rt32,rt32,rt32,rt192,rt32,rt77,rt438,rt169,rt28,rt29],
quote90 11901 108585844240 4666334022 171638965 1520093 0 0 [rt3,rt1,rt0,rt4,rt3,rt620,rt0,rt434,rt2,rt652,rt435,rt0,rt436,rt0,rt263,rt0,rt262,rt437,rt1,rt228,rt76,rt1,rt229,rt28,rt29] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt32,rt32,rt32,rt192,rt32,rt32,rt32,rt192,rt32,rt77,rt438,rt169,rt28,rt29],
quote90 11901 108585844240 4767031115 178336142 1464608 0 0 [rt2,rt0,rt0,rt0,rt1,(207659310,1234152),rt0,(162064438,1625752),rt1,(152188346,1738567),(93761768,2903209),rt0,(106056054,2552330),rt0,rt2,rt0,(166885588,1570680),(96389606,2821721),(229964210,1108157),(67043145,4117126),(30582140,9183980),rt1,(207055734,1237561),(134909983,1979751),(146958102,1798313)] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,(105411318,2567707),(105411318,2567707),(105411318,2567707),rt354,rt354,rt354,(106224343,2548316),rt354,rt354,rt354,(106224343,2548316),rt354,(62041303,4457262),(115020977,2338514),(136855331,1950447),(134909983,1979751),(146958102,1798313)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt2,rt0,rt0,rt1,rt2,rt620,rt2,rt434,rt1,rt3,rt435,rt1,rt436,rt2,rt263,rt1,rt262,rt437,rt2,rt228,rt76,rt1,rt1,rt28,rt29] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt32,rt32,rt32,rt192,rt32,rt32,rt32,rt192,rt32,rt77,rt438,rt169,rt28,rt29],
quote90 11901 131112591028 3342587602 250671290 991188 0 0 [rt1,rt0,rt1,rt2,rt1,rt0,rt0,rt1,rt2,rt17,(149336939,1771139),rt3,rt17,rt11,rt2,rt0,rt1,(153085082,1728324),rt7,(97815058,2780387),(45002051,6198678),rt1,rt0,(137254361,1944437),(148561972,1779991)] [rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt2,rt3,rt11,rt7,rt355,rt355,rt355,rt3,rt355,rt355,rt355,rt7,rt355,(91294652,2988684),(121285020,2217501),(144391937,1836921),(137254361,1944437),(148561972,1779991)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt4,rt0,rt4,rt0,rt620,rt4,rt434,rt1,rt652,rt435,(232712413,1092633),rt436,rt0,rt263,rt2,rt262,rt437,rt0,rt228,rt76,(207613085,1234413),rt0,rt28,rt29] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt32,rt32,rt32,rt192,rt32,rt32,rt32,rt192,rt32,rt77,rt438,rt169,rt28,rt29],
quote90 11901 131900040940 2774302083 250671290 991188 0 0 [rt0,rt0,rt0,rt0,rt0,rt2,rt2,(217947952,1176034),rt2,rt3,(133458043,2001622),rt0,(150613738,1756554),rt2,rt3,rt3,rt0,(136886093,1949984),rt0,(87464573,3121380),(40882005,6835807),rt1,rt1,(136584527,1954527),(148103716,1785226)] [rt270,rt270,rt270,rt270,rt270,rt270,rt270,rt270,rt7,rt7,rt2,rt356,rt356,rt356,rt7,rt356,rt356,rt356,rt11,rt356,(82936407,3303057),(121503424,2213306),(141804316,1875899),(136584527,1954527),(148103716,1785226)],
quote90 0 189087842158 0 250671290 991188 0 0 [rt1,rt0,rt4,rt3,rt4,rt1,rt1,rt0,rt3,rt0,rt0,rt4,rt0,rt1,rt1,rt2,rt1,rt1,rt0,(138507112,1925566),(61199664,4521381),(245470408,1020566),rt1,(139887757,1904769),(150363569,1759412)] [rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt264,rt1,rt1,rt264,rt357,rt357,rt357,(238887324,1057752),rt357,rt357,rt357,rt1,rt357,(124154386,2162392),(134788817,1981576),(154564950,1711419),(139887757,1904769),(150363569,1759412)],
quote90 11901 114425954791 4429413578 202924386 1260898 0 0 [rt17,rt11,rt0,rt2,rt2,rt2,rt2,(208716213,1228182),rt0,rt0,rt3,rt3,rt7,rt2,rt2,rt3,rt7,rt3,rt2,(91053246,2997048),(51233814,5428660),rt0,rt3,(138267517,1929175),(149255107,1772074)] [rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt7,rt3,(159780972,1651836),(159780972,1651836),rt358,rt358,rt358,rt2,rt358,rt358,rt358,rt2,rt358,rt11,(116656884,2306388),(142701484,1862385),(138267517,1929175),(149255107,1772074)],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt2,rt2,rt4,rt0,rt620,rt0,rt434,rt3,rt652,rt435,rt1,rt436,rt0,rt263,rt1,rt262,rt437,(214279725,1196755),rt228,rt76,(207613085,1234413),rt229,rt28,rt29] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt32,rt32,rt32,rt192,rt32,rt32,rt32,rt192,rt32,rt77,rt438,rt169,rt28,rt29],
quote90 11901 108585844240 4939723887 171638965 1520093 0 0 [rt0,rt0,rt0,rt0,rt1,rt620,rt4,rt434,rt0,rt652,rt435,rt1,rt436,rt0,rt263,rt3,rt262,rt437,(214279725,1196755),rt228,rt76,rt0,rt229,rt28,rt29] [rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt36,rt32,rt32,rt32,rt192,rt32,rt32,rt32,rt192,rt32,rt77,rt438,rt169,rt28,rt29]]
private theorem success : checkAll pk2_28_28_28_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨26412409570935904,44992293294260224,43005720400060760,55676960969275432,38678375104065104,50823187298507016,52102012282741160,58338181323073440⟩,⟨26412403476938100,39416777620777728,38480265898119808,48476960733708656,35489217971453704,45160620903143680,45851219664393888,52514943287833088⟩,⟨26412402802586872,35710066976685992,33200575414501588,41288648845422056,31564108326501136,39509284150340384,37807673374838736,44543258455499344⟩,⟨23765237090109876,33547817061362228,33200572981526460,39407699102930536,31564105893526008,37661566409495664,37807670941863608,42976840887486864⟩,⟨22381079032383116,32849059005926588,32152199983721288,38284855985723704,31007041492935816,36913390303268216,36759529208479008,41743601345629712⟩,⟨14246203682161284,32638021382199240,30930808612495748,37605380110940792,26604350226366796,35786899028731004,35385382584133968,40686689917887136⟩,⟨13051068872502594,24542891150259212,26163776379597996,36186132507069584,22709000531043392,34453371899595096,31297046281327636,38557190963047216⟩,⟨12326089041452878,21783777483964624,24206151592850524,33779827730004268,22708995709991068,31633622903808912,31297041460275312,36814074481815120⟩,⟨7126528788,13393120096106530,21830138665986492,31380617264211832,12416430766205880,26098474810358416,28089183196009448,34932336348587544⟩,⟨5671589616,11749791896433892,21830137211047320,30208777944459736,12416429311266708,24419694945093784,28089181741070276,34092684200080504⟩,⟨5250580844,11749791475425120,21830136790038548,30208777523450964,12416428890257936,24419694524085012,28089181320061504,34092683779071732⟩,⟨4950116552,10065381261609026,10933536637888440,29007643411553428,12416428589793644,22698946353037120,23349960277565532,33232041517700380⟩,⟨4847770600,10065381159263074,10933536535542488,20998912847034960,11825170218891640,22097347913004116,22758701906663528,33030879600776000⟩]
private theorem credit : claim92 pk2_28_28_28_0 mn introIndices startCap (flat92 60361023090683888) qs92 = true := by decide +kernel
private theorem amount : price pk2_28_28_28_0 lg 60361023090683888 ≤ 96424247493019235 := by decide +kernel
theorem cert : Cert pk2_28_28_28_0 vx1 96424247493019235 := approve _ lg mn tickets _ success 60361023090683888 qs92 credit amount
theorem total : totalFee pk2_28_28_28_0 96424247493019235 ≤ 100047643834992914 := by decide +kernel
end pk2_28_28_28_0_v
namespace p_24_24_24_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,76886018778,157282875,0],
![0,0,2140269307,0],
vx0,
![0,0,15055130691,903306918],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,142995916052,129084121004,218244938],
![6772410665093,422442134931,0,1743422813],
![8152341310217,87789197748,29736739823,0],
![27720397369587,672708461315,0,0],
![26838815956500,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![720380439628,55813571758,13372966688,223247960]
    | 3 => ![1369050869797,70906885916,21984242044,149498331]
    | 4 => ![1109525541121,66904467106,16449806233,164154460]
    | 5 => vx29
    | 7 => vx29
    | 9 => ![2266483883566,121020773204,23807943756,406010626]
    | 10 => vx30
    | 12 => ![3047938659316,136224792449,26671526087,294948022]
    | 13 => vx30
    | 15 => ![2564371558846,125538762259,24303378731,356279102]
    | 16 => ![3047938659316,150233898752,35558149228,294948022]
    | 17 => ![2479222415441,126225236369,24679732744,369209190]
    | 18 => vx30
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt0,rt2,rt0,rt0,rt359,rt0,rt0,rt653,rt3,rt1,rt0,rt0,rt0,rt0,rt2,rt1,(107038284,2528904),(50656879,5491015),(209710331,1222566),(205067120,1248794),rt654,rt655] [rt55,rt55,rt55,rt55,rt55,rt55,rt103,rt103,rt170,rt170,rt103,rt360,rt360,rt360,rt103,rt360,rt360,rt360,rt103,rt360,(102766474,2636811),rt7,(135540939,1970246),rt654,rt655],
quote90 11901 70906084225 6389409225 202924386 1260898 176456870 1480177 [rt0,rt4,rt2,rt2,rt1,rt2,rt2,rt1,rt0,rt3,rt2,rt3,rt2,rt11,rt7,rt0,rt0,rt2,rt7,(130630819,2044209),(62534680,4422518),rt2,rt1,(137120934,1946446),(148470690,1781034)] [rt439,rt439,rt439,rt439,rt439,rt439,rt621,rt621,rt2,rt3,rt621,rt361,rt361,rt361,rt621,rt361,rt361,rt361,rt621,rt361,(126862702,2110377),(119359535,2254481),(141439073,1881401),(137120934,1946446),(148470690,1781034)],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt1,rt0,rt1,rt2,rt1,rt1,rt0,(172174599,1515655),rt0,rt0,rt0,rt2,rt2,rt1,rt0,rt1,rt3,rt1,rt4,(115467981,2329222),(57782513,4797052),(218265604,1174239),rt1,rt656,rt657] [rt193,rt193,rt193,rt193,rt193,rt193,rt271,rt271,rt658,rt658,rt271,rt362,rt362,rt362,rt271,rt362,rt362,rt362,rt271,rt362,(117222089,2295533),(117280733,2294406),(137648363,1938502),rt656,rt657],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt1,rt2,rt0,rt1,rt0,rt17,rt56,rt7,rt3,rt0,rt7,rt3,rt3,rt1,rt2,rt0,rt0,rt0,rt109,rt440,rt0,rt229,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt13,rt13,rt13,rt18,rt13,rt13,rt13,rt18,rt13,rt441,rt442,rt169,rt28,rt29],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt2,rt0,(297437113,826816),rt0,rt78,rt1,rt56,rt3,rt2,rt73,rt0,(207744717,1233669),rt0,rt4,rt2,rt0,(188809886,1377835),rt0,rt109,rt440,rt0,rt229,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt13,rt13,rt13,rt18,rt13,rt13,rt13,rt18,rt13,rt441,rt442,rt169,rt28,rt29],
quote90 11901 121019972268 4269676024 218421433 1173359 0 0 [rt0,rt2,rt2,rt1,rt2,rt4,rt0,(190503649,1363802),rt1,rt0,(193704898,1337280),rt0,rt0,rt16,rt0,rt0,rt1,rt0,rt4,(122699168,2190341),(50259986,5533911),(209233809,1225258),rt1,(135125324,1976507),(147105424,1796630)] [rt443,rt443,rt443,rt443,rt443,rt443,rt622,rt622,(132330460,2018607),(132330460,2018607),rt622,rt17,rt17,rt17,rt622,rt17,rt17,rt17,rt622,rt17,(101961307,2660159),(115868526,2321529),(139456160,1911270),(135125324,1976507),(147105424,1796630)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt1,rt3,rt1,rt0,rt78,rt1,rt56,rt4,rt1,rt73,rt3,rt1,rt16,rt1,rt0,rt1,rt0,rt1,rt109,rt440,(206546629,1240437),rt229,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt13,rt13,rt13,rt18,rt13,rt13,rt13,rt18,rt13,rt441,rt442,rt169,rt28,rt29],
quote90 11901 136223947824 3118431887 244692825 1024959 0 0 [rt0,rt0,rt0,rt2,rt0,rt0,rt3,rt0,rt1,rt3,rt0,rt3,rt7,rt2,rt96,rt2,rt2,rt2,rt7,(130544598,2045508),(64569199,4279244),rt0,rt0,rt659,rt660] [rt2,rt2,rt2,rt2,rt2,rt2,rt230,rt230,rt661,rt661,rt230,rt363,rt363,rt363,rt230,rt363,rt363,rt363,rt230,rt363,(130990086,2038798),(121049888,2222017),(141417518,1881726),rt659,rt660],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt0,rt4,rt2,rt78,rt4,rt56,rt0,rt0,rt73,rt4,rt0,rt2,rt1,rt1,rt1,rt0,rt0,rt109,rt440,(206546629,1240437),rt229,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt13,rt13,rt13,rt18,rt13,rt13,rt13,rt18,rt13,rt441,rt442,rt169,rt28,rt29],
quote90 11901 125537958449 3078176382 222966708 1147684 0 0 [rt0,rt1,rt0,rt3,rt2,rt2,rt7,(193944170,1335298),rt2,rt2,rt0,rt2,rt0,rt11,rt3,rt3,rt2,rt0,rt0,(124056524,2164272),(55714607,4979536),rt1,(211504071,1212434),(136012132,1963149),rt29] [rt444,rt444,rt444,rt444,rt444,rt444,rt623,rt623,(146692033,1802274),(146692033,1802274),rt623,rt364,rt364,rt364,rt623,rt364,rt364,rt364,rt623,rt364,(113026974,2386072),(118086066,2278939),(139795499,1906159),(136012132,1963149),rt29],
quote90 0 150233047101 0 250671290 991188 0 0 [rt0,rt2,rt1,rt2,rt4,rt0,rt2,rt4,rt0,rt0,(248853431,1001456),rt2,rt1,rt0,rt0,rt2,rt3,rt2,rt2,(154891512,1707689),(64569199,4279244),rt1,(223167046,1146552),rt659,rt660] [rt2,rt2,rt2,rt2,rt2,rt2,rt230,rt230,rt661,rt661,rt230,rt365,rt365,rt365,rt230,rt365,rt365,rt365,rt230,rt365,(130990086,2038798),(124935393,2147393),(147504246,1792074),rt659,rt660],
quote90 11901 126224390139 3947179094 202924386 1260898 0 0 [rt7,rt7,rt7,rt2,rt1,rt0,rt3,(196557739,1313645),rt1,rt0,rt2,rt1,rt7,rt0,rt2,rt2,rt2,rt11,rt11,(125087631,2144469),(54155443,5128605),rt2,rt0,(135758644,1966967),(147538700,1791680)] [rt445,rt445,rt445,rt445,rt445,rt445,rt624,rt624,(142586880,1864111),(142586880,1864111),rt624,rt366,rt366,rt366,rt624,rt366,rt366,rt366,rt624,rt366,(109863932,2461511),(118276452,2275283),(140053276,1902276),(135758644,1966967),(147538700,1791680)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt2,rt1,rt3,rt78,rt4,rt56,rt0,rt3,rt73,rt4,(207744717,1233669),rt1,rt4,rt4,rt0,rt0,rt0,rt109,rt440,(206546629,1240437),rt1,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt13,rt13,rt13,rt18,rt13,rt13,rt13,rt18,rt13,rt441,rt442,rt169,rt28,rt29],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt2,rt1,rt0,rt78,rt1,rt56,rt0,rt0,rt73,rt0,(207744717,1233669),rt2,rt2,rt0,rt1,(188809886,1377835),rt0,rt109,rt440,rt0,rt229,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt13,rt13,rt13,rt18,rt13,rt13,rt13,rt18,rt13,rt441,rt442,rt169,rt28,rt29]]
private theorem success : checkAll p_24_24_24_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484737507859708,48064621231184024,46078048336984568,58749288906199232,41750703040988912,53895515235430832,55174340219664960,61410509259997248⟩,⟨29484734809639852,42489108953479480,41552597230821568,51549292066410416,38561549304155456,48232952235845432,48923550997095640,55587274620534824⟩,⟨28628276278208968,36418814260257784,36272907301516128,44360980732436600,34636440213515684,42581616037354928,40880005261853288,47615590342513888⟩,⟨23592748245177308,34607057511207608,36272903571547072,42480029692951160,33465163217512008,40733896999516280,40880001531884232,46049171477507488⟩,⟨21980727685388036,33820317529649672,34863993818759740,41123733001969408,31945640146108628,39757956652938016,39628355723772280,44790623675869480⟩,⟨19191188084296880,33230239460761480,33253585064258128,40210805580099288,27299920380631664,37239946534295672,37973858003544952,43655035421701936⟩,⟨15636896307792218,28030867802302244,29235751850997092,38216352612730664,22928232875873900,35429260177242632,33585707991823544,40973725080092520⟩,⟨13068795981882412,25055157487461048,28049387228162668,36060169536761208,22928231334772876,32383207482090060,33585706450722520,39199910578404776⟩,⟨10942361640,11974379224807852,25053268204746792,33859166352741348,16627672969454778,24633117582941604,30223260182483164,37071684024935728⟩,⟨10103314112,10505130743742384,25053267365699264,32778687213326388,16627672130407250,23650853601134956,30223259343435636,36231385781906296⟩,⟨9841685180,10505130482113452,25053267104070332,32778686951697456,16627671868778318,23650853339506024,30223259081806704,36231385520277360⟩,⟨6897279188,8999148704639071,13199672911809438,31671193749414844,13470433038893632,22644030673771936,26670099053423892,35370077736789908⟩,⟨6794660752,8999148602020635,13199672809191002,22198814616550888,12828984072388792,21994274286909076,26028650086919048,35193940301439328⟩]
private theorem credit : claim92 p_24_24_24_0_0 mn introIndices startCap (flat92 63433351527204048) qs92 = true := by decide +kernel
private theorem amount : price p_24_24_24_0_0 lg 63433351527204048 ≤ 105837917243365099 := by decide +kernel
theorem cert : Cert p_24_24_24_0_0 vx1 105837917243365099 := approve _ lg mn tickets _ success 63433351527204048 qs92 credit amount
theorem total : totalFee p_24_24_24_0_0 105837917243365099 ≤ 109453657100988859 := by decide +kernel
end p_24_24_24_0_0_v
namespace p_31_31_31_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,0,2416260465,0],
![0,131561638663,0,0],
![0,0,6131228523,0],
![489129651610,0,0,1724128195],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333332987647,555192095502,7881986471,776085426],
![7839847422321,0,138350672852,0],
![35807613322984,108394542675,28877135481,0],
![0,617554868364,0,0],
![26838815956500,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![842914380228,81100557946,13818208146,550924602]
  | some i => match i.val with
    | 1 => ![720380394525,55813571758,13372966986,223247960]
    | 3 => ![1314649459099,70204972668,23038704206,151425714]
    | 4 => ![1013165737992,70165306054,17970435006,151534390]
    | 5 => ![1078339255098,91349881347,17771107580,471214442]
    | 7 => ![962554101288,86548961615,15827017956,508552482]
    | 9 => ![1236590487018,93756508348,20428224806,452498702]
    | 10 => ![834646798938,80345735864,13094769386,562986998]
    | 12 => ![1619447941938,110784240165,26725268712,320070862]
    | 13 => ![860211695938,80345735864,13094769386,562986998]
    | 15 => ![1518115650288,95550628902,25155170324,438544022]
    | 16 => ![2640035389294,130822585002,43992753766,206788018]
    | 17 => ![1190120487938,83443050631,17362806366,532706722]
    | 18 => ![830892306110,80879780805,13616353864,552643022]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt1,rt0,rt0,rt265,rt0,rt625,rt0,rt662,rt663,(235703784,1075735),(101942722,2660698),rt1,(192284662,1349047),rt2,(148111152,1785141),(92651182,2941686),rt2,(60055987,4611826),rt76,(207978396,1232349),(204176339,1253826),rt28,rt29] [rt54,rt54,rt54,rt54,rt54,rt54,rt231,rt231,rt54,rt54,rt231,rt171,rt171,rt171,rt664,rt171,rt171,rt171,rt664,rt171,rt77,rt7,(134952169,1979115),rt28,rt29],
quote90 11901 70204114825 6416416951 250545726 991897 174153561 1499260 [rt2,rt0,rt1,rt0,rt2,rt3,rt0,(159990942,1649438),rt0,rt2,(98240234,2768058),rt2,(149017250,1774791),rt11,rt3,rt1,rt3,(135435116,1971841),rt7,(86537459,3156146),(40550185,6891496),rt1,(214192647,1197247),(136530580,1955339),(148066809,1785648)] [rt194,rt194,rt194,rt194,rt194,rt194,rt446,rt446,rt3,(141068516,1886983),rt446,rt172,rt172,rt172,rt7,rt172,rt172,rt172,rt2,rt172,(82263252,3330519),(119164839,2258221),(141572537,1879390),(136530580,1955339),(148066809,1785648)],
quote90 11901 70164523262 6417940205 236453031 1071503 174023653 1500336 [rt2,rt2,rt2,rt1,rt2,rt0,rt0,(124794626,2150096),rt0,(124923324,2147624),(76964052,3569594),rt0,(125135477,2143550),rt3,rt2,rt2,(179175125,1457657),(113730040,2369303),rt4,(72651790,3789305),(35029723,8000128),(214415219,1195989),(208940554,1226914),(135633067,1968859),(147452789,1792662)] [rt195,rt195,rt195,rt195,rt195,rt195,rt665,rt665,rt666,rt666,(86526548,3156591),rt173,rt173,rt173,rt667,rt173,rt173,rt173,rt667,rt173,(71064013,3876005),(118322260,2274403),(138101120,1931682),(135633067,1968859),(147452789,1792662)],
quote90 11901 91349061543 5483005772 144743507 1831625 0 0 [rt2,rt0,rt2,rt2,rt0,rt17,rt3,(123410410,2176681),rt3,rt96,(76100150,3610586),rt7,(124165777,2162174),rt7,rt0,rt1,rt2,(112848724,2390323),rt2,(72105688,3819125),(34805569,8053336),rt0,(208733997,1228081),(135596625,1969408),(147427857,1792947)] [rt196,rt196,rt196,rt196,rt196,rt196,rt668,rt668,rt669,rt669,(85555310,3196214),rt174,rt174,rt174,(124362803,2158390),rt174,rt174,rt174,(124362803,2158390),rt174,(70609277,3900836),(118185734,2277025),(137964594,1933738),(135596625,1969408),(147427857,1792947)],
quote90 11901 86548122507 5567422891 129201873 2065734 0 0 [rt0,rt0,rt0,rt1,rt1,(150446069,1758469),(222915691,1147972),(109909786,2460418),rt0,(110258184,2452108),(67929001,4061971),rt2,(114993948,2339159),rt4,rt2,rt0,(164692578,1595731),(104512858,2589136),rt0,(66779414,4133547),(32685427,8584308),(211600580,1211889),(206719397,1239461),(135251934,1974600),(147192042,1795640)] [rt197,rt197,rt197,rt197,rt197,rt197,rt670,rt670,rt671,rt671,(76368926,3597833),rt175,rt175,rt175,rt672,rt175,rt175,rt175,rt672,rt175,(66308194,4162886),(116854166,2302599),(136633026,1953796),(135251934,1974600),(147192042,1795640)],
quote90 11901 93755646719 5360227053 165985293 1580964 0 0 [rt0,rt0,rt2,rt0,rt1,rt0,rt0,(141862612,1875021),rt1,(141648389,1878248),(87268202,3128183),rt1,(136701527,1952764),rt1,rt2,rt1,(195781814,1320073),(124241906,2160712),rt1,(79385461,3454699),(37703307,7422049),(217625213,1177857),(211487487,1212527),(136067737,1962311),(147750161,1789265)] [rt198,rt198,rt198,rt198,rt198,rt198,rt447,rt447,rt673,rt673,rt447,rt176,rt176,rt176,rt674,rt176,rt176,rt176,rt674,rt176,(76487855,3592189),(118853215,2264206),(139784537,1906324),(136067737,1962311),(147750161,1789265)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt2,rt0,rt1,rt7,rt0,rt675,rt0,rt159,(183036530,1425666),(95606709,2844423),(58902369,4703057),rt3,(104861868,2580812),rt0,rt263,rt0,rt262,(95304263,2853193),rt1,rt228,(30343316,9256379),(208788563,1227773),rt229,rt28,(146931539,1798666)] [rt19,rt19,rt19,rt19,rt19,rt19,rt137,rt137,rt448,rt448,(66220769,4168329),rt32,rt32,rt32,rt272,rt32,rt32,rt32,rt272,rt32,(61556805,4493137),(114982763,2339426),rt169,rt28,(146931539,1798666)],
quote90 11901 110783389176 4234113466 217375533 1179267 0 0 [rt0,rt2,rt0,rt1,rt2,rt2,rt0,(185592085,1404494),rt0,rt3,(114287065,2356018),rt7,rt7,rt7,rt17,rt1,rt1,(151805426,1742941),rt11,(96637636,2814529),(44713805,6239492),rt0,rt0,(137207498,1945142),(148529912,1780358)] [rt449,rt449,rt449,rt449,rt449,rt449,(128486807,2079185),(128486807,2079185),(164111037,1602374),(164111037,1602374),rt7,rt367,rt367,rt367,rt2,rt367,rt367,rt367,rt17,rt367,(90709894,3008943),(123575958,2173502),(144097581,1841355),(137207498,1945142),(148529912,1780358)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,rt676,rt2,rt450,rt273,rt451,rt232,rt159,rt0,(98535106,2759508),(60706526,4560379),rt1,(106886971,2532513),rt1,rt263,rt0,rt3,(97144789,2799823),rt0,rt228,(30811435,9114469),(209350602,1224598),rt229,rt28,(146983606,1798021)] [rt19,rt19,rt19,rt19,rt19,rt19,rt137,rt137,rt452,rt452,(68249085,4042042),rt32,rt32,rt32,rt272,rt32,rt32,rt32,rt272,rt32,(62506467,4424504),(114982763,2339426),rt169,rt28,(146983606,1798021)],
quote90 11901 95549828326 4510509592 202924386 1260898 0 0 [rt2,rt1,rt2,rt2,rt2,rt1,rt7,rt0,rt7,rt3,(107135893,2526576),rt2,(159002317,1660731),rt2,rt0,rt2,rt0,(144510097,1835141),rt2,(92335997,2952606),(42858313,6515296),rt0,(216385876,1184858),(136905834,1949687),rt29] [rt3,rt3,rt3,rt3,rt3,rt3,rt677,rt677,(153842278,1719674),(153842278,1719674),rt7,rt368,rt368,rt368,rt2,rt368,rt368,rt368,rt3,rt368,(86945699,3139491),(119350841,2254648),(143022171,1857554),(136905834,1949687),rt29],
quote90 0 130821729290 0 327548863 720980 0 0 [rt16,rt2,rt4,rt0,rt1,rt1,rt4,rt3,rt1,rt0,rt0,rt4,rt2,rt0,rt4,rt0,rt1,rt2,rt0,(143945813,1843641),(63401779,4361455),(248479651,1003568),(235906687,1074589),(140245775,1899376),(150608501,1756614)] [rt1,(203452603,1257914),(203452603,1257914),rt1,rt1,(203452603,1257914),(181861918,1435397),(181861918,1435397),rt2,rt0,rt1,rt177,rt177,rt177,(248267615,1004765),rt177,rt177,rt177,rt0,rt177,(128621768,2076593),rt3,(155924626,1695888),(140245775,1899376),(150608501,1756614)],
quote90 11901 83442249007 5695802800 159291730 1657425 0 0 [rt3,rt2,rt7,rt0,rt0,rt11,rt0,(120574985,2231138),rt0,(136325350,1958431),(83988730,3260125),rt0,(133020434,2008214),rt0,rt3,rt2,rt7,(120896325,2224966),rt7,(70987054,3880207),(36852393,7598611),(216603578,1183628),rt1,(135929396,1964395),(147655518,1790346)] [rt17,rt17,rt17,rt17,rt17,rt17,(83474968,3281085),(83474968,3281085),(120604003,2230580),(120604003,2230580),(94424016,2880265),rt369,rt369,rt369,(124568665,2154436),rt369,rt369,rt369,(124568665,2154436),rt369,(74761624,3674098),(115992734,2319143),(137684936,1937951),(135929396,1964395),(147655518,1790346)],
quote90 11901 80878927617 6005722480 111529166 2421795 0 0 [rt2,rt1,rt0,rt1,rt0,(129867503,2055707),(191779580,1353231),(94557954,2875625),rt0,(95176665,2856893),(58637423,4724009),rt0,(104564475,2587905),rt3,(194419636,1331359),rt0,(149755659,1766356),(95033976,2861030),rt1,(60722801,4559092),(30274571,9277219),rt1,(204428553,1252402),(134859978,1980504),(146923892,1798781)] [rt453,rt453,rt453,rt453,rt453,rt453,(65463177,4216289),(65463177,4216289),(84200677,3251479),(84200677,3251479),(65922904,4186874),rt370,rt370,rt370,(104730398,2583947),rt370,rt370,rt370,(104730398,2583947),rt370,(61417344,4504166),(115281782,2332798),(135118872,1976604),(134859978,1980504),(146923892,1798781)],
quote90 11901 81099760301 5997226142 113142847 2383308 0 0 [rt1,rt2,rt1,rt0,rt1,(131746516,2027403),rt2,(95959718,2834186),rt2,(96553747,2816961),(59485830,4656915),(240491322,1048692),(105516782,2565192),rt2,(196190285,1316689),rt0,rt2,(95899486,2835933),rt0,(61275826,4515358),(30494705,9210485),rt1,(204637728,1251220),(134895768,1979965),(146948377,1798424)] [rt454,rt454,rt454,rt454,rt454,rt454,(66433629,4155076),(66433629,4155076),(85418951,3201777),(85418951,3201777),(66876722,4127488),rt371,rt371,rt371,(105684216,2561199),rt371,rt371,rt371,(105684216,2561199),rt371,(61863924,4469753),(115343031,2331621),(135257129,1974522),(134895768,1979965),(146948377,1798424)]]
private theorem success : checkAll p_31_31_31_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353957032041018,26933840755365340,24947267861165872,37618508430380552,20619922565170220,32764734759612140,34043559743846276,40279728784178552⟩,⟨8353945750136804,21358319893976440,20421808171318512,30418503006907368,17430760244652454,27102163176342384,27792761937592584,34456485561031784⟩,⟨8353945429918470,17651609604017592,15142118041833182,23230191472753656,13505650953832758,21450826777671988,19749216002170364,26484801082830940⟩,⟨8353944966305510,15489361658055998,15142117578220222,21349243699624308,13505650490219798,19603111006189444,19749215538557404,24918385484180636⟩,⟨8353944383929318,14979688454840488,14387875594520176,20247411575621612,13137670941849730,18868442595888636,18722084798376944,23686648362606124⟩,⟨5672652130403742,14979680245515900,13633625983871732,19588937976199384,11279286157444880,18369876163352748,17461153206587120,22636232835487688⟩,⟨4051993183229800,13230531664530422,11359059962758440,18272005133024524,9744542200827394,17533905484255250,14674704955864068,20677208996196776⟩,⟨22513251936,11026819628683680,9525671953424706,16612246735957630,8959769117328293,15663725022722948,14674697963313280,19236041359929744⟩,⟨18664802320,8630060942629074,5630355941048066,13005373873967826,6818647485947231,14026533962545800,12394944859373182,17939571017503086⟩,⟨16823810518,7571158208652394,5630354100056264,12100461857157650,6818645644955429,13033594457348650,12394943018381380,17259246948519886⟩,⟨15207731734,7571156592573610,5630352483977480,12100460241078866,5664297008044253,13033592841269866,12394941402302596,17259245332441102⟩,⟨13145747874,6485781115280250,5630350421993620,11172925248881170,5664294946060393,11874768853165136,11294632222306140,16561912986766056⟩,⟨2937655100,6485770907187476,4687147071256021,11172915040788396,4996953776657253,11618140181363558,9684097910258174,16305284314964478⟩]
private theorem credit : claim92 p_31_31_31_0_0 mn introIndices startCap (flat92 42302570670250424) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_31_0_0 lg 42302570670250424 ≤ 75227783917931575 := by decide +kernel
theorem cert : Cert p_31_31_31_0_0 vx1 75227783917931575 := approve _ lg mn tickets _ success 42302570670250424 qs92 credit amount
theorem total : totalFee p_31_31_31_0_0 75227783917931575 ≤ 78626116734752335 := by decide +kernel
end p_31_31_31_0_0_v
namespace p_31_27_9_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![0,0,12061628163,1213378495],
vx0,
![0,83282467629,0,0],
![294650848796,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326117195344,6233627041,620844068],
![13691344886792,393241740340,170401381239,47728269],
![2471447879250,8102175638,0,0],
![28926944927573,577808678271,0,0],
![26707074473190,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380592707,55813531813,13372966819,223248426]
    | 3 => ![1301230155707,69147315479,23298805245,185218346]
    | 4 => ![1048627922113,69665670846,17410815255,201757226]
    | 5 => ![1196847644746,92795812314,14868166997,498793462]
    | 7 => vx13
    | 9 => ![1304777504896,94006854834,16680363500,489508386]
    | 10 => vx13
    | 12 => ![2046599805256,107939295158,24281012202,440940026]
    | 13 => vx13
    | 15 => ![1895112492746,102709876872,21177942415,450857806]
    | 16 => ![2272526025746,119602229808,31796697615,426148766]
    | 17 => ![1550764798307,95446965732,17203558665,473403126]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt0,rt0,rt2,rt0,rt626,rt1,rt2,rt627,rt1,(127536791,2097431),rt0,rt1,rt16,(181486731,1438506),(115912488,2320684),rt0,(73589098,3738124),(30374523,9246919),rt1,(210875612,1215984),(139169869,1915583),rt678] [rt67,rt67,rt67,rt67,rt67,rt67,rt160,rt160,rt233,rt233,rt160,rt110,rt110,rt110,rt679,rt110,rt110,rt110,rt679,rt110,(61620113,4488131),(139169869,1915583),(139380094,1912416),(139169869,1915583),rt678],
quote90 11901 69146529303 6457106730 246155109 1016698 170683402 1528010 [rt0,rt0,rt4,rt2,rt0,rt7,rt0,rt3,rt0,rt7,(133819574,1996176),rt17,rt0,rt7,rt7,rt1,rt2,(157730325,1675261),rt7,(100783176,2694321),(41010459,6814426),rt2,rt0,(140899052,1889535),rt680] [rt224,rt224,rt224,rt3,rt224,rt224,rt455,rt455,(142230976,1869472),rt3,rt455,rt178,rt178,rt178,(105972439,2554324),rt178,rt178,rt178,(105972439,2554324),rt178,(83196999,3292425),(144436055,1836256),(146178614,1810007),(140899052,1889535),rt680],
quote90 11901 69664889316 6437163232 202924386 1260898 172384249 1513918 [rt0,rt2,rt1,rt2,rt2,(216508680,1184164),rt2,(130807314,2041551),rt0,rt0,(115993024,2319138),rt0,rt3,rt1,rt1,rt0,rt0,(139544420,1909941),rt1,(84651697,3233079),(36385061,7696129),rt4,(215059911,1192348),(140147058,1900863),rt681] [rt199,rt199,rt199,rt199,rt199,rt199,rt456,rt456,rt682,rt682,rt456,rt179,rt179,rt179,rt683,rt179,rt179,rt179,rt683,rt179,(73813558,3725867),(142145744,1870756),(142145744,1870756),(140147058,1900863),rt681],
quote90 11901 92795023979 5425567858 136405131 1957229 0 0 [rt0,rt1,rt1,rt1,rt0,rt3,rt11,(103251101,2622759),rt3,rt3,(92393747,2950605),rt7,(127049291,2106794),rt3,rt2,rt0,(181958040,1434601),(115469420,2329194),rt0,(73780205,3727688),(30261833,9281081),rt1,(210947896,1215575),(139151548,1915859),rt684] [rt200,rt200,rt200,rt200,rt200,rt200,rt457,rt457,rt685,rt685,rt457,rt180,rt180,rt180,rt686,rt180,rt180,rt180,rt686,rt180,(61391502,4506210),(139114073,1916423),(139427871,1911696),(139151548,1915859),rt684],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt2,rt2,rt0,rt4,rt0,rt107,rt121,rt97,rt1,rt104,rt98,rt0,rt99,rt0,rt2,rt0,rt2,rt100,rt1,rt105,rt76,rt16,rt1,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt628,rt629,rt25,rt20],
quote90 11901 94006061759 5350210654 153030786 1728944 0 0 [rt2,rt2,rt0,rt2,rt1,rt0,rt3,(115835798,2322157),rt4,rt3,(100010538,2716725),rt1,(135598873,1969374),rt4,rt0,rt4,(194202610,1333157),(123239753,2179959),rt1,(78745126,3485083),(32238137,8704744),rt4,(212825820,1204967),(139472855,1911019),rt687] [rt201,rt201,rt201,rt201,rt201,rt201,rt458,rt458,rt688,rt688,rt458,rt181,rt181,rt181,rt689,rt181,rt181,rt181,rt689,rt181,(65400786,4220683),(140092603,1901683),(140669101,1892999),(139472855,1911019),rt687],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt1,rt0,rt0,rt0,rt107,rt0,rt97,(280003960,888090),rt104,rt98,rt0,rt99,rt16,rt1,rt2,rt0,rt100,rt1,rt105,rt76,rt4,rt101,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt628,rt629,rt25,rt20],
quote90 11901 107938408924 4358878496 222761509 1148843 0 0 [rt0,rt0,rt0,rt1,rt0,rt17,rt0,(168618081,1550890),rt1,rt3,rt2,rt11,rt3,rt3,rt7,rt0,rt0,rt2,rt0,(99568822,2729533),(45821642,6082628),rt0,rt3,(141681251,1877753),rt690] [rt459,rt459,rt459,rt459,rt459,rt459,(104429316,2591128),(104429316,2591128),(161939070,1627184),(161939070,1627184),(104429316,2591128),rt106,rt106,rt106,rt7,rt106,rt106,rt106,rt17,rt106,(92957338,2931079),(145875025,1814581),(145875025,1814581),(141681251,1877753),rt690],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt1,rt4,rt1,rt107,rt121,rt97,rt4,rt104,rt98,rt1,rt99,rt4,rt2,rt4,rt2,rt100,rt1,rt105,rt76,rt4,rt1,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt628,rt629,rt25,rt20],
quote90 11901 102709085939 4168559547 194292974 1332408 0 0 [rt0,rt2,rt1,rt2,rt0,rt0,rt7,rt2,rt3,rt7,rt3,rt0,(182361785,1431256),rt3,rt1,rt2,rt1,(165740473,1583761),rt2,(91067259,2996562),(43047758,6486165),rt2,rt1,(141230275,1884546),(151013719,1751985)] [rt3,rt3,rt3,rt3,rt3,rt3,(97101882,2801067),(97101882,2801067),rt2,rt7,(97101882,2801067),rt182,rt182,rt182,(111354124,2425970),rt182,rt182,rt182,(111354124,2425970),rt182,(87330021,3126041),(143749635,1846596),(143749635,1846596),(141230275,1884546),(151013719,1751985)],
quote90 3310 119601377538 27356140 202924386 1260898 0 0 [rt1,rt1,rt1,rt0,rt4,rt2,rt4,(220810338,1159865),rt2,rt0,(168306134,1554453),rt2,rt2,rt0,rt2,rt1,rt0,rt0,rt1,(120159739,2239113),(49958576,5568362),rt4,(228490414,1116482),(142353830,1867622),(151782382,1743205)] [rt0,rt0,rt0,rt0,rt0,rt0,(115357352,2331346),(115357352,2331346),(178885232,1460059),(178885232,1460059),(115357352,2331346),rt372,rt372,rt372,(129609594,2059592),rt372,rt372,rt372,(129609594,2059592),rt372,(101349843,2677889),(148866548,1776512),(151022755,1751882),(142353830,1867622),(151782382,1743205)],
quote90 11901 95446183210 5205169013 157830743 1674114 0 0 [rt7,rt3,rt7,rt2,rt1,rt3,rt0,(119469099,2252377),rt0,(190508221,1363764),rt11,rt2,rt3,rt0,rt2,rt3,rt7,rt7,rt7,(80178538,3417068),(36742412,7621432),rt2,rt1,(140205156,1899988),rt20] [rt460,rt460,rt460,rt460,rt460,rt460,(80445814,3404664),(80445814,3404664),(124747732,2150997),(124747732,2150997),(80445814,3404664),rt373,rt373,rt373,rt17,rt373,rt373,rt373,rt17,rt373,(74538507,3686281),(141027454,1887601),(141027454,1887601),(140205156,1899988),rt20],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt0,rt3,rt4,rt0,rt107,rt121,rt97,rt1,rt104,rt98,rt4,rt99,rt4,rt1,rt4,rt0,rt100,rt2,rt105,rt76,rt0,rt101,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt628,rt629,rt25,rt20],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt0,rt1,rt3,rt1,rt107,rt0,rt97,rt2,rt104,rt98,rt1,rt99,rt0,rt2,rt16,rt2,rt100,rt2,rt105,rt76,rt4,rt1,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt628,rt629,rt25,rt20]]
private theorem success : checkAll p_31_27_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228572374891472,29808456098215792,27821883204016328,40493123773231008,23494537908020672,35639350102462592,36918175086696728,43154344127029000⟩,⟨11228570630364348,24232944774203980,23296433051546060,33293127887134908,20305385124879952,29976788056569924,30667386817820128,37331110441259328⟩,⟨11228570461528876,20526234635627992,18016743073443588,26104816504364052,16380275985443136,24325451809282388,22623841033780748,29359426114441340⟩,⟨11228569685534336,18363986377284824,18016742297449048,24223868418853128,16380275209448596,22477735725418252,22623840257786208,27793010203409452⟩,⟨10843159097963076,17854313537343748,17262500677023440,23122036658124872,15984766712319430,21743067678391888,21596709880880184,26561273445109352⟩,⟨8068661031954045,17854313020461360,15718600091084212,22463570751144844,12676670485057894,21244508938298204,20326609544188060,25510865610433120⟩,⟨4289903041958772,14934105559726238,13532896862906826,21146633616809368,9354708172796950,20004513197824684,17056668797633298,23551837479981608⟩,⟨1795813127645006,12378496313286688,12501809871637124,19318618714607784,9354699997056814,17447558827264372,17056660621893162,21992383210344324⟩,⟨60782388186501,9159470666582828,10360603895375602,17930587606880466,6591479596853237,15643735365546162,14524789182138334,20477099379460472⟩,⟨60780828963517,8043065637617964,10360602336152618,17001753690417620,6591478037630253,14533027577035702,14524787622915350,19746753010750104⟩,⟨60780634262753,8043065442917200,10360602141451854,17001753495716856,6591477842929489,14533027382334938,14524787428214586,19746752816049340⟩,⟨7826134762,6898750080943830,6732487389773025,16049698524058058,6550190616743757,13394551691827336,13282670180382022,18998147580836840⟩,⟨4815428592,6898747070237660,5772522254633556,12671264509442622,6046106043265152,13085224794888620,11818623482470116,18857742234093584⟩]
private theorem credit : claim92 p_31_27_9_0_0 mn introIndices startCap (flat92 45177183447178016) qs92 = true := by decide +kernel
private theorem amount : price p_31_27_9_0_0 lg 45177183447178016 ≤ 81654322107695944 := by decide +kernel
theorem cert : Cert p_31_27_9_0_0 vx1 81654322107695944 := approve _ lg mn tickets _ success 45177183447178016 qs92 credit amount
theorem total : totalFee p_31_27_9_0_0 81654322107695944 ≤ 85052654924516704 := by decide +kernel
end p_31_27_9_0_0_v
namespace p_15_15_15_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,131561638663,8547488988,0],
vx0,
vx0,
![489129651610,0,0,1724128195],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333332987647,861719105897,6610692463,162241406],
![71796812166804,0,174767818201,0],
![0,0,0,2174],
![0,419422400643,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![842590863838,81094604728,13812778656,549059628]
  | some i => match i.val with
    | 1 => ![720380386911,55813542177,13372966646,223248120]
    | 3 => ![1314649459100,70204904000,23038703990,151425714]
    | 4 => ![1013165737992,70165306054,17970435016,153995226]
    | 5 => ![1078339149583,87709791178,17771107580,489433942]
    | 7 => ![962553970143,83977974664,15827017776,518717908]
    | 9 => ![1236590444700,93756437500,20428225018,449408788]
    | 10 => ![834646798939,80345735864,13094769396,562986998]
    | 12 => ![1664453001939,103269330658,27467977376,353754682]
    | 13 => ![860211695939,80345735864,13094769441,562986998]
    | 15 => ![1527791007939,95550621485,25317623398,378317722]
    | 16 => ![2640035382223,131260796932,43992753776,206788018]
    | 17 => ![1133738506070,83443037402,18234226356,482457348]
    | 18 => ![830313723939,80869085630,13606637286,552164302]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt4,rt2,rt0,rt265,rt2,rt625,rt2,rt662,rt663,(235703784,1075735),(101942722,2660698),rt1,(192284662,1349047),rt1,(148111152,1785141),(92651182,2941686),rt0,(60055987,4611826),rt76,rt4,(210672417,1217131),rt461,rt20] [rt54,rt54,rt54,rt54,rt54,rt54,rt231,rt231,rt54,rt54,rt231,rt171,rt171,rt171,rt664,rt171,rt171,rt171,rt664,rt171,rt77,rt462,rt462,rt461,rt20],
quote90 11901 70204114825 6416416951 202924386 1260898 174153561 1499260 [rt0,rt3,rt3,rt1,rt2,rt2,rt0,(159990942,1649438),rt1,rt3,(98240234,2768058),rt7,(149017250,1774791),rt3,rt3,rt0,rt2,(135435116,1971841),rt2,(86537459,3156146),(40550185,6891496),rt2,rt0,(145866004,1814716),(150735924,1755158)] [rt194,rt194,rt194,rt194,rt194,rt194,rt446,rt446,(141068516,1886983),(141068516,1886983),rt446,rt172,rt172,rt172,rt2,rt172,rt172,rt172,rt11,rt172,(82263252,3330519),(145866103,1814715),(145866103,1814715),(145866004,1814716),(150735924,1755158)],
quote90 11901 70164523262 6417940205 236453031 1071503 174023653 1500336 [rt0,rt0,rt0,rt0,rt1,rt0,rt0,(124794626,2150096),rt0,(124923324,2147624),(76964052,3569594),rt1,(125135477,2143550),rt0,rt1,rt2,(179175125,1457657),(113730040,2369303),rt1,(72651790,3789305),(35029723,8000128),rt1,(215436633,1190220),(142394587,1867008),(150121904,1762172)] [rt195,rt195,rt195,rt195,rt195,rt195,rt665,rt665,rt666,rt666,(86526548,3156591),rt173,rt173,rt173,rt667,rt173,rt173,rt173,rt667,rt173,(71064013,3876005),(142394686,1867006),(142394686,1867006),(142394587,1867008),(150121904,1762172)],
quote90 11901 87709005447 5627599589 144743507 1831625 0 0 [rt2,rt0,rt2,rt1,rt2,rt3,rt7,(123410410,2176681),rt7,(123521091,2174555),(76100150,3610586),rt3,(124165777,2162174),rt96,rt3,rt1,rt0,(112848724,2390323),rt0,(72105688,3819125),(34805569,8053336),rt1,(215230076,1191386),(142258061,1869064),(150096972,1762457)] [rt196,rt196,rt196,rt196,rt196,rt196,rt668,rt668,rt669,rt669,(85555310,3196214),rt174,rt174,rt174,rt11,rt174,rt174,rt174,rt7,rt174,(70609277,3900836),(142258160,1869063),(142258160,1869063),(142258061,1869064),(150096972,1762457)],
quote90 11901 83977186575 5672544545 129201873 2065734 0 0 [rt1,rt0,rt1,(266487806,935596),rt0,(150446069,1758469),(222915691,1147972),(109909786,2460418),rt2,(110258184,2452108),(67929001,4061971),rt0,(114993948,2339159),rt0,rt0,rt0,(164692578,1595731),(104512858,2589136),rt2,(66779414,4133547),(32685427,8584308),rt1,(213215475,1202766),(140926493,1889122),(149861157,1765151)] [rt197,rt197,rt197,rt197,rt197,rt197,rt670,rt670,rt671,rt671,(76368926,3597833),rt175,rt175,rt175,rt672,rt175,rt175,rt175,rt672,rt175,(66308194,4162886),(140926592,1889120),(140926592,1889120),(140926493,1889122),(149861157,1765151)],
quote90 11901 93755646719 5360227053 165985293 1580964 0 0 [rt1,rt3,rt1,rt2,rt0,rt0,rt2,(141862612,1875021),rt2,(141648389,1878248),(87268202,3128183),rt1,(136701527,1952764),rt3,rt0,rt3,(195781814,1320073),(124241906,2160712),rt1,(79385461,3454699),(37703307,7422049),rt1,(217983565,1175833),(144078005,1841650),(150419276,1758775)] [rt198,rt198,rt198,rt198,rt198,rt198,rt447,rt447,rt673,rt673,rt447,rt176,rt176,rt176,rt674,rt176,rt176,rt176,rt674,rt176,(76487855,3592189),(144078103,1841648),(144078103,1841648),(144078005,1841650),(150419276,1758775)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt0,rt0,rt0,rt1,rt0,rt3,rt0,rt159,rt2,(95606709,2844423),(58902369,4703057),rt2,(104861868,2580812),rt0,rt263,rt0,rt262,(95304263,2853193),rt0,rt228,(30343316,9256379),rt1,rt1,rt25,rt463] [rt19,rt19,rt19,rt19,rt19,rt19,rt137,rt137,rt448,rt448,(66220769,4168329),rt32,rt32,rt32,rt272,rt32,rt32,rt32,rt272,rt32,(61556805,4493137),rt33,rt33,rt25,rt463],
quote90 11901 103268548125 4563672649 223416508 1145143 0 0 [rt0,rt1,rt0,rt3,rt1,rt7,rt2,rt2,rt0,rt11,(117463160,2290903),rt7,rt17,rt3,rt7,rt1,rt7,(155045546,1705929),rt7,(98672454,2755525),(45537896,6122805),rt0,rt1,(148899753,1776133),(151290687,1748821)] [rt2,rt2,rt2,rt2,rt2,rt2,(132057520,2022718),(132057520,2022718),(168671765,1550277),(168671765,1550277),rt7,rt374,rt374,rt374,rt96,rt374,rt374,rt374,rt2,rt374,(92381709,2951022),(148899852,1776132),(148899852,1776132),(148899753,1776133),(151290687,1748821)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,rt676,rt2,rt450,rt273,rt451,rt232,rt159,rt0,(98535106,2759508),(60706526,4560379),(232712413,1092633),(106886971,2532513),rt1,rt263,rt0,rt262,(97144789,2799823),rt2,rt228,(30811435,9114469),rt1,rt101,rt25,rt464] [rt19,rt19,rt19,rt19,rt19,rt19,rt137,rt137,rt452,rt452,(68249085,4042042),rt32,rt32,rt32,rt272,rt32,rt32,rt32,rt272,rt32,(62506467,4424504),rt33,rt33,rt25,rt464],
quote90 11901 95549828326 4510509592 205072602 1248763 0 0 [rt2,rt3,rt0,rt0,rt0,rt0,rt7,rt0,rt7,rt11,(107818693,2510291),rt1,(159768737,1651976),rt7,rt0,rt3,rt1,(145206662,1824648),rt1,(92781073,2937186),(43035477,6488053),rt2,(223050299,1147212),(147426908,1792957),(151012353,1752001)] [rt3,rt3,rt3,rt3,rt3,rt3,rt677,rt677,(154822748,1708474),(154822748,1708474),(121214764,2218850),rt375,rt375,rt375,(160022257,1649080),rt375,rt375,rt375,rt11,rt375,(87305108,3126905),(147427006,1792956),(147427006,1792956),(147426908,1792957),(151012353,1752001)],
quote90 0 131259927691 0 250671290 991188 0 0 [rt4,rt1,rt16,rt0,rt1,rt1,rt4,rt2,rt0,rt1,rt7,rt4,rt2,rt0,rt4,rt1,rt1,rt0,rt3,(143945813,1843641),(63401779,4361455),rt16,(242402766,1037895),(160218093,1646843),(153277616,1726125)] [rt1,rt1,rt1,(204285271,1253211),(204285271,1253211),rt1,(182553543,1429667),(182553543,1429667),rt1,rt0,rt1,rt177,rt177,rt177,(248267615,1004765),rt177,rt177,rt177,rt2,rt177,(128621768,2076593),(160218192,1646842),(160218192,1646842),(160218093,1646843),(153277616,1726125)],
quote90 11901 83442249007 5695802800 152179664 1738666 0 0 [rt7,rt1,rt11,rt3,rt0,rt7,rt0,(126626511,2114913),rt2,(129866952,2055716),(80009773,3425076),rt2,(128554194,2077891),rt0,rt3,rt0,rt3,rt11,rt3,(73374506,3749841),(35819986,7821680),rt3,(215709992,1188675),(142575266,1864286),(150209802,1761168)] [rt17,rt17,rt17,rt17,rt17,rt17,(87664486,3114454),(87664486,3114454),(114890402,2341628),(114890402,2341628),(89950689,3035247),rt376,rt376,rt376,(128758183,2073973),rt376,rt376,rt376,(128758183,2073973),rt376,(72667203,3788463),(142575365,1864284),(142575365,1864284),(142575266,1864286),(150209802,1761168)],
quote90 11901 80868297481 6006131465 111451489 2423647 0 0 [rt0,rt3,rt2,(229876411,1108653),rt2,(129777054,2057070),(191642727,1354365),(94490477,2877962),rt0,(95110377,2858815),(58596583,4727239),rt0,(104518634,2588998),rt2,(194334403,1332065),rt0,(149690007,1767106),(94992314,2862238),rt1,(60696180,4561198),(30263975,9280431),rt4,(210914563,1215764),(139405684,1912030),(149591829,1768227)] [rt465,rt465,rt465,rt465,rt465,rt465,(65416463,4219579),(65416463,4219579),(84142034,3253871),(84142034,3253871),(65876990,4189733),rt377,rt377,rt377,(104684484,2585043),rt377,rt377,rt377,(104684484,2585043),rt377,(61395847,4505866),(139405783,1912029),(139405783,1912029),(139405684,1912030),(149591829,1768227)],
quote90 11901 81093820438 5997454673 113099443 2384343 0 0 [rt0,rt2,rt4,rt2,rt0,(131695976,2028164),(194546124,1330311),(95922014,2835280),(184778696,1411232),(96516707,2818035),(59463009,4658720),rt1,(105491167,2565803),rt0,(196142659,1317084),rt0,(151082853,1751195),(95876206,2836608),rt2,(61260951,4516534),(30488783,9212281),rt4,(211128181,1214557),(139546877,1909904),(149616833,1767942)] [rt466,rt466,rt466,rt466,rt466,rt466,(66407526,4156701),(66407526,4156701),(85386182,3203114),(85386182,3203114),(66851067,4129085),rt378,rt378,rt378,(105658561,2561811),rt378,rt378,rt378,(105658561,2561811),rt378,(61851912,4470599),(139546976,1909902),(139546976,1909902),(139546877,1909904),(149616833,1767942)]]
private theorem success : checkAll p_15_15_15_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353933240083698,26933816963408020,24947244069208552,37618484638423232,20619898773212900,32764710967654820,34043535951888952,40279704992221232⟩,⟨8353929937273914,21358304081113548,20421792358455624,30418487194044476,17430744431789504,27102147363479492,27792746124729696,34456469748168884⟩,⟨8353929614382640,17651593788481760,15142102226297352,23230175657217824,13505635138296896,21450810962136144,19749200186634496,26484785267295104⟩,⟨8353929452120488,15489346143870976,15142102064035200,21349228185439288,13505634976034744,19603095492004400,19749200024372344,24918369969995600⟩,⟨8353929286764574,14979673357675742,14387860497355428,20247396478456868,13137655844684954,18868427498723868,18722069701212164,23686633265441372⟩,⟨5678686228264894,14979670150080394,13633615888436224,19588927880763880,11277416310225762,18369866067917224,17461143111151600,22636222740052172⟩,⟨4179707729907560,13190712469511758,11360776778992738,18271995036888352,9744532104691206,17533895388119056,14674694859727880,20677198900060588⟩,⟨17653969948,11027229389388054,9350279029951702,16612656496662036,8918005195143685,15663720163440956,14674693104031292,19236036500647756⟩,⟨13780094816,8708665655401437,5628968791621135,12997539515892130,6818642601239727,14011437973062538,12361211500782790,17939645867408350⟩,⟨11951618304,7640117584556014,5628966963144623,12093418580143102,6818640772763215,13041610368690438,12361209672306278,17255173564499252⟩,⟨8846154784,7640114479092494,5628963857681103,12093415474679582,5660277619761898,13041607263226918,12361206566842758,17255170459035732⟩,⟨7183986958,6480440296190651,5628962195513277,11166691727557428,5660275957594072,11867335129207730,11289230969120390,16553586560574510⟩,⟨3381792294,6480436493995987,4686254813159073,11166687925362764,4995014186015446,11610812525440824,9681265617382226,16297063956807604⟩]
private theorem credit : claim92 p_15_15_15_0_0 mn introIndices startCap (flat92 42302541609890520) qs92 = true := by decide +kernel
private theorem amount : price p_15_15_15_0_0 lg 42302541609890520 ≤ 77557378567304864 := by decide +kernel
theorem cert : Cert p_15_15_15_0_0 vx1 77557378567304864 := approve _ lg mn tickets _ success 42302541609890520 qs92 credit amount
theorem total : totalFee p_15_15_15_0_0 77557378567304864 ≤ 80955836915158440 := by decide +kernel
end p_15_15_15_0_0_v
namespace p_0_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,167105198654,26657776542,0],
vx0,
vx0,
![3233678110850,0,0,599282357],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13615618,231204716534,845379208],
![30693495357378,936528010739,0,0],
![641474796976,15490898353,0,4275923],
![26608694409343,179819158280,0,0],
![25122010101851,103864847180,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx14
  | some i => match i.val with
    | 1 => ![720380439627,55813707684,13372966750,223247218]
    | 3 => ![1491322125627,71148912277,19614270569,195486761]
    | 4 => ![1105964931341,67063856316,16505996634,209362601]
    | 5 => ![2144254632318,114491107650,16953919169,429533328]
    | 7 => vx14
    | 9 => ![2382449228955,115502422564,23655357673,398528768]
    | 10 => vx14
    | 12 => ![2879060192257,120631137196,22880828518,381272611]
    | 13 => vx14
    | 15 => ![2740174940601,125670161590,21760585634,407106268]
    | 16 => ![3407458295536,128806776000,27142862848,361618508]
    | 17 => ![2577211046776,117127911306,20446125790,401931611]
    | 18 => vx14
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt2,rt1,rt0,rt0,rt359,rt0,rt2,rt653,rt2,rt4,rt1,rt1,rt1,rt1,rt0,rt0,rt467,rt468,rt1,(289718881,853944),(190359965,1364992),(181396794,1439251)] [rt55,rt55,rt55,rt55,rt55,rt55,rt103,rt103,rt170,rt170,rt103,rt57,rt57,rt57,rt469,rt57,rt57,rt57,rt1,rt57,rt470,(190864731,1360811),(191492199,1355612),(190359965,1364992),(181396794,1439251)],
quote90 11901 71148024149 6380100775 250671290 991188 177250726 1473600 [rt0,rt2,rt2,rt0,rt0,rt3,rt1,rt3,rt2,rt17,rt2,rt3,rt0,rt2,rt11,rt3,rt0,rt1,rt11,rt471,rt472,rt4,rt1,(192655049,1345978),(182966940,1426242)] [rt68,rt68,rt68,rt68,rt68,rt68,rt122,rt122,rt473,rt3,rt122,rt45,rt45,rt45,rt0,rt45,rt45,rt45,rt0,rt45,rt45,(195130186,1325472),(195767065,1320195),(192655049,1345978),(182966940,1426242)],
quote90 11901 67063073185 6537266082 217184110 1180349 163425649 1610203 [rt0,rt0,rt1,rt0,rt0,rt2,rt0,rt630,rt0,rt3,rt1,rt0,rt2,rt1,rt3,rt2,rt0,rt2,rt4,rt631,rt632,rt16,(292965544,842533),(191507845,1355482),(182182098,1432745)] [rt84,rt84,rt84,rt84,rt84,rt84,rt161,rt161,rt234,rt234,rt161,rt62,rt62,rt62,rt235,rt62,rt62,rt62,rt235,rt62,rt62,(193475702,1339179),(193638110,1337834),(191507845,1355482),(182182098,1432745)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt2,rt0,rt1,rt0,rt1,rt2,rt11,rt56,rt11,rt3,rt0,rt7,rt0,rt3,rt0,rt1,rt2,rt0,rt1,rt37,rt34,rt4,rt4,rt183,rt138] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt2,rt6,rt6,rt202,(188077440,1383903),rt183,rt138],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt3,rt0,rt4,rt0,rt78,rt1,rt56,rt0,rt2,rt73,rt0,rt4,rt0,rt3,rt3,rt2,rt4,rt0,rt37,rt34,rt16,rt4,rt183,rt138] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt0,rt6,rt6,rt6,rt1,rt6,rt6,rt202,rt202,rt183,rt138],
quote90 11901 115501439450 4490412885 217021560 1181267 0 0 [rt0,rt0,rt1,rt0,rt2,(271900587,916571),rt1,rt474,rt4,rt1,rt475,rt1,rt4,rt16,rt0,rt1,rt4,rt1,rt4,rt476,rt477,rt1,(295484308,833680),(190640666,1362667),(181588831,1437660)] [rt69,rt69,rt69,rt69,rt69,rt69,rt123,rt123,rt203,rt203,rt123,rt46,rt46,rt46,rt1,rt46,rt46,rt46,rt274,rt46,rt46,(190994169,1359738),(195302909,1324041),(190640666,1362667),(181588831,1437660)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt3,rt0,rt1,rt0,rt78,rt0,rt56,rt4,rt0,rt73,rt1,rt1,rt1,rt1,rt2,rt1,rt1,rt0,rt37,rt34,rt4,(288539812,858088),rt183,rt138] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt202,rt202,rt183,rt138],
quote90 11901 120630304280 3802282469 202924386 1260898 0 0 [rt0,rt0,rt0,rt1,rt1,rt2,rt0,rt0,rt3,rt11,rt1,rt7,rt11,rt7,rt11,rt2,rt0,rt0,rt2,(145652532,1817932),(120688730,2228953),rt4,rt1,(192119071,1350419),(182600259,1429280)] [rt204,rt204,rt204,rt204,rt204,rt204,rt478,rt478,rt3,rt2,rt478,rt139,rt139,rt139,rt2,rt139,rt139,rt139,rt1,rt139,rt139,(192420745,1347919),(194772410,1328436),(192119071,1350419),(182600259,1429280)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,(297437123,826816),rt2,rt1,rt2,rt78,rt4,rt56,rt3,rt4,rt73,rt16,rt16,rt3,rt0,rt4,rt1,rt1,rt2,rt37,rt34,rt1,(288539812,858088),rt183,rt138] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt202,rt202,rt183,rt138],
quote90 11901 125669338022 3071901255 199638330 1288123 0 0 [rt1,rt2,rt3,rt0,rt1,rt2,rt2,rt691,rt7,rt7,rt0,rt0,rt1,rt3,rt0,rt7,rt2,rt0,rt0,rt633,rt634,rt1,rt4,rt183,rt138] [rt85,rt85,rt85,rt85,rt85,rt85,rt162,rt162,rt2,rt3,rt162,rt63,rt63,rt63,rt1,rt63,rt63,rt63,rt3,rt63,rt63,(193822335,1336307),(194005120,1334793),rt183,rt138],
quote90 0 128805950359 0 249017018 1000532 0 0 [rt4,rt1,rt4,rt2,rt4,rt2,rt1,rt1,rt0,rt1,(274225326,908400),rt3,rt0,rt2,rt2,rt2,rt1,rt1,rt3,rt479,rt480,rt16,(299098303,820977),(193692106,1337386),(183676426,1420365)] [rt70,rt70,rt70,rt70,rt70,rt70,rt124,rt124,rt225,rt225,rt124,rt47,rt47,rt47,rt4,rt47,rt47,rt47,rt1,rt47,rt47,(194694773,1329079),(197691611,1304251),(193692106,1337386),(183676426,1420365)],
quote90 11901 117127119137 4319009566 187579064 1388032 0 0 [rt3,rt17,rt7,rt1,rt1,rt0,rt3,(167157690,1567572),rt1,rt2,rt7,rt0,rt3,rt0,rt2,rt2,rt11,rt11,rt7,(138982115,1918411),(115161571,2335161),rt0,rt4,(191220470,1357863),rt138] [rt481,rt481,rt481,rt481,rt481,rt481,(115268056,2333061),(115268056,2333061),(147311043,1794281),(147311043,1794281),(115268056,2333061),rt275,rt275,rt275,rt0,rt275,rt275,rt275,(237256819,1066963),rt275,rt275,rt202,(193104805,1342252),(191220470,1357863),rt138],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt4,rt1,rt78,rt635,rt56,rt0,rt2,rt73,rt16,rt1,rt16,rt1,rt16,rt0,rt4,rt2,rt37,rt34,rt4,rt4,rt183,rt138] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt202,rt202,rt183,rt138],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt3,rt4,rt3,rt0,rt2,rt78,rt2,rt56,rt2,rt1,rt73,rt3,rt4,rt0,rt0,rt1,rt3,rt1,rt0,rt37,rt34,rt4,(288539812,858088),rt183,rt138] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt202,rt202,rt183,rt138]]
private theorem success : checkAll p_0_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484803302860748,48064687026185064,46078114131985608,58749354701200272,41750768835989952,53895581030431872,55174406014666000,61410575054998288⟩,⟨29484788098710900,42489162242550536,41552650519892616,51549345355481464,38561602593226504,48233005524916480,48923604286166680,55587327909605872⟩,⟨28628329408209544,36418867390258360,36272960431516704,44361033862437248,34636493343516264,42581669167355504,40880058391853864,47615643472514464⟩,⟨23592791824096572,34607101090126880,36272947150466344,42480073271870488,33465206796431280,40733940578435552,40880045110803504,46049215056426752⟩,⟨21980763359732732,33820353203994376,34864029493104436,41123768676314152,31945675820453328,39757992327282720,39628391398116984,44790659350214176⟩,⟨19790483201725436,32811012124228316,33013897069968828,40210827046300872,27299941846833180,37368967632107920,37973879469746464,43655056887903464⟩,⟨15636906715927218,28510019699277428,29235762259132084,38096577648655792,22928243284008892,35370527845969128,33585718399958532,40973735488227536⟩,⟨10844362602549594,25419272122296596,28605510296138496,35969155601195072,22928243113286968,32383219260604072,33585718229236608,39199922356918888⟩,⟨21165200688,11974389447646900,25053278427585820,33859176575580492,13470447306815132,25676948649551160,30223270405322184,37071694247774776⟩,⟨21049045896,10505141689474168,25053278311431028,32778698159058256,13470447190660340,24179218307293784,30223270289167392,36231396727638072⟩,⟨20861935792,10505141502364064,25053278124320924,32778697971948152,13470447003550236,24179218120183680,30223270102057288,36231396540527968⟩,⟨20623961792,8999162431321675,13199686638492042,31671207476097528,13470446765576236,22644044400454540,26670112780106496,35370091463472508⟩,⟨20523260228,8999162330620111,13199686537790478,22198828345150364,12828997800988268,21994288015508552,26028663815518524,35193954030038804⟩]
private theorem credit : claim92 p_0_0_0_0_0 mn introIndices startCap (flat92 63433439679804992) qs92 = true := by decide +kernel
private theorem amount : price p_0_0_0_0_0 lg 63433439679804992 ≤ 134108347025606445 := by decide +kernel
theorem cert : Cert p_0_0_0_0_0 vx1 134108347025606445 := approve _ lg mn tickets _ success 63433439679804992 qs92 credit amount
theorem total : totalFee p_0_0_0_0_0 134108347025606445 ≤ 137724220976551021 := by decide +kernel
end p_0_0_0_0_0_v
namespace p_10_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2694300252,0],
![0,114458924817,25355073163,0],
vx0,
![2590319191608,0,0,348415397],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7729287,1648377656,0],
![27316415921811,880183291258,187404758271,1153523828],
![48024058226610,376706261813,0,0],
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229169410,101591000125,15408134205,477363124]
  | some i => match i.val with
    | 1 => ![720380497284,55813535889,13372966950,223248275]
    | 3 => ![1434391224284,69078160550,20717756830,154519344]
    | 4 => ![1076206724284,68395936109,16975603220,182095255]
    | 5 => vx5
    | 7 => ![1515229169410,101591000125,15854077806,477363124]
    | 9 => ![1515229228911,101591183002,23178658366,477363124]
    | 10 => vx5
    | 12 => ![2574945133173,115813096666,24578071286,357938040]
    | 13 => vx5
    | 15 => ![2188595400173,110654960636,22257945866,384439960]
    | 16 => ![2774900955173,124369615444,28280353886,315646220]
    | 17 => ![2178562522726,110445604742,22154890306,657747580]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt3,rt2,rt2,rt132,rt0,rt692,rt184,rt0,rt1,rt0,rt2,rt3,rt0,rt1,rt0,rt693,rt694,rt4,(241631717,1042250),rt236,rt237] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt90,rt90,rt90,rt276,rt90,rt90,rt90,rt276,rt90,rt695,rt238,rt238,rt236,rt237],
quote90 11901 69077374201 6459767419 202924386 1260898 170456489 1529890 [rt1,rt0,rt3,rt0,rt2,rt7,rt2,(162617795,1619431),rt1,rt11,rt0,rt0,rt2,rt7,rt3,rt1,rt2,rt0,rt3,rt696,rt697,rt2,rt698,rt239,rt240] [rt79,rt79,rt79,rt79,rt79,rt79,rt205,rt205,rt379,rt379,rt205,rt80,rt80,rt80,(189016495,1376123),rt80,rt80,rt80,rt2,rt80,rt80,rt241,rt241,rt239,rt240],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt0,rt2,rt0,rt2,rt1,rt699,rt3,rt277,rt1,rt0,rt482,rt1,rt0,rt0,rt1,rt2,rt1,rt2,rt1,rt700,rt701,rt1,rt702,rt278,rt279] [rt48,rt48,rt48,rt48,rt48,rt48,rt102,rt102,rt140,rt140,rt102,rt91,rt91,rt91,rt280,rt91,rt91,rt91,rt280,rt91,rt703,rt281,rt281,rt278,rt279],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt2,rt2,rt2,rt3,rt3,rt3,rt31,rt7,rt17,rt23,rt3,rt1,rt11,rt1,rt1,rt0,rt0,rt0,rt119,rt92,rt1,rt1,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt3,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt2,rt4,rt0,rt3,rt190,rt133,rt0,rt0,rt23,rt0,rt4,rt2,rt2,rt0,rt1,rt483,rt0,rt704,rt92,rt0,(241405703,1043527),rt242,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt243,rt243,rt242,rt21],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt2,rt2,rt0,rt163,rt2,rt134,rt1,rt86,rt23,rt0,rt16,rt16,rt2,rt0,rt1,rt4,rt4,rt705,rt92,rt16,rt706,rt244,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt245,rt245,rt244,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt2,rt1,rt1,rt0,rt2,rt31,rt4,rt3,rt23,rt0,rt16,rt4,rt1,rt0,rt1,rt4,rt1,rt119,rt92,rt0,rt1,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 115812314027 4013572758 202924386 1260898 0 0 [rt1,rt2,rt1,rt0,rt2,rt7,rt0,(170680988,1528030),rt0,rt3,(190094841,1367189),rt3,rt7,rt96,rt11,rt1,rt0,rt1,rt0,(144184723,1840042),(96754615,2811137),rt3,rt1,(165534413,1586115),(164204556,1601306)] [rt484,rt484,rt484,rt484,rt484,rt484,(101616262,2670164),(101616262,2670164),(166294845,1577428),(166294845,1577428),(101616262,2670164),rt380,rt380,rt380,rt0,rt380,rt380,rt380,rt0,rt380,(120079153,2240660),(165534512,1586114),(165534512,1586114),(165534413,1586115),(164204556,1601306)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt1,rt0,rt1,rt191,rt2,rt93,rt31,rt0,rt0,rt23,rt4,rt1,rt0,rt0,rt4,rt0,rt4,rt3,rt119,rt92,rt1,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 110654173760 3789075628 204201263 1253685 0 0 [rt0,rt2,rt0,rt0,rt2,rt2,rt7,rt2,rt7,rt3,rt3,rt0,rt4,rt2,rt1,rt2,rt3,rt3,rt0,(137828215,1935792),(89680171,3044619),rt0,rt1,rt485,rt707] [rt118,rt118,rt118,rt118,rt118,rt118,rt486,rt486,rt708,rt708,rt486,rt141,rt141,rt141,rt0,rt141,rt141,rt141,rt0,rt141,rt141,rt487,rt487,rt485,rt707],
quote90 0 124368834049 0 250671290 991188 0 0 [rt4,rt0,rt4,rt1,rt1,rt0,rt0,rt636,rt0,rt0,rt0,rt0,rt4,rt2,rt2,rt0,rt1,rt1,rt2,rt709,rt710,rt1,rt4,rt246,rt247] [rt81,rt81,rt81,rt81,rt81,rt81,rt206,rt206,rt381,rt381,rt206,rt82,rt82,rt82,rt488,rt82,rt82,rt82,rt1,rt82,rt82,rt248,rt248,rt246,rt247],
quote90 11901 110444818847 4592133547 203255804 1259026 0 0 [rt11,rt7,rt2,rt4,rt2,rt0,rt3,rt2,rt1,rt1,rt2,rt1,rt7,rt1,rt3,rt0,rt7,rt7,rt3,(137545872,1940045),(89496460,3050984),rt4,(247935042,1006644),(163874700,1605074),rt21] [rt637,rt637,rt637,rt637,rt3,rt637,(86662951,3151026),(86662951,3151026),(141823775,1875606),(141823775,1875606),(86662951,3151026),rt282,rt282,rt282,(184381345,1414524),rt282,rt282,rt282,(184381345,1414524),rt282,rt282,(147557619,1791464),(163874799,1605072),(163874700,1605074),rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt4,rt0,rt2,rt93,rt31,rt0,rt86,rt23,rt4,rt1,rt1,rt4,rt16,rt0,rt483,rt3,rt119,rt92,rt4,rt1,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 5208874427 141358960 1882608 0 0 [rt1,rt4,rt1,rt2,rt2,rt2,rt3,(107000874,2529796),rt3,rt0,rt23,rt2,rt4,rt0,rt0,rt2,rt1,rt0,rt1,(119061609,2260203),rt92,rt4,rt1,(159253634,1657860),rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,(159253733,1657859),(159253733,1657859),(159253634,1657860),rt21]]
private theorem success : checkAll p_10_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22932481911380544,41512365634704864,39525792740505408,52197033309720064,35198447444509744,47343259638951664,48622084623185792,54858253663518080⟩,⟨22932481418894144,35936855562733772,35000343840075856,44997038675664704,32009295913409748,41680698845099712,42371297606349936,49035021229789120⟩,⟨22932480816912476,31948270254882076,29720653428827192,37808726859747656,28084186340826736,36029362164665992,34327751389164332,41063336469824936⟩,⟨21426626323686688,29851574457580084,29720652849657664,35927778971061740,28084185761657208,34181646277626864,34327750809994804,39496920755618064⟩,⟨19768434813058992,29227699438646596,28799093763392428,34791676639318128,27335475735383240,33423368988706404,33275749901089952,38262735761130336⟩,⟨16141269020359264,28739868375202476,27670260411792472,34096178506425908,23102915225084352,32120021676232856,31909758976315016,37201194005443024⟩,⟨13424465226377508,24376067198663372,24376262075943760,32565803387779988,19376196214422352,30692371725557588,28212986513059872,35000341146291776⟩,⟨10707883797010178,21746658401180364,23347171328074936,30599546683598408,19376193018676976,27975431285879972,28212983317314496,33370739984991884⟩,⟨921769768269209,11003807976161324,20819313568388452,28828968773641268,10885764700682380,22405285476961924,25363642035704804,31625772372839224⟩,⟨921768957846421,9766747262929686,20819312757965664,27846188183432804,10885763890259592,20991846534480296,25363641225282016,30857412011847800⟩,⟨921768694340599,9766746999423864,20819312494459840,27846187919926984,10885763626753770,20991846270974472,25363640961776192,30857411748341976⟩,⟨923155440,8498759781108122,10898834185750732,26838837827710048,10885762808817096,19543071367677488,21784596071412388,30069842391072448⟩,⟨820647756,8498759678600438,10898834083243048,19397592941195728,10367393092706474,19017151665809356,21266226355301768,29915984928404648⟩]
private theorem credit : claim92 p_10_0_0_0_0 mn introIndices startCap (flat92 56881091726957408) qs92 = true := by decide +kernel
private theorem amount : price p_10_0_0_0_0 lg 56881091726957408 ≤ 106289467788107051 := by decide +kernel
theorem cert : Cert p_10_0_0_0_0 vx1 106289467788107051 := approve _ lg mn tickets _ success 56881091726957408 qs92 credit amount
theorem total : totalFee p_10_0_0_0_0 106289467788107051 ≤ 109905341739051627 := by decide +kernel
end p_10_0_0_0_0_v
namespace p_11_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,114458924817,28049373414,348415397],
vx0,
vx0,
![2590319191609,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7729287,99899699,1153522180],
![27316415921811,1256889553070,188953236228,0],
vx32,
![48024058226610,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx15
  | some i => match i.val with
    | 1 => ![720380497283,55813535889,13372966951,223248463]
    | 3 => ![1434391224283,71749985565,20717756831,147183512]
    | 4 => ![1076206724283,68395936109,16975603221,182095443]
    | 5 => vx15
    | 7 => ![1515229169409,101591000125,15854077807,477363124]
    | 9 => ![1515229228910,101591000125,23178658367,477363124]
    | 10 => vx15
    | 12 => ![2482199161172,114653576128,25273782909,349989988]
    | 13 => vx15
    | 15 => ![2194418297745,110776469318,22217858369,384898588]
    | 16 => ![2774900955172,124369615444,28280353887,315646408]
    | 17 => ![2180733622785,109133140616,22177191807,385362868]
    | 18 => vx15
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt0,rt4,rt2,rt0,rt0,rt132,rt0,rt2,rt184,rt0,rt4,rt1,rt0,rt2,rt1,rt4,rt0,rt693,rt694,rt4,(241631717,1042250),rt236,rt237] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt90,rt90,rt90,rt276,rt90,rt90,rt90,rt276,rt90,rt695,rt238,rt238,rt236,rt237],
quote90 11901 71749200679 6356970976 250671290 991188 179223312 1457258 [rt4,rt1,rt0,rt1,rt0,rt11,rt1,rt2,rt0,rt7,rt3,rt2,rt1,rt96,rt3,rt1,rt0,rt1,rt3,rt696,rt697,rt1,rt698,rt239,rt240] [rt79,rt79,rt79,rt79,rt79,rt79,rt205,rt205,rt379,rt379,rt205,rt80,rt80,rt80,rt2,rt80,rt80,rt80,rt2,rt80,rt80,rt241,rt241,rt239,rt240],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt4,rt0,rt0,rt0,rt0,rt699,rt0,rt277,rt0,rt2,rt482,rt0,rt1,rt0,rt0,rt2,rt1,rt1,rt1,rt700,rt701,rt1,rt702,rt278,rt279] [rt48,rt48,rt48,rt48,rt48,rt48,rt102,rt102,rt140,rt140,rt102,rt91,rt91,rt91,rt280,rt91,rt91,rt91,rt280,rt91,rt703,rt281,rt281,rt278,rt279],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt0,rt1,rt0,rt7,rt2,rt31,rt7,rt3,rt23,rt11,rt0,rt96,rt1,rt2,rt0,rt0,rt2,rt119,rt92,rt0,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt3,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt2,rt1,(278141646,894635),rt1,rt2,rt1,rt133,rt0,rt86,rt23,rt1,rt4,rt0,rt0,rt3,rt0,rt4,rt2,rt704,rt92,rt1,rt1,rt242,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt243,rt243,rt242,rt21],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt0,rt0,rt2,rt3,rt163,rt1,rt134,rt1,rt2,rt23,rt2,rt1,rt4,rt1,rt1,rt1,rt4,rt4,rt705,rt92,rt16,rt706,rt244,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt245,rt245,rt244,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt0,rt0,rt0,rt0,rt0,rt31,rt1,rt0,rt23,rt2,rt4,rt4,rt1,rt2,rt2,rt1,rt2,rt119,rt92,rt16,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 114652792563 4064422928 202924386 1260898 0 0 [rt2,rt0,rt1,rt1,rt0,rt2,rt0,(175512320,1488003),rt3,rt17,rt2,rt2,rt3,rt3,rt11,rt0,rt3,rt0,rt7,(146090782,1811331),(95056347,2860381),rt0,rt1,(166010928,1580671),(164015664,1603463)] [rt2,rt2,rt2,rt2,rt2,rt2,(98117477,2771618),(98117477,2771618),(160569087,1642834),rt2,(98117477,2771618),rt283,rt283,rt283,rt3,rt283,rt283,rt283,rt0,rt283,rt283,(166011026,1580670),(166011026,1580670),(166010928,1580671),(164015664,1603463)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt1,rt4,rt191,rt0,rt1,rt31,rt2,rt0,rt23,rt4,rt1,rt0,rt2,rt1,rt1,rt4,rt1,rt119,rt92,rt4,rt1,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 110775681430 3783272016 203833488 1255763 0 0 [rt0,rt0,rt1,rt1,rt2,rt11,rt7,(154290621,1714553),rt7,rt7,(163240457,1612319),rt2,rt3,rt7,rt2,rt2,rt0,rt3,rt2,(137718386,1937447),(89786795,3040925),rt1,rt1,rt711,rt712] [rt125,rt125,rt125,rt125,rt125,rt125,rt266,rt266,rt489,rt489,rt266,rt185,rt185,rt185,rt2,rt185,rt185,rt185,(184979495,1409569),rt185,(111431607,2424122),rt713,rt713,rt711,rt712],
quote90 0 124368834049 0 250671290 991188 0 0 [rt4,rt0,rt4,rt1,rt1,rt2,rt1,rt636,rt0,rt1,(204206052,1253658),rt0,rt1,rt0,rt1,rt0,rt4,rt4,rt1,rt709,rt710,rt16,(254282673,978494),rt246,rt247] [rt81,rt81,rt81,rt81,rt81,rt81,rt206,rt206,rt381,rt381,rt206,rt82,rt82,rt82,rt1,rt82,rt82,rt82,rt488,rt82,rt82,rt248,rt248,rt246,rt247],
quote90 11901 109132352102 4645777671 203460401 1257870 0 0 [rt7,rt17,rt96,rt0,rt1,rt0,rt3,rt11,rt0,rt0,rt11,rt0,rt17,rt2,rt3,rt2,rt3,rt7,rt3,(137606971,1939125),(89536215,3049606),rt4,rt1,rt638,rt21] [rt207,rt207,rt207,rt207,rt207,rt207,(86744854,3147685),(86744854,3147685),(141957809,1873587),(141957809,1873587),(86744854,3147685),rt284,rt284,rt284,(184463248,1413846),rt284,rt284,rt284,(184463248,1413846),rt284,rt284,(163890074,1604898),(163890074,1604898),rt638,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt2,rt1,rt1,rt2,rt93,rt31,rt0,rt3,rt23,rt4,rt4,rt1,rt1,rt4,rt0,rt483,rt3,rt119,rt92,rt4,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt0,rt0,rt0,rt2,rt31,rt3,rt2,rt23,rt1,rt4,rt1,rt1,rt0,rt1,rt1,rt0,rt119,rt92,rt4,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21]]
private theorem success : checkAll p_11_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400501774939300,37980385498263624,35993812604064164,48665053173278840,31666467308068508,43811279502510424,45090104486744560,51326273527076848⟩,⟨19400500317723096,32404874461562732,31468362738904812,41465057574493664,28477314812238704,38148717743928672,38839316505178896,45503040128618080⟩,⟨19400499715478364,28416289153447956,26188672327393076,34276745758313548,24552205239392628,32497381063231872,30795770287730228,37531355368390832⟩,⟨17894645221957962,26319593355851356,26188671747928936,32395797869333020,24552204659928488,30649665175898144,30795769708266088,35964939653889336⟩,⟨16236453711044406,25695718336631876,25267112661377700,31259695537303404,23803494633368528,29891387886691680,29743768799075228,34730754659115616⟩,⟨12609288617463008,25207887972306236,24138280008896244,30564198103529668,19570934822188128,28588041273336624,28377778573418776,33669213602546784⟩,⟨9892484823053794,20844086795339088,20844281672620056,29033822984456280,15844215811098652,27160391322233464,24681006109736168,31468360742968064⟩,⟨7440001086142276,18214680005489192,19749169011178532,27067568287907676,15844214622986248,24443452890188924,24681004921623764,29838761589301152⟩,⟨4421069100,10638724777903652,17287335172370206,25296990377622904,9502778961320948,20351551947699460,21831663639686536,28093793976820952⟩,⟨2730482560,9333358626355818,17287333481783666,24314208907250752,9502777270734408,19020412467373224,21831661949099996,27325432735665768⟩,⟨2466945214,9333358362818472,17287333218246320,24314208643713408,9502777007197062,19020412203835880,21831661685562648,27325432472128424⟩,⟨936712516,7995358260100446,9188041834234304,23306857839200468,9502775476964364,17655994439119994,18690816374486152,26537862402562872⟩,⟨834196100,7995358157584030,9188041731717888,17183399055105818,9050262301102622,17195964042364552,18238303198624412,26384004939886340⟩]
private theorem credit : claim92 p_11_0_0_0_0 mn introIndices startCap (flat92 53349112585596352) qs92 = true := by decide +kernel
private theorem amount : price p_11_0_0_0_0 lg 53349112585596352 ≤ 102757488646662734 := by decide +kernel
theorem cert : Cert p_11_0_0_0_0 vx1 102757488646662734 := approve _ lg mn tickets _ success 53349112585596352 qs92 credit amount
theorem total : totalFee p_11_0_0_0_0 102757488646662734 ≤ 106193888148781210 := by decide +kernel
end p_11_0_0_0_0_v
namespace p_11_11_10_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97729874899,12747847072,534748284],
vx0,
![0,0,7299463681,605766587],
![0,40629272753,0,0],
vx0,
![569129253180,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,241467942282,169878688898,1098890335],
![25979293083569,904593700083,0,0],
![45463918455512,0,0,1648],
vx0,
![0,149765683629,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![864300252939,80346020556,13094769397,562986998]
  | some i => match i.val with
    | 1 => ![720380380651,55813530657,13372966602,223247595]
    | 3 => ![1401789684100,71329313703,21349670717,148338548]
    | 4 => ![1120070087100,66432460821,16283406477,179406715]
    | 5 => ![1077512583939,87752592950,17791357667,489128277]
    | 7 => ![961643457939,84011962770,15845857617,518434669]
    | 9 => ![1263726931100,90186938254,18936680652,471875457]
    | 10 => ![834646798939,80346020556,13094769442,562986998]
    | 12 => ![1512889274720,101832118440,23555127459,402306457]
    | 13 => ![860211695939,80346020556,13094769442,562986998]
    | 15 => ![1697076023939,91008446340,19279957197,466705409]
    | 16 => ![1882774187939,124477323254,31290538107,310088477]
    | 17 => ![1373208427460,89126692954,18601320407,476928329]
    | 18 => ![797795290490,80346020556,13094769397,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt1,rt1,rt2,rt265,rt0,(171350243,1522485),rt1,(160908281,1638959),(99134036,2742141),rt0,(156357616,1690942),rt2,rt2,rt2,rt2,(142106446,1871348),rt1,(91562348,2979410),(36143311,7749842),rt16,(210672417,1217131),rt461,rt20] [rt54,rt54,rt54,rt54,rt54,rt54,rt490,rt490,rt714,rt714,rt490,rt66,rt66,rt66,rt715,rt66,rt66,rt66,rt715,rt66,rt66,rt462,rt462,rt461,rt20],
quote90 11901 71328527198 6373156060 250671290 991188 177842994 1468694 [rt0,rt1,rt0,rt0,rt2,rt2,rt0,rt0,rt0,rt3,(147222194,1795296),rt7,rt3,rt3,rt3,rt1,rt0,rt2,rt3,(113416330,2376785),(48620591,5727247),rt1,rt2,(144709132,1832143),(150913399,1753131)] [rt491,rt491,rt491,rt491,rt491,rt491,(78698448,3487298),(78698448,3487298),rt0,rt0,(78698448,3487298),rt382,rt382,rt382,(100168542,2712143),rt382,rt382,rt382,(100168542,2712143),rt382,(98635502,2756597),(144709231,1832141),(144709231,1832141),(144709132,1832143),(150913399,1753131)],
quote90 11901 66431676543 6561558576 214255288 1196893 161221784 1635378 [rt2,rt0,rt0,rt0,rt0,(187165513,1391458),rt0,rt2,rt4,rt2,(127340787,2101195),rt1,(188018711,1384389),rt0,rt0,rt0,rt2,rt0,rt4,(99536155,2730481),(43462026,6422462),rt4,(213688417,1200095),(141239088,1884413),(150339632,1759685)] [rt492,rt492,rt492,rt492,rt492,rt492,(68070731,4053147),(68070731,4053147),rt2,rt2,(68070731,4053147),rt383,rt383,rt383,(89540825,3049447),rt383,rt383,rt383,(89540825,3049447),rt383,(88170438,3096925),(141239187,1884412),(141239187,1884412),(141239088,1884413),(150339632,1759685)],
quote90 11901 87751807892 5625899349 144632543 1833296 0 0 [rt2,rt0,rt0,rt3,rt0,rt3,rt2,rt0,rt7,rt7,(118874132,2263804),rt7,rt0,rt7,rt1,rt1,rt2,(162244471,1623696),rt0,(103667529,2610684),(41265210,6772023),rt0,rt1,(142271931,1868855),(150095289,1762476)] [rt493,rt493,rt493,rt493,rt493,rt493,(63544833,4351381),(63544833,4351381),rt0,rt2,(63544833,4351381),rt285,rt285,rt285,(85014927,3218260),rt285,rt285,rt285,(85014927,3218260),rt285,rt285,(142272030,1868854),(142272030,1868854),(142271931,1868855),(150095289,1762476)],
quote90 11901 84011173754 5671154861 129079634 2067799 0 0 [rt0,rt0,rt0,rt4,rt2,(150303732,1760095),rt16,(191336581,1356901),rt1,(179676665,1453502),(110697056,2441641),rt3,(169336703,1542681),rt0,rt0,rt2,rt0,(153902558,1718986),rt1,(98337391,2765241),(39143531,7144174),rt4,rt1,(140939397,1888928),(149859303,1765172)] [rt494,rt494,rt494,rt494,rt494,rt494,(59173731,4681597),(59173731,4681597),(158955947,1661261),(158955947,1661261),(59173731,4681597),rt286,rt286,rt286,(80643825,3396586),rt286,rt286,rt286,(80643825,3396586),rt286,rt286,(140939496,1888926),(140939496,1888926),(140939397,1888928),(149859303,1765172)],
quote90 11901 90186149684 5503004055 169627774 1539356 0 0 [rt1,rt2,rt1,rt4,rt1,(197519055,1305681),rt1,rt1,rt4,rt2,(132015591,2023350),rt1,rt0,rt1,rt0,rt2,rt1,(175650841,1486855),rt1,(106805399,2534458),(44674982,6244989),rt16,(216437924,1184564),(143056399,1857038),(150474544,1758144)] [rt495,rt495,rt495,rt495,rt495,rt495,(70569674,3902998),(70569674,3902998),rt2,rt0,(70569674,3902998),rt384,rt384,rt384,(92039768,2962869),rt384,rt384,rt384,(92039768,2962869),rt384,(90631135,3011672),(143056498,1857037),(143056498,1857037),(143056399,1857038),(150474544,1758144)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt1,rt0,rt0,rt0,rt0,rt675,rt1,rt7,rt4,(165129506,1590740),(101734692,2666730),rt0,(159276761,1657596),rt0,rt4,rt2,rt2,(144759527,1831384),rt2,rt716,(36818095,7605728),rt4,rt101,rt25,rt463] [rt19,rt19,rt19,rt19,rt19,rt19,(54382849,5106339),(54382849,5106339),(146086399,1811397),(146086399,1811397),(54382849,5106339),rt66,rt66,rt66,(75852943,3622316),rt66,rt66,rt66,(75852943,3622316),rt66,(74692044,3677898),rt33,rt33,rt25,rt463],
quote90 11901 101831330437 4626701033 203072383 1260062 0 0 [rt0,rt0,rt3,rt1,rt2,rt3,rt1,rt1,rt0,rt17,rt2,rt7,rt7,rt11,rt17,rt0,rt0,rt0,rt7,(119458678,2252577),(49237392,5654002),rt0,rt0,(146219719,1809388),(150982003,1752347)] [rt496,rt496,rt496,rt496,rt496,rt496,(79969189,3427002),(79969189,3427002),rt0,rt1,(79969189,3427002),rt385,rt385,rt385,(101439283,2675296),rt385,rt385,rt385,(101439283,2675296),rt385,(99886794,2720313),(146219817,1809387),(146219817,1809387),(146219719,1809388),(150982003,1752347)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt1,rt676,rt1,rt450,rt273,rt451,rt4,(178963832,1459408),rt0,(168057903,1557289),(103538849,2614415),rt4,(161301865,1634463),rt0,rt0,rt4,rt1,(146600053,1803659),rt0,rt716,(37286214,7508594),rt4,rt101,rt25,rt464] [rt19,rt19,rt19,rt19,rt19,rt19,(55347272,5011952),(55347272,5011952),(148677087,1778677),(148677087,1778677),(55347272,5011952),rt66,rt66,rt66,(76817366,3576554),rt66,rt66,rt66,(76817366,3576554),rt66,(75641706,3632339),rt33,rt33,rt25,rt464],
quote90 11901 91007662809 4727458581 176880266 1476670 0 0 [rt1,rt1,rt1,rt1,rt2,rt0,rt11,rt0,rt11,rt11,(162597735,1619660),rt1,rt0,rt7,rt0,rt3,rt1,rt1,rt2,(107745882,2512027),(52610033,5279919),rt2,rt1,(143291520,1853497),(151357129,1748062)] [rt497,rt497,rt497,rt497,rt497,rt497,(86917530,3140640),(86917530,3140640),rt1,rt1,(86917530,3140640),rt386,rt386,rt386,(108387624,2496722),rt386,rt386,rt386,(108387624,2496722),rt386,(106728795,2536285),(143291619,1853495),(143291619,1853495),(143291520,1853497),(151357129,1748062)],
quote90 0 124476535063 0 202924386 1260898 0 0 [rt4,rt1,rt4,rt2,rt0,rt2,rt0,rt1,rt0,rt1,(175702750,1486425),rt0,rt0,rt2,rt1,rt4,rt2,rt0,rt1,(140651585,1893263),(56010349,4953438),rt4,rt0,(151517945,1746225),(151735333,1743742)] [rt498,rt498,rt498,rt498,rt498,rt498,(93922890,2897627),(93922890,2897627),rt4,rt1,(93922890,2897627),rt387,rt387,rt387,(115392984,2330662),rt387,rt387,rt387,(115392984,2330662),rt387,(113626939,2371762),(151518044,1746224),(151518044,1746224),(151517945,1746225),(151735333,1743742)],
quote90 11901 89125911029 5463495910 170654245 1528251 0 0 [rt11,rt0,rt17,rt0,rt1,rt7,rt3,rt0,rt0,rt2,rt3,rt2,rt7,rt0,rt17,rt0,rt3,rt7,rt11,(105886605,2556372),(46679697,5971148),rt0,(216090400,1186527),(142826700,1860499),rt20] [rt499,rt499,rt499,rt499,rt499,rt499,(74699804,3677474),(74699804,3677474),(200662994,1279634),(200662994,1279634),(74699804,3677474),rt388,rt388,rt388,(96169898,2828092),rt388,rt388,rt388,(96169898,2828092),rt388,rt17,(142826799,1860497),(142826799,1860497),(142826700,1860499),rt20],
quote90 11901 80344931026 6026267517 107086614 2527751 0 0 [rt0,rt1,rt0,(220873555,1159508),rt2,rt265,rt4,(171350243,1522485),rt1,(160908281,1638959),(99134036,2742141),rt16,(156357616,1690942),rt4,rt4,rt1,rt1,(142106446,1871348),rt4,rt716,(36143311,7749842),rt4,rt1,rt25,rt20] [rt19,rt19,rt19,rt19,rt19,rt19,rt490,rt490,rt714,rt714,rt490,rt66,rt66,rt66,rt715,rt66,rt66,rt66,rt715,rt66,rt66,rt33,rt33,rt25,rt20],
quote90 11901 80344931026 6026267517 116013424 2318746 0 0 [rt0,rt676,rt4,rt2,rt0,rt3,rt0,(179462555,1455276),rt0,(168526234,1551939),(103827383,2606048),rt2,(161625734,1630764),rt0,rt2,rt2,rt1,(146894404,1799225),rt3,rt716,(37361079,7493060),rt1,rt1,rt25,(149661048,1767437)] [rt19,rt19,rt19,rt19,rt19,rt19,(55501509,4998341),(55501509,4998341),(149091409,1773944),(149091409,1773944),(55501509,4998341),rt66,rt66,rt66,(76971603,3569236),rt66,rt66,rt66,(76971603,3569236),rt66,(75793583,3625132),rt33,rt33,rt25,(149661048,1767437)]]
private theorem success : checkAll p_11_11_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10303464525007360,28883348248331680,26896775354132212,39568015923346896,22569430058136560,34714242252578480,35993067236812620,42229236277144896⟩,⟨10303462285888756,23307836429728384,22371324707070464,32368019542659320,19380276780404360,29051679712094328,29742278473344536,36406002096783728⟩,⟨10303461902592186,19601126076691304,17091634514506886,25179707945427368,15455167426506446,23400343250345688,21698732474844048,28434317555504656⟩,⟨10303461413665798,17438878105416282,17091634025580498,23298760146984592,15455166937580058,21552627453549712,21698731985917656,26867901931540912⟩,⟨10303460745661112,16929204816572276,16337391956251954,22196927937353396,15087187303581496,20817958957620412,20671601160108700,25636164724337928⟩,⟨8140480086290822,16929203706636820,15583149444992644,21538461437320300,13069331312483872,20319399624473656,19410676667708024,24585756296608616⟩,⟨6148772181933867,16270453118469434,13456642842549454,20221501014310924,11226278239603572,19483401365541644,16624200837150456,22626704877483172⟩,⟨3630235311835940,13840304517946060,12460033749306336,18597302867800916,10184860417623888,17415981525036862,16624199407869888,21185542804486360⟩,⟨32546479112,9052814117714042,10694069965443038,17645899101460722,6183602694356401,15236384265591332,14443585677296000,19895909654002908⟩,⟨30706567518,7942041532865647,10694068125531444,16792912091485608,6183600854444807,14125611680742938,14443583837384418,19226911007133408⟩,⟨30429464224,7942041255762353,10694067848428154,16792911814382314,6183600577341513,14125611403639644,14443583560281124,19226910730030116⟩,⟨28219921072,6803499032658980,5723716459408788,15918599805524056,6048853193553562,12987069180536270,11772541433041278,18541186793355120⟩,⟨28117426560,6803498930164468,5723716356914276,12527187169652186,5760813806600359,12692613356714266,11484502046088076,18416301596201984⟩]
private theorem credit : claim92 p_11_11_10_0_0 mn introIndices startCap (flat92 44252067767801312) qs92 = true := by decide +kernel
private theorem amount : price p_11_11_10_0_0 lg 44252067767801312 ≤ 81932450588559508 := by decide +kernel
theorem cert : Cert p_11_11_10_0_0 vx1 81932450588559508 := approve _ lg mn tickets _ success 44252067767801312 qs92 credit amount
theorem total : totalFee p_11_11_10_0_0 81932450588559508 ≤ 85330908936413084 := by decide +kernel
end p_11_11_10_0_0_v
namespace p_11_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2548144954,0],
vx0,
![0,114458924817,25501228461,0],
![2590319191608,0,0,348415397],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,880191020544,189053135926,1153523828],
![27316415921811,0,0,0],
![48024058226610,230395229774,0,0],
vx0,
![0,146311032040,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![720380497284,55813530657,13372966951,223248275]
    | 3 => ![1434391224284,71749985565,20717756831,147183512]
    | 4 => ![1076206724284,68395936109,16975603221,182095255]
    | 5 => vx16
    | 7 => ![1515229169410,101591000125,15854077807,477363124]
    | 9 => ![1515229228911,101591278528,23178658367,477363124]
    | 10 => vx16
    | 12 => ![2469400755173,116839185110,25142318947,351492140]
    | 13 => vx16
    | 15 => ![2188595347858,110654960636,22257945867,384439960]
    | 16 => ![2774900955173,124369615444,28280353887,315646220]
    | 17 => ![2157682531173,107512628090,20499565667,404526640]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt2,rt1,rt2,rt2,rt0,rt132,rt2,rt692,rt184,rt0,rt4,rt1,rt1,rt0,rt1,rt4,rt1,rt693,rt694,rt4,rt0,rt236,rt237] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt90,rt90,rt90,rt276,rt90,rt90,rt90,rt276,rt90,rt695,rt238,rt238,rt236,rt237],
quote90 11901 71749200679 6356970976 170456489 1529890 179223312 1457258 [rt2,rt0,rt2,rt0,rt0,rt11,rt0,(162617795,1619431),rt0,rt7,rt2,rt17,rt0,rt3,rt11,rt3,rt2,rt2,rt2,rt696,rt697,rt0,rt1,rt239,rt240] [rt79,rt79,rt79,rt79,rt79,rt79,rt205,rt205,rt379,rt379,rt205,rt80,rt80,rt80,rt2,rt80,rt80,rt80,rt0,rt80,rt80,rt241,rt241,rt239,rt240],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt2,rt0,rt1,rt2,rt0,rt1,rt2,rt277,rt1,rt3,rt482,rt0,rt0,rt0,rt2,rt0,rt2,rt1,rt4,rt700,rt701,rt1,rt702,rt278,rt279] [rt48,rt48,rt48,rt48,rt48,rt48,rt102,rt102,rt140,rt140,rt102,rt91,rt91,rt91,rt280,rt91,rt91,rt91,rt280,rt91,rt703,rt281,rt281,rt278,rt279],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt1,rt2,rt2,rt1,rt7,rt7,rt31,rt7,rt7,rt23,rt2,rt0,rt96,rt1,rt0,rt0,rt0,rt3,rt119,rt92,rt0,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt3,rt1,rt2,rt0,rt190,rt133,rt0,rt86,rt23,rt0,rt4,rt0,rt0,rt2,rt2,rt4,rt2,rt704,rt92,rt1,rt1,rt242,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt243,rt243,rt242,rt21],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt1,rt1,rt0,rt163,rt3,rt134,rt4,rt86,rt23,rt1,rt4,rt1,rt0,rt2,rt4,rt1,rt16,rt705,rt92,rt1,rt1,rt244,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt245,rt245,rt244,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt31,rt4,rt0,rt23,rt0,rt4,rt16,rt4,rt2,rt0,rt483,rt2,rt119,rt92,rt4,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 116838388217 3968574844 202924386 1260898 0 0 [rt0,rt0,rt0,rt0,rt0,rt11,rt2,(174599376,1495566),rt1,rt3,rt2,rt7,rt11,rt3,rt3,rt1,rt2,rt0,rt3,(145730607,1816756),(94821993,2867177),rt0,rt4,rt717,rt718] [rt226,rt226,rt2,rt226,rt226,rt226,rt500,rt500,(159778957,1651859),(159778957,1651859),rt500,rt142,rt142,rt142,rt0,rt142,rt142,rt142,rt0,rt142,rt142,rt719,rt719,rt717,rt718],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt4,rt4,rt3,rt1,rt191,rt108,rt93,rt31,rt0,rt86,rt23,rt4,rt16,rt1,rt0,rt4,rt0,rt1,rt0,rt119,rt92,rt4,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 110654173760 3789075628 202924386 1260898 0 0 [rt3,rt7,rt1,rt2,rt0,rt7,rt3,(154569006,1711373),rt7,rt17,rt2,rt1,rt2,rt3,rt2,rt3,rt0,rt0,rt0,(137828215,1935792),(89680171,3044619),rt1,(248041835,1006041),rt485,rt21] [rt118,rt118,rt118,rt118,rt118,rt118,rt486,rt486,rt708,rt708,rt486,rt141,rt141,rt141,rt3,rt141,rt141,rt141,rt2,rt141,rt141,rt487,rt487,rt485,rt21],
quote90 0 124368834049 0 250671290 991188 0 0 [rt0,rt0,rt4,rt0,rt4,rt3,rt0,rt636,rt0,rt2,(204206052,1253658),rt1,rt4,rt0,rt0,rt2,rt1,rt1,rt3,rt709,rt710,rt4,rt1,rt246,rt247] [rt81,rt81,rt81,rt81,rt81,rt81,rt206,rt206,rt0,rt381,rt206,rt82,rt82,rt82,rt488,rt82,rt82,rt82,rt488,rt82,rt82,rt248,rt248,rt246,rt247],
quote90 11901 107511833145 4712012735 188069336 1383970 0 0 [rt2,rt7,rt3,rt3,rt0,rt0,rt0,rt11,rt2,rt2,rt3,rt0,rt7,rt0,rt2,rt2,rt3,rt7,rt11,(133010735,2008360),(89114123,3064230),rt4,rt1,(162740916,1618025),(163354734,1611013)] [rt501,rt501,rt501,rt501,rt501,rt501,(85875258,3183162),(85875258,3183162),(140534718,1895023),(140534718,1895023),(85875258,3183162),rt389,rt389,rt389,(183593652,1421050),rt389,rt389,rt389,(183593652,1421050),rt389,(110596776,2444033),(162740916,1618025),(162741015,1618024),(162740916,1618025),(163354734,1611013)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt0,rt1,rt0,rt0,rt93,rt31,rt1,rt86,rt23,rt4,rt4,rt4,rt4,rt1,rt2,rt483,rt1,rt119,rt92,rt1,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt1,rt0,rt108,rt2,rt31,rt0,rt86,rt23,rt0,rt0,rt3,rt3,rt2,rt0,rt4,rt0,rt119,rt92,rt1,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21]]
private theorem success : checkAll p_11_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227189866027442,35807073589351764,33820500695152300,46491741264366976,29493155399156644,41637967593598560,42916792577832696,49152961618164976⟩,⟨17227188408802522,30231562552642152,29295050829984236,39291745665573088,26304002903318128,35975405835008100,36666004596258304,43329728219697496⟩,⟨17227187806553566,26242977244523164,24015360418468280,32103433849388744,22378893330467828,30324069154307076,28622458378805432,35358043459466036⟩,⟨15721333313028188,24146281446921576,24015359838999156,30222485960403236,22378892750998704,28476353266968360,28622457799336308,33791627744959564⟩,⟨14063141802109428,23522406427697724,23093800752443556,29086383628369256,21630182724434348,27718075977757528,27570456890141076,32557442750181472⟩,⟨10435975573789230,23034574928632228,21964966965222156,28390885059855680,17397621778514132,26414728229662632,26204465529744780,31495900558872808⟩,⟨7719171779375758,18670773751661372,18670968628941992,26860509940778224,13670902767420652,24987078278555308,22507693066058108,29295047699290016⟩,⟨5225171652417481,16041364977724636,17586232584903710,24894253260142856,13670899595221488,22270137862424048,22507689893858944,27665446561536336⟩,⟨4504393200,10231310740597226,15114020144604678,23123675349857428,8817208499139609,19048514735343640,19658348611921016,25920478949055428⟩,⟨3757440896,8975934995337681,15114019397652374,22140894823119512,8817207752187305,17793138990084094,19658347864968712,25152118651534488⟩,⟨3493902762,8975934731799547,15114019134114240,22140894559581376,8817207488649171,17793138726545960,19658347601430576,25152118387996352⟩,⟨851702872,7689172716334734,8124180843817906,21133542643101260,8659343207681579,16506376711081144,16783523199796616,24364547206463604⟩,⟨749186440,7689172613818302,8124180741301474,15813352605933336,8246993469166160,16086509751672026,16371173461281196,24210689743787060⟩]
private theorem credit : claim92 p_11_1_0_0_0 mn introIndices startCap (flat92 51175798672956928) qs92 = true := by decide +kernel
private theorem amount : price p_11_1_0_0_0 lg 51175798672956928 ≤ 100584174734080316 := by decide +kernel
theorem cert : Cert p_11_1_0_0_0 vx1 100584174734080316 := approve _ lg mn tickets _ success 51175798672956928 qs92 credit amount
theorem total : totalFee p_11_1_0_0_0 100584174734080316 ≤ 103982633081933892 := by decide +kernel
end p_11_1_0_0_0_v
namespace p_11_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,114458924817,4982393018,348415397],
![0,0,23066980397,0],
vx0,
![2590319191608,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,7729287,482452778,1153522180],
![27316415921811,1256889553070,188570683149,0],
vx32,
![23742031257517,0,0,0],
![24282026969093,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx5
  | some i => match i.val with
    | 1 => ![720380497284,55813535889,13372966950,223248463]
    | 3 => ![1434391224284,71749985565,20717756830,147183512]
    | 4 => ![1076206724284,68395936109,16975603220,182095443]
    | 5 => vx5
    | 7 => ![1515229169410,101591000125,15854077806,477363124]
    | 9 => ![1515229228911,101591000125,23178658366,477363124]
    | 10 => vx5
    | 12 => ![2469400755173,116839185110,25142318946,351492328]
    | 13 => vx5
    | 15 => ![2194418297746,110776469318,22217858368,384898588]
    | 16 => ![2774900955173,124369615444,28280353886,315646408]
    | 17 => ![1888836196402,104622178538,18696429166,425124320]
    | 18 => vx5
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt0,rt4,rt1,rt720,rt1,rt132,rt3,rt692,rt184,rt2,rt1,rt0,rt0,rt3,rt2,rt1,rt0,rt693,rt694,rt4,(241631717,1042250),rt236,rt237] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt90,rt90,rt90,rt276,rt90,rt90,rt90,rt276,rt90,rt695,rt238,rt238,rt236,rt237],
quote90 11901 71749200679 6356970976 250671290 991188 179223312 1457258 [rt1,rt0,rt1,rt0,rt1,rt11,rt0,(162617795,1619431),rt0,rt7,(170792524,1527106),rt3,rt0,rt7,rt3,rt1,rt2,rt2,rt3,rt696,rt697,rt0,rt698,rt239,rt240] [rt79,rt79,rt79,rt79,rt79,rt79,rt205,rt205,rt3,rt379,rt205,rt80,rt80,rt80,rt0,rt80,rt80,rt80,(189016495,1376123),rt80,rt80,rt241,rt241,rt239,rt240],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt0,rt2,rt2,rt1,rt1,rt1,rt0,rt277,rt0,rt1,rt482,rt2,rt2,rt1,rt2,rt0,rt0,rt1,rt4,rt700,rt701,rt1,rt702,rt278,rt279] [rt48,rt48,rt48,rt48,rt48,rt48,rt102,rt102,rt140,rt140,rt102,rt91,rt91,rt91,rt280,rt91,rt91,rt91,rt280,rt91,rt703,rt281,rt281,rt278,rt279],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt1,rt1,rt2,rt0,rt3,rt3,rt31,rt7,rt17,rt23,rt3,rt1,rt17,rt0,rt0,rt0,rt0,rt3,rt119,rt92,rt0,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt0,rt0,(278141646,894635),rt2,rt721,rt190,rt133,rt3,rt0,rt23,rt1,rt16,rt0,rt0,rt0,rt1,rt483,rt1,rt704,rt92,rt4,(241405703,1043527),rt242,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt243,rt243,rt242,rt21],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt0,rt2,rt1,rt0,rt163,rt1,rt134,rt4,rt2,rt23,rt2,rt4,rt1,rt0,rt0,rt4,rt4,rt4,rt705,rt92,rt1,rt706,rt244,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt245,rt245,rt244,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt0,rt2,rt1,rt108,rt3,rt31,rt16,rt0,rt23,rt0,rt1,rt4,rt4,rt1,rt2,rt4,rt2,rt119,rt92,rt4,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 116838388217 3968574844 230663403 1104207 0 0 [rt2,rt2,rt0,rt3,rt2,rt3,rt2,rt0,rt2,rt7,rt0,rt2,rt3,rt17,rt3,rt3,rt3,rt0,rt3,(145730607,1816756),(94821993,2867177),rt1,(251030823,989924),rt717,rt718] [rt226,rt226,rt226,rt226,rt226,rt226,rt500,rt500,rt2,(159778957,1651859),rt500,rt142,rt142,rt142,rt3,rt142,rt142,rt142,rt0,rt142,rt142,rt719,rt719,rt717,rt718],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt4,rt1,rt4,rt191,rt0,rt93,rt31,rt0,rt2,rt23,rt1,rt1,rt0,rt2,rt4,rt1,rt4,rt2,rt119,rt92,rt0,rt1,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 110775681430 3783272016 203833488 1255763 0 0 [rt4,rt3,rt1,rt0,rt1,rt7,rt7,(154290621,1714553),rt2,rt3,rt3,rt2,rt2,rt7,rt0,rt2,rt0,rt1,rt1,(137718386,1937447),(89786795,3040925),rt0,(248000294,1006275),rt711,rt712] [rt125,rt125,rt125,rt125,rt125,rt125,rt266,rt266,rt489,rt489,rt266,rt185,rt185,rt185,rt0,rt185,rt185,rt185,rt2,rt185,(111431607,2424122),rt713,rt713,rt711,rt712],
quote90 0 124368834049 0 250671290 991188 0 0 [rt4,rt2,rt4,rt0,rt4,rt0,rt0,rt636,rt1,rt1,rt0,rt1,rt4,rt2,rt2,rt0,rt1,rt4,rt2,rt709,rt710,rt4,rt4,rt246,rt247] [rt81,rt81,rt81,rt81,rt81,rt81,rt206,rt206,rt381,rt381,rt206,rt82,rt82,rt82,rt488,rt82,rt82,rt82,rt488,rt82,rt82,rt248,rt248,rt246,rt247],
quote90 11901 104621385637 4830153270 171526798 1521022 0 0 [rt7,rt11,rt2,rt2,rt1,rt0,rt0,rt3,rt0,rt2,rt7,rt0,rt3,rt2,rt2,rt3,rt2,rt7,rt7,(128070634,2087178),(84191283,3251862),rt16,rt1,(161505891,1632133),(162807185,1617268)] [rt502,rt502,rt502,rt502,rt502,rt502,(75733181,3627998),(75733181,3627998),(123937225,2166563),(123937225,2166563),(75733181,3627998),rt390,rt390,rt390,(173451575,1505076),rt390,rt390,rt390,(173451575,1505076),rt390,(104487191,2589748),(161505990,1632131),(161505990,1632131),(161505891,1632133),(162807185,1617268)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt1,rt639,rt0,rt2,rt93,rt31,rt2,rt86,rt23,rt4,rt4,rt4,rt4,rt1,rt0,rt4,rt2,rt119,rt92,rt4,rt1,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt1,rt0,rt0,rt0,rt31,rt2,rt86,rt23,rt0,rt4,rt1,rt0,rt1,rt2,rt4,rt1,rt119,rt92,rt1,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt12,rt12,rt12,rt41,rt12,rt12,rt12,rt41,rt12,rt12,rt27,rt27,rt26,rt21]]
private theorem success : checkAll p_11_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595635400067932,33175519123392256,31188946229192792,43860186798407472,26861600933197140,39006413127639056,40285238111873192,46521407152205472⟩,⟨14595633943362884,27600008087202520,26663496364544596,36660191200133448,23672448437878492,33343851369568464,34034450130818676,40698173754257856⟩,⟨14595633341381220,23611422779350820,21383805953295932,29471879384216408,19747338865295488,27692514689134732,25990903913633084,32726488994293688⟩,⟨13089778848155440,21514726982048832,21383805374126408,27590931495530492,19747338286125964,25844798802095616,25990903334463560,31160073280086816⟩,⟨11431587337527738,20890851963115328,20462246287861156,26454829163786856,18998628259851972,25086521513175136,24938902425558680,29925888285599072⟩,⟨7804422243988046,20403021598831264,19333413635421256,25759331730054692,14766068448713144,23783174899861656,23572912199943796,28864347229071824⟩,⟨2593622023136674,16827201583126936,16039415827462016,24228957139298248,11039349965940600,22355525477075316,19876140264578132,26663494897810040⟩,⟨2593618561668198,13409811886975484,14954679494154412,22262700169393564,11039346504472124,19638584771674728,19876136803109656,25033893470787044⟩,⟨5616475616,9737995289502116,12482467054183612,20492122259436396,7795941458377920,17533931131404418,17026795521499944,23288925858634368⟩,⟨3926137032,8543148240509975,12482465363845028,19509340789312192,7795939768039336,16339084082412278,17026793831161360,22520564617727136⟩,⟨3662631158,8543147977004101,12482465100339154,19509340525806320,7795939504533462,16339083818906404,17026793567655486,22520564354221264⟩,⟨1009939892,7318428831692938,7717230216589880,18501988598834796,7638075213074499,15114364673595242,15355304419724486,21732993162197140⟩,⟨645892000,7318428467645046,6836006814424371,14154434636177418,7274357029829720,14743129269456766,14110363198362094,21579135437989136⟩]
private theorem credit : claim92 p_11_1_1_0_0 mn introIndices startCap (flat92 48544246209861736) qs92 = true := by decide +kernel
private theorem amount : price p_11_1_1_0_0 lg 48544246209861736 ≤ 97952622271004584 := by decide +kernel
theorem cert : Cert p_11_1_1_0_0 vx1 97952622271004584 := approve _ lg mn tickets _ success 48544246209861736 qs92 credit amount
theorem total : totalFee p_11_1_1_0_0 97952622271004584 ≤ 101351080618858160 := by decide +kernel
end p_11_1_1_0_0_v
namespace p_11_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![372382353937,76989966246,15554329943,481633385],
vx0,
![0,108768006428,12622434354,0],
![0,0,0,317078975],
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
![0,868508348418,82816528,1120945037],
![26891294181869,0,189860063319,0],
![48535800080392,0,0,0],
![0,235561255416,0,0],
![0,144358897138,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380592707,55813822451,13372967094,223248426]
    | 3 => ![1437387892707,71788653518,20659673516,147077361]
    | 4 => ![1077201109740,68351420313,16959909694,182273526]
    | 5 => ![1200800426231,92831418588,14771336166,497108690]
    | 7 => vx17
    | 9 => ![1314022362173,94142360550,16172215204,480478286]
    | 10 => vx17
    | 12 => ![2102709763991,109499192634,24099035544,389930546]
    | 13 => vx17
    | 15 => ![1859486514746,103373479402,21463443544,420035746]
    | 16 => ![2436657022314,119602170660,27954878024,345883806]
    | 17 => ![1500747675746,96239342478,17695735528,463075086]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt1,rt0,rt722,rt0,(192166866,1350023),rt0,rt0,(111177414,2430184),rt1,rt4,rt3,rt1,rt2,rt0,rt4,rt2,(117740156,2285583),(76470057,3593034),rt4,(241365776,1043752),rt503,rt504] [rt67,rt67,rt67,rt67,rt67,rt67,(59430510,4661290),(59430510,4661290),(118165614,2277411),(118165614,2277411),(59430510,4661290),rt287,rt287,rt287,(157544243,1677387),rt287,rt287,rt287,(157544243,1677387),rt287,rt287,rt505,rt505,rt503,rt504],
quote90 11901 71787867688 6355483293 250671290 991188 179350187 1456207 [rt2,rt2,rt0,rt0,rt2,rt7,rt0,rt1,rt0,rt7,(161777798,1629027),rt3,rt0,rt3,rt3,rt0,rt2,rt1,rt17,(137703735,1937668),(89599176,3047425),rt0,rt1,rt506,rt507] [rt126,rt126,rt126,rt126,rt126,rt126,(86479228,3158522),(86479228,3158522),rt2,rt0,(86479228,3158522),rt288,rt288,rt288,rt2,rt288,rt288,rt288,(184592961,1412771),rt288,rt288,rt508,rt508,rt506,rt507],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt0,rt1,rt1,rt3,rt0,(211325855,1213440),rt2,(235692205,1075801),rt2,rt2,(136358835,1957926),rt3,rt0,rt0,rt2,rt1,rt1,rt0,rt4,(127567397,2096843),(83003799,3300307),rt1,rt0,rt509,rt510] [rt127,rt127,rt127,rt127,rt127,rt127,(72891379,3776222),(72891379,3776222),(144929845,1828818),(144929845,1828818),(72891379,3776222),rt289,rt289,rt289,(171005112,1525344),rt289,rt289,rt289,(171005112,1525344),rt289,rt289,rt511,rt511,rt509,rt510],
quote90 11901 92830635241 5424153274 135516770 1970611 0 0 [rt2,rt1,rt0,rt2,rt1,rt96,rt3,rt2,rt2,rt11,(111022071,2433889),rt2,rt1,rt3,rt0,rt2,rt1,rt2,rt1,(117665971,2287007),(76429751,3594946),rt1,rt1,(159514139,1654884),(162120316,1625114)] [rt512,rt512,rt512,rt512,rt512,rt512,(59347470,4667857),(59347470,4667857),(118000506,2280582),(118000506,2280582),(59347470,4667857),rt290,rt290,rt290,(157461203,1678335),rt290,rt290,rt290,(157461203,1678335),rt290,rt290,(159514237,1654883),(159514237,1654883),(159514139,1654884),(162120316,1625114)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt1,rt0,rt1,rt1,rt107,rt4,(187463822,1388987),rt2,rt2,rt640,rt1,rt1,rt0,rt1,rt0,rt2,rt0,rt0,rt641,rt642,rt1,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt164,rt164,rt249,rt249,rt164,rt64,rt64,rt64,rt250,rt64,rt64,rt64,rt250,rt64,rt64,rt27,rt27,rt26,rt21],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt2,rt1,rt0,rt1,rt2,(185887452,1402047),rt0,rt0,rt4,(193173506,1341683),(119012329,2261150),rt2,rt1,rt4,rt0,rt2,rt1,rt4,rt4,(121503997,2213295),(78502957,3496574),rt4,rt1,rt513,rt514] [rt128,rt128,rt128,rt128,rt128,rt128,(63618707,4346179),(63618707,4346179),(126493002,2117478),(126493002,2117478),(63618707,4346179),rt291,rt291,rt291,(161732440,1629545),rt291,rt291,rt291,(161732440,1629545),rt291,rt291,rt515,rt515,rt513,rt514],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt0,rt1,rt0,rt1,rt2,rt2,rt2,rt1,rt3,rt640,rt0,rt1,rt16,rt4,rt2,rt3,rt1,rt2,rt641,rt642,rt4,rt0,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt164,rt164,rt249,rt249,rt164,rt64,rt64,rt64,rt250,rt64,rt64,rt64,rt250,rt64,rt64,rt27,rt27,rt26,rt21],
quote90 11901 109498409536 4290465535 221091994 1158274 0 0 [rt2,rt0,rt2,rt2,rt0,rt11,rt0,rt2,rt1,rt7,rt2,rt2,rt3,rt7,rt3,rt1,rt2,rt1,rt11,(143221312,1854554),(92944607,2931520),rt2,rt4,(165902974,1581905),(163957199,1604131)] [rt2,rt2,rt2,rt3,rt2,rt2,(93371513,2916730),(93371513,2916730),rt2,rt2,(93371513,2916730),rt292,rt292,rt292,rt2,rt292,rt292,rt292,(191485247,1355670),rt292,rt292,(165903073,1581903),(165903073,1581903),(165902974,1581905),(163957199,1604131)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt1,rt1,rt723,rt2,rt1,(187463822,1388987),rt0,rt2,rt640,rt4,rt1,rt0,rt0,rt4,rt0,rt0,rt0,rt641,rt642,rt1,rt1,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt164,rt164,rt249,rt249,rt164,rt64,rt64,rt64,rt250,rt64,rt64,rt64,rt250,rt64,rt64,rt27,rt27,rt26,rt21],
quote90 11901 103372659621 4136865053 196912252 1310708 0 0 [rt4,rt0,rt0,rt1,rt0,rt0,rt3,rt2,rt11,rt7,(157506614,1677817),rt4,rt1,rt3,rt2,rt7,rt3,rt0,rt2,(136000512,1963324),(88490946,3085820),rt0,(248272542,1004738),rt724,rt725] [rt208,rt208,rt208,rt208,rt208,rt208,(84196043,3251668),(84196043,3251668),(167406895,1564725),(167406895,1564725),(84196043,3251668),rt293,rt293,rt293,rt3,rt293,rt293,rt293,rt0,rt293,rt293,rt726,rt726,rt724,rt725],
quote90 3310 119601377538 27356140 202924386 1260898 0 0 [rt4,rt0,rt4,rt3,rt4,rt0,rt0,rt4,rt2,rt0,(198238484,1299720),rt2,rt4,rt1,rt2,rt2,rt0,rt4,rt0,(153785265,1720326),(99059513,2744302),rt4,rt0,rt516,rt517] [rt0,rt0,rt0,rt0,rt0,rt0,(105969493,2554395),(105969493,2554395),(210699019,1216981),(210699019,1216981),(105969493,2554395),rt294,rt294,rt294,(204083226,1254352),rt294,rt294,rt294,(204083226,1254352),rt294,rt294,rt518,rt518,rt516,rt517],
quote90 11901 96238551592 5172782739 162346128 1622535 0 0 [rt11,rt17,rt3,rt0,rt1,rt0,rt4,rt2,rt0,rt0,rt7,rt2,rt2,rt2,rt17,rt0,rt17,rt11,rt7,(125678026,2133130),(81922081,3344438),rt4,rt1,(161517152,1632004),(162731207,1618136)] [rt519,rt519,rt519,rt519,rt519,rt519,(70662815,3897912),(70662815,3897912),(140498794,1895565),(140498794,1895565),(70662815,3897912),rt391,rt391,rt391,(168776548,1549080),rt391,rt391,rt391,(168776548,1549080),rt391,(101670955,2668578),(161517251,1632003),(161517152,1632004),(161517152,1632004),(162731207,1618136)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt0,rt4,rt2,rt107,rt1,rt0,rt0,(176039909,1483632),rt640,rt1,rt4,rt4,rt4,rt1,rt0,rt4,rt3,rt641,rt642,rt1,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt164,rt164,rt249,rt249,rt164,rt64,rt64,rt64,rt250,rt64,rt64,rt64,rt250,rt64,rt64,rt27,rt27,rt26,rt21],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt0,rt2,rt2,rt107,rt2,(187463822,1388987),rt0,rt0,rt640,rt2,rt4,rt0,rt2,rt0,rt3,rt4,rt1,rt641,rt642,rt16,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt164,rt164,rt249,rt249,rt164,rt64,rt64,rt64,rt250,rt64,rt64,rt64,rt250,rt64,rt64,rt27,rt27,rt26,rt21]]
private theorem success : checkAll p_11_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228548584701460,29808432308025780,27821859413826316,40493099983040992,23494514117830660,35639326312272580,36918151296506712,43154320336838992⟩,⟨11228546580844936,24232920724684568,23296409002026648,33293103837615504,20305361075360560,29976764007050512,30667362768300724,37331086391739904⟩,⟨11228546352187368,20526210526286488,18016718964102080,26104792395022556,16380251876101642,24325427699940872,22623816924439232,29359402005099836⟩,⟨11228546132519634,18363962824270120,18016718744434344,24223844865838432,16380251656433908,22477712172403552,22623816704771496,27792986650394760⟩,⟨10843135612031250,17854290051411904,17262477191091594,23122013172193036,15984743226387602,21743044192460044,21596686394948336,26561249959177532⟩,⟨6214931990180746,17854289907873792,16460059350170938,22463547638557284,12676647372470328,21244485825710628,20326586431600492,25510842497845572⟩,⟨4289884830054645,14934087347822176,13532878651002678,21146615404905224,9354689960892820,20027913603775516,17056650585729150,23551819268077468⟩,⟨1607492738469660,12378483747080566,12548874261173226,19318606148401592,9354687430850640,17447546261058194,17056648055686970,21992370644138140⟩,⟨5134354580,9179556052998482,10360597644183720,17930581355688596,6550187924963574,15657378579972744,14524782930946452,20477093128268596⟩,⟨3891545548,8053229544098174,10360596401374688,17001747755639702,6550186682154542,14539930631027618,14524781688137420,19746747075972184⟩,⟨3752589492,8053229405142118,10360596262418632,17001747616683646,6550186543198486,14539930492071562,14524781549181364,19746746937016128⟩,⟨1838866610,6898744093675678,6732481402504873,16049692536789906,6550184629475604,13394545704559184,13282664193113868,18998141593568688⟩,⟨1120892092,6898743375701160,5772518560097056,12671260814906122,6046102348728652,13085221100352120,11818619787933616,18857738539557084⟩]
private theorem credit : claim92 p_11_3_1_0_0 mn introIndices startCap (flat92 45177215977481680) qs92 = true := by decide +kernel
private theorem amount : price p_11_3_1_0_0 lg 45177215977481680 ≤ 93004432271899627 := by decide +kernel
theorem cert : Cert p_11_3_1_0_0 vx1 93004432271899627 := approve _ lg mn tickets _ success 45177215977481680 qs92 credit amount
theorem total : totalFee p_11_3_1_0_0 93004432271899627 ≤ 96402890619753203 := by decide +kernel
end p_11_3_1_0_0_v
namespace p_11_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,58324492804,2561915536,0],
vx0,
![0,0,20028009419,0],
![625158032468,0,0,541653093],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,188446864257,8423920656,1335658889],
![25419343807191,689304831738,156665656031,0],
vx0,
![45738640075370,435280018375,0,1648],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![720380497284,55813553271,13372966950,223247593]
    | 3 => ![1384212667453,71102507616,21690362281,148961213]
    | 4 => vx33
    | 5 => vx18
    | 7 => ![1515229174706,101591001898,15854077806,477363166]
    | 9 => ![1515229228911,101591110358,23178658366,477363166]
    | 10 => vx19
    | 12 => ![2574939241173,116416761763,24710398386,324980355]
    | 13 => vx18
    | 15 => ![2191088207173,111872287019,22272690406,361700815]
    | 16 => ![2761054264173,124712767188,28604459560,272670203]
    | 17 => ![2182861199174,111120178798,21860320706,367911843]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt0,rt2,rt0,rt720,rt1,rt132,rt0,rt692,rt184,rt2,(184670256,1412131),rt0,rt0,rt1,rt2,(167838539,1559795),rt1,(105923522,2555491),(42688004,6541485),rt4,rt727,rt251,rt252] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt111,rt111,rt111,rt520,rt111,rt111,rt111,rt520,rt111,(86600197,3153587),rt253,rt253,rt251,rt252],
quote90 11901 71101723985 6381882137 202924386 1260898 177098805 1474859 [rt1,rt0,rt0,rt0,rt1,rt2,rt2,(169372002,1542278),rt0,rt3,rt2,rt11,rt0,rt7,rt11,rt1,rt1,rt2,rt7,(128710907,2074881),(54843433,5061243),rt1,rt0,(145252562,1823957),(151024629,1751860)] [rt521,rt521,rt521,rt521,rt521,rt521,(89405143,3054147),(89405143,3054147),(146311369,1808008),(146311369,1808008),(89405143,3054147),rt11,rt11,rt11,(112988893,2386980),rt11,rt11,rt11,(112988893,2386980),rt11,(111259642,2428223),(145252661,1823955),(145252661,1823955),(145252562,1823957),(151024629,1751860)],
quote90 11901 68395151855 6486015392 170456489 1529890 168075218 1557091 [rt0,rt1,rt0,rt1,rt2,rt699,rt0,rt277,rt0,rt0,rt3,rt0,rt0,rt2,rt0,rt1,rt0,rt3,rt4,(115793759,2322965),(49203536,5658022),rt1,rt1,rt522,rt523] [rt48,rt48,rt48,rt48,rt48,rt48,rt102,rt102,rt140,rt140,rt102,rt112,rt112,rt112,rt524,rt112,rt112,rt112,rt524,rt112,(99818111,2722305),rt525,rt525,rt522,rt523],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt0,rt2,rt2,rt11,rt3,rt31,rt3,rt11,rt23,rt17,rt0,rt3,rt0,rt0,rt0,rt135,rt2,rt109,rt113,rt1,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt3,rt2,rt1,rt1,rt1,rt2,rt190,rt133,rt2,rt86,rt23,rt0,rt129,rt3,rt4,rt0,rt0,rt135,rt0,(105325978,2569743),rt113,rt4,(210915539,1215758),rt254,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt255,rt255,rt254,rt20],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt1,rt1,rt2,rt0,rt0,rt163,rt0,rt134,rt4,rt3,rt23,rt1,rt129,rt4,rt2,rt1,rt4,rt135,rt4,(113123995,2383758),rt113,rt4,rt0,rt256,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt257,rt257,rt256,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt1,rt0,rt0,rt0,rt2,rt31,rt1,rt0,rt23,rt2,rt129,rt4,rt1,rt2,rt0,rt135,rt1,rt109,rt113,rt4,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 116415977459 3987099433 226700827 1126591 0 0 [rt0,rt1,rt0,rt0,rt2,rt3,rt1,rt0,rt0,rt11,rt0,rt7,rt7,rt17,rt2,rt0,rt0,rt2,rt3,(129589870,2059889),(60770457,4555324),rt0,rt1,rt526,rt527] [rt143,rt143,rt143,rt143,rt143,rt2,rt267,rt267,rt3,rt728,rt267,rt114,rt114,rt114,rt528,rt114,rt114,rt114,rt528,rt114,(123283664,2179115),rt529,rt529,rt526,rt527],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,(269144984,926257),rt0,rt4,rt0,rt0,rt93,rt31,rt1,rt0,rt23,rt4,rt129,rt1,rt1,rt1,rt0,rt135,rt2,rt109,rt113,rt4,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 111871505880 3730931782 204336536 1252921 0 0 [rt0,rt0,rt0,rt3,rt2,rt2,rt2,rt2,rt2,rt17,rt2,rt3,rt0,rt17,rt0,rt2,rt3,rt1,rt0,(122911218,2186268),(53741761,5169110),rt0,(217566951,1178186),rt729,rt730] [rt209,rt209,rt209,rt209,rt209,rt209,rt530,rt530,(142597052,1863958),(142597052,1863958),rt530,rt186,rt186,rt186,rt731,rt186,rt186,rt186,rt731,rt186,(109024705,2481527),rt732,rt732,rt729,rt730],
quote90 0 124711965951 0 202924386 1260898 0 0 [rt1,rt2,rt1,rt2,rt4,rt2,rt3,(198642022,1296377),rt1,rt0,(203228880,1259178),rt1,rt1,rt0,rt0,rt1,rt0,rt4,rt2,(140258532,1899184),(64178408,4306764),rt4,rt1,(148139468,1784818),(152062922,1740000)] [rt0,rt0,rt0,rt0,rt0,rt0,(108637137,2490771),(108637137,2490771),(177784494,1469178),(177784494,1469178),(108637137,2490771),rt392,rt392,rt392,(132220886,2020258),rt392,rt392,rt392,(132220886,2020258),rt392,(130197297,2050740),(148139567,1784817),(148139567,1784817),(148139468,1784818),(152062922,1740000)],
quote90 11901 111119384745 4564562185 200553326 1280542 0 0 [rt3,rt11,rt3,rt1,rt1,rt0,rt1,rt3,rt0,rt0,rt3,rt1,rt7,rt1,rt7,rt1,rt3,rt11,rt2,(121781438,2207967),(53591119,5183859),rt1,rt0,(143520195,1850052),(150885339,1753452)] [rt531,rt531,rt531,rt531,rt531,rt531,(86825116,3144411),(86825116,3144411),(142089158,1871608),(142089158,1871608),(86825116,3144411),rt393,rt393,rt393,(110408865,2448514),rt393,rt393,rt393,(110408865,2448514),rt393,(108719101,2488816),(143520294,1850051),(143520294,1850051),(143520195,1850052),(150885339,1753452)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt1,rt4,rt0,rt2,rt93,rt31,rt1,rt0,rt23,rt0,rt129,rt4,rt4,rt4,rt2,rt135,rt2,rt109,rt113,rt4,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt2,rt1,rt0,rt3,rt0,rt31,rt2,rt2,rt23,rt0,rt129,rt2,rt0,rt1,rt1,rt2,rt2,rt109,rt113,rt4,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20]]
private theorem success : checkAll p_11_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400503830849948,37980387554174272,35993814659974812,48665055229189488,31666469363979156,43811281558421072,45090106542655208,51326275582987496⟩,⟨19400503084959332,32404877228798968,31468365506141048,41465060341729904,28477317579474944,38148720511164912,38839319272415128,45503042895854312⟩,⟨19400502497678512,28416291935648120,26188675109593228,34276748540513708,24552208021592784,32497383845432032,30795773069930376,37531358150590984⟩,⟨17894647791014110,26319595924907496,26188674316985072,32395800438389160,24552207228984628,30649667744954284,30795772277322220,35964942222945480⟩,⟨16236456073303822,25695720698891836,25267115023637656,31259697899563368,23803496995628464,29891390248951640,29743771161335184,34730757021375600⟩,⟨12609290611861256,25207889966704344,24138282003294300,30564200097927800,19570936816586204,28588043267734768,28377780567816888,33669215596944928⟩,⟨9892486458825936,20844088431111200,20844283308392164,29033824620228404,15844217446870704,27160392958005468,24681007745508272,31468362378740204⟩,⟨7155856741051299,18214680861356036,19820206167284816,27067569143774524,15844215478853028,24443453746055668,24681005777490596,29838762445168004⟩,⟨5251120952,10638725607955504,17287336002422040,25296991207674756,9502779791372800,20351552777751312,21831664469738360,28093794806872808⟩,⟨3131161460,9333359027034718,17287333882462548,24314209307929652,9502777671413308,19020412868052124,21831662349778868,27325433136344676⟩,⟨3000992814,9333358896866072,17287333752293902,24314209177761008,9502777541244662,19020412737883480,21831662219610224,27325433006176032⟩,⟨1287755008,7995358611142938,9188042185276796,23306858190242960,9502775828006856,17655994790162486,18690816725528644,26537862753605364⟩,⟨1184784952,7995358508172882,9188042082306740,17183399405694670,9050262651691474,17195964392953404,18238303549213264,26384005290475192⟩]
private theorem credit : claim92 p_11_8_8_0_0 mn introIndices startCap (flat92 53349113393637856) qs92 = true := by decide +kernel
private theorem amount : price p_11_8_8_0_0 lg 53349113393637856 ≤ 94904201992187850 := by decide +kernel
theorem cert : Cert p_11_8_8_0_0 vx1 94904201992187850 := approve _ lg mn tickets _ success 53349113393637856 qs92 credit amount
theorem total : totalFee p_11_8_8_0_0 94904201992187850 ≤ 98340601494306326 := by decide +kernel
end p_11_8_8_0_0_v
namespace p_11_9_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,90339794749,25577857704,429657346],
vx0,
vx0,
![1649557094419,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1122416789180,178194158136,0],
![73495977370610,0,0,1224556610],
vx0,
vx0,
![0,158599623244,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx20
  | some i => match i.val with
    | 1 => ![720380497284,55813532966,13372966952,223247232]
    | 3 => ![1380316412284,71052232586,21765885220,149099280]
    | 4 => ![1076206724284,68395936109,16975603166,182094144]
    | 5 => vx20
    | 7 => ![1515229174971,101591000125,15854077808,477363257]
    | 9 => ![1515229174971,101591023079,23178658368,477363257]
    | 10 => vx20
    | 12 => ![2574940223173,114653576128,24690548228,356652129]
    | 13 => vx20
    | 15 => ![2194418300067,110776469318,22217858370,384898749]
    | 16 => ![2697980895173,123604967688,30080823196,295079549]
    | 17 => ![1889595578583,104715398163,18673511270,425386009]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt0,rt3,rt2,rt0,rt2,rt132,rt1,rt0,rt184,rt1,rt4,rt0,rt1,rt3,rt1,rt1,rt3,(114109639,2360250),(61445769,4501918),rt1,(227817734,1120282),(150577986,1756962),(156520679,1689079)] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt394,rt394,rt394,(126591080,2115594),rt394,rt394,rt394,(126591080,2115594),rt394,(92519337,2946254),(150578085,1756961),(150578085,1756961),(150577986,1756962),(156520679,1689079)],
quote90 11901 71051447201 6383816498 250671290 991188 176933837 1476226 [rt0,rt0,rt2,rt0,rt2,rt3,rt0,rt2,rt0,rt7,(166976371,1569643),rt7,rt0,rt3,rt7,rt0,rt0,rt2,rt3,(137103937,1946702),(73529851,3741359),rt2,rt1,(156326560,1691296),(157864744,1673726)] [rt532,rt532,rt532,rt532,rt532,rt532,(89258155,3059240),(89258155,3059240),(146070822,1811631),(146070822,1811631),(89258155,3059240),rt295,rt295,rt295,(151486806,1746581),rt295,rt295,rt295,(151486806,1746581),rt295,rt295,(156326659,1691295),(156326659,1691295),(156326560,1691296),(157864744,1673726)],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt1,rt0,rt1,rt1,rt0,rt1,rt1,rt277,rt2,rt0,rt3,rt2,rt1,rt2,rt0,rt2,rt2,rt0,rt16,(123979876,2165744),(67961301,4059960),rt4,rt1,(153045545,1728775),(157245376,1680801)] [rt48,rt48,rt48,rt48,rt48,rt48,rt102,rt102,rt140,rt140,rt102,rt395,rt395,rt395,(140014434,1902861),rt395,rt395,rt395,(140014434,1902861),rt395,(102329821,2649473),(153045644,1728774),(153045644,1728774),(153045545,1728775),(157245376,1680801)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt0,rt0,rt2,rt3,rt11,rt7,rt31,rt7,rt2,rt23,rt7,rt0,rt3,rt0,rt0,rt2,rt1,rt2,rt643,rt396,rt2,rt0,rt94,rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt39,rt39,rt39,rt187,rt39,rt39,rt39,rt187,rt39,rt39,rt95,rt95,rt94,rt83],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt2,rt0,rt1,rt2,rt721,rt190,rt133,rt3,rt86,rt23,rt1,rt4,rt0,rt0,rt1,rt0,rt1,rt2,(113512095,2374501),rt396,rt4,(227591720,1121558),(150428600,1758669),rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt39,rt39,rt39,rt187,rt39,rt39,rt39,rt187,rt39,rt39,(150428699,1758668),(150428699,1758668),(150428600,1758669),rt83],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt2,rt1,rt3,rt0,rt163,rt1,rt134,rt1,rt86,rt23,rt1,rt4,rt4,rt2,rt1,rt16,rt3,rt4,(133579439,1999793),rt396,rt1,(235181959,1078683),(155445436,1701361),rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt39,rt39,rt39,rt187,rt39,rt39,rt39,rt187,rt39,rt39,(155445535,1701360),(155445535,1701360),(155445436,1701361),rt83],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt1,rt1,rt1,rt108,rt0,rt31,rt1,rt86,rt23,rt1,rt4,rt1,rt4,rt0,rt2,rt0,rt0,rt643,rt396,rt16,rt1,rt94,rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt39,rt39,rt39,rt187,rt39,rt39,rt39,rt187,rt39,rt39,rt95,rt95,rt94,rt83],
quote90 11901 114652792563 4064422928 202924386 1260898 0 0 [rt0,rt0,rt0,rt2,rt1,rt7,rt0,rt2,rt0,rt2,(190094500,1367192),rt7,rt17,rt7,rt17,rt2,rt1,rt0,rt3,(137721603,1937398),(79528238,3447925),rt0,rt1,(156480977,1689532),(158531921,1666104)] [rt2,rt2,rt2,rt2,rt2,rt2,(101616080,2670169),(101616080,2670169),rt2,(166294546,1577432),(101616080,2670169),rt397,rt397,rt397,rt2,rt397,rt397,rt397,rt2,rt397,(119746240,2247054),(156481076,1689531),(156481076,1689531),(156480977,1689532),(158531921,1666104)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt4,rt0,rt4,rt191,rt0,rt93,rt31,rt1,rt0,rt23,rt4,rt4,rt0,rt1,rt1,rt1,(236392027,1071848),rt0,rt643,rt396,rt4,rt258,rt94,rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt39,rt39,rt39,rt187,rt39,rt39,rt39,rt187,rt39,rt39,rt95,rt95,rt94,rt83],
quote90 11901 110775681430 3783272016 203833488 1255763 0 0 [rt0,rt0,rt1,rt1,rt3,rt7,rt7,rt2,rt2,rt11,(163240457,1612319),rt2,rt2,rt2,rt1,rt7,rt0,rt0,rt0,(130947110,2039445),(72560506,3794289),rt1,rt1,(154787354,1708879),(157756927,1674957)] [rt125,rt125,rt125,rt125,rt125,rt125,rt266,rt266,rt489,rt489,rt266,rt398,rt398,rt398,rt2,rt398,rt398,rt398,(149489752,1769393),rt398,(109254876,2476037),(154787452,1708878),(154787452,1708878),(154787354,1708879),(157756927,1674957)],
quote90 0 123604152648 0 250671290 991188 0 0 [rt4,rt0,rt4,rt1,rt4,rt2,rt1,rt1,rt0,rt1,(198777678,1295253),rt2,rt4,rt0,rt0,rt1,rt1,rt1,rt0,(152489481,1735127),(81781234,3350184),rt4,rt1,(160172946,1647359),(158782513,1663242)] [rt533,rt533,rt533,rt533,rt533,rt533,(106257722,2547520),(106257722,2547520),(173890585,1501439),rt0,(106257722,2547520),rt296,rt296,rt296,(168486373,1552394),rt296,rt296,rt296,(168486373,1552394),rt296,rt296,(160173045,1647358),(160173045,1647358),(160172946,1647359),(158782513,1663242)],
quote90 11901 104714602454 4826343242 171316542 1522764 0 0 [rt11,rt7,rt7,rt2,rt0,rt3,rt0,rt11,rt1,rt0,rt3,rt0,rt2,rt2,rt7,rt1,rt7,rt11,rt3,(121236570,2218431),(66978899,4121126),rt2,(230513412,1105055),rt733,rt83] [rt534,rt534,rt534,rt534,rt534,rt534,(75761829,3626639),(75761829,3626639),(123984107,2165663),(123984107,2165663),(75761829,3626639),rt399,rt399,rt399,(137990480,1933348),rt399,rt399,rt399,(137990480,1933348),rt399,(100850610,2692366),rt733,rt733,rt733,rt83],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt4,rt0,rt108,rt1,rt31,rt1,rt0,rt23,rt16,rt4,rt1,rt4,rt16,rt0,rt2,rt1,rt643,rt396,rt4,rt1,rt94,rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt39,rt39,rt39,rt187,rt39,rt39,rt39,rt187,rt39,rt39,rt95,rt95,rt94,rt83],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt1,rt2,rt2,rt2,rt31,rt0,rt86,rt23,rt0,rt4,rt0,rt2,rt1,rt0,(236392027,1071848),rt2,rt643,rt396,rt4,rt258,rt94,rt83] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt39,rt39,rt39,rt187,rt39,rt39,rt39,rt187,rt39,rt39,rt95,rt95,rt94,rt83]]
private theorem success : checkAll p_11_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595635679342866,33175519402667184,31188946508467716,43860187077682400,26861601212472064,39006413406913984,40285238391148128,46521407431480400⟩,⟨14595633693857938,27600007837697568,26663496115039652,36660190950628496,23672448188373544,33343851120063516,34034449881313720,40698173504752904⟩,⟨14595633106309822,23611422544279412,21383805718224536,29471879149145012,19747338630224084,27692514454063332,25990903678561688,32726488759222284⟩,⟨13089778362527840,21514726496421228,21383804888498812,27590931009902896,19747337800498360,25844798316468016,25990902848835964,31160072794459216⟩,⟨11431586611490344,20890851237078044,20462245561823880,26454828437749584,18998627533814692,25086520787137852,24938901699521404,29925887559561796⟩,⟨7804421561317220,20403020916160388,19333412952750372,25759331047383828,14766067766042276,23783174217190776,23572911517272928,28864346546400948⟩,⟨5087617245781540,16039219218067380,16039414095347788,24228955407184020,11039348233826386,22355523744961112,19876138532463904,26663493165695808⟩,⟨2409587392710858,13409812376171100,15000687897888238,22262700658589156,11039346993667730,19638585260870344,19876137292305248,25033893959982632⟩,⟨6101066448,9737995774092948,12482467538774446,20492122744027232,7795941942968751,17533931615995254,17026796006090784,23288926343225192⟩,⟨4196933684,8543148511306627,12482465634641682,19509341060108844,7795940038835987,16339084353208930,17026794101958020,22520564888523788⟩,⟨3941013434,8543148255386377,12482465378721432,19509340804188592,7795939782915737,16339084097288680,17026793846037770,22520564632603536⟩,⟨1347493916,7318429169246962,7717230554143904,18501988936388820,7638075550628523,15114365011149266,15355304757278510,21732993499751164⟩,⟨975838576,7318428797591622,6836007144370947,14154434966123994,7274357359776296,14743129599403342,14110363528308670,21579135767935712⟩]
private theorem credit : claim92 p_11_9_1_0_0 mn introIndices startCap (flat92 48544239416887328) qs92 = true := by decide +kernel
private theorem amount : price p_11_9_1_0_0 lg 48544239416887328 ≤ 94308686555704413 := by decide +kernel
theorem cert : Cert p_11_9_1_0_0 vx1 94308686555704413 := approve _ lg mn tickets _ success 48544239416887328 qs92 credit amount
theorem total : totalFee p_11_9_1_0_0 94308686555704413 ≤ 97707144903557989 := by decide +kernel
end p_11_9_1_0_0_v
namespace p_11_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,3467975474,0],
![0,0,0,541653093],
vx0,
![625158032468,58324492804,19121949481,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,877751695994,165089576686,1335658889],
![25419343807191,0,0,0],
vx0,
![45738640075370,435280018375,0,1648],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![720380497284,55813553271,13372966951,223247593]
    | 3 => ![1429629559845,71688542799,20810050731,147352182]
    | 4 => vx33
    | 5 => ![1515229174706,101591000125,15341267407,477363166]
    | 7 => ![1515229174706,101591000125,15854077807,477363166]
    | 9 => ![1515229228911,101591110359,23178658367,477363166]
    | 10 => vx26
    | 12 => ![2574939241173,116416761763,24710398387,324980355]
    | 13 => vx26
    | 15 => ![2194689322318,111777295053,22220601987,362485023]
    | 16 => ![2724143339173,126553399793,29468438829,262800603]
    | 17 => ![2199664956488,107806136208,20004796487,395862083]
    | 18 => vx26
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt0,rt0,rt1,rt0,rt2,rt3,rt132,rt2,rt0,rt184,rt1,(184670256,1412131),rt0,rt2,rt2,rt0,(167838539,1559795),rt0,(105923522,2555491),(42688004,6541485),rt1,rt1,rt251,rt252] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt111,rt111,rt111,rt520,rt111,rt111,rt111,rt520,rt111,(86600197,3153587),rt253,rt253,rt251,rt252],
quote90 11901 71687759296 6359334885 202924386 1260898 179021710 1458928 [rt3,rt0,rt2,rt3,rt0,rt3,rt2,rt2,rt2,rt7,rt0,rt11,rt1,rt2,rt11,rt2,rt1,rt2,rt7,(126299094,2121202),(55675061,4983026),rt2,rt0,(144649609,1833039),(151117128,1750804)] [rt734,rt734,rt734,rt3,rt3,rt734,(91118471,2994788),(91118471,2994788),(149115227,1773672),(149115227,1773672),(91118471,2994788),rt400,rt400,rt400,(114702221,2346117),rt400,rt400,rt400,(114702221,2346117),rt400,(112946749,2387985),(144649708,1833038),(144649708,1833038),(144649609,1833039),(151117128,1750804)],
quote90 11901 68395151855 6486015392 223363142 1145445 168075218 1557091 [rt2,rt1,rt2,rt1,rt0,rt699,rt0,rt277,rt0,rt1,rt482,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt4,(115793759,2322965),(49203536,5658022),rt4,(214874855,1193393),rt522,rt523] [rt48,rt48,rt48,rt48,rt48,rt48,rt102,rt102,rt140,rt140,rt102,rt112,rt112,rt112,rt524,rt112,rt112,rt112,rt524,rt112,(99818111,2722305),rt525,rt525,rt522,rt523],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt0,rt1,rt1,rt7,rt17,rt31,rt11,rt7,rt23,rt96,rt0,rt3,rt4,rt3,rt0,rt135,rt0,rt109,rt113,rt1,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt3,rt0,rt1,rt1,rt2,rt190,rt133,rt2,rt0,rt23,rt1,rt129,rt0,rt2,rt1,rt2,rt135,rt3,(105325978,2569743),rt113,rt1,rt1,rt254,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt255,rt255,rt254,rt20],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt3,rt1,rt1,rt0,rt2,rt163,rt0,rt134,rt4,rt0,rt23,rt2,rt129,rt4,rt2,rt0,rt4,rt2,rt4,(113123995,2383758),rt113,rt16,(218505778,1172883),rt256,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt257,rt257,rt256,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt1,rt3,rt0,rt108,rt3,rt31,rt4,rt2,rt23,rt0,rt129,rt1,rt4,rt3,rt1,rt2,rt1,rt109,rt113,rt4,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 116415977459 3987099433 170456489 1529890 0 0 [rt3,rt0,rt0,rt0,rt0,rt11,rt3,(171599926,1520416),rt1,rt7,(190094439,1367192),rt2,rt3,rt3,rt0,rt0,rt1,rt2,rt2,(129589870,2059889),(60770457,4555324),rt1,rt0,rt526,rt527] [rt143,rt143,rt143,rt143,rt143,rt143,rt267,rt267,rt2,rt728,rt267,rt114,rt114,rt114,rt528,rt114,rt114,rt114,rt528,rt114,(123283664,2179115),rt529,rt529,rt526,rt527],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt0,rt4,rt191,rt108,rt93,rt31,rt1,rt86,rt23,rt1,rt129,rt0,rt1,rt4,rt2,rt135,rt0,rt109,rt113,rt4,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 111776502440 3735469464 203858664 1255621 0 0 [rt0,rt2,rt1,rt1,rt2,rt11,rt7,rt3,rt3,rt3,(163259584,1612100),rt2,rt0,rt7,rt0,rt3,rt3,rt2,rt4,(122768511,2189009),(53807703,5162653),rt0,(217512974,1178491),(143766963,1846335),(150909429,1753176)] [rt535,rt535,rt535,rt535,rt535,rt535,(87271326,3128075),(87271326,3128075),(142819380,1860609),(142819380,1860609),(87271326,3128075),rt401,rt401,rt401,(110855075,2437872),rt401,rt401,rt401,(110855075,2437872),rt401,(109158482,2478336),(143767062,1846334),(143767062,1846334),(143766963,1846335),(150909429,1753176)],
quote90 0 126552603763 0 250671290 991188 0 0 [rt4,rt1,rt16,rt1,rt1,rt1,rt2,rt1,rt3,rt0,rt0,rt1,rt4,rt1,rt2,rt0,rt0,rt1,rt0,(142625597,1863528),(63502529,4354360),rt1,rt1,rt735,rt736] [rt210,rt210,rt210,rt210,rt210,rt210,rt536,rt536,(175505750,1488057),rt0,rt536,rt7,rt7,rt7,rt737,rt7,rt7,rt7,rt737,rt7,(128826157,2072668),rt738,rt738,rt735,rt736],
quote90 11901 107805351034 4700015852 183530169 1421576 0 0 [rt3,rt2,rt3,rt0,rt0,rt0,rt1,rt7,rt0,rt0,rt3,rt2,rt11,rt2,rt3,rt3,rt7,rt7,rt3,(116697810,2305602),(53898812,5153732),rt1,(215216802,1191461),(142249288,1869196),rt20] [rt537,rt537,rt537,rt537,rt537,rt537,(87459029,3121572),(87459029,3121572),(143126556,1855982),(143126556,1855982),(87459029,3121572),rt402,rt402,rt402,(111042778,2433395),rt402,rt402,rt402,(111042778,2433395),rt402,(109343312,2473928),(142249387,1869195),(142249387,1869195),(142249288,1869196),rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt4,rt0,rt0,rt93,rt31,rt0,rt2,rt23,rt0,rt129,rt1,rt1,rt1,rt1,rt135,rt0,rt109,rt113,rt1,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt2,rt0,rt1,rt0,rt2,rt31,rt0,rt0,rt23,rt2,rt129,rt2,rt2,rt2,rt0,rt135,rt0,rt109,rt113,rt16,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20]]
private theorem success : checkAll p_11_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227185645217272,35807069368541588,33820496474342124,46491737043556800,29493151178346468,41637963372788384,42916788357022520,49152957397354800⟩,⟨17227184889076860,30231559032916492,29295047310258568,39291742145847424,26303999383592460,35975402315282432,36666001076532640,43329724699971824⟩,⟨17227184301796028,26242973739765620,24015356913710740,32103430344631212,22378889825710288,30324065649549536,28622454874047896,35358039954708488⟩,⟨15721329711708178,24146277845601572,24015356237679156,30222482359083240,22378889149678704,28476349665648356,28622454198016312,33791624143639556⟩,⟨14063138106629212,23522402732217684,23093797056963520,29086379932889224,21630179028954312,27718072282277488,27570453194661048,32557439054701428⟩,⟨10435972645159896,23034572000002828,21964964036592744,28390882131226300,17397618849884760,26414725301033248,26204462601115392,31495897630243400⟩,⟨7719168652523488,18670770624809292,18670965502089744,26860506813925976,13670899640568364,24987075151703000,22507689939205868,29295044572437760⟩,⟨4982538934477479,16041363054782232,17646888360710556,24894251337200328,13670897672278920,22270135939481464,22507687970916424,27665444638593804⟩,⟨554762963644340,10047898217660632,15114018203131918,23123673408384688,8896735146581804,19022219668556124,19658346670448244,25920477007582656⟩,⟨554762843052072,8883096225409924,15114018082539650,22140893508006800,8896735025989536,17779828809071300,19658346549855976,25152117336421752⟩,⟨554762569753196,8883095952111048,15114017809240774,22140893234707924,8896734752690660,17779828535772424,19658346276557100,25152117063122876⟩,⟨1025543580,7689172890175442,8124181017658614,21133542816941968,8659343381522287,16506376884921852,16783523373637324,24364547380304312⟩,⟨922564776,7689172787196638,8124180914679810,15813352779311672,8246993642544496,16086509925050362,16371173634659532,24210689917165396⟩]
private theorem credit : claim92 p_11_9_8_0_0 mn introIndices startCap (flat92 51175795208882672) qs92 = true := by decide +kernel
private theorem amount : price p_11_9_8_0_0 lg 51175795208882672 ≤ 92730883807408434 := by decide +kernel
theorem cert : Cert p_11_9_8_0_0 vx1 92730883807408434 := approve _ lg mn tickets _ success 51175795208882672 qs92 credit amount
theorem total : totalFee p_11_9_8_0_0 92730883807408434 ≤ 96129342155262010 := by decide +kernel
end p_11_9_8_0_0_v
namespace p_11_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2561915536,0],
vx0,
![0,58324492804,20028009419,541653093],
![625158032468,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,188446864257,8423920656,1335658889],
![25419343807191,689304831738,156665656031,0],
vx0,
![45738640075370,264929708414,0,1648],
![0,170350309962,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380497284,55813553271,13372966950,223247593]
    | 3 => ![1438310386284,71800552193,20641795672,147044637]
    | 4 => vx33
    | 5 => vx19
    | 7 => ![1515229174706,101591001898,15854077806,477363166]
    | 9 => ![1515229228911,101591110358,23178658366,477363166]
    | 10 => vx18
    | 12 => ![2574939241173,116416761763,24710398386,324980355]
    | 13 => vx19
    | 15 => ![2191088207173,111872287019,22272690406,361700815]
    | 16 => ![2724143339173,126553399793,29468438828,262800603]
    | 17 => ![1894453503173,105607825933,18526901326,418124163]
    | 18 => vx18
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt2,rt2,rt0,rt720,rt2,rt132,rt1,rt0,rt184,rt3,(184670256,1412131),rt0,rt1,rt2,rt0,(167838539,1559795),rt0,(105923522,2555491),(42688004,6541485),rt4,rt727,rt251,rt252] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt111,rt111,rt111,rt520,rt111,rt111,rt111,rt520,rt111,(86600197,3153587),rt253,rt253,rt251,rt252],
quote90 11901 71799769135 6355025394 250671290 991188 179389238 1455883 [rt2,rt1,rt0,rt0,rt4,rt11,rt0,(162090286,1625457),rt0,rt11,rt0,rt96,rt0,rt11,rt11,rt2,rt1,rt1,rt2,(125838121,2130055),(55834012,4968999),rt0,rt1,(144534366,1834775),(151134808,1750602)] [rt538,rt538,rt538,rt538,rt538,rt538,(91445942,2983443),(91445942,2983443),rt2,rt2,(91445942,2983443),rt403,rt403,rt403,(115029692,2338306),rt403,rt403,rt403,(115029692,2338306),rt403,(113269208,2380294),(144534464,1834774),(144534464,1834774),(144534366,1834775),(151134808,1750602)],
quote90 11901 68395151855 6486015392 202924386 1260898 168075218 1557091 [rt2,rt2,rt3,rt2,rt0,rt1,rt1,rt277,rt2,rt3,rt482,rt2,rt3,rt2,rt0,rt3,rt0,(193455980,1339342),rt4,(115793759,2322965),(49203536,5658022),rt0,(214874855,1193393),rt522,rt523] [rt48,rt48,rt48,rt48,rt48,rt48,rt102,rt102,rt140,rt140,rt102,rt112,rt112,rt112,rt524,rt112,rt112,rt112,rt524,rt112,(99818111,2722305),rt525,rt525,rt522,rt523],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt1,rt0,rt2,rt1,rt3,rt7,rt31,rt2,rt7,rt23,rt11,rt0,rt11,rt2,rt0,rt0,rt135,rt0,rt109,rt113,rt1,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt0,rt2,rt4,rt0,rt3,rt190,rt133,rt1,rt0,rt23,rt0,rt129,rt1,rt2,rt2,rt1,rt135,rt1,(105325978,2569743),rt113,rt16,(210915539,1215758),rt254,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt255,rt255,rt254,rt20],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt0,rt0,rt4,rt163,rt1,rt134,rt1,rt3,rt23,rt2,rt129,rt16,rt0,rt0,rt1,rt2,rt1,(113123995,2383758),rt113,rt1,rt1,rt256,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt257,rt257,rt256,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt0,rt0,rt2,rt108,rt1,rt31,rt1,rt0,rt23,rt0,rt129,rt1,rt4,rt3,rt4,rt135,rt0,rt109,rt113,rt4,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 116415977459 3987099433 226700827 1126591 0 0 [rt1,rt0,rt0,rt0,rt2,rt2,rt2,rt3,rt0,rt17,rt2,rt7,rt17,rt17,rt3,rt2,rt0,rt3,rt3,(129589870,2059889),(60770457,4555324),rt2,rt2,rt526,rt527] [rt143,rt143,rt2,rt143,rt143,rt143,rt267,rt267,rt728,rt728,rt267,rt114,rt114,rt114,rt528,rt114,rt114,rt114,rt528,rt114,(123283664,2179115),rt529,rt529,rt526,rt527],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt1,rt1,rt1,rt0,rt93,rt31,rt2,rt0,rt23,rt0,rt129,rt2,rt2,rt4,rt3,rt135,rt1,rt109,rt113,rt4,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 111871505880 3730931782 204336536 1252921 0 0 [rt1,rt0,rt0,rt0,rt2,rt3,rt7,rt2,rt7,rt17,(163005437,1615003),rt1,rt1,rt3,rt1,rt0,rt1,rt2,rt2,(122911218,2186268),(53741761,5169110),rt0,(217566951,1178186),rt729,rt730] [rt209,rt209,rt209,rt209,rt209,rt209,rt530,rt530,(142597052,1863958),rt3,rt530,rt186,rt186,rt186,rt731,rt186,rt186,rt186,rt731,rt186,(109024705,2481527),rt732,rt732,rt729,rt730],
quote90 0 126552603763 0 202924386 1260898 0 0 [rt1,rt3,rt0,rt1,rt4,rt0,rt0,(204641874,1251197),rt0,rt4,(200624004,1279957),rt2,rt1,rt0,rt0,rt3,rt1,rt2,rt2,(142625597,1863528),(63502529,4354360),rt4,(225023685,1136065),rt735,rt736] [rt210,rt210,rt210,rt210,rt210,rt210,rt536,rt536,(175505750,1488057),(175505750,1488057),rt536,rt7,rt7,rt7,rt737,rt7,rt7,rt7,rt737,rt7,(128826157,2072668),rt738,rt738,rt735,rt736],
quote90 11901 105607021781 4789867611 169971501 1535430 0 0 [rt17,rt2,rt7,rt1,rt0,rt2,rt0,rt11,rt2,rt0,rt11,rt0,rt3,rt2,rt7,rt0,rt11,rt7,rt96,(112648783,2395092),(48310087,5764119),rt2,(213685305,1200112),(141237031,1884444),(150297951,1760161)] [rt539,rt539,rt539,rt539,rt539,rt539,(75945091,3617943),(75945091,3617943),(124284016,2159903),(124284016,2159903),(75945091,3617943),rt404,rt404,rt404,(99528841,2730693),rt404,rt404,rt404,(99528841,2730693),rt404,(98005591,2774862),(141237130,1884443),(141237130,1884443),(141237031,1884444),(150297951,1760161)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt3,rt4,rt0,rt0,rt93,rt31,rt0,rt0,rt23,rt4,rt129,rt16,rt16,rt4,rt2,rt135,rt0,rt109,rt113,rt4,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt3,rt2,rt2,rt0,rt0,rt31,rt0,rt86,rt23,rt1,rt129,rt0,rt1,rt1,rt2,rt135,rt2,rt109,rt113,rt1,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt13,rt13,rt13,rt59,rt13,rt13,rt13,rt59,rt13,rt13,rt33,rt33,rt25,rt20]]
private theorem success : checkAll p_11_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595637018930500,33175520742254820,31188947848055352,43860188417270032,26861602552059700,39006414746501624,40285239730735760,46521408771068032⟩,⟨14595634241042712,27600008384882344,26663496662224424,36660191497813280,23672448735558292,33343851667248288,34034450428498500,40698174051937680⟩,⟨14595633653761860,23611423091731444,21383806265676576,29471879696597052,19747339177676108,27692515001515364,25990904226013716,32726489306674320⟩,⟨13089778933615446,21514727067508832,21383805459586424,27590931580990508,19747338371585956,25844798887555616,25990903419923564,31160073365546820⟩,⟨11431587215905164,20890851841493168,20462246166239016,26454829042164720,18998628138229804,25086521391552976,24938902303936532,29925888163976912⟩,⟨7804421754462592,20403021109305692,19333413145895652,25759331240529148,14766067959187584,23783174410336076,23572911710418236,28864346739546248⟩,⟨5087617620845927,16039219593131534,16039414470412180,24228955782248416,11039348608890778,22355524120023740,19876138907528296,26663493540760192⟩,⟨2350987903071288,13409812023374936,15015337329303154,22262700305793184,11039346640871750,19638584908073020,19876136939509268,25033893607186656⟩,⟨5711962636,9737995384989136,12482467149670632,20492122354923388,7795941553864942,17533931226891438,17026795616986964,23288925954121384⟩,⟨3592003128,8543147906376071,12482465029711124,19509340455178264,7795939433905434,16339083748278374,17026793497027456,22520564283593236⟩,⟨3318736570,8543147633109513,12482464756444566,19509340181911704,7795939160638876,16339083475011816,17026793223760898,22520564010326680⟩,⟨1382093364,7318429203846410,7717230588743352,18501988970988212,7638075585227971,15114365045748714,15355304791877958,21732993534350616⟩,⟨912292664,7318428734045710,6836007080825035,14154434902578082,7274357296230384,14743129535857430,14110363464762758,21579135704389800⟩]
private theorem credit : claim92 p_11_9_9_0_0 mn introIndices startCap (flat92 48544246581718408) qs92 = true := by decide +kernel
private theorem amount : price p_11_9_9_0_0 lg 48544246581718408 ≤ 90099335180273242 := by decide +kernel
theorem cert : Cert p_11_9_9_0_0 vx1 90099335180273242 := approve _ lg mn tickets _ success 48544246581718408 qs92 credit amount
theorem total : totalFee p_11_9_9_0_0 90099335180273242 ≤ 93497793528126818 := by decide +kernel
end p_11_9_9_0_0_v
namespace p_15_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![0,0,0,1363705759],
![0,0,11044510445,0],
vx0,
![1053527076890,170772381823,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,10618355,0],
![28971907050328,787435086432,206047380541,290543604],
![0,376706261813,0,0],
![48024058226610,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![720380497283,55813530657,13372966951,223248274]
    | 3 => ![1434391224283,71749985565,20717756831,147183512]
    | 4 => ![1073790148761,68504106268,17013737163,181658714]
    | 5 => vx21
    | 7 => ![1515229173178,101591036182,15854077807,477363501]
    | 9 => ![1515229228910,101591183004,23178658367,477363501]
    | 10 => vx21
    | 12 => ![2517453540202,108633213898,25635908955,345853619]
    | 13 => vx21
    | 15 => ![2188595400172,110654960636,22257945867,384439959]
    | 16 => ![2774900955172,124369615444,28280353887,315646219]
    | 17 => ![2180733622246,109133140616,22177191807,385362679]
    | 18 => vx21
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt1,rt0,rt0,rt0,rt2,rt132,rt1,rt0,(112026836,2409925),rt0,rt0,rt0,rt2,rt1,(183220854,1424139),rt0,rt0,(74292250,3699728),(48358370,5758385),rt4,rt1,rt236,rt237] [rt22,rt22,rt22,rt22,rt22,rt22,rt268,rt268,rt22,rt22,rt268,rt115,rt115,rt115,(127742446,2093481),rt115,rt115,rt115,(127742446,2093481),rt115,(60016074,4614982),rt238,rt238,rt236,rt237],
quote90 11901 71749200679 6356970976 202924386 1260898 179223312 1457258 [rt2,rt0,rt0,rt2,rt0,rt7,rt1,rt2,rt2,rt2,(162415742,1621739),rt11,rt1,rt3,rt3,rt0,rt0,rt0,rt11,(94414961,2880579),(61432617,4502958),rt0,rt698,rt239,rt240] [rt79,rt79,rt79,rt79,rt79,rt79,(111320066,2426782),(111320066,2426782),rt79,rt79,(111320066,2426782),rt297,rt297,rt297,rt2,rt297,rt297,rt297,rt17,rt297,rt297,rt241,rt241,rt239,rt240],
quote90 11901 68503322130 6481853625 223864905 1142610 168452783 1552778 [rt3,rt1,rt0,rt0,rt2,(226585574,1127242),rt1,(136895438,1949843),rt2,rt2,(136967538,1948757),rt2,rt2,rt1,rt1,rt1,rt0,rt0,rt4,(84266963,3248774),(54829654,5062592),rt16,rt1,(162202139,1624179),(162913079,1616058)] [rt298,rt298,rt298,rt298,rt298,rt298,(93877818,2899188),(93877818,2899188),rt298,rt298,(93877818,2899188),rt299,rt299,rt299,(144836853,1830219),rt299,rt299,rt299,(144836853,1830219),rt299,rt299,(162202238,1624178),(162202238,1624178),(162202139,1624179),(162913079,1616058)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt2,rt0,rt2,rt17,rt3,rt31,rt3,rt7,rt116,rt3,rt0,rt3,rt2,rt0,rt3,rt2,rt1,rt120,rt136,rt2,rt1,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt1,rt3,rt4,rt2,rt2,rt1,rt133,rt0,rt405,rt116,rt1,rt0,rt0,rt0,rt0,rt2,rt406,rt1,(73694706,3732357),rt136,rt1,(241405703,1043527),rt242,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt243,rt243,rt242,rt21],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt2,rt2,rt0,rt163,rt0,rt134,rt4,rt0,rt116,rt0,rt2,rt4,rt0,rt0,(231237590,1100964),rt2,rt16,(93762049,2903199),rt136,rt4,rt706,rt244,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt245,rt245,rt244,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt0,rt0,rt1,rt108,rt2,rt31,(247439718,1009442),rt405,rt116,rt0,rt2,rt4,rt739,rt1,rt0,rt0,rt1,rt120,rt136,rt4,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 108632420905 4328442985 235191755 1078628 0 0 [rt1,rt0,rt0,rt0,rt0,rt2,rt1,rt2,rt1,rt3,rt2,rt17,rt2,rt11,rt7,rt0,rt1,rt1,rt3,(100494244,2702699),(65388203,4221569),rt0,rt4,(166258959,1577838),(164087465,1602643)] [rt3,rt3,rt3,rt3,rt3,rt3,(121769058,2208205),(121769058,2208205),(155417552,1701680),(155417552,1701680),(121769058,2208205),rt300,rt300,rt300,rt2,rt300,rt300,rt300,rt11,rt300,rt300,(166259058,1577837),(166259058,1577837),(166258959,1577838),(164087465,1602643)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt2,rt4,rt191,rt2,rt93,rt31,rt1,rt0,rt116,rt0,rt2,rt4,rt3,rt4,rt3,rt0,rt0,rt120,rt136,rt1,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 110654173760 3789075628 204201263 1253685 0 0 [rt2,rt0,rt0,rt2,rt0,rt3,rt7,rt2,rt17,rt11,(154452739,1712701),rt1,rt0,rt7,rt0,rt3,rt2,rt0,rt0,(91239549,2990593),(59366483,4666353),rt1,rt1,rt485,rt707] [rt118,rt118,rt118,rt118,rt118,rt118,(105862209,2556953),(105862209,2556953),rt118,rt118,(105862209,2556953),rt301,rt301,rt301,(156821243,1685646),rt301,rt301,rt301,(156821243,1685646),rt301,rt301,rt487,rt487,rt485,rt707],
quote90 0 124368834049 0 259452716 960323 0 0 [rt16,rt0,rt4,rt0,rt1,rt1,rt1,rt636,rt0,rt1,rt0,rt3,rt1,rt0,rt2,rt4,rt0,rt1,rt0,(107739298,2512184),(70102318,3928518),rt4,rt4,rt246,rt247] [rt81,rt81,rt81,rt81,rt81,rt81,(134221763,1990118),(134221763,1990118),rt81,rt81,(134221763,1990118),rt302,rt302,rt302,(185180798,1407901),rt302,rt302,rt302,rt3,rt302,rt302,rt248,rt248,rt246,rt247],
quote90 11901 109132352102 4645777671 202924386 1260898 0 0 [rt7,rt3,rt7,rt2,rt2,rt1,rt0,rt96,rt0,rt0,rt11,rt2,rt3,rt0,rt3,rt0,rt11,rt2,rt11,(91018305,2998258),(59222527,4677738),rt4,rt1,rt638,(163401681,1610477)] [rt207,rt207,rt207,rt207,rt207,rt207,(105481938,2566023),(105481938,2566023),rt3,(134629805,1983971),(105481938,2566023),rt303,rt303,rt303,(156440972,1689989),rt303,rt303,rt303,rt3,rt303,rt303,rt638,(163890074,1604898),rt638,(163401681,1610477)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt0,rt639,rt0,rt108,rt1,rt31,rt1,rt405,rt116,rt4,rt0,rt4,rt739,rt1,rt2,rt406,rt3,rt120,rt136,rt1,rt1,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt2,rt2,rt1,rt2,rt1,rt31,rt0,rt0,rt116,rt3,rt1,rt0,rt1,rt1,rt0,rt0,rt0,rt120,rt136,rt4,rt88,rt26,rt21] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21]]
private theorem success : checkAll p_15_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400517395500980,37980401118825304,35993828224625844,48665068793840520,31666482928630188,43811295123072104,45090120107306240,51326289147638528⟩,⟨19400515938284784,32404890082124420,31468378359466500,41465073195055360,28477330432800392,38148733364490368,38839332125740576,45503055749179760⟩,⟨19400515706502548,28416305144472140,26188688318417260,34276761749337732,24552221230416812,32497397054256056,30795786278754412,37531371359415016⟩,⟨17894658187310782,26319606321204168,26188684713281748,32395810834685832,24552217625281300,30649678141250956,30795782673618900,35964952619242148⟩,⟨16236463762544076,25695728388131560,25267122712877384,31259705588803088,23803504684868212,29891397938191364,29743778850574912,34730764710615300⟩,⟨12609297969812532,25207897324655768,24138289361245768,30564207455879192,19570944174537652,28588050625686148,28377787925768300,33669222954896308⟩,⟨9892489477401796,20844091449687080,20844286326968048,29033827638804276,16034419548722266,27100302401190696,24681010764084160,31468365397316056⟩,⟨7554359503203579,18214684171975156,19720584615020660,27067572454393640,15844218789472212,24443457056674888,24681009088109728,29838765755787116⟩,⟨8129695508,10638728486530060,17287338880996614,25296994086249312,9502782669947356,20351555656325868,21831667348312944,28093797685447360⟩,⟨7320332008,9333363216205266,17287338071633114,24314213497100200,9502781860583856,19020417057222672,21831666538949444,27325437325515216⟩,⟨7056794666,9333362952667924,17287337808095772,24314213233562856,9502781597046514,19020416793685328,21831666275412104,27325437061977872⟩,⟨5791642784,7995363115030714,9188046689164572,23306862694130736,9502780331894632,17655999294050262,18690821229416420,26537867257493140⟩,⟨5689077372,7995363012465302,9188046586599160,17183403909987090,9050267155983894,17195968897245824,18238308053505684,26384009794767612⟩]
private theorem credit : claim92 p_15_0_0_0_0 mn introIndices startCap (flat92 53349126197127832) qs92 = true := by decide +kernel
private theorem amount : price p_15_0_0_0_0 lg 53349126197127832 ≤ 99334622957670216 := by decide +kernel
theorem cert : Cert p_15_0_0_0_0 vx1 99334622957670216 := approve _ lg mn tickets _ success 53349126197127832 qs92 credit amount
theorem total : totalFee p_15_0_0_0_0 99334622957670216 ≤ 102771022459788692 := by decide +kernel
end p_15_0_0_0_0_v
namespace p_15_11_11_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![192097386656,75068293107,0,653851517],
vx0,
![0,66006590742,8633615643,0],
vx0,
![0,0,4657375729,0],
![587076523115,0,0,927777618],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![43288729487,325974294212,176635008280,657776071],
![27255233685399,551940956344,0,0],
vx32,
![44541578481406,415196339242,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![896041508370,80415554588,13192081316,558409469]
  | some i => match i.val with
    | 1 => ![720380381620,55813574723,13372966646,223247595]
    | 3 => ![1311152660190,70159787570,23106478218,151549540]
    | 4 => ![1009091812098,69952044612,18034726116,153025975]
    | 5 => ![1075275587937,87868406878,17846152238,488303189]
    | 7 => ![959179128937,84103922080,15896835236,517666709]
    | 9 => ![1234827760326,93981037124,20525110900,447948977]
    | 10 => ![834646798937,80345737176,13094769396,562987266]
    | 12 => ![1842250975937,103269330658,24645994198,385989497]
    | 13 => ![860211695937,80345737176,13094769396,562987266]
    | 15 => ![1558917548822,90071642437,25966737938,382921230]
    | 16 => ![2636408123937,130544534698,44058332318,206788018]
    | 17 => ![1252172224822,85288220722,16553316676,507778129]
    | 18 => ![899196283892,80345737176,13094769441,562987266]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt2,rt4,rt0,rt2,rt265,rt3,rt625,(217081725,1180927),(113389767,2377419),(69858339,3941847),rt1,(124918345,2147720),rt1,rt1,rt4,rt0,(113532698,2374010),rt0,(73051884,3767458),rt76,rt4,(210672417,1217131),rt461,rt20] [rt54,rt54,rt54,rt54,rt54,rt54,rt32,rt32,rt540,rt540,rt32,rt407,rt407,rt407,(76277894,3602152),rt407,rt407,rt407,(76277894,3602152),rt407,rt77,rt462,rt462,rt461,rt20],
quote90 11901 70158996926 6418152827 250358417 992955 174005520 1500486 [rt0,rt0,rt2,rt1,rt1,rt7,rt2,(160461593,1644062),rt3,rt2,(111550101,2421296),rt3,rt2,rt11,rt7,rt0,rt1,(156064899,1694285),rt11,(99719038,2725178),(40486159,6902997),rt2,rt1,(145912425,1814017),(150728802,1755240)] [rt541,rt541,rt541,rt541,rt541,rt541,(76456657,3593670),(76456657,3593670),(160180881,1647268),rt2,(76456657,3593670),rt408,rt408,rt408,(104853509,2581011),rt408,rt408,rt408,rt11,rt408,(82133364,3335818),(145912523,1814016),(145912523,1814016),(145912425,1814017),(150728802,1755240)],
quote90 11901 69951258513 6426145401 237298970 1066725 173323887 1506134 [rt1,rt0,rt1,rt1,rt0,(169819722,1537163),rt0,(125241094,2141521),rt1,(146460935,1805755),(90233166,3025460),rt2,(147788378,1788828),rt2,rt0,rt3,rt0,(134318249,1988664),(310155558,782113),(85823827,3185260),(34955123,8017836),rt4,(215503256,1189843),(142438622,1866344),(150113607,1762267)] [rt542,rt542,rt542,rt542,rt542,rt542,(61845988,4471016),(61845988,4471016),(129570730,2060178),(129570730,2060178),(61845988,4471016),rt409,rt409,rt409,(90242840,3025125),rt409,rt409,rt409,(90242840,3025125),rt409,(70912674,3884269),(142438721,1866343),(142438721,1866343),(142438622,1866344),(150113607,1762267)],
quote90 11901 87867625554 5621298728 144332290 1837819 0 0 [rt1,rt0,rt4,rt0,rt2,rt7,rt3,(123931550,2166672),rt2,rt3,(89440574,3052920),rt7,(146898722,1799160),rt3,rt2,rt1,rt1,rt3,rt2,(85307185,3206337),(34749472,8066652),rt2,(215307842,1190947),(142309462,1868290),(150090733,1762528)] [rt543,rt543,rt543,rt543,rt543,rt543,(61302744,4513229),(61302744,4513229),(128432605,2080226),(128432605,2080226),(61302744,4513229),rt410,rt410,rt410,(89699596,3043946),rt410,rt410,rt410,(89699596,3043946),rt410,(70495475,3907050),(142309560,1868288),(142309560,1868288),(142309462,1868290),(150090733,1762528)],
quote90 11901 84103138492 5667394563 128748873 2074152 0 0 [rt1,rt2,rt3,rt4,rt2,(149918585,1764495),(223899038,1142418),(110394631,2448854),rt0,(131875887,2025454),(81247458,3371960),rt0,(137702235,1937690),rt1,rt2,rt2,rt0,(125151404,2143244),rt0,(79966592,3427125),(32623630,8600947),rt16,rt1,(140974313,1888402),(149854284,1765229)] [rt544,rt544,rt544,rt544,rt544,rt544,(55687166,4981958),(55687166,4981958),(116667662,2306181),(116667662,2306181),(55687166,4981958),rt411,rt411,rt411,(84084019,3256238),rt411,rt411,rt411,(84084019,3256238),rt411,(66182828,4170691),(140974412,1888400),(140974412,1888400),(140974313,1888402),(149854284,1765229)],
quote90 11901 93980248038 5351243182 165748689 1583667 0 0 [rt2,rt0,rt0,rt0,rt1,(193002146,1343102),rt0,(142535433,1864886),rt4,rt3,(100700431,2696720),rt0,(159537519,1654617),rt1,rt2,rt2,(228487142,1116500),(144996518,1827814),rt1,(92646799,2941838),(37671031,7428746),rt4,rt1,(144144365,1840650),(150415686,1758816)] [rt545,rt545,rt545,rt545,rt545,rt545,(69020272,3994027),(69020272,3994027),(144601248,1833768),(144601248,1833768),(69020272,3994027),rt412,rt412,rt412,(97417124,2791926),rt412,rt412,rt412,(97417124,2791926),rt412,(76422376,3595296),(144144464,1840649),(144144464,1840649),(144144365,1840650),(150415686,1758816)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt1,rt1,rt1,rt0,rt0,rt675,rt0,rt159,rt1,(117610992,2288063),(72458995,3799832),rt2,(127837490,2091656),rt16,rt304,rt4,rt0,(116185779,2315436),rt1,rt105,(30343316,9256379),rt4,rt1,rt25,rt463] [rt19,rt19,rt19,rt19,rt19,rt19,rt546,rt546,rt740,rt740,rt546,rt8,rt8,rt8,(78060388,3517573),rt8,rt8,rt8,(78060388,3517573),rt8,(61556805,4493137),rt33,rt33,rt25,rt463],
quote90 11901 103268548125 4563672649 202924386 1260898 0 0 [rt3,rt0,rt1,rt2,rt0,rt7,rt1,rt2,rt0,rt3,(143567276,1849343),rt11,rt3,rt7,rt96,rt2,rt2,rt2,rt7,rt11,(48793553,5706707),rt1,rt1,(146966888,1798212),(151652801,1744685)] [rt2,rt2,rt2,rt2,rt2,rt2,(98401291,2763388),(98401291,2763388),rt1,rt1,(98401291,2763388),rt413,rt413,rt413,(126798143,2111617),rt413,rt413,rt413,(126798143,2111617),rt413,(98986387,2746422),(146966986,1798211),(146966986,1798211),(146966888,1798212),(151652801,1744685)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt2,rt0,rt3,rt1,rt273,rt451,rt232,rt159,(230769489,1103608),(120539389,2231821),(74263152,3701317),rt4,(129862594,2055781),rt1,rt0,rt4,rt2,(118026305,2280087),rt0,rt105,(30811435,9114469),rt4,rt1,rt25,rt464] [rt19,rt19,rt19,rt19,rt19,rt19,rt547,rt547,rt741,rt741,rt547,rt8,rt8,rt8,(79296961,3458899),rt8,rt8,rt8,(79296961,3458899),rt8,(62506467,4424504),rt33,rt33,rt25,rt464],
quote90 11901 90070685530 4772211744 209250675 1225163 0 0 [rt1,rt0,rt0,rt0,rt1,rt0,rt2,rt0,rt17,rt11,(123571977,2173578),rt3,(185210031,1407659),rt7,rt1,rt11,rt0,(168329117,1554191),rt1,(107555366,2516571),(43605437,6400409),rt0,(223722957,1143412),(147871507,1787879),rt20] [rt7,rt7,rt7,rt7,rt7,rt7,(84696474,3231252),(84696474,3231252),rt0,(177443749,1472001),(84696474,3231252),rt414,rt414,rt414,(113093326,2384489),rt414,rt414,rt414,(113093326,2384489),rt414,(88461373,3086845),(147871605,1787878),(147871605,1787878),(147871507,1787879),rt20],
quote90 0 130543750966 0 250671290 991188 0 0 [rt1,rt4,rt16,rt2,rt4,rt0,rt0,rt1,rt0,rt1,rt3,rt2,rt0,rt1,rt0,rt4,rt0,rt1,rt0,(157121377,1682217),(63335359,4366133),rt0,rt1,(160263010,1646330),(153270229,1726209)] [rt1,rt1,rt1,rt1,rt1,rt1,(136814619,1951061),(136814619,1951061),rt4,rt4,(136814619,1951061),rt415,rt415,rt415,(165211471,1589804),rt415,rt415,rt415,(165211471,1589804),rt415,(128487024,2079181),(160263108,1646329),(160263108,1646329),(160263010,1646330),(153270229,1726209)],
quote90 11901 85287439083 5620384809 151865217 1742258 0 0 [rt7,rt2,rt2,rt1,rt0,rt3,rt0,(114953527,2340123),rt0,(165437525,1587221),(101924459,2661227),rt1,rt11,rt2,rt11,rt2,rt2,(146245220,1809004),rt7,(81765170,3350839),(37988625,7366775),rt1,(213968116,1198515),(141423958,1881629),(150451011,1758413)] [rt548,rt548,rt548,rt548,rt548,rt548,rt259,rt259,(146358896,1807292),(146358896,1807292),rt259,rt416,rt416,rt416,(98256075,2767599),rt416,rt416,rt416,(98256075,2767599),rt416,(77066673,3564725),(141424057,1881627),(141424057,1881627),(141423958,1881629),(150451011,1758413)],
quote90 11901 80344931026 6026267517 120135427 2239580 0 0 [rt0,rt1,rt2,rt450,rt273,(140543337,1894894),rt232,rt159,rt1,(125005001,2146056),(77014372,3567206),rt4,(132950743,2009263),rt1,rt304,rt16,rt0,(120832986,2226183),rt0,rt105,(31525285,8905290),rt1,rt101,rt25,(149732119,1766625)] [rt19,rt19,rt19,rt19,rt19,rt19,(52785801,5262709),(52785801,5262709),(110589142,2444215),(110589142,2444215),(52785801,5262709),rt8,rt8,rt8,(81182653,3374604),rt8,rt8,rt8,(81182653,3374604),rt8,(63954639,4322522),rt33,rt33,rt25,(149732119,1766625)],
quote90 11901 80414764015 6023580756 120274025 2236918 0 0 [rt2,rt0,rt4,rt0,rt2,(140050248,1902321),rt0,(91611615,2977703),rt2,(124643628,2152996),(76791734,3577770),rt2,(132700839,2013028),rt2,rt1,rt1,rt0,(120605859,2230545),rt1,(72556307,3794519),(31467518,8921808),rt4,(210484971,1218190),(139121742,1916308),(149725694,1766698)] [rt549,rt549,rt549,rt549,rt549,rt549,(52633204,5277650),(52633204,5277650),(110269443,2451840),(110269443,2451840),(52633204,5277650),rt417,rt417,rt417,(81030056,3380829),rt417,rt417,rt417,(81030056,3380829),rt417,(63837448,4330775),(139121841,1916306),(139121841,1916306),(139121742,1916308),(149725694,1766698)]]
private theorem success : checkAll p_15_11_11_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353938489139399,26933822212463716,24947249318264252,37618489887478928,20619904022268596,32764716216710516,34043541200944656,40279710241276928⟩,⟨8353936896746725,21358311040586352,20421799317928440,30418494153517288,17430751391262332,27102154322952304,27792753084202512,34456476707641696⟩,⟨8353936153739559,17651600327838676,15142108765654272,23230182196574744,13505641677653824,21450817501493068,19749206725991412,26484791806652020⟩,⟨8353935916772855,15489352608523340,15142108528687568,21349234650091652,13505641440687120,19603101956656776,19749206489024708,24918376434647968⟩,⟨8353935759939003,14979679830850168,14387866970529858,20247402951631292,13137662317859392,18868433971898308,18722076174386588,23686639738615808⟩,⟨5645876784559554,14979677499361498,13633623237717330,19588935230044984,11287521134271916,18369873417198336,17461150460432700,22636230089333288⟩,⟨26678775864,14508333682327784,11351407821534508,18272002305997672,9744539373800522,17533902657228390,14674702128837198,20677206169169920⟩,⟨25207815440,11024985774617134,9890792315651548,16610412881891070,9046704589906866,15663727717286448,14674700657876774,19236044054493248⟩,⟨20130078824,8481954168742172,6273340371850145,12760358284848468,6818648951223735,14050090277552682,12465161260738780,17939219300350732⟩,⟨10375510312,7441216311270182,6273330617281633,11964395412120652,6818639196655223,13033882712693940,12465151506170268,17267545982639650⟩,⟨10012220304,7441215947980174,6273330253991625,11964395048830644,5651286035883266,13033882349403932,12465151142880260,17267545619349642⟩,⟨7676591892,6374467306875697,5694115953250568,11148540767088948,5651283700254854,11805014671286844,11345391976913530,16579088131500096⟩,⟨4042328292,6374463672612097,4774077502541542,11148537132825348,5042671520151566,11546413543479854,9816744980364818,16320487003693108⟩]
private theorem credit : claim92 p_15_11_11_0_0 mn introIndices startCap (flat92 42302550286972144) qs92 = true := by decide +kernel
private theorem amount : price p_15_11_11_0_0 lg 42302550286972144 ≤ 78738120269101960 := by decide +kernel
theorem cert : Cert p_15_11_11_0_0 vx1 78738120269101960 := approve _ lg mn tickets _ success 42302550286972144 qs92 credit amount
theorem total : totalFee p_15_11_11_0_0 78738120269101960 ≤ 82136578616955536 := by decide +kernel
end p_15_11_11_0_0_v
namespace p_15_11_1_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![0,127645609781,3205529007,1213378495],
vx0,
vx0,
![840461930408,0,8856108507,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,167909128072,1114408632,0],
![27414276296836,936350031026,191613104498,439918469],
vx0,
![47247906351646,0,0,0],
![0,156647488343,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![720380592707,55813567000,13372967094,223247314]
    | 3 => ![1385420452707,71118087625,21666955534,148918389]
    | 4 => ![1046538768101,69765154771,17443784354,176746314]
    | 5 => ![1200642190828,92830054393,14775211716,497176258]
    | 7 => vx22
    | 9 => ![1313785802968,94138886190,16185217964,480329714]
    | 10 => vx22
    | 12 => ![2035544384746,102709876872,25179836766,377583674]
    | 13 => vx22
    | 15 => ![1774920076072,104234040372,21833714144,415806474]
    | 16 => ![2374663354746,123214713954,29405967644,329308774]
    | 17 => ![1514458359746,96039507000,17571607406,464493094]
    | 18 => vx22
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt0,rt0,rt3,rt722,(208428304,1229808),rt626,rt1,rt3,rt627,rt0,rt0,rt1,rt0,rt4,rt0,rt2,rt1,(73589124,3738122),(39475491,7084544),rt4,(227551793,1121784),(150402210,1758970),(156452175,1689861)] [rt67,rt67,rt67,rt67,rt67,rt67,rt160,rt160,rt233,rt233,rt160,rt110,rt110,rt110,(104277621,2594746),rt110,rt110,rt110,(104277621,2594746),rt110,(59438531,4660656),(150402309,1758969),(150402309,1758969),(150402210,1758970),(156452175,1689861)],
quote90 11901 71117306225 6381282623 202924386 1260898 177149934 1474435 [rt3,rt0,rt1,rt1,rt2,rt11,rt2,(160363844,1645178),rt2,rt3,(139761008,1906678),rt11,rt0,rt2,rt96,rt2,rt1,rt1,rt7,(96312381,2823960),(51653032,5383351),rt0,(236146600,1073234),(156083024,1694078),(157806635,1674389)] [rt644,rt644,rt644,rt3,rt644,rt644,(95792468,2839036),(95792468,2839036),(148545866,1780175),(148545866,1780175),(95792468,2839036),rt305,rt305,rt305,rt11,rt305,rt305,rt305,(136445555,1956620),rt305,rt305,(156083123,1694077),(156083123,1694077),(156083024,1694078),(157806635,1674389)],
quote90 11901 69764371223 6433335743 229523414 1110647 172710670 1511214 [rt1,rt0,rt0,rt1,rt2,rt1,rt0,(131036263,2038102),rt0,rt0,(115845588,2321969),rt1,rt0,rt0,rt0,rt0,rt2,(178689267,1461682),rt4,(84742047,3229393),(45447775,6135565),rt4,rt1,(153190441,1727120),(157116448,1682273)] [rt550,rt550,rt550,rt550,rt550,rt550,(79400792,3453972),(79400792,3453972),(123127211,2182120),(123127211,2182120),(79400792,3453972),rt306,rt306,rt306,(120053880,2241146),rt306,rt306,rt306,(120053880,2241146),rt306,rt306,(153190540,1727119),(153190540,1727119),(153190441,1727120),(157116448,1682273)],
quote90 11901 92829209769 5424209897 135552330 1970075 0 0 [rt2,rt1,rt0,rt2,rt0,rt7,rt17,(102605578,2641477),rt7,rt7,(92661550,2941327),rt11,(170585876,1528818),rt3,rt1,rt0,(181330027,1439804),(155037876,1706017),rt3,(73525558,3741593),(39432287,7092304),rt0,rt1,(150386318,1759152),(156447369,1689916)] [rt551,rt551,rt551,rt551,rt551,rt551,(63510407,4353806),(63510407,4353806),rt17,(98485911,2760935),(63510407,4353806),rt307,rt307,rt307,(104163495,2597468),rt307,rt307,rt307,(104163495,2597468),rt307,rt307,(150386417,1759151),(150386417,1759151),(150386318,1759152),(156447369,1689916)],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt0,rt1,(251300503,988976),rt0,rt3,rt121,rt97,rt1,rt104,rt98,rt2,(167718630,1561164),rt1,rt2,rt0,rt0,(152431964,1735784),rt1,rt645,rt646,rt1,rt258,rt94,rt83] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt260,rt8,rt8,rt8,rt260,rt8,rt8,rt95,rt95,rt94,rt83],
quote90 11901 94138102570 5344929128 148488164 1780835 0 0 [rt1,rt4,rt0,rt3,rt1,rt0,rt1,(112397286,2401090),(312753901,772981),(163362862,1610920),(100646279,2698291),rt0,(179548456,1454564),rt4,rt0,rt0,(190857094,1360874),(163183564,1612968),rt4,(77388588,3549450),(41504059,6732266),rt4,(228988896,1113666),(151352076,1748120),(156677804,1687284)] [rt552,rt552,rt552,rt552,rt552,rt552,(68983156,3996338),(68983156,3996338),(106972531,2530472),(106972531,2530472),(68983156,3996338),rt308,rt308,rt308,(109636244,2466942),rt308,rt308,rt308,(109636244,2466942),rt308,rt308,(151352175,1748119),(151352175,1748119),(151352076,1748120),(156677804,1687284)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt0,rt0,rt1,rt2,rt121,rt97,rt4,rt104,rt98,rt1,rt2,rt4,(231454085,1099741),rt0,(178282195,1465055),(152431964,1735784),rt0,rt645,rt646,rt4,rt258,rt94,rt83] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt260,rt8,rt8,rt8,rt260,rt8,rt8,rt95,rt95,rt94,rt83],
quote90 11901 102709085939 4588207553 231007602 1102263 0 0 [rt0,rt0,rt0,rt1,rt2,rt11,rt0,(174859915,1493408),rt3,rt3,(151581950,1745494),rt2,rt7,rt3,rt7,rt1,rt0,rt2,rt7,(102031379,2658127),(54720174,5073311),rt0,(238309744,1061015),(157512774,1677746),(158147781,1670492)] [rt3,rt3,rt3,rt3,rt3,rt3,(103894564,2604100),(103894564,2604100),rt3,rt2,(103894564,2604100),rt309,rt309,rt309,rt7,rt309,rt309,rt309,(144547652,1834575),rt309,rt309,(157512872,1677745),(157512872,1677745),(157512774,1677746),(158147781,1670492)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt4,rt0,rt4,rt1,rt107,rt121,rt97,rt4,rt104,rt98,rt4,rt2,rt4,rt1,rt4,rt3,rt2,rt2,rt645,rt646,rt1,rt258,rt94,rt83] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt260,rt8,rt8,rt8,rt260,rt8,rt8,rt95,rt95,rt94,rt83],
quote90 11901 104233257291 4095760035 200309228 1282564 0 0 [rt0,rt1,rt2,rt2,rt0,rt0,rt2,(151622952,1745026),rt11,rt11,(133189276,2005670),rt1,rt1,rt7,rt0,rt2,rt0,rt2,rt0,(92863920,2934316),(49947886,5569631),rt3,(234842260,1080602),(155220909,1703926),rt83] [rt553,rt553,rt553,rt553,rt553,rt553,(91288190,2988908),(91288190,2988908),(141561060,1879563),rt11,(91288190,2988908),rt418,rt418,rt418,(131941277,2024469),rt418,rt418,rt418,(131941277,2024469),rt418,(75206891,3652971),(155221008,1703925),(155221008,1703925),(155220909,1703926),rt83],
quote90 0 123213924811 0 250671290 991188 0 0 [rt1,rt0,rt4,rt0,rt4,rt1,rt0,(204208048,1253647),rt0,rt1,rt2,rt1,rt2,rt2,rt0,rt4,rt0,rt0,rt0,(113609820,2372171),(60929779,4542724),rt4,(242689155,1036277),(160407384,1644681),(158838451,1662603)] [rt554,rt554,rt554,rt554,rt554,rt554,(120297726,2236463),(120297726,2236463),(186546295,1396588),(186546295,1396588),(120297726,2236463),rt310,rt310,rt310,(160950814,1638473),rt310,rt310,rt310,(160950814,1638473),rt310,rt310,(160407483,1644680),(160407483,1644680),(160407384,1644681),(158838451,1662603)],
quote90 11901 96038713924 5180950654 161207334 1635543 0 0 [rt11,rt11,rt3,rt0,rt0,(201972420,1268785),rt2,(122024991,2203289),rt1,rt0,(114808061,2343592),rt0,rt2,rt1,rt17,rt0,rt7,rt7,rt3,(81186916,3374430),(45178571,6173683),rt0,rt1,rt742,(157086506,1682615)] [rt555,rt555,rt555,rt555,rt555,rt555,(78689669,3487714),(78689669,3487714),(122024470,2203299),(122024470,2203299),(78689669,3487714),rt165,rt165,rt165,(119342757,2254804),rt165,rt165,rt165,(119342757,2254804),rt165,(68025700,4055950),rt742,rt742,rt742,(157086506,1682615)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt1,rt1,rt3,rt107,rt121,rt97,rt1,rt104,rt98,rt4,(167718630,1561164),rt1,(231454085,1099741),rt4,rt0,rt2,rt0,rt645,rt646,rt4,rt258,rt94,rt83] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt260,rt8,rt8,rt8,rt260,rt8,rt8,rt95,rt95,rt94,rt83],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt1,rt2,rt0,rt2,rt0,rt97,rt2,rt3,rt98,rt1,rt2,rt3,rt1,rt4,rt2,(152431964,1735784),rt2,rt645,rt646,rt4,rt258,rt94,rt83] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt260,rt8,rt8,rt8,rt260,rt8,rt8,rt95,rt95,rt94,rt83]]
private theorem success : checkAll p_15_11_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228556266406812,29808439989731136,27821867095531672,40493107664746352,23494521799536016,35639333993977936,36918158978212072,43154328018544344⟩,⟨11228554257123308,24232928400962944,23296416678305020,33293111513893872,20305368751638916,29976771683328888,30667370444579092,37331094068018288⟩,⟨11228553895376946,20526218069476064,18016726507291664,26104799938212136,16380259419291212,24325435243130456,22623824467628824,29359409548289416⟩,⟨11228553737894572,18363970429645064,18016726349809288,24223852471213368,16380259261808838,22477719777778492,22623824310146448,27792994255769692⟩,⟨10843143202594586,17854297641975256,17262484781654944,23122020762756380,15984750816950942,21743051783023396,21596693985511692,26561257549740868⟩,⟨8068645514267175,17854297502774484,15718584573397342,22463555233457968,12676654967371026,21244493420611328,20326594026501192,25510850092746252⟩,⟨4289888918547193,14934091436314634,13532882739495248,21146619493397784,9354694049385376,20004499074413100,17056654674221720,23551823356570016⟩,⟨1996493632861150,12378488167521722,12451629563126908,19318610568842832,9354691851291872,17447550681499422,17056652476128216,21992375064579372⟩,⟨9230278792,9179560148922694,10360601740107948,17930585451612802,6550192020887787,15657382675896956,14524787026870678,20477097224192808⟩,⟨8336749036,8053233989301662,10360600846578192,17001752200843188,6550191127358031,14539935076231106,14524786133340922,19746751521175672⟩,⟨8117927632,8053233770480258,10360600627756788,17001751982021784,6550190908536627,14539934857409702,14524785914519518,19746751302354268⟩,⟨5849372166,6898748104181234,6732485413010429,16049696547295462,6550188639981161,13394549715064740,13282668203619426,18998145604074240⟩,⟨3701760896,6898745956569964,5772521140965860,12671263395774926,6046104929597456,13085223681220924,11818622368802420,18857741120425888⟩]
private theorem credit : claim92 p_15_11_1_0_0 mn introIndices startCap (flat92 45177168488718224) qs92 = true := by decide +kernel
private theorem amount : price p_15_11_1_0_0 lg 45177168488718224 ≤ 86761718677680927 := by decide +kernel
theorem cert : Cert p_15_11_1_0_0 vx1 86761718677680927 := approve _ lg mn tickets _ success 45177168488718224 qs92 credit amount
theorem total : totalFee p_15_11_1_0_0 86761718677680927 ≤ 90160177025534503 := by decide +kernel
end p_15_11_1_0_0_v
namespace p_15_11_8_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![0,0,2602217338,0],
vx0,
![0,0,0,1213378495],
![294650848796,83282467629,9459410826,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326117195344,7148796837,620844068],
![26230356252058,547244671682,169486211443,43106651],
![21795603681242,0,0,0],
![0,431907922567,0,1648],
![23770852233506,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx35
  | some i => match i.val with
    | 1 => ![720380592706,55813531813,13372967094,223247684]
    | 3 => ![1301230155706,69078160550,23298805006,154519344]
    | 4 => ![1048627922113,69665670846,17410815816,162424084]
    | 5 => ![1196847644745,92795812314,14868166996,498793462]
    | 7 => vx35
    | 9 => ![1304777344354,94006854834,16680363824,467822264]
    | 10 => vx35
    | 12 => ![1873902765745,104814856087,26236254806,325308556]
    | 13 => ![1164446070480,92503960328,14324132604,512602741]
    | 15 => ![1949617587599,102709876872,21177942004,400073884]
    | 16 => ![2268721020356,119479531926,31885758731,260773824]
    | 17 => ![1731493223340,98159499912,20079606402,416618604]
    | 18 => ![1164446070480,92503960328,14324132604,512602741]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt1,rt1,rt0,rt722,rt2,rt626,rt0,(150672808,1755879),rt627,rt0,(127536791,2097431),rt2,rt0,rt4,rt0,(115912488,2320684),rt1,(73589098,3738124),(30374523,9246919),rt4,(210875612,1215984),(139379940,1912418),rt678] [rt67,rt67,rt67,rt67,rt67,rt67,rt160,rt160,rt233,rt233,rt160,rt110,rt110,rt110,rt679,rt110,rt110,rt110,rt679,rt110,(61620113,4488131),(139380039,1912417),(139380039,1912417),(139379940,1912418),rt678],
quote90 11901 69077374201 6459767419 202924386 1260898 170456489 1529890 [rt2,rt2,rt1,rt2,rt1,rt3,rt0,rt3,rt1,rt2,(133819574,1996176),rt3,(173548338,1504274),rt3,rt7,rt1,rt0,(157730325,1675261),rt2,(100783176,2694321),(41010459,6814426),rt0,rt0,(146178459,1810010),rt680] [rt224,rt224,rt224,rt224,rt224,rt224,rt455,rt455,(142230976,1869472),(142230976,1869472),rt455,rt178,rt178,rt178,rt11,rt178,rt178,rt178,(105972439,2554324),rt178,(83196999,3292425),(146178558,1810008),(146178558,1810008),(146178459,1810010),rt680],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt0,rt0,rt0,rt3,rt0,(216508680,1184164),rt0,(130807314,2041551),rt0,rt0,(115993024,2319138),rt2,(153538656,1723143),rt2,rt2,rt2,rt1,(139544420,1909941),rt1,(84651697,3233079),(36385061,7696129),rt4,rt1,(142145590,1870758),rt681] [rt199,rt199,rt199,rt199,rt199,rt199,rt456,rt456,rt682,rt682,rt456,rt179,rt179,rt179,rt683,rt179,rt179,rt179,rt683,rt179,(73813558,3725867),(142145688,1870757),(142145688,1870757),(142145590,1870758),rt681],
quote90 11901 92795023979 5425567858 136405131 1957229 0 0 [rt1,rt3,rt2,rt3,rt2,rt2,rt17,(103251101,2622759),rt11,rt17,(92393747,2950605),rt2,(127049291,2106794),rt3,rt1,rt0,rt2,(115469420,2329194),rt3,(73780205,3727688),(30261833,9281081),rt0,rt1,(139427716,1911699),rt684] [rt200,rt200,rt200,rt200,rt200,rt200,rt457,rt457,rt685,rt685,rt457,rt180,rt180,rt180,rt686,rt180,rt180,rt180,rt686,rt180,(61391502,4506210),(139427815,1911697),(139427815,1911697),(139427716,1911699),rt684],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt0,rt2,rt2,rt4,rt1,rt107,rt121,rt97,rt0,rt104,rt98,rt3,rt99,rt3,rt0,rt2,rt0,rt100,rt0,rt105,rt76,rt1,rt101,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 94006061759 5350210654 153030786 1728944 0 0 [rt0,rt3,rt1,rt2,rt1,rt2,rt2,(115835798,2322157),rt1,(162330965,1622708),(100010538,2716725),rt1,(135598873,1969374),rt4,rt3,rt0,(194202610,1333157),(123239753,2179959),(284574114,872027),(78745126,3485083),(32238137,8704744),rt0,(212825820,1204967),(140668947,1893001),rt687] [rt201,rt201,rt201,rt201,rt201,rt201,rt458,rt458,rt688,rt688,rt458,rt181,rt181,rt181,rt689,rt181,rt181,rt181,rt689,rt181,(65400786,4220683),(140669046,1893000),(140669046,1893000),(140668947,1893001),rt687],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt3,rt3,rt1,rt107,rt0,rt97,rt4,rt104,rt98,rt0,rt99,rt4,rt304,rt2,rt0,rt100,rt1,rt105,rt76,rt4,rt101,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 104814059472 4495895107 202924386 1260898 0 0 [rt0,rt0,rt1,rt1,rt1,rt2,rt1,rt0,rt2,rt17,(140174631,1900448),rt3,rt11,rt7,rt3,rt0,rt3,(164213489,1601204),rt7,(104925650,2579291),(42659385,6545885),rt0,rt0,(147214078,1795389),(150970522,1752479)] [rt556,rt556,rt556,rt556,rt556,rt556,(96075965,2830816),(96075965,2830816),(148985487,1775154),rt2,(96075965,2830816),rt419,rt419,rt419,rt11,rt419,rt419,rt419,(110328207,2450438),rt419,(86542138,3155955),(147214176,1795387),(147214176,1795387),(147214078,1795389),(150970522,1752479)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt4,rt3,rt4,rt1,rt107,rt121,rt97,rt1,rt104,rt98,rt4,rt99,rt4,rt0,rt16,rt2,rt100,rt0,rt105,rt76,rt4,rt1,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 102709085939 4168559547 194292974 1332408 0 0 [rt1,rt2,rt2,rt1,rt2,rt2,rt2,(147068982,1797046),rt11,rt3,(145517965,1819959),rt0,rt0,rt11,rt0,rt7,rt2,rt2,rt1,(91067259,2996562),(44045803,6334078),rt3,rt1,(143749480,1846598),(151124727,1750717)] [rt3,rt3,rt3,rt3,rt3,rt3,(99738297,2724619),(99738297,2724619),rt7,rt3,(99738297,2724619),rt182,rt182,rt182,(113990539,2363090),rt182,rt182,rt182,(113990539,2363090),rt182,(89354733,3055894),(143749579,1846597),(143749579,1846597),(143749480,1846598),(151124727,1750717)],
quote90 3467 119478740150 30012800 250671290 991188 0 0 [rt4,rt0,rt4,rt2,rt16,rt0,rt2,(221428822,1156371),rt1,rt2,(168037615,1557520),rt4,rt3,rt2,rt0,rt1,rt7,rt0,rt0,(120403744,2234426),(49888904,5576635),rt4,rt1,(151083601,1751187),(151774632,1743293)] [rt557,rt557,rt557,rt557,rt557,rt557,rt7,rt7,(178599835,1462423),(178599835,1462423),rt7,rt420,rt420,rt420,(129425551,2062365),rt420,rt420,rt420,(129425551,2062365),rt420,(101208501,2681988),(151083700,1751186),(151083700,1751186),(151083601,1751187),(151774632,1743293)],
quote90 11901 98158711373 5094300531 184216503 1415890 0 0 [rt7,rt11,rt3,rt0,rt0,rt1,rt3,rt7,rt3,rt1,rt3,rt0,rt7,rt0,rt7,rt3,rt96,rt7,rt11,(88058121,3100816),(40051729,6981034),rt3,(216348351,1185070),(142997195,1857930),rt20] [rt7,rt7,rt7,rt7,rt7,rt7,(89187636,3061683),(89187636,3061683),(138303721,1928630),rt3,(89187636,3061683),rt421,rt421,rt421,(103439878,2617285),rt421,rt421,rt421,(103439878,2617285),rt421,(81252045,3371773),(142997294,1857929),(142997294,1857929),(142997195,1857930),rt20],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt1,rt4,rt723,rt2,rt121,rt97,rt1,rt104,rt98,rt1,rt99,rt1,rt304,rt1,rt743,rt100,rt1,rt105,rt76,rt16,rt1,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt0,rt1,rt3,rt3,rt107,rt121,rt97,rt3,rt104,rt98,rt0,rt99,rt2,rt1,rt1,rt0,rt100,rt3,rt105,rt76,rt4,rt101,rt25,rt20] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20]]
private theorem success : checkAll p_15_11_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707764214101920,32287647937426240,30301075043226772,42972315612441456,25973729747231116,38118541941673040,39397366925907176,45633535966239456⟩,⟨13707763978754916,26712138122594556,25775626399936636,35772321235525484,22784578473270528,32455981404960496,33146580166210704,39810303789649904⟩,⟨13707763659970888,23005427834070012,20495936271885608,28584009702806076,18859469183885156,26804645007724392,25103034232222760,31838619312883360⟩,⟨13707762884095804,20843179575846296,20495935496010524,26703061617414604,18859468408010072,24956928923979720,25103033456347676,30272203401970928⟩,⟨13322352349281258,20333506788661928,19741693928341616,25601229909443052,18463959963637612,24222260929710060,24075903132198360,29040466696427556⟩,⟨8694148728023600,20333506645716680,18939276088013824,24942764376400160,15155864110313200,23723702563553516,22805803169443372,27990059235688460⟩,⟨4798860636737085,18035804058263148,16012095797138232,23625832551040780,11833907107028378,22483712132056148,19535867731864704,26031036414213020⟩,⟨4798856385568061,14857699172089032,14850052630659514,21797821573410308,11833902855859354,19926761686066940,19535863480695680,24471586069146848⟩,⟨7873719960,9709292291277752,12839812575658910,20409796287163740,7449366973678428,17158651391236216,17003997862421642,22956308059743784⟩,⟨7001246972,8517968177386629,12839811703185922,19480963057450896,7449366101205440,15967327277345096,17003996989948654,22225962377783416⟩,⟨6894696516,8517968070836173,12839811596635466,19480962950900440,7449365994654984,15967327170794640,17003996883398198,22225962271232960⟩,⟨5741767064,7296860595453134,6945472784609628,18528908631800168,7301969520070411,14746219695411602,14247436562912976,21477357688578944⟩,⟨5639265928,7296860492951998,6945472682108492,14242327535794564,6954256856697687,14391488207198156,13899723899540252,21336955250040724⟩]
private theorem credit : claim92 p_15_11_8_0_0 mn introIndices startCap (flat92 47656371603700624) qs92 = true := by decide +kernel
private theorem amount : price p_15_11_8_0_0 lg 47656371603700624 ≤ 85617341450092955 := by decide +kernel
theorem cert : Cert p_15_11_8_0_0 vx1 85617341450092955 := approve _ lg mn tickets _ success 47656371603700624 qs92 credit amount
theorem total : totalFee p_15_11_8_0_0 85617341450092955 ≤ 89015799797946531 := by decide +kernel
end p_15_11_8_0_0_v
namespace p_15_15_6_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,0,5012312019,0],
![0,182866320021,0,0],
vx0,
![978090082257,0,4048102851,1661624072],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,219660221694,804883286,0],
![75003577273804,620547349821,196153215696,0],
![0,246947553546,0,0],
vx0,
![0,142681700122,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![864300252939,80345721786,13094769396,562986998]
  | some i => match i.val with
    | 1 => ![720380377541,55813530657,13372966646,223248549]
    | 3 => ![1395101773100,71243016650,21479301716,148575494]
    | 4 => ![1057454968868,69245349006,17271518416,178714169]
    | 5 => ![1110919241939,86045416846,16973040972,514560971]
    | 7 => ![983758228053,83234920364,15388352016,532662051]
    | 9 => ![1264606910475,89711868696,18888313378,492681411]
    | 10 => ![834646798939,80345721786,13094769396,562986998]
    | 12 => ![1549269311939,98874396834,22435798616,452159111]
    | 13 => ![860211695939,80345721786,13094769396,562986998]
    | 15 => ![1399778218527,92282568510,20572829931,473440071]
    | 16 => ![2014787884939,115163606998,28237136036,385889711]
    | 17 => ![1340190709939,84443291952,19597781676,484578411]
    | 18 => ![797795287380,80488617550,13094769396,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt3,rt4,rt0,rt2,rt265,(188351593,1381632),rt625,rt0,rt662,rt663,(241219116,1044581),rt3,rt0,(196784012,1311770),rt1,(151576868,1745552),(127853517,2091348),rt2,(61461263,4500693),(32518225,8629328),rt1,rt0,(150267906,1760505),rt83] [rt54,rt54,rt54,rt54,rt54,rt54,rt231,rt231,rt54,rt54,rt231,rt144,rt144,rt144,(107852734,2509479),rt144,rt144,rt144,(107852734,2509479),rt144,rt144,(150268005,1760503),(150268005,1760503),(150267906,1760505),rt83],
quote90 11901 71242229807 6376476285 250671290 991188 177559834 1471040 [rt1,rt0,rt1,rt2,rt0,rt7,rt2,rt2,rt0,rt3,(103917893,2603424),rt7,(194122832,1333818),rt11,rt17,rt1,rt1,(176429563,1480404),rt11,(83670400,3273112),(44873042,6216945),rt0,(235748945,1075480),(155820190,1697081),(157747828,1675061)] [rt558,rt558,rt558,rt558,rt558,rt558,(103265812,2622332),(103265812,2622332),rt2,rt2,rt11,rt311,rt311,rt311,rt7,rt311,rt311,rt311,rt7,rt311,rt311,(155820289,1697079),(155820289,1697079),(155820190,1697081),(157747828,1675061)],
quote90 11901 69244563056 6453334958 227256762 1123451 171005071 1525345 [rt0,rt0,rt0,rt2,rt2,rt0,rt2,(119941040,2243313),rt1,(129996546,2053764),(80089615,3421288),rt0,(167376420,1565073),rt1,rt3,rt1,(177918432,1468069),rt2,(260712149,955896),(72142226,3817129),(38690396,7231114),rt4,(231388547,1100111),(152938147,1730002),(157060156,1682916)] [rt559,rt559,rt559,rt559,rt559,rt559,(83036083,3298990),(83036083,3298990),(115005051,2338894),(115005051,2338894),(90040451,3032137),rt312,rt312,rt312,(126595770,2115504),rt312,rt312,rt312,(126595770,2115504),rt312,rt312,(152938246,1730001),(152938246,1730001),(152938147,1730002),(157060156,1682916)],
quote90 11901 86044627832 5693713601 149116648 1773655 0 0 [rt2,rt0,rt1,rt0,rt1,rt7,rt11,(117868281,2283122),rt7,(127253038,2102881),(78399366,3501489),rt17,(165479175,1586746),rt11,rt1,rt1,rt2,(150396624,1759034),rt2,(71324480,3861782),(38251832,7315894),rt0,rt1,(152733710,1732338),(157011377,1683474)] [rt560,rt560,rt560,rt560,rt560,rt560,(81601096,3357533),(81601096,3357533),(112577931,2396781),(112577931,2396781),(88140195,3097972),rt313,rt313,rt313,rt7,rt313,rt313,rt313,rt11,rt313,rt313,(152733809,1732336),(152733809,1732336),(152733710,1732338),(157011377,1683474)],
quote90 11901 83234138590 5702926645 132048082 2022861 0 0 [rt1,rt0,rt0,rt0,rt3,(153760271,1720611),(216737293,1182872),(106863493,2533073),rt2,(112687080,2394178),(69425420,3968801),rt3,(155406233,1701809),rt0,rt0,rt0,(165194332,1589999),(141241778,1884373),rt2,(66982865,4120879),(35923391,7798705),rt1,(229437079,1111135),(151648307,1744736),(156752393,1686432)] [rt561,rt561,rt561,rt561,rt561,rt561,(73982397,3716648),(73982397,3716648),(99691752,2725969),(99691752,2725969),(78051270,3518006),rt314,rt314,rt314,(117542083,2289387),rt314,rt314,rt314,(117542083,2289387),rt314,rt314,(151648406,1744735),(151648406,1744735),(151648307,1744736),(156752393,1686432)],
quote90 11901 89711081266 5522006409 169745892 1538007 0 0 [rt2,rt2,rt1,rt1,rt1,(197656595,1304541),rt3,(131168781,2036106),rt2,(144857605,1829906),(89245370,3059683),rt0,rt0,rt2,rt0,rt3,(188842720,1377563),(161461265,1632642),rt1,(76571801,3588206),(41066010,6805179),rt4,(233063982,1090647),(154045541,1717352),(157324386,1679898)] [rt562,rt562,rt562,rt562,rt562,rt562,(90809134,3005505),(90809134,3005505),(128152299,2085610),(128152299,2085610),(100333774,2707352),rt315,rt315,rt315,(134368821,1987902),rt315,rt315,rt315,(134368821,1987902),rt315,rt315,(154045639,1717351),(154045639,1717351),(154045541,1717352),(157324386,1679898)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt1,rt0,rt0,rt0,rt0,rt3,rt232,rt159,rt2,(95606709,2844423),(58902369,4703057),rt0,(143594475,1848933),rt2,rt744,rt1,(149697155,1767024),(130506598,2046080),rt0,rt745,(33193009,8450209),rt4,rt258,rt94,(156448704,1689901)] [rt19,rt19,rt19,rt19,rt19,rt19,rt137,rt137,rt448,rt448,(66220769,4168329),rt117,rt117,rt117,rt316,rt117,rt117,rt117,rt316,rt117,(49978953,5565942),rt95,rt95,rt94,(156448704,1689901)],
quote90 11901 98873607991 4756410309 170456489 1529890 0 0 [rt1,rt0,rt0,rt3,rt0,rt7,rt1,(155804098,1697264),rt1,rt11,(109334443,2474140),rt3,rt2,rt3,rt3,rt0,rt2,rt0,rt3,(86290940,3166203),(46278457,6023278),rt2,(236740133,1069881),(156475325,1689597),(157904147,1673275)] [rt563,rt563,rt563,rt563,rt563,rt563,(107864354,2509202),(107864354,2509202),(156999297,1683612),(156999297,1683612),rt7,rt317,rt317,rt317,rt17,rt317,rt317,rt317,rt7,rt317,rt317,(156475424,1689596),(156475424,1689596),(156475325,1689597),(157904147,1673275)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt1,rt1,rt1,rt450,rt273,rt451,rt232,rt159,(188642869,1379218),(98535106,2759508),(60706526,4560379),(238227745,1061478),(145619578,1818428),rt1,rt744,rt1,(149697155,1767024),(132347124,2018356),rt1,rt745,(33661128,8331745),rt4,rt1,rt94,(156500771,1689306)] [rt19,rt19,rt19,rt19,rt19,rt19,rt137,rt137,rt452,rt452,(68249085,4042042),rt117,rt117,rt117,rt316,rt117,rt117,rt117,rt316,rt117,(50683803,5488105),rt95,rt95,rt94,(156500771,1689306)],
quote90 11901 92281786357 4666602187 187889690 1385458 0 0 [rt0,rt3,rt1,rt0,rt0,rt1,rt11,rt3,rt2,rt7,(98784628,2752273),rt1,rt3,rt3,rt0,rt11,(200224591,1283266),rt0,rt2,(81186916,3374430),(43541131,6410298),rt2,(234809596,1080786),(155199319,1704173),(157599684,1676753)] [rt564,rt564,rt564,rt564,rt564,rt564,(98907773,2748702),(98907773,2748702),rt3,(141850242,1875207),(111058250,2433026),rt165,rt165,rt165,rt7,rt165,rt165,rt165,rt7,rt165,rt165,(155199418,1704172),(155199418,1704172),(155199319,1704173),(157599684,1676753)],
quote90 8992 115162816123 201893322 250671290 991188 0 0 [rt16,rt0,rt1,rt0,rt4,rt1,rt1,(196091160,1317510),rt3,rt0,(142186864,1870137),rt1,rt2,rt0,rt1,rt2,rt2,(215469974,1190031),rt2,(102185014,2653672),(54802569,5065244),rt4,(242751882,1035922),(160448844,1644207),(158852250,1662445)] [rt565,rt565,rt565,rt565,rt565,rt565,(135755397,1967016),(135755397,1967016),rt0,rt0,(159853051,1651013),rt318,rt318,rt318,(179315084,1456498),rt318,rt318,rt318,rt0,rt318,rt318,(160448943,1644206),(160448943,1644206),(160448844,1644207),(158852250,1662445)],
quote90 11901 84442207167 5654931761 179796092 1452512 0 0 [rt3,rt1,rt7,rt0,rt2,rt11,rt1,(136095648,1961891),rt1,(153515525,1723407),(94579430,2874881),rt1,rt17,rt1,rt7,rt1,rt2,rt3,rt7,(78515551,3495976),(42450021,6578080),rt0,rt1,(154531478,1711802),(157478325,1678140)] [rt566,rt566,rt566,rt566,rt566,rt566,(94220042,2887332),(94220042,2887332),(135811769,1966167),(135811769,1966167),(106330572,2545783),rt422,rt422,rt422,rt3,rt422,rt422,rt422,(137779729,1936523),rt422,(63917303,4325152),(154531577,1711800),(154531478,1711802),(154531478,1711802),(157478325,1678140)],
quote90 11901 80487832158 6020769525 107086614 2527751 0 0 [rt0,rt1,rt4,rt1,rt0,rt265,rt232,rt159,(174955105,1492619),rt662,rt663,rt0,rt3,rt0,rt744,rt1,(149697155,1767024),(127853517,2091348),rt0,rt745,(32518225,8629328),rt16,rt258,rt94,rt83] [rt19,rt19,rt19,rt19,rt19,rt19,rt137,rt137,rt54,rt54,rt231,rt144,rt144,rt144,rt316,rt144,rt144,rt144,rt316,rt144,rt144,rt95,rt95,rt94,rt83],
quote90 11901 80344931026 6026267517 116013424 2318746 0 0 [rt1,rt2,(267240134,932952),rt2,rt2,(135089092,1977053),rt0,rt159,rt0,(99003437,2745928),(60995060,4537561),(238227745,1061478),(145943448,1813550),rt0,rt744,rt2,rt2,(132641475,2013922),rt0,rt745,(33735993,8312800),rt4,rt258,rt94,(156509098,1689211)] [rt19,rt19,rt19,rt19,rt19,rt19,rt137,rt137,(87586138,3117168),(87586138,3117168),(68573469,4021845),rt117,rt117,rt117,rt316,rt117,rt117,rt117,rt316,rt117,(50796528,5475922),rt95,rt95,rt94,(156509098,1689211)]]
private theorem success : checkAll p_15_15_6_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10303420605289906,28883304328614228,26896731434414764,39567972003629440,22569386138419108,34714198332861028,35993023317095160,42229192357427440⟩,⟨10303418423309938,23307792567149568,22371280844491652,32367975680080504,19380232917825544,29051635849515516,29742234610765720,36405958234204912⟩,⟨10303418144764512,19601082318863632,17091590756679226,25179664187599704,15455123668678792,23400299492518024,21698688717016376,28434273797676984⟩,⟨10303417420693584,17438834112444072,17091590032608298,23298716154012384,15455122944607864,21552583460577504,21698687992945448,26867857938568704⟩,⟨10303417195559514,16929161266470680,16337348406150372,22196884387251808,15087143753479916,20817915407518820,20671557610007112,25636121174236320⟩,⟨8140436863392526,16929160483738536,15583106222094370,21538418214422024,13069288089585592,20319356401575376,19410633444809744,24585713073710324⟩,⟨6148756080611243,16255049868975204,13456626741226848,20221484912988320,11543460488635940,19483385264219032,16624184735827852,22626688776160556⟩,⟨2708573105630984,13828595307124166,12699270560917746,18597286454890320,10176423265476662,17418749111629000,16624182994959302,21185526391575760⟩,⟨19768860796,9052801340095726,10701130608783444,17643547764260142,6183589916738084,15236371487973016,14443572899677674,19895896876384592⟩,⟨18251105972,7942029077404101,10701129091028620,16791715920679954,6183588398983260,14125599225281392,14443571381922850,19226898551671864⟩,⟨18121393268,7942028947691397,10701128961315916,16791715790967250,6183588269270556,14125599095568688,14443571252210146,19226898421959160⟩,⟨2778292164,6803473591030072,5723691017779880,15918574363895204,6048827751924654,12987043738907362,11772515991412370,18541161351726208⟩,⟨2675846824,6803473488584732,5723690915334540,12527161728072450,5760788365020623,12692587915134530,11484476604508340,18416276154622248⟩]
private theorem credit : claim92 p_15_15_6_0_0 mn introIndices startCap (flat92 44252028887504384) qs92 = true := by decide +kernel
private theorem amount : price p_15_15_6_0_0 lg 44252028887504384 ≤ 82939717017257502 := by decide +kernel
theorem cert : Cert p_15_15_6_0_0 vx1 82939717017257502 := approve _ lg mn tickets _ success 44252028887504384 qs92 credit amount
theorem total : totalFee p_15_15_6_0_0 82939717017257502 ≤ 86338175365111078 := by decide +kernel
end p_15_15_6_0_0_v
namespace p_15_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![0,0,3401327698,0],
![0,0,8660317550,1213378495],
vx0,
![1291938176952,164341282658,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1080306557458,206057998896,0],
![28460165196546,0,0,287643738],
vx0,
![48535800080392,0,0,0],
![0,143904417105,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![720380592707,55813531813,13372967094,223248425]
    | 3 => ![1437387892707,71788653518,20659673516,147077361]
    | 4 => ![1077201123001,68351420313,16959909694,182273525]
    | 5 => ![1202922477480,92793359892,14719354604,498909738]
    | 7 => vx4
    | 9 => ![1314022385736,94142360550,16172215324,480478285]
    | 10 => vx4
    | 12 => ![2133788083746,105607307304,24281012586,387851505]
    | 13 => vx4
    | 15 => ![1862948568744,102709876872,21499006224,419629865]
    | 16 => ![2436657022314,119602170660,27954878024,345883805]
    | 17 => ![1729784579364,97312849812,20131172826,435254785]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt0,rt1,rt0,rt722,rt0,rt626,rt2,(150672808,1755879),rt627,rt2,rt1,rt3,rt2,rt16,(181486847,1438505),(187711431,1386935),rt0,(73589145,3738121),(47742469,5833071),rt0,rt1,rt503,rt504] [rt67,rt67,rt67,rt67,rt67,rt67,rt160,rt160,rt233,rt233,rt160,rt145,rt145,rt145,rt746,rt145,rt145,rt145,rt746,rt145,rt145,rt505,rt505,rt503,rt504],
quote90 11901 71787867688 6355483293 202924386 1260898 179350187 1456207 [rt2,rt0,rt0,rt1,rt3,rt11,rt0,(153368826,1725083),rt1,rt3,(143428443,1851434),rt7,rt0,rt11,rt7,rt2,rt0,rt1,rt7,(93552724,2910452),(60871588,4547326),rt1,(248916767,1001099),rt506,rt507] [rt126,rt126,rt126,rt126,rt126,rt126,rt567,rt567,rt2,(152443822,1735649),rt567,rt146,rt146,rt146,rt7,rt146,rt146,rt146,rt17,rt146,rt146,rt508,rt508,rt506,rt507],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt2,rt2,rt0,rt2,rt0,(211325855,1213440),rt0,(127676024,2094757),rt2,rt2,(118009480,2280410),rt0,rt0,rt2,rt0,rt0,rt2,rt0,rt1,(83416386,3283475),(54276212,5116781),rt16,rt1,rt509,rt510] [rt127,rt127,rt127,rt127,rt127,rt127,rt568,rt568,rt747,rt747,rt568,rt147,rt147,rt147,rt748,rt147,rt147,rt147,rt748,rt147,rt147,rt511,rt511,rt509,rt510],
quote90 11901 92792567205 5425665449 135039876 1977794 0 0 [rt0,rt1,rt3,rt1,rt0,rt2,rt17,(102217679,2652725),rt7,rt7,(92822474,2935752),rt3,rt2,rt2,rt1,rt2,(180952664,1442930),rt0,rt1,(73372545,3749948),(47741020,5833259),rt3,(241283849,1044215),rt749,rt750] [rt211,rt211,rt211,rt211,rt211,rt211,rt569,rt569,(98656950,2755975),(98656950,2755975),rt569,rt148,rt148,rt148,rt11,rt148,rt148,rt148,rt7,rt148,rt148,rt751,rt751,rt749,rt750],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt1,rt0,rt2,rt4,rt0,rt107,rt121,rt97,rt2,rt104,rt98,rt3,(203481957,1257749),rt2,rt0,rt0,rt2,rt406,rt0,rt120,rt136,rt1,rt1,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt1,rt0,rt2,rt2,rt2,(185887452,1402047),rt0,(112306990,2403244),rt1,(163389960,1610611),(100662974,2697806),rt1,rt0,rt1,rt0,rt2,(190769291,1361601),rt0,rt4,(77352986,3551139),(49775370,5590117),rt1,(242789405,1035710),rt513,rt514] [rt128,rt128,rt128,rt128,rt128,rt128,rt570,rt570,rt752,rt752,rt570,rt149,rt149,rt149,rt753,rt149,rt149,rt149,rt753,rt149,rt149,rt515,rt515,rt513,rt514],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt4,rt1,rt0,rt1,rt2,rt0,rt97,rt1,rt104,rt98,rt0,rt0,rt4,rt1,rt2,(178282247,1465054),rt0,rt0,rt120,rt136,rt1,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 105606516070 4461142362 202924386 1260898 0 0 [rt2,rt0,rt1,rt3,rt3,rt2,rt2,(168618081,1550890),rt0,rt3,(158515169,1666296),rt3,rt11,rt7,rt7,rt0,rt1,rt0,rt7,(99568868,2729532),(64786092,4263971),rt0,rt1,rt754,rt755] [rt212,rt212,rt212,rt212,rt212,rt212,rt647,rt647,rt756,rt756,rt17,rt106,rt106,rt106,rt3,rt106,rt106,rt106,rt2,rt106,rt106,rt757,rt757,rt754,rt755],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt1,rt1,rt1,rt723,rt107,rt121,rt97,rt4,rt104,rt98,rt4,rt0,rt1,rt2,rt1,rt0,rt0,rt1,rt120,rt136,rt4,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 102709085939 4168559547 197238514 1308005 0 0 [rt0,rt0,rt1,rt2,rt1,rt2,rt11,(149298592,1771577),rt7,rt7,(139401590,1912092),rt1,rt1,rt7,rt3,rt2,rt0,rt3,rt2,(91946933,2966085),(59826754,4629954),rt0,(248309395,1004529),(164122132,1602247),(163468887,1609709)] [rt3,rt3,rt3,rt3,rt3,rt3,(95546122,2846179),(95546122,2846179),rt2,rt11,(95546122,2846179),rt319,rt319,rt319,(158037085,1671757),rt319,rt319,rt319,rt2,rt319,rt319,(164122231,1602246),(164122231,1602246),(164122132,1602247),(163468887,1609709)],
quote90 3310 119601377538 27356140 202924386 1260898 0 0 [rt4,rt0,rt4,rt3,rt4,rt2,rt0,(194131037,1333750),rt0,rt3,(179889130,1451742),rt0,rt2,rt0,rt2,rt1,rt0,rt0,rt0,(109634254,2466989),(70331925,3915980),rt4,rt4,rt516,rt517] [rt0,rt0,rt0,rt0,rt0,rt0,rt571,rt571,rt758,rt758,rt571,rt150,rt150,rt150,rt0,rt150,rt150,rt150,rt0,rt150,rt150,rt518,rt518,rt516,rt517],
quote90 11901 97311939851 5128910411 184689588 1411971 0 0 [rt3,rt7,rt2,rt1,rt2,rt0,rt2,rt17,rt0,rt0,rt11,rt1,rt3,rt1,rt3,rt2,rt3,rt7,rt3,(88199445,3095920),(57388389,4831832),rt0,rt1,rt759,(163197677,1612807)] [rt572,rt572,rt572,rt572,rt572,rt572,(89104989,3064546),(89104989,3064546),(138175559,1930560),(138175559,1930560),(89104989,3064546),rt320,rt320,rt320,(151595952,1745334),rt320,rt320,rt320,(151595952,1745334),rt320,rt320,rt759,rt759,rt759,(163197677,1612807)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt3,rt4,rt0,rt107,rt121,rt97,rt4,rt104,rt98,rt4,rt2,rt16,rt0,rt1,rt0,rt0,rt0,rt120,rt136,rt16,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt1,rt0,rt1,rt1,rt107,rt0,rt97,rt2,rt104,rt98,rt1,rt2,rt2,rt3,rt0,rt0,rt406,rt2,rt120,rt136,rt16,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21]]
private theorem success : checkAll p_15_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707773286393824,32287657009718144,30301084115518676,42972324684733360,25973738819523020,38118551013964944,39397375998199080,45633545038531360⟩,⟨13707771282537304,26712145426376936,25775633703719016,35772328539307864,22784585777052920,32455988708742876,33146587469993084,39810311093432280⟩,⟨13707770997944832,23005435172043952,20495943609859544,28584017040780020,18859476521859100,26804652345698340,25103041570196700,31838626650857300⟩,⟨13707770834186652,20843187525937140,20495943446101364,26703069567505452,18859476358100920,24956936874070568,25103041406438520,30272211352061776⟩,⟨13322360293119480,20333514732500140,19741701872179832,25601237853281268,18463967907475832,24222268873548280,24075911076036576,29040474640265728⟩,⟨8694156630612171,20333514548305224,18939283990602372,24942772278988712,15155872012901770,23723710466142068,22805811072031924,27990067138276976⟩,⟨6769105431732940,17413307949500404,16012099252681002,23625836006583548,11833910562571130,22606049001674248,19535871187407476,26031039869755780⟩,⟨4140481690921105,14857703919820544,15014652238985438,21797826321141656,11833907603590686,19926766433798240,19535868228427032,24471590816878192⟩,⟨12716102696,9709297133660488,12839817418041654,20409801129546516,7449371816061165,17158656233618952,17004002704804388,22956312902126520⟩,⟨11669432508,8517972845572165,12839816371371466,19480967725636468,7449370769390977,15967331945530632,17004001658134200,22225967045968952⟩,⟨11530476456,8517972706616113,12839816232415414,19480967586680416,7449370630434925,15967331806574580,17004001519178148,22225966907012900⟩,⟨5085803820,7296859939489890,6945472128646384,18528907975836924,7301968864107167,14746219039448358,14247435906949732,21477357032615700⟩,⟨4983247148,7296859836933218,6945472026089712,14242326879775784,6954256200678907,14391487551179376,13899723243521472,21336954594021944⟩]
private theorem credit : claim92 p_15_3_0_0_0 mn introIndices startCap (flat92 47656384594702288) qs92 = true := by decide +kernel
private theorem amount : price p_15_3_0_0_0 lg 47656384594702288 ≤ 92372791436282051 := by decide +kernel
theorem cert : Cert p_15_3_0_0_0 vx1 92372791436282051 := approve _ lg mn tickets _ success 47656384594702288 qs92 credit amount
theorem total : totalFee p_15_3_0_0_0 92372791436282051 ≤ 95771249784135627 := by decide +kernel
end p_15_3_0_0_0_v
namespace p_15_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx11,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx12,
vx0,
![0,0,3401327698,1213378495],
vx0,
![0,164341282658,8660317550,0],
![1291938176952,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,170990294,287642090],
![52774635448347,778677811585,205887008602,0],
![0,376376453068,0,1648],
vx0,
![24221329828590,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx4
  | some i => match i.val with
    | 1 => ![720380592708,55813531813,13372967094,223248425]
    | 3 => ![1437387892708,70235145495,20659673516,151342692]
    | 4 => ![1077201123001,68351420313,16959909694,182273713]
    | 5 => ![1202922477480,92793359892,14719354604,498909738]
    | 7 => vx4
    | 9 => ![1314022385736,94142360550,16172215204,480478473]
    | 10 => vx4
    | 12 => ![2133788083747,105607457307,24281012586,387851693]
    | 13 => vx4
    | 15 => ![1859486514747,103373452938,21463443544,420035933]
    | 16 => ![2436657014747,119602170660,27954878024,345883993]
    | 17 => ![1505310213740,96172836552,17654428304,463546853]
    | 18 => vx4
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt0,rt0,rt2,rt0,rt626,rt1,(150672808,1755879),rt627,rt3,rt0,rt1,rt3,rt1,rt2,rt2,rt2,(73589145,3738121),(47742469,5833071),rt4,(241365776,1043752),rt503,rt504] [rt67,rt67,rt67,rt67,rt67,rt67,rt160,rt160,rt233,rt233,rt160,rt145,rt145,rt145,rt746,rt145,rt145,rt145,rt746,rt145,rt145,rt505,rt505,rt503,rt504],
quote90 11901 70234359828 6415253298 250671290 991188 174252802 1498438 [rt2,rt2,rt0,rt4,rt0,rt11,rt0,rt3,rt0,rt3,(143428443,1851434),rt7,rt0,rt7,rt3,rt0,rt2,rt2,rt2,(93552724,2910452),(60871588,4547326),rt0,(248916767,1001099),rt506,rt507] [rt126,rt126,rt126,rt126,rt126,rt126,rt567,rt567,(152443822,1735649),(152443822,1735649),rt567,rt146,rt146,rt146,rt2,rt146,rt146,rt146,rt7,rt146,rt146,rt508,rt508,rt506,rt507],
quote90 11901 68350635511 6487728124 202924386 1260898 167919836 1558866 [rt0,rt0,rt1,rt0,rt2,(211325855,1213440),rt2,(127676024,2094757),rt0,rt0,(118009480,2280410),rt1,rt0,rt1,rt0,rt0,rt3,rt0,rt1,(83416386,3283475),(54276212,5116781),rt4,(245082815,1022756),rt509,rt510] [rt127,rt127,rt127,rt127,rt127,rt127,rt568,rt568,rt747,rt747,rt568,rt147,rt147,rt147,rt748,rt147,rt147,rt147,rt748,rt147,rt147,rt511,rt511,rt509,rt510],
quote90 11901 92792567205 5425665449 135039876 1977794 0 0 [rt0,rt0,rt0,rt2,rt2,rt2,rt17,(102217679,2652725),rt3,rt7,(92822474,2935752),rt7,rt0,rt11,rt1,rt0,rt3,rt2,rt0,(73372545,3749948),(47741020,5833259),rt3,rt1,rt749,rt750] [rt211,rt211,rt211,rt211,rt211,rt211,rt569,rt569,rt17,rt17,rt569,rt148,rt148,rt148,rt11,rt148,rt148,rt148,(126111668,2124801),rt148,rt148,rt751,rt751,rt749,rt750],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt1,rt0,rt1,rt1,rt0,rt107,rt121,rt97,rt2,rt104,rt98,rt0,(203481957,1257749),rt2,rt0,rt2,rt3,rt406,rt1,rt120,rt136,rt4,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt2,rt0,rt1,rt0,rt2,rt0,rt2,(112306990,2403244),rt4,rt2,(100662974,2697806),rt0,rt0,rt4,rt1,rt0,(190769291,1361601),rt0,(279543111,889709),(77352986,3551139),(49775370,5590117),rt4,rt1,rt513,rt514] [rt128,rt128,rt128,rt128,rt128,rt128,rt570,rt570,rt752,rt752,rt570,rt149,rt149,rt149,rt753,rt149,rt149,rt149,rt753,rt149,rt149,rt515,rt515,rt513,rt514],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt2,rt0,rt0,rt0,rt2,rt2,rt97,(280003960,888090),rt3,rt98,rt2,rt2,rt4,rt739,rt0,rt2,rt2,rt0,rt120,rt136,rt1,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 105606516070 4461142362 222761509 1148843 0 0 [rt3,rt2,rt1,rt0,rt0,rt7,rt2,(168618081,1550890),rt0,rt3,(158515169,1666296),rt3,rt17,rt7,rt11,rt2,rt3,rt0,rt7,(99568868,2729532),(64786092,4263971),rt1,rt4,rt754,rt755] [rt212,rt212,rt212,rt212,rt212,rt212,rt647,rt647,rt756,rt756,rt647,rt106,rt106,rt106,rt7,rt106,rt106,rt106,rt3,rt106,rt106,rt757,rt757,rt754,rt755],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt1,rt0,rt1,rt4,rt723,rt107,rt121,rt97,rt4,rt104,rt98,rt4,rt1,rt4,rt0,rt4,rt2,rt3,rt0,rt120,rt136,rt1,rt1,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 103372659621 4136865053 196912252 1310708 0 0 [rt1,rt0,rt0,rt0,rt1,rt1,rt2,rt2,rt11,rt2,(139157260,1915773),rt1,rt0,rt2,rt2,rt3,rt1,rt2,rt1,(91849501,2969461),(59763358,4634967),rt0,(248272542,1004738),rt724,rt725] [rt208,rt208,rt208,rt208,rt208,rt208,(95378658,2851035),(95378658,2851035),rt2,rt3,(95378658,2851035),rt321,rt321,rt321,(157869621,1673670),rt321,rt321,rt321,(157869621,1673670),rt321,rt321,rt726,rt726,rt724,rt725],
quote90 3310 119601377538 27356140 202924386 1260898 0 0 [rt4,rt0,rt4,rt2,rt16,rt0,rt0,(194131037,1333750),rt0,rt2,(179889130,1451742),rt0,rt0,rt4,rt0,rt1,rt0,rt0,rt1,(109634254,2466989),(70331925,3915980),rt4,rt1,rt516,rt517] [rt0,rt0,rt0,rt0,rt0,rt0,rt571,rt571,rt758,rt758,rt571,rt150,rt150,rt150,(185787324,1402876),rt150,rt150,rt150,(185787324,1402876),rt150,rt150,rt518,rt518,rt516,rt517],
quote90 11901 96172049749 5175500852 161967161 1626864 0 0 [rt2,rt3,rt7,rt0,rt2,rt1,rt1,(122600137,2192243),rt0,(185301511,1406901),(114162469,2358990),rt3,rt17,rt0,rt7,rt1,rt2,rt11,rt2,(81413844,3365172),(53278040,5214513),rt4,(244325377,1027034),(161488859,1632327),(162740499,1618030)] [rt573,rt573,rt573,rt573,rt573,rt573,(78247179,3508710),(78247179,3508710),(121338298,2216478),(121338298,2216478),(78247179,3508710),rt423,rt423,rt423,(140738143,1891959),rt423,rt423,rt423,(140738143,1891959),rt423,(66121724,4174496),(161488958,1632326),(161488859,1632327),(161488859,1632327),(162740499,1618030)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt1,rt0,rt1,rt2,rt107,rt121,rt97,rt4,rt104,rt98,rt4,rt2,rt16,rt1,rt4,rt0,rt406,rt0,rt120,rt136,rt1,rt1,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt1,rt1,rt2,rt0,rt107,rt121,rt97,rt0,rt104,rt98,rt0,rt0,rt0,rt0,rt16,rt3,rt406,rt0,rt120,rt136,rt4,rt88,rt26,rt21] [rt15,rt15,rt15,rt15,rt15,rt15,rt35,rt35,rt43,rt43,rt35,rt8,rt8,rt8,rt74,rt8,rt8,rt8,rt74,rt8,rt8,rt27,rt27,rt26,rt21]]
private theorem success : checkAll p_15_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228565153910992,29808448877235312,27821875983035844,40493116552250528,23494530687040192,35639342881482112,36918167865716256,43154336906048528⟩,⟨11228564447926192,24232938591765824,23296426869107904,33293121704696756,20305378942441800,29976781874131768,30667380635381980,37331104258821168⟩,⟨11228564163333708,20526228337432828,18016736775248420,26104810206168892,16380269687247972,24325445511087216,22623834735585580,29359419816246172⟩,⟨11228563999575524,18363980691326012,18016736611490236,24223862732894320,16380269523489788,22477730039459440,22623834571827396,27793004517450644⟩,⟨10843153458508348,17854307897889018,17262495037568706,23122031018670140,15984761072864704,21743062038937152,21596704241425456,26561267805654636⟩,⟨6214949801280083,17854307718973134,16460077161270276,22463565449656616,12676665183569664,21244503636809972,20326604242699832,25510860308944904⟩,⟨4289898602400868,14934101120168312,13532892423348908,21146629177251452,9354703733239092,20126842172342156,17056664358075380,23551833040423680⟩,⟨1661265894820757,12378488123720200,12535436442885076,19318610525041296,9354691807490388,17447550637697876,17056652432326676,21992375020777832⟩,⟨9112112152,9179560030756054,10360601621941300,17930585333446166,6550191902721147,15657382557730316,14524786908704044,20477097106026168⟩,⟨8125225588,8053233777778214,10360600635054736,17001751989319740,6550190915834583,14539934864707658,14524785921817480,19746751309652224⟩,⟨7991990190,8053233644542816,10360600501819338,17001751856084342,6550190782599185,14539934731472260,14524785788582082,19746751176416824⟩,⟨6606068964,6898748860878032,6732486169707227,16049697303992260,6550189396677959,13394550471761538,13282668960316224,18998146360771040⟩,⟨4130624504,6898746385433572,5772521569829468,12671263824638534,6046105358461064,13085224110084532,11818622797666028,18857741549289496⟩]
private theorem credit : claim92 p_15_3_1_0_0 mn introIndices startCap (flat92 45177176462233696) qs92 = true := by decide +kernel
private theorem amount : price p_15_3_1_0_0 lg 45177176462233696 ≤ 89893583303813163 := by decide +kernel
theorem cert : Cert p_15_3_1_0_0 vx1 89893583303813163 := approve _ lg mn tickets _ success 45177176462233696 qs92 credit amount
theorem total : totalFee p_15_3_1_0_0 89893583303813163 ≤ 93292041651666739 := by decide +kernel
end p_15_3_1_0_0_v
namespace p_15_3_2_0_0_v
private def lg : Ledger := ⟨vx1,vx10,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![192097386656,75068293107,0,653851517],
vx0,
![0,0,11613181561,0],
vx0,
![0,147065405771,1677826895,937583053],
![1576103373343,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69320763068,654770722,0],
![28393700957149,1142732011700,205403228175,270949853],
vx0,
![48605024513914,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![864300252938,80345752795,13094769395,562986998]
  | some i => match i.val with
    | 1 => ![720380385326,55813566680,13372966694,223248198]
    | 3 => ![1445086555099,71887990764,20510449575,146804560]
    | 4 => ![1085964311234,67959146675,16821619622,183854478]
    | 5 => ![1130773317938,85168042256,16486698335,520115920]
    | 7 => ![997058305938,82832074110,15113205064,535805080]
    | 9 => ![1265845575249,89927317644,18820230935,493459240]
    | 10 => ![834646798938,80345752795,13094769395,562986998]
    | 12 => ![1564241865938,97470764374,21904604757,458226520]
    | 13 => ![860211695938,80345752795,13094769395,562986998]
    | 15 => ![1496823213381,90071472128,20246687488,477165640]
    | 16 => ![2094066909348,109800360652,26381451215,407087100]
    | 17 => ![1363922703938,87356177952,18881560877,492759900]
    | 18 => ![797795295165,80488653622,13094769395,562986998]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,(272917633,912997),rt0,rt0,rt265,rt0,rt625,rt0,(113389767,2377419),(69858339,3941847),rt2,rt0,rt0,rt1,rt1,(180161959,1449481),rt2,rt1,(73051931,3767455),(46985937,5931361),rt4,rt1,(159398381,1656207),rt21] [rt54,rt54,rt54,rt54,rt54,rt54,rt32,rt32,rt540,rt540,rt32,rt151,rt151,rt151,rt760,rt151,rt151,rt151,rt760,rt151,rt151,(159398480,1656206),(159398480,1656206),(159398381,1656207),rt21],
quote90 11901 71887207968 6351661253 250671290 991188 179676143 1453506 [rt0,rt4,rt4,rt0,rt2,rt11,rt0,(142433616,1866420),rt0,rt3,(121002034,2222936),rt7,rt1,rt11,rt3,rt1,rt2,rt0,rt17,(92606677,2943228),(60256027,4596006),rt1,(248558935,1003120),(164287068,1600363),(163522255,1609100)] [rt574,rt574,rt574,rt574,rt574,rt574,(82935030,3303113),(82935030,3303113),rt0,rt0,(82935030,3303113),rt322,rt322,rt322,rt11,rt322,rt322,rt322,rt3,rt322,rt322,(164287167,1600362),(164287167,1600362),(164287068,1600363),(163522255,1609100)],
quote90 11901 67958364891 6502820431 221337045 1156890 166550630 1574506 [rt2,rt1,rt0,rt1,rt3,(181834825,1435622),rt0,(116816745,2303317),rt1,(155266505,1703405),(95658192,2842930),rt0,rt0,rt2,rt0,rt2,rt0,rt1,rt4,(82500295,3320848),(53680142,5175143),rt1,(244736314,1024713),(161760472,1629225),(162790845,1617455)] [rt575,rt575,rt575,rt575,rt575,rt575,(65564312,4209201),(65564312,4209201),(137360822,1942833),(137360822,1942833),(65564312,4209201),rt323,rt323,rt323,(141800327,1875959),rt323,rt323,rt323,(141800327,1875959),rt323,rt323,(161760571,1629223),(161760571,1629223),(161760472,1629225),(162790845,1617455)],
quote90 11901 85167258919 5728565295 151254041 1749240 0 0 [rt1,rt0,rt0,rt0,rt2,rt3,rt0,(114490900,2351157),rt96,rt3,(93357137,2917228),rt11,rt2,rt3,rt0,rt1,(201200685,1275179),rt2,rt2,(81582702,3358283),(53083095,5233601),rt1,rt1,(161531074,1631845),(162724438,1618213)] [rt576,rt576,rt576,rt576,rt576,rt576,(63987164,4320232),(63987164,4320232),(134056611,1992605),(134056611,1992605),(63987164,4320232),rt324,rt324,rt324,rt7,rt324,rt324,rt324,rt11,rt324,rt324,(161531173,1631844),(161531173,1631844),(161531074,1631845),(162724438,1618213)],
quote90 11901 82831290355 5719398496 133833321 1995969 0 0 [rt3,rt0,rt2,rt4,rt2,rt2,rt1,(104952755,2578644),rt2,(136214849,1960095),(83920651,3262903),rt1,(219047766,1169821),rt0,rt1,rt0,(191920327,1352065),(199082721,1292726),rt1,(77819707,3528994),(50634640,5493418),rt1,rt1,(160590325,1642591),(162452106,1621324)] [rt577,rt577,rt577,rt577,rt577,rt577,(57519378,4820272),(57519378,4820272),(120506245,2232458),(120506245,2232458),(57519378,4820272),rt325,rt325,rt325,(133755393,1997143),rt325,rt325,rt325,(133755393,1997143),rt325,rt325,(160590424,1642590),(160590424,1642590),(160590325,1642591),(162452106,1621324)],
quote90 11901 89926526659 5513388767 169912155 1536108 0 0 [rt0,rt1,rt0,rt0,rt0,rt2,rt1,rt3,rt4,rt2,(102889410,2633247),rt0,rt0,rt4,rt1,rt2,(216967795,1181570),rt1,rt4,(87975941,3103663),(55556403,4993497),rt4,(246807413,1013014),(163129384,1613587),(162999534,1615071)] [rt578,rt578,rt578,rt578,rt578,rt578,(70520602,3905678),(70520602,3905678),(147744522,1789329),(147744522,1789329),(70520602,3905678),rt326,rt326,rt326,(146756617,1801301),rt326,rt326,rt326,(146756617,1801301),rt326,rt326,(163129483,1613586),(163129483,1613586),(163129384,1613587),(162999534,1615071)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt3,rt0,rt2,rt2,rt0,rt675,rt2,rt159,(225163150,1135277),(117610992,2288063),(72458995,3799832),rt1,rt0,rt0,rt739,rt0,(178282247,1465054),rt2,rt0,rt120,(47660721,5843692),rt4,rt1,rt26,(162121329,1625102)] [rt19,rt19,rt19,rt19,rt19,rt19,rt546,rt546,rt740,rt740,rt546,rt8,rt8,rt8,(125899551,2128875),rt8,rt8,rt8,(125899551,2128875),rt8,(59150243,4683454),rt27,rt27,rt26,(162121329,1625102)],
quote90 11901 97469975766 4817965821 200959601 1277176 0 0 [rt0,rt0,rt1,rt1,rt1,rt3,rt0,rt2,rt0,rt7,(123947718,2166362),rt2,rt17,rt7,rt11,rt0,rt1,rt2,rt96,(96426280,2820658),(61020334,4535563),rt2,rt0,(165241969,1589455),(163607266,1608129)] [rt579,rt579,rt579,rt579,rt579,rt579,(84954008,3220745),(84954008,3220745),rt0,rt0,(84954008,3220745),rt327,rt327,rt327,rt3,rt327,rt327,rt327,rt2,rt327,rt327,(165242067,1589454),(165242067,1589454),(165241969,1589455),(163607266,1608129)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt0,rt1,rt2,rt450,rt273,rt451,rt232,rt159,(230769489,1103608),(120539389,2231821),(74263152,3701317),(283717999,875036),rt0,rt1,rt0,rt4,rt0,rt3,rt2,rt120,(48128840,5785642),rt1,rt88,rt26,(162173396,1624508)] [rt19,rt19,rt19,rt19,rt19,rt19,rt547,rt547,rt741,rt741,rt547,rt8,rt8,rt8,rt761,rt8,rt8,rt8,rt761,rt8,(59731211,4637510),rt27,rt27,rt26,(162173396,1624508)],
quote90 11901 90070685530 4772211744 185749356 1403191 0 0 [rt1,rt1,rt0,rt3,rt1,rt0,rt3,(140601938,1894011),rt0,rt11,(119189878,2257740),rt1,rt3,rt3,rt3,rt3,rt2,rt0,rt0,(91884042,2968264),(59785833,4633190),rt1,rt1,(164106409,1602427),(163469957,1609697)] [rt7,rt7,rt7,rt7,rt7,rt7,(81692975,3353784),(81692975,3353784),rt0,rt2,(81692975,3353784),rt328,rt328,rt328,(157928990,1672992),rt328,rt328,rt328,rt2,rt328,rt328,(164106508,1602426),(164106508,1602426),(164106409,1602427),(163469957,1609697)],
quote90 11901 109799572184 588813768 242031589 1039991 0 0 [rt4,rt2,rt4,rt1,rt16,rt0,rt1,(183204461,1424275),rt1,rt0,(161338336,1634047),rt2,rt0,rt1,rt0,rt1,rt0,rt0,rt3,(108691613,2489471),(70721958,3894683),rt16,rt4,(168308302,1554428),(164686339,1595802)] [rt580,rt580,rt580,rt580,rt580,rt580,(110581610,2444394),(110581610,2444394),(231674526,1098496),rt1,(110581610,2444394),rt329,rt329,rt329,rt0,rt329,rt329,rt329,(186817625,1394340),rt329,rt329,(168308401,1554427),(168308401,1554427),(168308302,1554428),(164686339,1595802)],
quote90 11901 87355396326 5535861713 173225254 1506951 0 0 [rt11,rt2,rt7,rt1,rt1,rt7,rt0,(131121888,2036812),rt2,rt0,(109810869,2462777),rt0,rt17,rt0,rt7,rt0,rt17,rt3,rt7,(88143968,3097842),(57352291,4835017),rt1,(246870968,1012655),(163171391,1613108),(163199284,1612789)] [rt581,rt581,rt581,rt581,rt581,rt581,(75264584,3650233),(75264584,3650233),rt3,(157683422,1675797),(75264584,3650233),rt330,rt330,rt330,rt3,rt330,rt330,rt330,(151500599,1746423),rt330,rt330,(163171489,1613106),(163171489,1613106),(163171391,1613108),(163199284,1612789)],
quote90 11901 80487832158 6020769525 107086614 2527751 0 0 [rt0,rt0,rt1,(220873555,1159508),rt2,rt265,rt232,rt159,rt1,(113389767,2377419),(69858339,3941847),rt4,rt1,rt16,rt1,rt16,rt0,rt0,rt2,rt120,(46985937,5931361),rt4,rt88,rt26,rt21] [rt19,rt19,rt19,rt19,rt19,rt19,rt32,rt32,rt540,rt540,rt32,rt151,rt151,rt151,rt760,rt151,rt151,rt151,rt760,rt151,rt151,rt27,rt27,rt26,rt21],
quote90 11901 80344931026 6026267517 116013424 2318746 0 0 [rt1,rt0,rt4,rt0,rt273,(135089092,1977053),rt232,rt159,rt1,(121007720,2222827),(74551686,3685562),rt1,rt2,rt1,rt0,rt16,rt2,rt2,rt4,rt120,(48203705,5776752),rt1,rt88,rt26,(162181723,1624413)] [rt19,rt19,rt19,rt19,rt19,rt19,(51097871,5443353),(51097871,5443353),(107052837,2528557),(107052837,2528557),(51097871,5443353),rt8,rt8,rt8,rt761,rt8,rt8,rt8,rt761,rt8,(59824124,4630162),rt27,rt27,rt26,(162181723,1624413)]]
private theorem success : checkAll p_15_3_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10303411603572900,28883295326897220,26896722432697756,39567963001912432,22569377136702100,34714189331144020,35993014315378152,42229183355710432⟩,⟨10303410763366420,23307784907206072,22371273184548128,32367968020136980,19380225257882028,29051628189571996,29742226950822208,36405950574261392⟩,⟨10303410627571880,19601074801671012,17091583239486590,25179656670407068,15455116151486144,23400291975325392,21698681199823744,28434266280484356⟩,⟨10303410323180896,17438827014931394,17091582935095606,23298709056499696,15455115847095160,21552576363064816,21698680895432760,26867850841056016⟩,⟨10303410048042828,16929154118954004,16337341258633680,22196877239735124,15087136605963216,20817908260002136,20671550462490420,25636114026719632⟩,⟨8140429230807969,16929152851153984,15583098589509804,21538410581837464,13069280457001034,20319348768990816,19410625812225180,24585705441125760⟩,⟨6148745635604867,16255039423968894,13456616296220472,20221474467981948,11694011535784798,19483374819212664,16624174290821472,22626678331154192⟩,⟨2136976678315655,13828585577034492,12842157505134424,18597276724800608,10176413535386944,17418739381539280,16624173264869574,21185516661486048⟩,⟨9647642384,9052791218877314,10701120487565034,17643537643041742,6183579795519672,15236361366754604,14443562778459262,19895886755166184⟩,⟨8057167844,7942018883465973,10701118897090494,16791705726741840,6183578205045132,14125589031343264,14443561187984722,19226888357733736⟩,⟨7893350580,7942018719648709,10701118733273230,16791705562924576,6183578041227868,14125588867526000,14443561024167458,19226888193916472⟩,⟨5418470996,6803476231208904,5723693657958712,15918577004074036,6048830392103486,12987046379086194,11772518631591202,18541163991905040⟩,⟨5315933196,6803476128671104,5723693555420912,12527164368158822,5760791005106995,12692590555220902,11484479244594712,18416278794708620⟩]
private theorem credit : claim92 p_15_3_2_0_0 mn introIndices startCap (flat92 44252025133313376) qs92 = true := by decide +kernel
private theorem amount : price p_15_3_2_0_0 lg 44252025133313376 ≤ 87418445169814963 := by decide +kernel
theorem cert : Cert p_15_3_2_0_0 vx1 87418445169814963 := approve _ lg mn tickets _ success 44252025133313376 qs92 credit amount
theorem total : totalFee p_15_3_2_0_0 87418445169814963 ≤ 90816903517668539 := by decide +kernel
end p_15_3_2_0_0_v
namespace p_15_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![0,0,4982393018,0],
![0,0,6062100344,0],
![0,89713566794,0,0],
![56239748734,0,0,1363705759],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,879076854809,4830267185,665915835],
![26073430697684,0,171804741095,0],
![45723381469121,0,0,2174],
![0,435280018375,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx36
  | some i => match i.val with
    | 1 => ![720380497283,55813530657,13372966950,223247883]
    | 3 => ![1292712192283,69921835820,23463908790,152202909]
    | 4 => ![1025059918841,70787933057,17782736072,156822263]
    | 5 => vx36
    | 7 => ![1515229168906,101591020563,15854077806,477363501]
    | 9 => ![1515229168906,101591110359,23178658366,477363501]
    | 10 => vx36
    | 12 => ![2397382839172,113495103746,26141983866,303416154]
    | 13 => ![1515229168906,101591020563,15341267406,477363501]
    | 15 => ![2091707843172,108633213898,23067070288,349734654]
    | 16 => ![2626283111172,120683942544,31759055438,266489594]
    | 17 => ![2172184871517,107372471972,22809871126,353608748]
    | 18 => ![1515229168906,101591020563,15341267406,477363501]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt2,rt0,rt1,rt720,rt2,rt132,rt0,(181835083,1435620),(112026836,2409925),rt2,(130201205,2050681),rt0,rt1,rt1,(183220739,1424140),(118334054,2274176),rt1,(74292203,3699731),(30990423,9060209),rt16,rt727,rt251,rt252] [rt22,rt22,rt22,rt22,rt22,rt22,rt268,rt268,rt22,rt22,rt268,rt115,rt115,rt115,rt762,rt115,rt115,rt115,rt762,rt115,(62869577,4398934),rt253,rt253,rt251,rt252],
quote90 11901 69921050692 6427307623 249370572 998535 173224769 1506955 [rt0,rt1,rt0,rt1,rt1,rt11,rt0,(181688293,1436836),rt1,rt3,(152417223,1735953),rt3,rt0,rt7,rt7,rt0,rt0,(159538646,1654605),rt17,(101938618,2660817),(41470387,6737871),rt0,rt0,rt763,rt764] [rt152,rt152,rt152,rt152,rt152,rt152,rt765,rt765,rt152,rt152,rt11,rt188,rt188,rt188,rt11,rt188,rt188,rt188,(107187375,2525348),rt188,(84130044,3254360),rt766,rt766,rt763,rt764],
quote90 11901 70787151885 6393985054 233983305 1085454 176066628 1483410 [rt0,rt2,rt3,rt2,rt1,rt1,rt0,(142235704,1869401),rt0,rt0,(133528568,2000559),rt0,rt3,rt0,rt1,rt0,rt2,rt3,rt4,(86373761,3162824),(36569408,7657330),rt4,(215711262,1188668),(142576106,1864273),(150293157,1760216)] [rt331,rt331,rt331,rt331,rt331,rt331,(91520741,2980851),(91520741,2980851),rt331,rt331,(91520741,2980851),rt424,rt424,rt424,(94241054,2886604),rt424,rt424,rt424,(94241054,2886604),rt424,(74187539,3705446),(142576204,1864272),(142576204,1864272),(142576106,1864273),(150293157,1760216)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt2,rt0,rt3,rt2,rt0,rt3,rt31,rt11,rt7,rt116,rt2,rt99,rt2,rt3,rt0,rt0,rt100,rt1,rt105,rt76,rt0,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt1,rt4,rt1,rt0,rt190,rt133,rt0,rt2,rt116,rt0,rt99,rt0,rt2,rt0,(181747066,1436349),rt100,rt3,(73694659,3732359),rt76,rt1,rt1,rt254,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt255,rt255,rt254,rt20],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt0,rt1,rt2,rt163,rt0,rt134,rt4,rt0,rt116,rt0,rt99,rt4,rt2,rt2,rt1,rt100,rt1,(78691482,3487628),rt76,rt4,(218505778,1172883),rt256,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt257,rt257,rt256,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt0,rt0,rt0,rt3,rt31,rt1,rt0,rt116,rt1,rt99,rt4,rt304,rt2,rt743,rt100,rt1,rt105,rt76,rt4,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 113494320160 4115227092 239834642 1052401 0 0 [rt1,rt1,rt0,rt0,rt1,rt7,rt0,rt0,rt0,rt17,rt3,rt7,rt11,rt11,rt7,rt2,rt2,rt2,rt3,(101880703,2662496),(45821642,6082628),rt1,rt0,(146452841,1805877),rt690] [rt582,rt582,rt582,rt582,rt582,rt582,(115961245,2319748),(115961245,2319748),rt3,(148004864,1786355),rt7,rt425,rt425,rt425,(118681558,2267502),rt425,rt425,rt425,rt7,rt425,(92957338,2931079),(146452940,1805875),(146452940,1805875),(146452841,1805877),rt690],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt4,rt0,rt4,rt191,rt108,rt93,rt31,rt16,rt0,rt116,rt4,rt99,rt16,rt1,rt4,rt0,rt100,rt0,rt105,rt76,rt16,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 108632420905 3885641294 202924386 1260898 0 0 [rt1,rt0,rt0,rt3,rt1,rt17,rt7,rt2,rt3,rt7,(147615230,1790806),rt2,rt2,rt3,rt1,rt3,rt1,(154639853,1710564),rt0,(93456282,2913793),(40224429,6950012),rt1,(218390143,1173536),rt767,rt768] [rt3,rt3,rt3,rt3,rt3,rt3,rt583,rt583,rt3,rt3,rt583,rt189,rt189,rt189,rt769,rt189,rt189,rt189,rt769,rt189,(81602398,3357480),rt770,rt770,rt767,rt768],
quote90 1925 120683154698 9253583 202924386 1260898 0 0 [rt4,rt0,rt4,rt2,rt1,rt0,rt3,rt1,rt0,rt1,(185341064,1406573),rt1,rt0,rt3,rt1,rt4,rt0,rt0,rt4,(117269941,2294614),(50013030,5561895),rt4,rt1,(150300150,1760136),(151788439,1743135)] [rt332,rt332,rt332,rt332,rt332,rt332,(127033127,2107104),(127033127,2107104),rt332,rt332,(127033127,2107104),rt17,rt17,rt17,(129753440,2057426),rt17,rt17,rt17,(129753440,2057426),rt17,(101460313,2674686),(150300249,1760135),(150300249,1760135),(150300150,1760136),(151788439,1743135)],
quote90 11901 107371679672 4717741192 202924386 1260898 0 0 [rt3,rt11,rt7,rt0,rt2,rt0,rt0,rt7,rt0,rt2,rt3,rt2,rt3,rt1,rt2,rt0,rt2,rt3,rt2,(92751626,2938206),(41698044,6699977),rt2,(218123615,1175041),(144170572,1840255),rt20] [rt584,rt584,rt584,rt584,rt584,rt584,(105068435,2575885),(105068435,2575885),(134102040,1991921),(134102040,1991921),(105068435,2575885),rt426,rt426,rt426,(107788748,2511005),rt426,rt426,rt426,(107788748,2511005),rt426,(84591887,3235519),(144170671,1840254),(144170671,1840254),(144170572,1840255),rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt4,rt1,rt108,rt93,rt31,rt4,rt405,rt116,rt1,rt99,rt4,rt304,rt4,rt0,rt100,rt2,rt105,rt76,rt4,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt2,rt1,rt1,rt0,rt108,rt0,rt31,rt0,rt405,rt116,rt0,rt99,rt0,rt2,rt0,rt743,rt100,rt2,rt105,rt76,rt4,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20]]
private theorem success : checkAll p_15_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400511098999812,37980394822324136,35993821928124676,48665062497339352,31666476632129020,43811288826570936,45090113810805072,51326282851137360⟩,⟨19400509669448512,32404883813288144,31468372090630228,41465066926219088,28477324163964120,38148727095654096,38839325856904304,45503049480343488⟩,⟨19400509367080044,28416298805049764,26188681978994756,34276755409915228,24552214890994308,32497390714833552,30795779939331908,37531365019992512⟩,⟨17894652885584920,26319601019478352,26188679411555840,32395805532959924,24552212323555392,30649672839525048,30795777371892992,35964947317516248⟩,⟨16236459478119104,25695724103706568,25267118428452400,31259701304378112,23803500400443220,29891393653766372,29743774566149920,34730760426190316⟩,⟨12609294031492490,25207893386335768,24138285422925776,30564203517559208,19570940236217636,28588046687366136,28377783987448300,33669219016576300⟩,⟨7684784030433717,21541619225587284,20844287245163324,29033828556999572,15921748384373010,27135902167551892,24681011682279444,31468366315511340⟩,⟨7684781748358973,18214684484070076,19687979443850520,27067572766488616,15844219101567178,24443457368769864,24681009400204700,29838766067882088⟩,⟨8642326084,10638728999160636,17287339393627184,25296994598879880,9502783182577932,20351556168956444,21831667860943516,28093798198077936⟩,⟨6626242108,9333362522115366,17287337377543208,24314212803010300,9502781166493956,19020416363132772,21831665844859540,27325436631425316⟩,⟨6350074566,9333362245947824,17287337101375666,24314212526842760,9502780890326414,19020416086965232,21831665568692000,27325436355257776⟩,⟨4297002408,7995361620390338,9188045194524196,23306861199490360,9502778837254256,17655997799409886,18690819734776044,26537865762852764⟩,⟨4194501276,7995361517889206,9188045092023064,17183402415410994,9050265661407798,17195967402669728,18238306558929588,26384008300191516⟩]
private theorem credit : claim92 p_15_8_8_0_0 mn introIndices startCap (flat92 53349117831989464) qs92 = true := by decide +kernel
private theorem amount : price p_15_8_8_0_0 lg 53349117831989464 ≤ 92561010680591036 := by decide +kernel
theorem cert : Cert p_15_8_8_0_0 vx1 92561010680591036 := approve _ lg mn tickets _ success 53349117831989464 qs92 credit amount
theorem total : totalFee p_15_8_8_0_0 92561010680591036 ≤ 95997410182709512 := by decide +kernel
end p_15_8_8_0_0_v
namespace p_15_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx34,
vx0,
![0,0,412101313,1363705759],
![0,89713566794,0,0],
vx0,
![56239748734,0,10632392049,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326117195344,176635008280,665915835],
![26300103750831,553737257352,0,0],
![45496708415974,0,0,0],
![0,264152110528,0,2174],
![0,170350309962,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229168906,101591043920,15341267406,477363501]
  | some i => match i.val with
    | 1 => ![720380497283,55813530657,13372966950,223247883]
    | 3 => ![1292712192283,69921835820,23463908790,152202909]
    | 4 => ![1021894478731,70622233655,17832688790,156069649]
    | 5 => vx37
    | 7 => ![1515229168906,101591043920,15854077806,477363501]
    | 9 => ![1515229168906,101591043920,23178658366,477363501]
    | 10 => vx37
    | 12 => ![2294190591669,112858424892,26780206528,308068514]
    | 13 => ![1515229168906,101591043920,15341267406,477363501]
    | 15 => ![2091707843172,108633213898,23067070288,349734654]
    | 16 => ![2570624017226,119319999313,33061864106,272926758]
    | 17 => ![2134502354617,105285620838,21199125848,377871774]
    | 18 => vx37
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt0,rt1,rt3,rt1,rt0,rt0,rt132,rt2,rt0,(112026836,2409925),rt0,(130201205,2050681),rt2,rt1,rt0,rt2,(118334054,2274176),rt0,(74292203,3699731),(30990423,9060209),rt4,rt727,rt251,rt252] [rt22,rt22,rt22,rt22,rt22,rt22,rt268,rt268,rt22,rt22,rt268,rt115,rt115,rt115,rt762,rt115,rt115,rt115,rt762,rt115,(62869577,4398934),rt253,rt253,rt251,rt252],
quote90 11901 69921050692 6427307623 249370572 998535 173224769 1506955 [rt2,rt2,rt3,rt3,rt2,rt7,rt0,rt2,rt0,rt7,(152417223,1735953),rt96,rt0,rt2,rt3,rt1,rt2,(159538646,1654605),rt17,(101938618,2660817),(41470387,6737871),rt2,rt2,rt763,rt764] [rt152,rt152,rt152,rt152,rt152,rt152,rt765,rt765,rt152,rt152,rt17,rt188,rt188,rt188,rt17,rt188,rt188,rt188,(107187375,2525348),rt188,(84130044,3254360),rt766,rt766,rt763,rt764],
quote90 11901 70621449524 6400360323 234640582 1081741 175522924 1487915 [rt1,rt1,rt0,rt3,rt0,(235998809,1074069),rt1,(142582601,1864175),rt3,rt0,(133305177,2003925),rt0,(154085402,1716897),rt0,rt1,rt0,rt1,(140041332,1902455),rt1,(86510619,3157241),(36511446,7669357),rt1,(215763027,1188376),(142610320,1863758),(150286710,1760290)] [rt333,rt333,rt333,rt333,rt333,rt333,(91367629,2986156),(91367629,2986156),rt333,rt333,(91367629,2986156),rt259,rt259,rt259,(94087941,2891909),rt259,rt259,rt259,(94087941,2891909),rt259,(74069952,3711867),(142610419,1863756),(142610419,1863756),(142610320,1863758),(150286710,1760290)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt1,rt0,rt3,rt7,rt11,rt31,rt7,rt7,rt116,rt7,rt99,rt3,rt1,rt1,rt3,rt100,rt0,rt105,rt76,rt2,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt2,rt2,rt1,rt0,rt0,rt190,rt133,rt0,rt3,rt116,rt0,rt99,rt1,rt2,rt0,rt2,rt100,rt1,(73694659,3732359),rt76,rt4,(210915539,1215758),rt254,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt255,rt255,rt254,rt20],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt0,rt0,rt0,rt0,rt163,rt0,rt134,rt0,rt0,rt116,rt0,rt99,rt4,rt1,rt4,rt1,rt100,(269919084,923536),(78691482,3487628),rt76,rt4,rt1,rt256,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt257,rt257,rt256,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt2,rt1,rt0,rt93,rt31,rt1,rt405,rt116,rt1,rt99,rt4,rt304,rt3,rt743,rt100,rt0,rt105,rt76,rt1,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 112857631626 4143148714 245689893 1019326 0 0 [rt2,rt0,rt2,rt2,rt2,rt7,rt2,rt2,rt1,rt3,(161904768,1627576),rt7,rt3,rt2,rt11,rt0,rt1,(169217445,1544043),rt3,(103629257,2611793),(43932090,6350179),rt2,rt1,(146889980,1799292),(151112079,1750862)] [rt334,rt334,rt334,rt334,rt334,rt334,(110969844,2435135),(110969844,2435135),rt334,rt334,(110969844,2435135),rt427,rt427,rt427,(113690157,2370255),rt427,rt427,rt427,rt17,rt427,(89124046,3063886),(146890078,1799290),(146890078,1799290),(146889980,1799292),(151112079,1750862)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt0,rt1,rt191,rt2,rt1,rt31,rt1,rt3,rt116,rt4,rt99,rt1,rt1,rt4,rt0,rt100,rt0,rt105,rt76,rt4,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 108632420905 3885641294 202924386 1260898 0 0 [rt0,rt2,rt1,rt0,rt1,rt17,rt3,(160187926,1647188),rt7,rt3,(147615230,1790806),rt0,rt2,rt17,rt0,rt3,rt0,rt2,rt1,(93456282,2913793),(40224429,6950012),rt1,(218390143,1173536),rt767,rt768] [rt3,rt3,rt3,rt3,rt3,rt3,rt583,rt583,rt7,rt3,rt583,rt189,rt189,rt189,rt769,rt189,rt189,rt189,rt769,rt189,(81602398,3357480),rt770,rt770,rt767,rt768],
quote90 3671 119319104393 33663919 170456489 1529890 0 0 [rt4,rt0,rt4,rt1,rt1,rt0,rt0,(229596220,1110236),rt0,rt2,rt2,rt2,rt1,rt2,rt1,rt4,rt0,rt3,rt1,(120839279,2226062),(48993860,5682921),rt4,(228747442,1115030),(151192485,1749943),(151675080,1744430)] [rt335,rt335,rt335,rt335,rt335,rt335,(124340910,2158810),(124340910,2158810),rt335,rt335,(124340910,2158810),rt428,rt428,rt428,(127061223,2106564),rt428,rt428,rt428,(127061223,2106564),rt428,(99392747,2734639),(151192584,1749942),(151192584,1749942),(151192485,1749943),(151675080,1744430)],
quote90 11901 105284835932 4803036232 194487318 1330798 0 0 [rt11,rt3,rt11,rt0,rt2,rt2,rt0,rt2,rt0,rt3,rt2,rt1,rt11,rt2,rt7,rt2,rt11,rt11,rt2,(88338625,3091098),(41008039,6814829),rt1,rt0,(143067322,1856874),rt20] [rt585,rt585,rt585,rt585,rt585,rt585,(101918771,2661392),(101918771,2661392),(131775672,2026964),(131775672,2026964),(103245735,2622914),rt429,rt429,rt429,(105966048,2554477),rt429,rt429,rt429,(105966048,2554477),rt429,(83192091,3292626),(143067420,1856872),(143067420,1856872),(143067322,1856874),rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt2,rt1,rt4,rt3,rt0,rt93,rt31,rt1,rt2,rt116,rt4,rt99,rt4,rt304,rt1,rt2,rt100,rt1,rt105,rt76,rt4,rt101,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt3,rt3,rt0,rt0,rt31,rt2,rt405,rt116,rt1,rt99,rt4,rt1,rt1,rt3,rt100,rt1,rt105,rt76,rt1,rt1,rt25,rt20] [rt5,rt5,rt5,rt5,rt5,rt5,rt38,rt38,rt5,rt5,rt38,rt8,rt8,rt8,rt44,rt8,rt8,rt8,rt44,rt8,rt77,rt33,rt33,rt25,rt20]]
private theorem success : checkAll p_15_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227204274855706,35807087998180028,33820515103980568,46491755673195240,29493169807984912,41637982002426832,42916806986660960,49152976026993240⟩,⟨17227202845304386,30231576989144020,29295065266486096,39291760102074952,26304017339819996,35975420271509960,36666019032760176,43329742656199368⟩,⟨17227202607231118,26242992045200708,24015375219145832,32103448650066304,22378908131145380,30324083954984624,28622473179482984,35358058260143584⟩,⟨15721344586042552,24146292719935932,24015371112013520,30222497233417604,22378904024013068,28476364539982720,28622469072350672,33791639017973928⟩,⟨14063149690969456,23522414316556936,23093808641302772,29086391517228472,21630190613293584,27718083866616744,27570464779000296,32557450639040684⟩,⟨10435984547304748,23034583902147968,21964975938737976,28390894033371404,17397630752029860,26414737203178332,26204474503260512,31495909532388496⟩,⟨7719175351333713,18670777323619440,18670972200899996,26860513512736220,13830610681439012,24936623116672092,22507696638016112,29295051271247988⟩,⟨5783592217645193,16041370486596272,17446634329686274,24894258769014448,13670905104093014,22270143371295600,22507695402730544,27665452070407912⟩,⟨9461082764,10231315697286790,15114025101294262,23123680306547016,8817213455829170,19048519692033204,19658353568610592,25920483905744992⟩,⟨7444998764,8975938682895549,15114023085210262,22140898510677404,8817211439745170,17793142677641962,19658351552526592,25152122339092348⟩,⟨7329495262,8975938567392047,15114022969706760,22140898395173904,8817211324241668,17793142562138460,19658351437023088,25152122223588848⟩,⟨5724351048,7689177588982910,8124185716466082,21133547515749436,8659348080329755,16506381583729320,16783528072444792,24364552079111780⟩,⟨5621456388,7689177486088250,8124185613571422,15813357478203284,8246998341436108,16086514623941974,16371178333551144,24210694616057008⟩]
private theorem credit : claim92 p_15_9_8_0_0 mn introIndices startCap (flat92 51175811007845360) qs92 = true := by decide +kernel
private theorem amount : price p_15_9_8_0_0 lg 51175811007845360 ≤ 90387703856456612 := by decide +kernel
theorem cert : Cert p_15_9_8_0_0 vx1 90387703856456612 := approve _ lg mn tickets _ success 51175811007845360 qs92 credit amount
theorem total : totalFee p_15_9_8_0_0 90387703856456612 ≤ 93786162204310188 := by decide +kernel
end p_15_9_8_0_0_v
namespace p_16_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,2186221044,599282357],
vx0,
vx38,
![3233678110850,0,24471555499,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13615618,22922848,0],
![16638619198338,766940447066,198362150471,1124984921],
![27975416710228,16761359178,0,0],
![0,273538947922,0,295281418],
![26360447061981,178462160386,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380439628,55813676402,13372966749,223248591]
    | 3 => ![1491322125628,71428008797,19614270568,184970973]
    | 4 => ![1105964865275,67063856316,16505996633,204104273]
    | 5 => vx6
    | 7 => ![2144254638523,114490952910,16953919292,429532490]
    | 9 => ![2382449228955,115502247671,23655357599,399800358]
    | 10 => vx6
    | 12 => ![2900080883316,120904321836,23050378980,375155558]
    | 13 => vx6
    | 15 => ![2740174949316,126974837886,21760585633,409069100]
    | 16 => ![3407458295537,128806798022,27142862521,348970458]
    | 17 => ![2577212054507,117127923763,20446133318,392383558]
    | 18 => vx6
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt1,rt2,rt0,rt1,rt359,rt2,rt0,(194329413,1332106),rt1,rt4,rt0,rt1,rt0,rt1,rt4,rt0,rt467,rt468,rt4,rt4,rt771,rt772] [rt55,rt55,rt55,rt55,rt55,rt55,rt103,rt103,rt170,rt170,rt103,rt57,rt57,rt57,rt469,rt57,rt57,rt57,rt0,rt57,rt470,(168383055,1553575),(169013031,1546378),rt771,rt772],
quote90 11901 71427169196 6369360886 255449973 974392 178166659 1466012 [rt0,rt0,rt0,rt1,rt0,rt3,rt1,rt2,rt0,rt17,rt1,rt7,rt0,rt3,rt3,rt1,rt2,rt0,rt7,rt471,rt472,rt16,rt4,rt773,rt774] [rt68,rt68,rt68,rt68,rt68,rt68,rt122,rt122,rt473,rt473,rt122,rt45,rt45,rt45,rt0,rt45,rt45,rt45,rt0,rt45,rt45,(172428107,1513555),(173287897,1506432),rt773,rt774],
quote90 11901 67063073185 6537266082 202924386 1260898 163425649 1610203 [rt2,rt2,rt0,rt0,rt1,rt0,rt1,rt630,rt2,rt1,rt2,rt0,rt1,rt2,rt2,rt0,rt2,rt3,rt4,rt631,rt632,rt16,rt4,rt775,rt776] [rt84,rt84,rt84,rt84,rt84,rt84,rt161,rt161,rt234,rt234,rt161,rt62,rt62,rt62,rt235,rt62,rt62,rt62,rt235,rt62,rt62,rt777,rt777,rt775,rt776],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt1,rt1,rt0,rt2,rt2,rt7,rt56,rt7,rt3,rt73,rt17,rt1,rt3,rt1,rt0,rt1,rt0,rt3,rt37,rt34,rt4,rt1,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt2,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt2,rt2,rt4,rt0,rt78,rt4,rt56,rt0,rt2,rt73,rt3,rt4,rt0,rt2,rt0,rt2,rt16,rt0,rt37,rt34,(400034712,584083),rt0,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 115501439450 4490412885 217021560 1181267 0 0 [rt2,rt2,rt1,rt3,rt3,rt4,rt2,rt474,rt16,rt0,rt475,rt0,rt4,rt4,rt0,rt3,rt4,rt4,rt1,rt476,rt477,rt1,rt4,rt778,rt779] [rt69,rt69,rt69,rt69,rt69,rt69,rt123,rt123,rt203,rt203,rt123,rt46,rt46,rt46,rt274,rt46,rt46,rt46,rt274,rt46,rt46,(168510355,1552120),(172823741,1510277),rt778,rt779],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt2,rt2,rt2,rt0,rt0,rt3,rt56,rt4,rt0,rt73,rt2,rt1,rt1,rt4,rt1,rt0,rt4,rt2,rt37,rt34,rt4,(254529819,977626),rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 120903480763 3790302466 211471297 1212619 0 0 [rt2,rt1,rt0,rt0,rt2,rt0,rt0,(185242783,1407387),rt0,rt3,rt1,rt11,rt0,rt7,rt11,rt0,rt2,rt3,rt7,(146117055,1810935),(121073638,2221561),rt4,rt1,(152499506,1735013),(158017426,1671981)] [rt213,rt213,rt213,rt213,rt213,rt213,rt586,rt586,rt780,rt780,rt586,rt153,rt153,rt153,rt2,rt153,rt153,rt153,rt2,rt153,rt153,(169988098,1535240),(172409372,1513710),(152499506,1735013),(158017426,1671981)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt4,rt3,rt1,rt0,rt78,rt4,rt56,rt0,rt2,rt73,rt4,rt1,rt1,rt0,rt16,rt1,rt4,rt2,rt37,rt34,rt0,rt4,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 126974026199 3009584992 199638330 1288123 0 0 [rt2,rt1,rt2,rt1,rt2,rt2,rt11,rt691,rt11,rt7,rt1,rt4,rt0,rt2,rt3,rt3,rt1,rt0,rt1,rt633,rt634,rt0,rt4,rt60,rt781] [rt85,rt85,rt85,rt85,rt85,rt85,rt162,rt162,rt430,rt3,rt162,rt63,rt63,rt63,rt3,rt63,rt63,rt63,rt0,rt63,rt63,(171525952,1521029),(171525952,1521029),rt60,rt781],
quote90 0 128805950359 0 249017018 1000532 0 0 [rt1,rt3,rt16,rt1,rt4,rt0,rt4,rt782,rt2,rt1,rt1,rt1,rt1,rt0,rt2,rt2,rt1,rt4,rt3,rt479,rt480,rt4,rt0,rt783,rt784] [rt70,rt70,rt70,rt70,rt70,rt70,rt124,rt124,rt225,rt225,rt124,rt47,rt47,rt47,rt4,rt47,rt47,rt47,(268577447,928251),rt47,rt47,(171975480,1517305),(175212443,1490487),rt783,rt784],
quote90 11901 117127127433 4319009227 187579134 1388031 0 0 [rt7,rt2,rt11,rt0,rt0,rt1,rt1,rt2,rt0,rt3,rt3,rt0,rt7,rt1,rt7,rt0,rt7,rt7,rt11,(138982136,1918411),(115161588,2335160),rt4,rt4,rt785,rt61] [rt214,rt214,rt214,rt214,rt214,rt214,rt587,rt587,rt3,(147311088,1794280),rt587,rt154,rt154,rt154,(237256854,1066963),rt154,rt154,rt154,(237256854,1066963),rt154,rt154,(168955067,1547040),(170625642,1528488),rt785,rt61],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt3,rt4,rt1,rt78,rt4,rt56,rt0,rt3,rt73,rt4,rt1,rt4,rt4,rt1,rt3,rt1,rt1,rt37,rt34,rt1,rt1,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt1,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt3,rt1,rt1,rt0,rt1,rt78,rt2,rt56,rt1,rt0,rt73,rt2,rt1,rt2,rt1,rt2,rt0,rt1,rt4,rt37,rt34,rt4,rt4,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt71,rt71,rt60,rt61]]
private theorem success : checkAll p_16_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484728140482560,48064611863806880,46078038969607416,58749279538822088,41750693673611760,53895505868053672,55174330852287816,61410499892620096⟩,⟨29484719248436096,42489093392275728,41552581669617808,51549276505206656,38561533742951728,48232936674641664,48923535435891880,55587259059331064⟩,⟨28628260678554744,36418798660603552,36272891701861896,44360965132782400,34636424613861460,42581600437700696,40879989662199064,47615574742859648⟩,⟨23592734664726632,34607043930756948,36272889991096408,42480016112500520,33465149637061360,40733883419065624,40879987951433576,46049157897056816⟩,⟨21980716019953024,33820305864214672,34863982153324728,41123721336534424,31945628480673644,39757944987503016,39628344058337296,44790612010434480⟩,⟨19191176465146944,32810979038877096,33253573445108136,40210793960949328,27299908761481688,37368934546756280,37973846384394976,43655023802551944⟩,⟨15636887667627362,28510000650977156,29235743210832252,38096558600356008,22928224235709080,35437418860381480,33585699351658708,40973716439927672⟩,⟨10990720309988260,25419252876714936,28568896812302176,35969136355613792,22928223867705668,32383200015022724,33585698983655296,39199903111337536⟩,⟨1455582056002844,11493140185251876,25053261135770492,33859159283765120,13470430014999776,25676931357735804,30223253113506856,37071676955959408⟩,⟨1455581929317392,10261537834118690,25053261009085040,32778680856712224,13470429888314324,24179201004947768,30223252986821404,36231379425292056⟩,⟨1455581752767992,10261537657569290,25053260832535640,32778680680162824,13470429711764924,24179200828398368,30223252810272004,36231379248742656⟩,⟨3220564460,8999145027924343,13199669235094710,31671190072700184,13470429362178904,22644026997057208,26670095376709164,35370074060075180⟩,⟨3119871644,8999144927231527,13199669134401894,22198810941761780,12828980397599684,21994270612119968,26028646412129940,35193936626650220⟩]
private theorem credit : claim92 p_16_0_0_0_0 mn introIndices startCap (flat92 63433365741595824) qs92 = true := by decide +kernel
private theorem amount : price p_16_0_0_0_0 lg 63433365741595824 ≤ 122560422335197310 := by decide +kernel
theorem cert : Cert p_16_0_0_0_0 vx1 122560422335197310 := approve _ lg mn tickets _ success 63433365741595824 qs92 credit amount
theorem total : totalFee p_16_0_0_0_0 122560422335197310 ≤ 126176162192821070 := by decide +kernel
end p_16_0_0_0_0_v
namespace p_16_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,157282875,0],
vx38,
![0,0,26500493668,599282357],
![3233678110850,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,694899165899,22922848,0],
![11697578231578,0,185098564337,1276664901],
![30552689910708,16995669595,0,0],
![0,523821694676,0,278522484],
vx39] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx23
  | some i => match i.val with
    | 1 => ![720380439628,55813593697,13372966749,223248267]
    | 3 => ![1491322125628,71751868579,19614270568,172773147]
    | 4 => ![1105964865275,67063856316,16505996876,198003407]
    | 5 => ![2144254632318,114491041386,16953919168,429532490]
    | 7 => vx23
    | 9 => ![2382449228955,115502287516,23655357599,399945778]
    | 10 => vx23
    | 12 => ![2879060192257,120631159613,22880828516,378142138]
    | 13 => vx23
    | 15 => ![2678491412820,129803981722,22652766368,376368494]
    | 16 => ![3407458295537,141868942348,27142862436,328790014]
    | 17 => ![2577212049316,117127935703,20446132620,393034138]
    | 18 => vx23
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt3,rt2,rt1,rt0,rt2,rt359,rt2,rt2,rt653,rt0,rt16,rt0,rt0,rt1,rt2,rt16,rt2,rt467,rt468,rt1,rt1,rt786,rt787] [rt55,rt55,rt55,rt55,rt55,rt55,rt103,rt103,rt170,rt170,rt103,rt57,rt57,rt57,rt469,rt57,rt57,rt57,rt469,rt57,rt470,(159288242,1657465),(159928399,1650152),rt786,rt787],
quote90 11901 71750977443 6356902616 202924386 1260898 179229142 1457210 [rt3,rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt3,rt17,rt0,rt7,rt0,rt3,rt7,rt1,rt2,rt2,rt2,rt471,rt472,rt4,rt1,rt788,rt789] [rt68,rt68,rt68,rt68,rt68,rt68,rt122,rt122,rt473,rt473,rt122,rt45,rt45,rt45,rt2,rt45,rt45,rt45,rt3,rt45,rt45,(163350944,1611057),(164203265,1601320),rt788,rt789],
quote90 11901 67063073185 6537266082 217184110 1180349 163425649 1610203 [rt2,rt2,rt0,rt0,rt0,rt1,rt0,rt630,rt2,rt2,rt0,rt0,rt1,rt0,rt2,rt0,rt2,rt0,rt1,rt631,rt632,rt16,(245210903,1022032),rt790,rt791] [rt84,rt84,rt84,rt84,rt84,rt84,rt161,rt161,rt234,rt234,rt161,rt62,rt62,rt62,rt235,rt62,rt62,rt62,rt235,rt62,rt62,rt792,rt792,rt790,rt791],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt2,rt0,rt1,rt1,rt3,rt7,rt11,rt56,rt7,rt3,rt3,rt96,rt1,rt17,rt4,rt1,rt0,rt2,rt0,rt37,rt34,rt4,rt3,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt2,rt6,rt6,rt6,rt3,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt1,rt2,rt4,rt0,rt78,rt4,rt56,rt2,rt2,rt73,rt0,rt0,rt3,rt0,rt0,rt0,rt4,rt2,rt37,rt34,rt16,rt215,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 115501439450 4490412885 217021560 1181267 0 0 [rt0,rt0,rt2,rt2,rt1,rt1,rt1,rt474,rt16,rt0,rt475,rt2,rt4,rt4,rt1,rt0,rt4,rt16,rt1,rt476,rt477,rt1,(247729666,1007804),rt793,rt794] [rt69,rt69,rt69,rt69,rt69,rt69,rt123,rt123,rt203,rt203,rt123,rt46,rt46,rt46,rt274,rt46,rt46,rt46,rt274,rt46,rt46,(159406863,1656110),(163739109,1606622),rt793,rt794],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt1,rt0,rt3,rt78,rt0,rt56,rt4,rt3,rt73,rt0,rt1,rt4,rt4,rt0,rt2,rt1,rt0,rt37,rt34,rt4,rt215,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt0,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 120630304280 3802282469 209915782 1221406 0 0 [rt0,rt0,rt0,rt3,rt2,rt3,rt0,rt2,rt1,rt11,rt1,rt11,rt11,rt11,rt3,rt2,rt0,rt1,rt0,(145652532,1817932),(120688730,2228953),rt1,rt1,(145400020,1821736),(153602994,1722408)] [rt204,rt204,rt204,rt204,rt204,rt204,rt478,rt478,(161863603,1628046),(161863603,1628046),rt478,rt139,rt139,rt139,rt1,rt139,rt139,rt139,rt0,rt139,rt139,(160714226,1641176),(163208610,1612682),(145400020,1821736),(153602994,1722408)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt4,rt2,rt4,rt0,rt78,rt635,rt56,rt3,rt1,rt73,rt4,rt4,rt4,rt0,rt1,rt1,rt1,rt1,rt37,rt34,rt1,rt1,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 129803117466 2874458148 207823474 1233224 0 0 [rt2,rt4,rt0,rt2,rt0,rt3,rt3,(182481583,1430264),rt2,rt11,rt0,rt0,rt1,rt2,rt2,rt3,rt3,rt1,rt0,(145027706,1827344),(117016116,2299488),rt4,(246690711,1013673),(144802929,1830730),rt40] [rt3,rt3,rt3,rt3,rt3,rt3,(119088806,2259681),(119088806,2259681),rt2,rt2,(119088806,2259681),rt336,rt336,rt336,rt0,rt336,rt336,rt336,rt0,rt336,rt336,(163052403,1614467),(163052403,1614467),(144802929,1830730),rt40],
quote90 0 141868134593 0 202924386 1260898 0 0 [rt4,rt1,rt1,rt0,rt4,rt1,rt3,rt782,rt0,rt3,rt4,rt1,rt4,rt1,rt0,rt0,rt3,rt4,rt0,rt479,rt480,rt4,rt1,rt795,rt796] [rt70,rt70,rt70,rt70,rt70,rt70,rt124,rt124,rt0,rt225,rt124,rt47,rt47,rt47,rt1,rt47,rt47,rt47,rt4,rt47,rt47,(166127811,1579336),(166127811,1579336),rt795,rt796],
quote90 11901 117127126868 4319009250 187579129 1388031 0 0 [rt17,rt17,rt2,rt2,rt0,rt1,rt3,rt3,rt1,rt1,rt7,rt1,rt7,rt2,rt7,rt1,rt7,rt3,rt11,(138982134,1918411),(115161587,2335161),rt1,rt1,rt797,rt798] [rt216,rt216,rt216,rt216,rt216,rt216,rt588,rt588,rt799,rt799,rt588,rt155,rt155,rt155,(237256852,1066963),rt155,rt155,rt155,rt1,rt155,rt155,(159821256,1651376),(161541010,1631731),rt797,rt798],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt4,rt0,rt78,rt635,rt56,rt1,rt0,rt73,rt4,rt1,rt1,rt4,rt4,rt0,rt16,rt2,rt37,rt34,rt1,rt0,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt2,rt1,rt1,rt1,rt78,rt0,rt56,rt3,rt0,rt73,rt0,rt1,rt0,rt0,rt2,rt0,rt1,rt2,rt37,rt34,rt4,rt1,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt1,rt6,rt6,rt49,rt49,rt42,rt40]]
private theorem success : checkAll p_16_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨29484765442283520,48064649165607848,46078076271408384,58749316840623056,41750730975412728,53895543169854640,55174368154088784,61410537194421064⟩,⟨29484750035297784,42489124179137424,41552612456479504,51549307292068352,38561564529813400,48232967461503360,48923566222753576,55587289846192760⟩,⟨28628291437329516,36418829419378336,36272922460636688,44360995891557176,34636455372636216,42581631196475480,40880020420973824,47615605501634440⟩,⟨23592759622064400,34607068888094704,36272914948434176,42480041069838272,33465174594399092,40733908376403376,40880012908771312,46049182854394576⟩,⟨21980735378345784,33820325222607428,34864001511717500,41123740694927184,31945647839066372,39757964345895776,39628363416730024,44790631368827216⟩,⟨19191195463978400,32810998037708556,33253592443939724,40210812959780904,27299927760313256,37368953545587880,37973865383226528,43655042801383504⟩,⟨15636898640712488,28510011624062828,29235754183917368,38096569573441120,22928235208794200,35370519770754308,33585710324743824,40973727413012800⟩,⟨10844354527520940,25419264047268532,28605502221110468,35969147526166956,22928235038258840,32383211185575844,33585710154208464,39199914281890728⟩,⟨13927017492,11974382209463704,25053271189402640,33859169337397348,17204380592456380,24442454952470900,30223263167139004,37071687009591584⟩,⟨13808089816,10505134448518088,25053271070474964,32778690918102220,17204380473528704,23554347550105860,30223263048211328,36231389486681992⟩,⟨13634285688,10505134274713960,25053270896670836,32778690744298092,17204380299724576,23554347376301732,30223262874407200,36231389312877864⟩,⟨13171017804,8999154978377687,13199679185548054,31671200023153580,13470439312632248,22644036947510552,26670105327162508,35370084010528520⟩,⟨13070324984,8999154877684867,13199679084855234,22198820892215120,12828990348053024,21994280562573308,26028656362583280,35193946577103560⟩]
private theorem credit : claim92 p_16_16_0_0_0 mn introIndices startCap (flat92 63433385371863912) qs92 = true := by decide +kernel
private theorem amount : price p_16_16_0_0_0 lg 63433385371863912 ≤ 120369183349026510 := by decide +kernel
theorem cert : Cert p_16_16_0_0_0 vx1 120369183349026510 := approve _ lg mn tickets _ success 63433385371863912 qs92 credit amount
theorem total : totalFee p_16_16_0_0_0 120369183349026510 ≤ 123984923206650270 := by decide +kernel
end p_16_16_0_0_0_v
namespace p_17_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,167105198654,157282875,0],
![0,0,26500493668,0],
![0,0,0,599282357],
![3233678110850,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13615618,198385073318,1124984921],
![16638619198338,766940447066,0,0],
![375547030190,16761359178,0,0],
![27599869680039,452001108307,0,295281418],
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380439627,55813658521,13372966749,223248591]
    | 3 => ![1491322125627,71428008797,19614270568,184970973]
    | 4 => ![1105964865275,67063856316,16505996633,204104273]
    | 5 => ![2144254632318,114490952910,16953919168,429532490]
    | 7 => ![2144254638523,114490952910,16953919293,429532490]
    | 9 => ![2382449228955,115502247671,23655357599,399800358]
    | 10 => vx6
    | 12 => ![2879040060315,122616633189,23352671317,372586620]
    | 13 => vx6
    | 15 => ![2740174949315,122616633189,21760585633,409069100]
    | 16 => ![3407458295536,129689033011,27142862521,346351880]
    | 17 => ![2577212054506,117127923763,20446133318,392383558]
    | 18 => ![2144254632318,114490952910,16953919168,429532490]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt2,rt0,rt2,rt2,rt1,rt359,rt3,rt1,rt653,rt2,rt16,rt2,rt0,rt2,rt2,rt4,rt4,rt467,rt468,rt16,rt1,rt771,rt772] [rt55,rt55,rt55,rt55,rt55,rt55,rt103,rt103,rt170,rt170,rt103,rt57,rt57,rt57,rt1,rt57,rt57,rt57,rt469,rt57,rt470,(168383055,1553575),(169013031,1546378),rt771,rt772],
quote90 11901 71427169196 6369360886 250671290 991188 178166659 1466012 [rt0,rt1,rt3,rt1,rt0,rt3,rt1,rt0,rt0,rt11,rt1,rt7,rt2,rt7,rt11,rt1,rt1,rt1,rt7,rt471,rt472,rt1,rt4,rt773,rt774] [rt68,rt68,rt68,rt68,rt68,rt68,rt122,rt122,rt0,rt0,rt122,rt45,rt45,rt45,rt2,rt45,rt45,rt45,rt1,rt45,rt45,(172428107,1513555),(173287897,1506432),rt773,rt774],
quote90 11901 67063073185 6537266082 217184110 1180349 163425649 1610203 [rt1,rt0,rt3,rt0,rt0,rt2,rt0,rt630,rt2,rt0,rt1,rt2,rt0,rt1,rt1,rt1,rt1,rt0,rt4,rt631,rt632,rt16,rt1,rt775,rt776] [rt84,rt84,rt84,rt84,rt84,rt84,rt161,rt161,rt234,rt234,rt161,rt62,rt62,rt62,rt235,rt62,rt62,rt62,rt235,rt62,rt62,rt777,rt777,rt775,rt776],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt2,rt0,rt1,rt0,rt0,rt56,rt3,rt7,rt0,rt7,rt0,rt11,rt3,rt2,rt2,rt1,rt1,rt37,rt34,rt4,rt0,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt0,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt2,rt1,rt4,rt2,rt0,rt4,rt56,rt0,rt0,rt73,rt2,rt4,rt1,rt0,rt0,rt3,rt1,rt0,rt37,rt34,(400034712,584083),(254529819,977626),rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 115501439450 4490412885 217021560 1181267 0 0 [rt2,rt0,rt1,rt0,rt0,rt4,rt2,rt474,rt16,rt1,rt475,rt1,rt4,rt1,rt2,rt2,rt4,rt4,rt1,rt476,rt477,rt4,rt1,rt778,rt779] [rt69,rt69,rt69,rt69,rt69,rt69,rt123,rt123,rt203,rt203,rt123,rt46,rt46,rt46,rt274,rt46,rt46,rt46,rt274,rt46,rt46,(168510355,1552120),(172823741,1510277),rt778,rt779],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt4,rt1,rt0,rt1,rt1,rt78,rt3,rt56,rt1,rt0,rt73,rt0,rt4,rt1,rt1,rt0,rt2,rt4,rt0,rt37,rt34,rt1,rt4,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 122615731714 3715212651 214244617 1196953 0 0 [rt0,rt1,rt3,rt1,rt2,rt2,rt0,rt0,rt0,rt17,rt0,rt96,rt3,rt11,rt2,rt0,rt1,rt0,rt3,rt2,(120688359,2228960),rt4,rt4,(152436868,1735728),(157974573,1672471)] [rt589,rt589,rt589,rt589,rt589,rt589,(126654390,2114378),(126654390,2114378),rt2,(161862625,1628058),(126654390,2114378),rt337,rt337,rt337,rt0,rt337,rt337,rt337,rt0,rt337,rt337,rt0,(172616422,1511995),(152436868,1735728),(157974573,1672471)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,(297437123,826816),rt0,rt1,rt1,rt78,rt1,rt56,rt1,rt3,rt73,rt16,rt1,rt2,rt0,rt4,rt0,rt16,rt1,rt37,rt34,rt4,rt4,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt1,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 122615731714 3217751687 199638330 1288123 0 0 [rt0,rt0,rt3,rt0,rt0,rt1,rt17,rt691,rt3,rt7,rt3,rt2,rt3,rt3,rt2,rt11,rt2,rt3,rt0,rt633,rt634,rt4,rt4,rt60,rt781] [rt85,rt85,rt85,rt85,rt85,rt85,rt162,rt162,rt430,rt430,rt162,rt63,rt63,rt63,rt0,rt63,rt63,rt63,rt2,rt63,rt63,rt0,(171525952,1521029),rt60,rt781],
quote90 0 129688227754 0 249017018 1000532 0 0 [rt16,rt2,rt1,rt0,rt1,rt3,rt2,rt782,rt1,rt3,rt0,rt1,rt1,rt0,rt0,rt1,rt0,rt16,rt3,rt479,rt480,rt4,rt4,rt783,rt784] [rt70,rt70,rt70,rt70,rt70,rt70,rt124,rt124,rt225,rt225,rt124,rt47,rt47,rt47,rt4,rt47,rt47,rt47,rt4,rt47,rt47,(172191979,1515511),(175212443,1490487),rt783,rt784],
quote90 11901 117127127433 4319009227 187579134 1388031 0 0 [rt96,rt2,rt2,rt1,rt2,rt3,rt1,(167157742,1567571),rt1,rt3,rt11,rt2,rt11,rt0,rt3,rt2,rt2,rt7,rt7,(138982136,1918411),(115161588,2335160),rt0,rt4,rt785,rt61] [rt214,rt214,rt214,rt214,rt214,rt214,rt587,rt587,(147311088,1794280),(147311088,1794280),rt587,rt154,rt154,rt154,(237256854,1066963),rt154,rt154,rt154,rt1,rt154,rt154,(168955067,1547040),(170625642,1528488),rt785,rt61],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt1,rt1,rt1,rt1,rt78,rt1,rt56,rt0,rt2,rt0,rt4,rt1,rt16,rt4,rt4,rt2,rt4,rt1,rt37,rt34,rt4,rt1,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt2,rt0,rt0,rt78,rt0,rt56,rt0,rt0,rt73,rt1,rt1,rt0,rt0,rt1,rt2,rt1,rt2,rt37,rt34,rt1,rt1,rt60,rt61] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt71,rt71,rt60,rt61]]
private theorem success : checkAll p_17_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686139319366320,44266023042690640,42279450148491176,54950690717705848,37952104852495520,50096917046937432,51375742031171576,57611911071503856⟩,⟨25686130427328560,38690504571168192,37753992848510272,47750687684099120,34762944921844168,44434347853534136,45124946614784344,51788670238223528⟩,⟨24829671857447176,32620209839495988,32474302880754344,40562376311674824,30837835792753896,38783011616593144,37081400841091504,43816985921752096⟩,⟨19794145874519976,30808455140550284,32474301200889760,38681427322293848,29666560846854692,36935294628858968,37081399161226920,42250569106850168⟩,⟨18182127229455312,30021717073716944,31065393362827016,37325132546036704,28147039690175920,35959356197005300,35829755267839572,40992023219936760⟩,⟨15392587674648998,29012390248379380,29454984654610168,36412205170451344,23501319970983724,33570345756258252,34175257593897012,39856435012053968⟩,⟨11838298877129384,24711411860478380,25437154420334288,34297969809858096,19129635445211088,31571920007171432,29787110561160740,37175127649429704⟩,⟨7221841519714054,21620663948869632,24762880350064868,32170547427769148,19129634939860956,28584611087178144,29787110055810608,35401314183492852⟩,⟨1012540431472931,11050098560722038,21254672207925804,30060570355920344,15262433513706654,22500507092829468,26424664185662168,33273088028114724⟩,⟨1012540304788695,9818496209590060,21254672081241568,28980091928868680,15262433387022418,21612399778522800,26424664058977932,32432790497448576⟩,⟨1012540128240119,9818496033041484,21254671904692992,28980091752320104,15262433210473842,21612399601974224,26424663882429356,32432790320900000⟩,⟨2722192000,8556103403398019,11271641421459012,27872601144858960,11971532876352264,20702089385076704,23243171575619276,31571485132234016⟩,⟨2621579848,8556103302785867,11271641320846860,19827742002052880,11401459911256288,20123708999622708,22673098610523300,31395347698889720⟩]
private theorem credit : claim92 p_17_0_0_0_0 mn introIndices startCap (flat92 59634773470290624) qs92 = true := by decide +kernel
private theorem amount : price p_17_0_0_0_0 lg 59634773470290624 ≤ 118761830063843223 := by decide +kernel
theorem cert : Cert p_17_0_0_0_0 vx1 118761830063843223 := approve _ lg mn tickets _ success 59634773470290624 qs92 credit amount
theorem total : totalFee p_17_0_0_0_0 118761830063843223 ≤ 122198102540725683 := by decide +kernel
end p_17_0_0_0_0_v
namespace p_17_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,26657776542,0],
![0,0,0,599282357],
vx0,
![3233678110850,167105198654,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,13615618,185121487184,1276664901],
![11697578231578,694885550281,0,0],
![2689773174558,16995669595,0,278522484],
![27862916736151,523821694676,0,0],
vx39] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380439627,55813593697,13372967083,223248267]
    | 3 => ![1491322125627,71751868579,19614270569,172773147]
    | 4 => ![1105964865275,67063856316,16505996878,198003407]
    | 5 => ![2144254632318,114491041386,16953919169,429532490]
    | 7 => vx24
    | 9 => ![2382449228955,115502287516,23655357599,399945778]
    | 10 => vx24
    | 12 => ![2900080883315,130872367315,23050378934,361860474]
    | 13 => vx24
    | 15 => ![2740175095996,127406618573,21760585634,372330134]
    | 16 => ![3407458295536,132240222540,27142862521,328790014]
    | 17 => ![2577212049315,117127935703,20446132644,393034138]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt2,rt2,rt0,rt1,rt359,rt1,rt0,rt0,rt0,rt4,rt2,rt0,rt1,rt2,rt4,rt1,rt467,rt468,rt16,(241964240,1040372),rt786,rt787] [rt55,rt55,rt55,rt55,rt55,rt55,rt103,rt103,rt170,rt170,rt103,rt57,rt57,rt57,rt1,rt57,rt57,rt57,rt1,rt57,rt470,(159288242,1657465),(159928399,1650152),rt786,rt787],
quote90 11901 71750977443 6356902616 250671290 991188 179229142 1457210 [rt0,rt0,rt3,rt2,rt2,rt2,rt1,rt0,rt0,rt7,rt1,rt7,rt0,rt11,rt11,rt0,rt1,rt3,rt2,rt471,rt472,rt1,rt1,rt788,rt789] [rt68,rt68,rt68,rt68,rt68,rt68,rt122,rt122,rt0,rt2,rt122,rt45,rt45,rt45,rt2,rt45,rt45,rt45,rt0,rt45,rt45,(163350944,1611057),(164203265,1601320),rt788,rt789],
quote90 11901 67063073185 6537266082 217184110 1180349 163425649 1610203 [rt0,rt0,rt1,rt2,rt3,rt0,rt0,rt630,rt2,rt1,rt0,rt2,rt3,rt0,rt0,rt0,rt0,rt0,rt1,rt631,rt632,rt16,(245210903,1022032),rt790,rt791] [rt84,rt84,rt84,rt84,rt84,rt84,rt161,rt161,rt234,rt234,rt161,rt62,rt62,rt62,rt235,rt62,rt62,rt62,rt235,rt62,rt62,rt792,rt792,rt790,rt791],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt0,rt2,rt0,(249322298,998808),rt2,rt0,rt56,rt7,rt3,rt0,rt7,rt0,rt7,rt0,rt1,rt1,rt0,rt0,rt37,rt34,rt1,rt2,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt0,rt6,rt6,rt6,rt3,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt0,rt1,rt4,rt2,rt78,rt0,rt56,rt1,rt0,rt73,rt1,rt4,rt3,rt1,rt3,rt0,rt4,rt0,rt37,rt34,rt16,rt215,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 115501439450 4490412885 217021560 1181267 0 0 [rt0,rt0,rt0,rt3,rt2,rt1,rt0,rt474,rt4,rt3,rt475,rt2,rt1,rt4,rt0,rt0,rt1,rt4,rt0,rt476,rt477,rt16,(247729666,1007804),rt793,rt794] [rt69,rt69,rt69,rt69,rt69,rt69,rt123,rt123,rt203,rt203,rt123,rt46,rt46,rt46,rt274,rt46,rt46,rt46,rt1,rt46,rt46,(159406863,1656110),(163739109,1606622),rt793,rt794],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt1,rt1,rt0,rt78,rt1,rt56,rt16,rt0,rt73,rt1,rt4,rt1,rt16,rt1,rt3,rt1,rt1,rt37,rt34,rt4,rt215,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 130871514081 3353159898 211471297 1212619 0 0 [rt0,rt2,rt1,rt1,rt0,rt1,rt0,rt0,rt0,rt96,rt0,rt7,rt2,rt17,rt7,rt1,rt0,rt3,rt11,(146117055,1810935),(121073638,2221561),rt1,rt2,(145462598,1820793),(153645806,1721919)] [rt213,rt213,rt213,rt213,rt213,rt213,rt586,rt586,rt780,rt780,rt586,rt153,rt153,rt153,rt0,rt153,rt153,rt153,rt1,rt153,rt153,(163324740,1611356),(163324740,1611356),(145462598,1820793),(153645806,1721919)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt1,rt1,(297437113,826816),rt2,rt78,rt4,rt56,rt2,rt3,rt73,rt1,rt0,rt2,rt1,rt4,rt3,rt0,rt1,rt37,rt34,rt4,rt215,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 127405802432 2988961918 199638330 1288123 0 0 [rt0,rt1,rt0,rt0,rt4,rt2,rt3,rt0,rt2,rt2,rt1,rt2,rt3,rt2,rt0,rt2,rt3,rt2,rt2,rt633,rt634,rt4,rt1,(144986561,1827964),(153320132,1725639)] [rt85,rt85,rt85,rt85,rt85,rt85,rt162,rt162,rt430,rt430,rt162,rt63,rt63,rt63,rt0,rt63,rt63,rt63,rt0,rt63,rt63,(162441320,1621447),(162441320,1621447),(144986561,1827964),(153320132,1725639)],
quote90 0 132239378688 0 249017018 1000532 0 0 [rt4,rt2,rt4,rt2,rt1,rt0,rt2,rt1,rt1,rt1,rt1,rt1,rt4,rt2,rt0,rt0,rt2,rt0,rt1,rt479,rt480,rt4,rt4,rt795,rt796] [rt70,rt70,rt70,rt70,rt70,rt70,rt124,rt124,rt225,rt225,rt124,rt47,rt47,rt47,rt4,rt47,rt47,rt47,rt4,rt47,rt47,(163673413,1607373),(166127811,1579336),rt795,rt796],
quote90 11901 117127126868 4319009250 187579129 1388031 0 0 [rt7,rt11,rt7,rt1,rt2,rt1,rt0,(167157739,1567571),rt1,rt2,rt7,rt0,rt3,rt0,rt17,rt0,rt7,rt3,rt2,(138982134,1918411),(115161587,2335161),rt0,(244404044,1026590),rt797,rt798] [rt216,rt216,rt216,rt216,rt216,rt216,rt588,rt588,rt799,rt799,rt588,rt155,rt155,rt155,rt1,rt155,rt155,rt155,(237256852,1066963),rt155,rt155,(159821256,1651376),(161541010,1631731),rt797,rt798],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt4,rt3,rt78,rt635,rt56,rt2,rt0,rt73,rt1,rt4,rt4,rt1,rt4,rt0,rt16,rt1,rt37,rt34,rt4,rt1,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt0,rt1,rt0,rt78,rt0,rt56,rt0,rt0,rt73,rt1,rt1,rt2,rt0,rt1,rt1,rt4,rt1,rt37,rt34,rt1,rt215,rt42,rt40] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40]]
private theorem success : checkAll p_17_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686173062332904,44266056785657224,42279483891457760,54950724460672432,37952138595462104,50096950789904016,51375775774138160,57611944814470440⟩,⟨25686157654836000,38690531798675632,37754020076017712,47750714911606560,34762972149351608,44434375081041576,45124973842291784,51788697465730968⟩,⟨24829699056636524,32620237038685364,32474330079943704,40562403510864184,30837862991943256,38783038815782504,37081428040280864,43817013120941456⟩,⟨19794167241071812,30808476507102124,32474322567441592,38681448688845680,29666582213406524,36935315995410800,37081420527778752,42250590473402000⟩,⟨18182142997062148,30021732841323796,31065409130433856,37325148313643544,28147055457782760,35959371964612140,35829771035446412,40992038987543600⟩,⟨15989099367987488,29012400285204860,29216394028830348,36412215207276752,23501330007809144,33570355793083616,34175267630722428,39856445048879376⟩,⟨7192141621540515,26179382330511628,25437164154379104,34297979543902928,19129645179255908,31638839803928308,29787120295205552,37175137383474512⟩,⟨7192141253544987,21620673820268960,24770317755856408,32170557299168576,19129644811260380,28584620958577560,29787119927210024,35401324054892264⟩,⟨12129159504,11384864464152002,21254680962075972,30060579110070500,15262441680990304,22500516041004888,26424672939812336,33273096782264888⟩,⟨11823733600,9987949761794504,21254680656650068,28980100504277176,15262441375564400,21612408452141612,26424672634386432,32432799072857072⟩,⟨11647185024,9987949585245928,21254680480101492,28980100327728600,15262441199015824,21612408275593036,26424672457837856,32432798896308496⟩,⟨11183269192,8556111864475211,11271649882536204,27872609605936152,11971541337429456,20702097846153896,23243180036696468,31571493593311208⟩,⟨11082567632,8556111763773651,11271649781834644,19827750463040664,11401468372244072,20123717460610492,22673107071511084,31395356159877504⟩]
private theorem credit : claim92 p_17_16_0_0_0 mn introIndices startCap (flat92 59634793284981376) qs92 = true := by decide +kernel
private theorem amount : price p_17_16_0_0_0 lg 59634793284981376 ≤ 116570591262023794 := by decide +kernel
theorem cert : Cert p_17_16_0_0_0 vx1 116570591262023794 := approve _ lg mn tickets _ success 59634793284981376 qs92 credit amount
theorem total : totalFee p_17_16_0_0_0 116570591262023794 ≤ 120006863738906254 := by decide +kernel
end p_17_16_0_0_0_v
namespace p_17_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx7,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx8,
vx0,
![0,0,157282875,0],
![0,0,26500493668,0],
vx38,
![3233678110850,0,0,599282357],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,601801895703,84910728,1459061953],
![6318493667099,0,169084471497,0],
![6366171831576,18472155960,0,281985330],
![26726805735373,431003149066,0,0],
![26838815956500,184439329441,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![720380439627,55813535137,13372966806,223247829]
    | 3 => ![1491322125627,71751806971,19614270568,172772709]
    | 4 => ![1109525541121,67521072733,16449806636,197769369]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![2382449228955,115502300966,23655357599,400095446]
    | 10 => vx25
    | 12 => ![2900067920085,133094425333,23352671316,361861496]
    | 13 => vx25
    | 15 => ![2740175095995,128465630251,21760585633,372329696]
    | 16 => ![3407458295535,133688385325,27142862436,328642116]
    | 17 => ![2577211791299,117127934220,20446132516,393707946]
    | 18 => ![2144254638523,114491040224,16953919168,429532490]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt0,rt0,rt2,rt0,rt359,rt0,rt0,rt0,rt2,rt4,rt0,rt3,rt4,rt1,rt4,rt0,rt467,rt468,rt4,(225433561,1133749),rt654,rt655] [rt55,rt55,rt55,rt55,rt55,rt55,rt103,rt103,rt170,rt170,rt103,rt57,rt57,rt57,rt469,rt57,rt57,rt57,rt1,rt57,rt470,(148351616,1782394),(149002319,1774961),rt654,rt655],
quote90 11901 71750977443 6356902616 250671290 991188 179229142 1457210 [rt0,rt0,rt1,rt0,rt1,rt3,rt3,rt2,rt4,rt3,rt0,rt7,rt0,rt2,rt7,rt2,rt0,rt3,rt0,rt471,rt472,rt4,(231901233,1097215),(137484934,1940963),(148719715,1778190)] [rt68,rt68,rt68,rt68,rt68,rt68,rt122,rt122,rt2,rt473,rt122,rt45,rt45,rt45,rt0,rt45,rt45,rt45,rt0,rt45,rt45,(152106440,1739503),(153277185,1726129),(137484934,1940963),(148719715,1778190)],
quote90 11901 67520264915 6519675986 170456489 1529890 162869309 1616558 [rt1,rt3,rt0,rt0,rt0,rt0,rt3,(172174599,1515655),rt0,rt2,rt1,rt0,rt1,rt0,rt3,rt0,rt2,rt1,rt4,(140961389,1888596),(116994373,2299906),(279378059,890290),rt1,rt656,rt657] [rt193,rt193,rt193,rt193,rt193,rt193,rt271,rt271,rt658,rt658,rt271,rt431,rt431,rt431,(241032773,1045633),rt431,rt431,rt431,(241032773,1045633),rt431,(114017215,2362454),(151109744,1750888),(151109744,1750888),rt656,rt657],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt3,rt0,rt3,rt78,rt11,rt56,rt7,rt3,rt0,rt3,rt0,rt11,rt1,rt1,rt2,rt2,rt3,rt37,rt34,rt4,rt166,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt0,rt6,rt6,rt6,rt1,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt1,rt1,rt3,rt1,rt1,rt78,rt1,rt56,rt0,rt0,rt73,rt1,rt4,rt1,rt0,rt1,rt2,rt4,rt0,rt37,rt34,rt800,rt166,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 115501439450 4490412885 217021560 1181267 0 0 [rt0,rt1,rt0,rt3,rt2,rt0,rt1,rt474,rt1,rt2,rt475,rt0,rt16,rt4,rt0,rt0,rt1,rt4,rt16,rt476,rt477,rt4,rt1,(135470551,1971307),(147341606,1793932)] [rt69,rt69,rt69,rt69,rt69,rt69,rt123,rt123,rt203,rt203,rt123,rt46,rt46,rt46,rt1,rt46,rt46,rt46,rt1,rt46,rt46,(148461248,1781142),(152813029,1731432),(135470551,1971307),(147341606,1793932)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt3,rt3,rt1,rt78,rt0,rt56,rt4,rt0,rt73,rt3,rt4,rt16,rt4,rt0,rt2,rt4,rt0,rt37,rt34,rt4,rt166,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 133093578266 3255712506 214244617 1196953 0 0 [rt0,rt1,rt3,rt2,rt2,rt2,rt0,(187342032,1389996),rt2,rt2,rt0,rt7,rt2,rt96,rt7,rt0,rt1,rt0,rt3,rt2,(121073400,2221565),rt4,rt0,(137011496,1948095),(148395819,1781889)] [rt590,rt590,rt590,rt590,rt590,rt590,(127447655,2099143),(127447655,2099143),(162876407,1616477),(162876407,1616477),(127447655,2099143),rt338,rt338,rt338,rt2,rt338,rt338,rt338,rt1,rt338,rt338,(152605710,1733800),(152605710,1733800),(137011496,1948095),(148395819,1781889)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt4,rt2,rt0,rt1,rt78,rt4,rt56,rt0,rt2,rt73,rt16,rt0,rt0,rt1,rt1,rt1,rt4,rt3,rt37,rt34,rt1,rt166,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 128464825436 2938379443 199638330 1288123 0 0 [rt2,rt0,rt0,rt0,rt1,rt2,rt7,rt691,rt2,rt7,rt2,rt2,rt2,rt3,rt2,rt11,rt2,rt0,rt0,rt633,rt634,rt4,(229235493,1112273),(136535497,1955265),(148070172,1785609)] [rt85,rt85,rt85,rt85,rt85,rt85,rt162,rt162,rt430,rt430,rt162,rt63,rt63,rt63,rt3,rt63,rt63,rt63,rt2,rt63,rt63,(151515240,1746256),(151515240,1746256),(136535497,1955265),(148070172,1785609)],
quote90 0 133687577516 0 202924386 1260898 0 0 [rt1,rt1,rt4,rt1,rt16,rt0,rt0,rt782,rt2,rt0,rt0,rt0,rt4,rt1,rt2,rt0,rt0,rt1,rt1,rt479,rt480,rt1,(234812982,1080767),(138521991,1925342),(149429201,1770085)] [rt70,rt70,rt70,rt70,rt70,rt70,rt124,rt124,rt225,rt225,rt124,rt47,rt47,rt47,rt4,rt47,rt47,rt47,rt4,rt47,rt47,(152745648,1732201),(155201731,1704145),(138521991,1925342),(149429201,1770085)],
quote90 11901 117127126282 4319009274 187579124 1388031 0 0 [rt3,rt2,rt3,rt1,rt1,rt0,rt3,rt2,rt0,rt3,rt3,rt2,rt7,rt1,rt3,rt0,rt3,rt11,rt7,(138982133,1918411),(115161586,2335161),rt1,rt0,(136050357,1962573),(147738271,1789401)] [rt591,rt591,rt591,rt591,rt591,rt591,(115268087,2333061),(115268087,2333061),(147311082,1794280),rt2,(115268087,2333061),rt339,rt339,rt339,(237256849,1066963),rt339,rt339,rt339,rt1,rt339,rt339,(148844237,1776767),(150614930,1756540),(136050357,1962573),(147738271,1789401)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt2,rt1,rt0,rt78,rt635,rt56,rt2,rt0,rt73,rt1,rt4,rt4,rt1,rt4,rt0,rt4,rt2,rt37,rt34,rt800,rt1,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt0,rt1,rt3,rt0,rt1,rt56,rt1,rt4,rt73,rt2,rt4,rt0,rt3,rt0,rt1,rt1,rt0,rt37,rt34,rt1,rt166,rt28,rt29] [rt10,rt10,rt10,rt10,rt10,rt10,rt18,rt18,rt30,rt30,rt18,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29]]
private theorem success : checkAll p_17_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686167991654956,44266051714979280,42279478820779816,54950719389994488,37952133524784160,50096945719226072,51375770703460216,57611939743792496⟩,⟨25686160974713812,38690535118553448,37754023395895520,47750718231484376,34762975469229416,44434378400919392,45124977162169600,51788700785608784⟩,⟨24829702396702576,32620240378751392,32474333420009736,40562406850930208,30837866332009288,38783042155848536,37081431380346888,43817016461007496⟩,⟨19794170356428176,30808479622458480,32474325682797944,38681451804202032,29666585328762880,36935319110767152,37081423643135096,42250593588758352⟩,⟨18182145912013556,30021735756275196,31065412045385260,37325151228594936,28147058372734152,35959374879563548,35829773950397808,40992041902495008⟩,⟨15392605876273120,29012408450003544,29455002856234292,36412223372075464,23501338172607852,33570363957882332,34175275795521136,39856453213678096⟩,⟨11838308867831002,24711421851180912,25437164411035904,34297979800559716,19129645435912720,31638840060585124,29787120551862356,37175137640131312⟩,⟨7304953728235986,21620673983608188,24742114841356704,32170557462507008,19129644974598828,28584621121915804,29787120090548464,35401324218230700⟩,⟨1012548131998554,11050107707450546,21254680995321684,30060579143316368,15262441106374636,22500516275217036,26424672973058052,33273096815510600⟩,⟨1012547826658082,9818505000214124,21254680689981212,28980100537608452,15262440801034164,21612408587196512,26424672667717580,32432799106188228⟩,⟨1012547652855470,9818504826411512,21254680516178600,28980100363805840,15262440627231552,21612408413393900,26424672493914968,32432798932385616⟩,⟨11409238740,8556112090444759,11271650108505752,27872609831905812,11971541563399004,20702098072123444,23243180262666016,31571493819280752⟩,⟨11308545920,8556111989751939,11271650007812932,19827750689018952,11401468598222360,20123717686588780,22673107297489372,31395356385855792⟩]
private theorem credit : claim92 p_17_16_16_0_0 mn introIndices startCap (flat92 59634774355655080) qs92 = true := by decide +kernel
private theorem amount : price p_17_16_16_0_0 lg 59634774355655080 ≤ 113669686704064566 := by decide +kernel
theorem cert : Cert p_17_16_16_0_0 vx1 113669686704064566 := approve _ lg mn tickets _ success 59634774355655080 qs92 credit amount
theorem total : totalFee p_17_16_16_0_0 113669686704064566 ≤ 117105959180947026 := by decide +kernel
end p_17_16_16_0_0_v
namespace p_18_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2950460109,0],
![0,0,205576914,0],
![0,0,28738981603,0],
![4222319259482,148409715954,0,245531703],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![6318493667099,601931794413,169169382224,1446406008],
![6366171831576,22786056868,0,0],
![26726805735373,598228639938,0,286087312],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229165972,101591074124,15408134199,477363124]
  | some i => match i.val with
    | 1 => ![720380497282,55813593101,13372966743,223248349]
    | 3 => ![1497571716299,71837447716,19493133621,172364117]
    | 4 => ![1113158567563,66741839328,16392474512,197531597]
    | 5 => vx41
    | 7 => ![1515229165972,101591074124,15854077599,477363124]
    | 9 => ![1515229165268,101591074124,23178658088,477363124]
    | 10 => vx41
    | 12 => ![2574964773171,114695986132,24116534918,405163274]
    | 13 => vx41
    | 15 => ![2211751983572,110273524175,21973812504,422538734]
    | 16 => ![2780426451242,138833485795,28151017046,376992262]
    | 17 => ![2180084572916,110477372784,22072733126,421737194]
    | 18 => ![1515229162174,101591074124,15341267199,477363124]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt3,rt2,rt0,rt3,rt1,rt132,rt3,rt0,rt184,rt0,rt1,rt2,rt1,rt2,rt3,rt1,rt0,rt592,rt593,rt1,(225011915,1136131),rt594,rt595] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt50,rt50,rt50,rt432,rt50,rt50,rt50,rt432,rt50,rt50,(148316049,1782801),(148723629,1778145),rt594,rt595],
quote90 11901 71836604169 6353608195 250671290 991188 179510101 1454882 [rt2,rt0,rt0,rt2,rt0,rt7,rt0,rt3,rt2,rt7,rt0,rt3,rt0,rt7,rt2,rt2,rt3,rt0,rt3,rt596,rt597,rt4,(231354057,1100306),rt598,rt599] [rt75,rt75,rt75,rt75,rt75,rt75,rt130,rt130,rt227,rt227,rt130,rt51,rt51,rt51,rt0,rt51,rt51,rt51,rt1,rt51,rt51,(152091046,1739679),(152915524,1730261),rt598,rt599],
quote90 11901 66741057877 6549655370 202924386 1260898 162301667 1623042 [rt1,rt2,rt2,rt1,rt0,rt801,rt2,rt600,rt2,rt2,rt601,rt0,rt0,rt2,rt0,rt0,rt0,rt2,rt1,rt602,rt603,(277881334,895550),(228140939,1118456),rt604,rt605] [rt72,rt72,rt72,rt72,rt72,rt72,rt131,rt131,rt217,rt217,rt131,rt52,rt52,rt52,rt218,rt52,rt52,rt52,rt218,rt52,rt52,rt606,rt606,rt604,rt605],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt0,rt0,rt1,rt2,rt11,rt17,rt31,rt7,rt2,rt23,rt0,rt0,rt17,rt1,rt0,rt0,rt1,rt1,rt37,rt34,rt4,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt0,rt6,rt6,rt6,rt3,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt1,rt2,rt1,rt1,rt0,rt190,rt133,rt0,rt86,rt23,rt0,rt4,rt1,rt2,rt2,rt0,rt4,rt0,rt607,rt34,rt800,rt1,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,(148574243,1779851),rt28,rt29],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt4,rt1,rt0,rt163,rt0,rt134,rt4,rt0,rt23,rt1,rt4,rt4,rt2,rt1,rt1,rt4,rt4,rt608,rt34,rt4,rt1,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,(153591079,1722544),rt28,rt29],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt3,rt0,rt0,rt2,rt0,rt0,rt31,rt4,rt0,rt23,rt2,rt4,rt1,rt4,rt2,rt0,rt4,rt0,rt37,rt34,rt1,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 114695145173 4062565578 221252544 1157367 0 0 [rt0,rt3,rt0,rt0,rt0,rt3,rt0,(167475879,1563937),rt0,rt7,rt2,rt2,rt7,rt17,rt7,rt0,rt0,rt2,rt7,(153456255,1724084),(126638522,2114683),rt4,rt2,rt802,rt803] [rt167,rt167,rt167,rt167,rt167,rt167,rt609,rt609,rt2,(166296070,1577414),rt609,rt156,rt156,rt156,rt1,rt156,rt156,rt156,rt0,rt156,rt156,(151310341,1748597),(154233460,1715206),rt802,rt803],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,(269144984,926257),rt1,rt639,rt191,rt108,rt93,rt31,rt2,rt0,rt23,rt4,rt1,rt0,rt0,rt4,rt0,rt4,rt1,rt37,rt34,rt4,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 110272704030 3807295896 201594539 1271916 0 0 [rt0,rt0,rt0,rt3,rt0,rt2,rt11,rt2,rt7,rt3,(164463714,1598345),rt0,rt0,rt7,rt0,rt7,rt0,rt1,rt4,(147585783,1791143),(119987733,2242416),rt4,(231127595,1101585),(136834989,1950754),rt2] [rt610,rt610,rt610,rt610,rt610,rt610,(87915000,3105774),(87915000,3105774),rt3,(143872751,1844741),(87915000,3105774),rt340,rt340,rt340,rt0,rt340,rt340,rt340,rt0,rt340,rt340,(150268476,1760498),(152765842,1731971),(136834989,1950754),rt2],
quote90 0 138832671874 0 202924386 1260898 0 0 [rt4,rt2,rt1,rt0,rt1,rt2,rt1,rt648,rt0,rt0,rt804,rt1,rt4,rt1,rt0,rt1,rt1,rt4,rt0,rt649,rt650,rt0,rt1,rt805,rt806] [rt87,rt87,rt87,rt87,rt87,rt87,rt168,rt168,rt261,rt261,rt168,rt65,rt65,rt65,rt4,rt65,rt65,rt65,rt4,rt65,rt65,(156996804,1683640),(156996804,1683640),rt805,rt806],
quote90 11901 110476579586 4590835398 202502069 1264397 0 0 [rt11,rt7,rt11,rt0,rt1,rt2,rt0,(153282811,1726065),rt2,rt2,rt3,rt1,rt7,rt0,rt3,rt0,rt3,rt7,rt7,(147856798,1788047),(119407873,2253553),rt0,rt2,(136740715,1952174),(148210569,1784006)] [rt611,rt611,rt611,rt611,rt611,rt611,(86720369,3148684),(86720369,3148684),rt3,(141917740,1874190),(86720369,3148684),rt341,rt341,rt341,rt1,rt341,rt341,rt341,(246005086,1017546),rt341,rt341,(150316506,1759949),(152833596,1731197),(136740715,1952174),(148210569,1784006)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt0,rt1,rt2,rt108,rt93,rt31,rt2,rt0,rt23,rt4,rt1,rt4,rt1,rt4,rt0,rt4,rt1,rt37,rt34,rt4,rt1,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 101590214412 5208874427 141358960 1882608 0 0 [rt2,rt2,rt1,rt2,rt2,(177104916,1474808),rt0,(107000874,2529796),rt0,rt86,rt23,rt3,rt4,rt0,rt0,rt0,rt3,rt4,rt0,(129597623,2059773),rt34,rt4,rt1,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt53,(148268802,1783340),rt28,rt29]]
private theorem success : checkAll p_18_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨22932520804871824,41512404528196144,39525831633996680,52197072203211352,35198486338001024,47343298532442944,48622123516677072,54858292557009360⟩,⟨22932511174412840,35936885318252468,35000373595594552,44997068431183408,32009325668928448,41680728600618416,42371327361868624,49035050985307816⟩,⟨22932511003584256,31948300441553844,29720683615498972,37808757046419440,28084216527498524,36029392351337760,34327781575836120,41063366656496720⟩,⟨21426651428483976,29851599562377360,29720677954454948,35927804075859024,28084210866454500,34181671382424148,34327775914792096,39496945860415344⟩,⟨19768455283004164,29227719908591472,28799114233337308,34791697109263004,27335496205328132,33423389458651276,33275770371034824,38262756231075216⟩,⟨17730126247683784,28739884621940572,27034740266295992,34096194753163988,23102931471822440,32120037922970920,31909775223053104,37201210252181096⟩,⟨13424474563087214,24376076535371568,24376271412653488,32565812724489712,19376205551132080,30692381062267104,28212995849769600,35000350483001480⟩,⟨10425055761714090,21746668169973828,23417890547892280,30599556452393036,19376202787471608,27975441054674452,28212993086109128,33370749753786508⟩,⟨934102728925921,10999742201703536,20819322326275108,28828977531527660,10885773458568992,22405294234848536,25363650793591440,31625781130725848⟩,⟨934100770504561,9764692455211302,20819320367853748,27846195793320708,10885771500147632,20991854144368336,25363648835170080,30857419621735844⟩,⟨934100553229037,9764692237935778,20819320150578224,27846195576045184,10885771282872108,20991853927092812,25363648617894556,30857419404460320⟩,⟨9222756740,8498768080709422,10898842485352032,26838846127311244,10885771108418396,19543079667278788,21784604371013688,30069850690673752⟩,⟨9122153344,8498767980106026,10898842384748636,19397601242701316,10367401394212062,19017159967314944,21266234656807356,29915993229910236⟩]
private theorem credit : claim92 p_18_16_16_0_0 mn introIndices startCap (flat92 56881141869289880) qs92 = true := by decide +kernel
private theorem amount : price p_18_16_16_0_0 lg 56881141869289880 ≤ 107875834597848890 := by decide +kernel
theorem cert : Cert p_18_16_16_0_0 vx1 107875834597848890 := approve _ lg mn tickets _ success 56881141869289880 qs92 credit amount
theorem total : totalFee p_18_16_16_0_0 107875834597848890 ≤ 111491574455472650 := by decide +kernel
end p_18_16_16_0_0_v
namespace p_19_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,2950460109,0],
vx42,
![0,0,28944558516,245531703],
vx43,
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
![27975416710228,20943367327,0,298153144],
![0,434919162499,0,0],
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![720380497283,55813555715,13372966744,223248242]
    | 3 => ![1497571716299,71510990538,19493133621,184660442]
    | 4 => ![1113158567564,66741839328,16392474433,203747022]
    | 5 => vx27
    | 7 => ![1515229162174,101591029388,15854077669,477363124]
    | 9 => ![1515229165268,101591029388,23178658320,477363124]
    | 10 => vx27
    | 12 => ![2574954671073,115270870266,24354031089,406069827]
    | 13 => ![1515229165972,101591029388,15341267200,477363124]
    | 15 => ![2181550738352,110508060423,22087578189,425603167]
    | 16 => ![2780426451243,124522482302,28151017046,395868807]
    | 17 => ![2187861846172,109779674338,21734206065,425289267]
    | 18 => vx27
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt2,rt3,rt1,rt0,rt0,rt132,rt1,rt2,rt184,rt2,rt1,rt2,rt2,rt2,rt1,rt4,rt3,rt592,rt593,rt1,rt1,(150464333,1758261),(156625094,1687886)] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt50,rt50,rt50,rt1,rt50,rt50,rt50,rt432,rt50,rt50,(168341756,1554046),(168734341,1549562),(150464333,1758261),(156625094,1687886)],
quote90 11901 71510170956 6366167458 250671290 991188 178439005 1463756 [rt2,rt0,rt0,rt2,rt3,rt11,rt0,rt2,rt2,rt2,rt2,rt11,rt2,rt7,rt7,rt2,rt1,rt3,rt3,rt596,rt597,rt4,rt1,(152778022,1731831),(158207968,1669805)] [rt75,rt75,rt75,rt75,rt75,rt75,rt130,rt130,rt227,rt227,rt130,rt51,rt51,rt51,rt0,rt51,rt51,rt51,rt3,rt51,rt51,(172411429,1513693),(172926236,1509428),(152778022,1731831),(158207968,1669805)],
quote90 11901 66741057877 6549655370 215690397 1188786 162301667 1623042 [rt1,rt0,rt2,rt0,rt1,rt801,rt0,rt600,rt1,rt3,rt601,rt0,rt3,rt1,rt2,rt0,rt1,rt1,rt4,rt602,rt603,rt16,rt1,(151633629,1744904),(157425049,1678748)] [rt72,rt72,rt72,rt72,rt72,rt72,rt131,rt131,rt217,rt217,rt131,rt52,rt52,rt52,rt218,rt52,rt52,rt52,rt218,rt52,rt52,(170802497,1527023),(170802497,1527023),(151633629,1744904),(157425049,1678748)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt1,rt2,rt0,rt3,rt7,rt31,rt7,rt0,rt23,rt3,rt1,rt3,rt2,rt2,rt3,rt2,rt1,rt37,rt34,rt4,rt3,rt60,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt0,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt3,rt2,rt4,rt2,rt2,rt190,rt133,rt2,rt3,rt23,rt2,rt4,rt4,rt2,rt0,rt0,rt4,rt1,rt607,rt34,(400869908,582511),rt4,rt60,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt71,(168584955,1551268),rt60,rt61],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt0,rt2,rt1,rt163,rt0,rt134,rt4,rt2,rt23,rt0,rt4,rt16,rt0,rt0,rt4,rt16,rt16,rt608,rt34,rt4,(262651468,949080),rt60,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt71,(173601791,1503831),rt60,rt61],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt3,rt2,rt2,rt2,rt0,rt31,rt4,rt0,rt23,rt2,rt16,rt4,rt16,rt1,rt2,rt4,rt2,rt37,rt34,rt4,rt4,rt60,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 115270015152 4037354974 223431406 1145059 0 0 [rt2,rt2,rt0,rt0,rt2,rt17,rt1,rt2,rt3,rt17,rt0,rt7,rt3,rt7,rt11,rt0,rt3,rt2,rt7,(154106929,1716651),(126638335,2114686),rt4,rt4,(153404211,1724678),(158636365,1664911)] [rt612,rt612,rt612,rt612,rt612,rt612,(101616626,2670153),(101616626,2670153),(166295440,1577421),rt2,(101616626,2670153),rt342,rt342,rt342,rt4,rt342,rt342,rt342,rt0,rt342,rt342,(171819416,1518598),(174406841,1497162),(153404211,1724678),(158636365,1664911)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt1,rt1,rt191,rt0,rt1,rt31,rt1,rt86,rt23,rt1,rt4,rt2,rt1,rt4,rt2,rt4,rt0,rt37,rt34,rt4,rt4,rt60,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 110507173913 3796096832 202638256 1263269 0 0 [rt2,rt0,rt1,rt2,rt1,rt3,rt7,(153385897,1724888),rt11,rt11,(162332372,1622692),rt0,rt1,rt3,rt1,rt3,rt0,rt2,rt0,(147897468,1787582),(119434720,2253037),rt1,rt4,(152233052,1738057),(157835135,1674064)] [rt613,rt613,rt613,rt613,rt613,rt613,(86775679,3146428),(86775679,3146428),(142008255,1872827),(142008255,1872827),(86775679,3146428),rt343,rt343,rt343,rt2,rt343,rt343,rt343,rt2,rt343,rt343,(170650683,1528281),(172854476,1510023),(152233052,1738057),(157835135,1674064)],
quote90 0 124521590523 0 250671290 991188 0 0 [rt4,rt0,rt4,rt0,rt1,rt1,rt2,rt648,rt2,rt1,rt804,rt1,rt1,rt3,rt2,rt0,rt1,rt4,rt0,rt649,rt650,rt4,rt4,(154015898,1717691),(159054841,1660131)] [rt87,rt87,rt87,rt87,rt87,rt87,rt168,rt168,rt261,rt261,rt168,rt65,rt65,rt65,rt807,rt65,rt65,rt65,rt807,rt65,rt65,(174089620,1499790),(177007516,1475615),(154015898,1717691),(159054841,1660131)],
quote90 11901 109778875244 4619352493 199396315 1290128 0 0 [rt7,rt3,rt7,rt2,rt3,rt1,rt3,rt3,rt1,rt0,rt11,rt1,rt17,rt2,rt0,rt0,rt3,rt11,rt3,(146929327,1798699),(119550282,2250818),rt1,rt4,(152251840,1737842),(157847989,1673917)] [rt614,rt614,rt614,rt614,rt614,rt614,(87013760,3136999),(87013760,3136999),rt3,(142397874,1866958),(87013760,3136999),rt344,rt344,rt344,rt1,rt344,rt344,rt344,rt1,rt344,rt344,(170471968,1529761),(172612440,1512028),(152251840,1737842),(157847989,1673917)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt0,rt4,rt2,rt108,rt93,rt31,rt2,rt0,rt23,rt1,rt1,rt1,rt1,rt4,rt0,rt4,rt1,rt37,rt34,rt1,rt4,rt60,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt71,rt71,rt60,rt61],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt2,rt0,rt2,rt0,rt0,rt31,rt1,rt0,rt23,rt2,rt16,rt0,rt0,rt0,rt0,rt0,rt1,rt37,rt34,rt4,rt4,rt60,rt61] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt71,rt71,rt60,rt61]]
private theorem success : checkAll p_19_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400520746324092,37980404469648408,35993831575448948,48665072144663624,31666486279453292,43811298473895208,45090123458129344,51326292498461632⟩,⟨19400515642699524,32404889786539152,31468378063881236,41465072899470088,28477330137215128,38148733068905096,38839331830155312,45503055453594496⟩,⟨19400515492982472,28416304930952076,26188688104897184,34276761535817668,24552221016896736,32497396840735984,30795786065234340,37531371145894936⟩,⟨17894659168492610,26319607302386000,26188685694463576,32395811815867668,24552218606463128,30649679122432784,30795783654800732,35964953600423984⟩,⟨16236465871643042,25695730497230560,25267124821976388,31259707697902100,23803506793967212,29891400047290364,29743780959673916,34730766819714304⟩,⟨12609300796191684,25207900151034900,24138292187624900,30564210282258340,19570947000916784,28588053452065268,28377790752147440,33669225781275432⟩,⟨9892494466013672,20844096438298908,20844291315579940,29033832627416176,15844225454058518,27160400965193344,24681015752696052,31468370385927944⟩,⟨7193911450530253,18214685644343688,19810698468649720,27067573926762228,15844220261840778,24443458529043468,24681010560478312,29838767228155696⟩,⟨9760890172,10638730117724724,17287340512191278,25296995717443976,9502784301142020,20351557287520532,21831668979507612,28093799316642024⟩,⟨5756417304,9333361652290562,17287336507718410,24314211933185496,9502780296669152,19020415493307968,21831664975034744,27325435761600512⟩,⟨5539140902,9333361435014160,17287336290442008,24314211715909096,9502780079392750,19020415276031568,21831664757758344,27325435544324112⟩,⟨3598979828,7995360922367758,9188044496501616,23306860501467780,9502778139231676,17655997101387306,18690819036753464,26537865064830184⟩,⟨3498367680,7995360821755610,9188044395889468,17183401719277398,9050264965274202,17195966706536132,18238305862795992,26384007604057920⟩]
private theorem credit : claim92 p_19_0_0_0_0 mn introIndices startCap (flat92 53349134032072896) qs92 = true := by decide +kernel
private theorem amount : price p_19_0_0_0_0 lg 53349134032072896 ≤ 109416970815297445 := by decide +kernel
theorem cert : Cert p_19_0_0_0_0 vx1 109416970815297445 := approve _ lg mn tickets _ success 53349134032072896 qs92 credit amount
theorem total : totalFee p_19_0_0_0_0 109416970815297445 ≤ 112853243292179905 := by decide +kernel
end p_19_0_0_0_0_v
namespace p_19_16_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,3124749778,0],
vx0,
![0,0,0,245531703],
![4222319259482,148409715954,28770268847,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,185121487184,1264057593],
![11697578231578,695029064609,0,0],
![2397746611114,21059293189,0,282575829],
![28154943299595,336358826619,0,0],
![26577749408261,170499306802,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229165972,101591203388,15341267200,477363124]
  | some i => match i.val with
    | 1 => ![720380497283,55813530657,13372966744,223248475]
    | 3 => ![1497571716299,71837463527,19493133526,172364555]
    | 4 => ![1113158567564,66741839328,16392474788,197532035]
    | 5 => vx44
    | 7 => ![1515229167946,101591203388,15854077600,477363124]
    | 9 => ![1515229167946,101591203388,23178658089,477363124]
    | 10 => ![1515229165972,101591203388,15341267200,477363124]
    | 12 => ![2574963414898,114771721707,24147809009,400747029]
    | 13 => vx44
    | 15 => ![2183739901172,110553648738,22109741179,418677289]
    | 16 => ![2780426451243,136011207557,28151017046,377172280]
    | 17 => ![2196160198222,109035327392,21373010389,425133409]
    | 18 => vx44
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt0,rt1,rt0,rt0,rt2,rt0,rt132,rt1,rt0,rt184,rt0,rt4,rt0,rt0,rt1,rt1,rt1,rt0,rt592,rt593,rt16,rt1,rt808,rt809] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt50,rt50,rt50,rt432,rt50,rt50,rt50,rt0,rt50,rt50,(159249759,1657904),(159649709,1653336),rt808,rt809],
quote90 11901 71836604169 6353608195 256488544 970741 179510101 1454882 [rt1,rt0,rt2,rt2,rt2,rt11,rt3,rt2,rt0,rt11,rt0,rt0,rt2,rt11,rt7,rt0,rt0,rt1,rt7,rt596,rt597,rt1,rt1,rt810,rt811] [rt75,rt75,rt75,rt75,rt75,rt75,rt130,rt130,rt227,rt227,rt130,rt51,rt51,rt51,rt2,rt51,rt51,rt51,rt0,rt51,rt51,(163334287,1611247),(163841604,1605452),rt810,rt811],
quote90 11901 66741057877 6549655370 202924386 1260898 162301667 1623042 [rt0,rt0,rt1,rt0,rt0,rt801,rt0,rt600,rt3,rt2,rt601,rt2,rt2,rt1,rt1,rt2,rt3,rt1,rt1,rt602,rt603,rt16,(244671618,1025078),rt812,rt813] [rt72,rt72,rt72,rt72,rt72,rt72,rt131,rt131,rt217,rt217,rt131,rt52,rt52,rt52,rt218,rt52,rt52,rt52,rt218,rt52,rt52,rt814,rt814,rt812,rt813],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt0,rt4,rt0,rt3,rt17,rt31,rt11,rt3,rt23,rt2,rt1,rt7,rt0,rt1,rt2,rt3,rt0,rt37,rt34,rt4,rt0,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt0,rt6,rt6,rt6,rt3,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt3,rt3,rt0,rt4,rt1,rt2,rt1,rt133,rt0,rt3,rt23,rt2,rt1,rt0,rt1,rt0,rt0,rt4,rt2,rt607,rt34,(379267976,623186),(241316580,1044030),rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt49,(159500323,1655042),rt42,rt40],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt0,rt2,rt2,rt2,rt0,rt1,rt134,rt1,rt0,rt23,rt2,rt1,rt4,rt2,rt3,rt0,rt4,rt4,rt608,rt34,rt1,(241316580,1044030),rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt49,(164517159,1597735),rt42,rt40],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt0,rt0,rt2,rt0,rt2,rt2,rt31,rt4,rt86,rt23,rt0,rt4,rt1,rt1,rt1,rt1,rt1,rt2,rt37,rt34,rt4,rt215,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 114770844440 4059245828 221539458 1155746 0 0 [rt0,rt0,rt3,rt2,rt0,rt11,rt1,rt2,rt0,rt3,rt2,rt2,rt3,rt7,rt7,rt2,rt2,rt0,rt3,(153541936,1723105),(126638497,2114683),rt16,rt0,(146367329,1807165),(154264763,1714848)] [rt219,rt219,rt219,rt219,rt219,rt219,(101616961,2670144),(101616961,2670144),rt2,(166295987,1577415),(101616961,2670144),rt345,rt345,rt345,rt0,rt345,rt345,rt345,rt0,rt345,rt345,(162508864,1620676),(165180961,1590152),(146367329,1807165),(154264763,1714848)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt4,rt191,rt3,rt93,rt31,rt0,rt0,rt23,rt1,rt4,rt2,rt1,rt1,rt1,rt4,rt1,rt37,rt34,rt1,rt215,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 110552852976 3793915047 202841592 1261584 0 0 [rt0,rt1,rt1,rt0,rt0,rt17,rt3,(153539810,1723129),rt3,rt7,rt2,rt3,rt1,rt17,rt1,rt3,rt0,rt2,rt1,(147958190,1786889),(119474804,2252267),rt16,(247799133,1007412),rt815,rt816] [rt220,rt220,rt220,rt220,rt220,rt220,rt615,rt615,(142143399,1870791),(142143399,1870791),rt615,rt157,rt157,rt157,rt0,rt157,rt157,rt157,rt3,rt157,rt157,(161433686,1632957),(163785024,1606098),rt815,rt816],
quote90 0 136010379135 0 202924386 1260898 0 0 [rt1,rt2,rt4,rt2,rt1,rt0,rt0,rt648,rt3,rt0,rt804,rt2,rt4,rt0,rt3,rt2,rt0,rt1,rt2,rt649,rt650,rt1,rt4,rt817,rt818] [rt87,rt87,rt87,rt87,rt87,rt87,rt168,rt168,rt261,rt261,rt168,rt65,rt65,rt65,rt4,rt65,rt65,rt65,rt1,rt65,rt65,rt819,rt819,rt817,rt818],
quote90 11901 109034450961 4649779159 196082593 1317581 0 0 [rt3,rt2,rt7,rt1,rt0,rt3,rt0,rt17,rt0,rt2,rt7,rt2,rt7,rt0,rt2,rt1,rt3,rt2,rt11,(145939749,1813606),(119702234,2247899),rt0,(247035681,1011724),(145239636,1824152),rt40] [rt651,rt651,rt651,rt651,rt651,rt3,(87326814,3126153),(87326814,3126153),rt3,(142910186,1859241),(87326814,3126153),rt346,rt346,rt346,rt1,rt346,rt346,rt346,rt0,rt346,rt346,(161046641,1637379),(163280414,1611862),(145239636,1824152),rt40],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt1,rt1,rt2,rt3,rt1,rt31,rt2,rt2,rt23,rt1,rt1,rt4,rt16,rt16,rt1,rt4,rt0,rt37,rt34,rt4,rt1,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt0,rt0,rt0,rt2,rt0,rt31,rt0,rt86,rt23,rt1,rt4,rt1,rt0,rt2,rt1,rt1,rt0,rt37,rt34,rt4,rt215,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40]]
private theorem success : checkAll p_19_16_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400585798828892,37980469522153208,35993896627953748,48665137197168424,31666551331958092,43811363526400008,45090188510634144,51326357550966432⟩,⟨19400573074363000,32404947218202628,31468435495544712,41465130331133568,28477387568878612,38148790500568576,38839389261818784,45503112885257968⟩,⟨19400572829758716,28416362267728312,26188745441673424,34276818872593908,24552278353672980,32497454177512224,30795843402010584,37531428482671184⟩,⟨17894705035188856,26319653169082244,26188731561159820,32395857682563912,24552264473159376,30649724989129028,30795829521496980,35964999467120232⟩,⟨16236500646319168,25695765271907232,25267159596653060,31259742472578772,23803541568643872,29891434821967036,29743815734350592,34730801594390980⟩,⟨12609334782033854,25207934136876896,24138326173466840,30564244268100348,19570980986758792,28588087437907276,28377824737989448,33669259767117440⟩,⟨9892512652718002,20844114625003200,20844309502284272,29033850814120500,15844243640762764,27160419151897720,24681033939400388,31468388572632276⟩,⟨6904763804925233,18214705208138852,19883009834794972,27067593490557424,15844239825635888,24443478092838676,24681030124273512,29838786791950892⟩,⟨595807341921544,10441775254577792,17287357882107058,25297013087359744,9502801671057796,20351574657436308,21831686349423376,28093816686557800⟩,⟨595806612981832,9233680303226272,17287357153167346,24314232578634428,9502800942118084,19020436138756900,21831685620483664,27325456407049444⟩,⟨595806395705432,9233680085949872,17287356935890946,24314232361358028,9502800724841684,19020435921480500,21831685403207264,27325456189773044⟩,⟨20257023668,7995377580411598,9188061154545456,23306877159511620,9502794797275516,17656013759431146,18690835694797304,26537881722874024⟩,⟨20156411520,7995377479799450,9188061053933308,17183418377321238,9050281623318042,17195983364579972,18238322520839832,26384024262101760⟩]
private theorem credit : claim92 p_19_16_0_0_0 mn introIndices startCap (flat92 53349195481780888) qs92 = true := by decide +kernel
private theorem amount : price p_19_16_0_0_0 lg 53349195481780888 ≤ 107234558886398771 := by decide +kernel
theorem cert : Cert p_19_16_0_0_0 vx1 107234558886398771 := approve _ lg mn tickets _ success 53349195481780888 qs92 credit amount
theorem total : totalFee p_19_16_0_0_0 107234558886398771 ≤ 110670831363281231 := by decide +kernel
end p_19_16_0_0_0_v
namespace p_19_16_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,148409715954,2159048965,0],
![0,0,1273447401,245531703],
![0,0,28462522259,0],
vx43,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,601931794413,169169382224,1446406008],
![6318493667099,0,0,0],
![7037653480012,22786056868,0,0],
![26055324086937,598228639938,0,286087312],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229165972,101591074124,15341267200,477363124]
  | some i => match i.val with
    | 1 => ![720380497282,55813593101,13372966744,223248349]
    | 3 => ![1497571716299,71837447716,19493133606,172364117]
    | 4 => ![1113158567563,66741839328,16392474513,197531597]
    | 5 => ![1515229162174,101591074124,15341267200,477363124]
    | 7 => ![1515229162174,101591074124,15854077600,477363124]
    | 9 => ![1515229165268,101591074124,23178658089,477363124]
    | 10 => ![1515229165972,101591074124,15341267574,477363124]
    | 12 => ![2602270265171,114695986132,24116534918,405163274]
    | 13 => ![1515229162174,101591074124,15341267574,477363124]
    | 15 => ![2182844010454,110534956490,22100671834,421510894]
    | 16 => ![2788805726192,138263283405,27954881004,376444762]
    | 17 => ![2187762998956,109788556515,21738509709,424444034]
    | 18 => ![1515229162174,101591074124,15341267574,477363124]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt2,rt3,rt1,rt2,rt0,rt132,rt2,rt0,rt184,rt0,rt4,rt3,rt2,rt1,rt0,rt4,rt3,rt592,rt593,rt4,rt1,rt594,rt595] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt50,rt50,rt50,rt432,rt50,rt50,rt50,rt1,rt50,rt50,(148316049,1782801),(148723629,1778145),rt594,rt595],
quote90 11901 71836604169 6353608195 250671290 991188 179510101 1454882 [rt1,rt0,rt1,rt1,rt0,rt96,rt0,(154113470,1716577),rt0,rt7,rt0,rt17,rt3,rt7,rt3,rt1,rt2,rt2,rt3,rt596,rt597,rt1,rt1,rt598,rt599] [rt75,rt75,rt75,rt3,rt75,rt75,rt130,rt130,(148484028,1780882),rt227,rt130,rt51,rt51,rt51,rt1,rt51,rt51,rt51,rt1,rt51,rt51,(152091046,1739679),(152915524,1730261),rt598,rt599],
quote90 11901 66741057877 6549655370 215690397 1188786 162301667 1623042 [rt1,rt0,rt0,rt0,rt2,rt801,rt0,rt600,rt1,rt2,rt601,rt2,rt0,rt0,rt0,rt0,rt1,rt0,rt4,rt602,rt603,(277881334,895550),(228140939,1118456),rt604,rt605] [rt72,rt72,rt72,rt72,rt72,rt72,rt131,rt131,rt217,rt217,rt131,rt52,rt52,rt52,rt218,rt52,rt52,rt52,rt218,rt52,rt52,rt606,rt606,rt604,rt605],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt3,rt3,rt0,rt0,rt3,rt7,rt31,rt7,rt17,rt23,rt7,rt1,rt17,rt0,rt1,rt2,rt2,rt1,rt37,rt34,rt1,rt1,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt0,rt6,rt6,rt6,rt0,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt1,rt1,rt1,rt2,rt721,rt1,rt133,rt0,rt2,rt23,rt0,rt4,rt4,rt1,rt0,rt0,rt1,rt2,rt607,rt34,rt800,(224785901,1137408),rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,(148574243,1779851),rt28,rt29],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt2,rt2,rt0,rt0,rt163,rt0,rt134,rt4,rt0,rt23,rt0,rt4,rt4,rt3,rt1,rt1,rt4,rt1,rt608,rt34,rt4,(232376140,1094532),rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,(153591079,1722544),rt28,rt29],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt1,rt1,rt1,rt2,rt3,rt31,rt4,rt86,rt23,rt0,rt4,rt4,rt4,rt0,rt0,rt4,rt0,rt37,rt34,rt1,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 114695145173 4062565578 221252544 1157367 0 0 [rt1,rt1,rt0,rt2,rt1,rt17,rt2,(167475879,1563937),rt0,rt3,rt2,rt3,rt2,rt11,rt3,rt0,rt1,rt0,rt3,(153456255,1724084),(127138511,2105080),rt4,rt1,(137997557,1933242),(149070418,1774183)] [rt167,rt167,rt2,rt2,rt3,rt167,(102647093,2640273),(102647093,2640273),rt2,(167981798,1558158),(102647093,2640273),rt347,rt347,rt347,rt2,rt347,rt347,rt347,rt3,rt347,rt347,(151310341,1748597),(154233460,1715206),(137997557,1933242),(149070418,1774183)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt1,rt0,rt1,rt1,rt2,rt1,rt31,rt0,rt0,rt23,rt4,rt4,rt0,rt0,rt4,rt3,rt1,rt0,rt37,rt34,rt1,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 110534160898 3794807843 202758386 1262274 0 0 [rt1,rt1,rt0,rt1,rt2,rt2,rt7,(153476828,1723849),rt3,rt7,rt3,rt1,rt3,rt11,rt0,rt7,rt2,rt2,rt0,(147933342,1787172),(119458401,2252582),rt1,(231259056,1100843),rt820,(148216189,1783941)] [rt221,rt221,rt221,rt221,rt221,rt221,rt616,rt616,rt821,rt821,rt616,rt158,rt158,rt158,rt2,rt158,rt158,rt158,rt2,rt158,rt158,(150330072,1759794),(152852732,1730978),rt820,(148216189,1783941)],
quote90 0 138262433987 0 202924386 1260898 0 0 [rt16,rt1,rt16,rt1,rt4,rt3,rt1,(194131057,1333750),rt2,rt2,(205187345,1248115),rt0,rt1,rt2,rt2,rt0,rt0,rt0,rt1,(163972271,1603959),(130554162,2045364),rt4,(237325594,1066574),(138552871,1924877),(149450327,1769844)] [rt0,rt0,rt0,rt0,rt0,rt0,(109684045,2465802),(109684045,2465802),(179497758,1454984),(179497758,1454984),(109684045,2465802),rt348,rt348,rt348,rt4,rt348,rt348,rt348,rt4,rt348,rt348,(156862464,1685175),(156862464,1685175),(138552871,1924877),(149450327,1769844)],
quote90 11901 109787744241 4618989992 199435794 1289801 0 0 [rt3,rt11,rt2,rt2,rt0,rt0,rt3,rt2,rt1,rt3,rt3,rt1,rt7,rt1,rt3,rt2,rt2,rt3,rt3,(146941116,1798522),(119548473,2250853),rt4,rt0,(136763574,1951829),rt2] [rt617,rt617,rt617,rt617,rt617,rt617,(87010034,3137128),(87010034,3137128),(142391776,1867050),(142391776,1867050),(87010034,3137128),rt349,rt349,rt349,rt1,rt349,rt349,rt349,(246294750,1015910),rt349,rt349,(150154226,1761803),(152604676,1733812),(136763574,1951829),rt2],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt1,rt0,rt3,rt93,rt31,rt2,rt2,rt23,rt16,rt1,rt4,rt4,rt4,rt0,rt4,rt0,rt37,rt34,rt4,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt0,rt0,rt1,rt108,rt0,rt31,rt3,rt86,rt23,rt3,rt1,rt0,rt0,rt0,rt3,rt0,rt0,rt37,rt34,rt4,rt1,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29]]
private theorem success : checkAll p_19_16_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400529548943816,37980413272268136,35993840378068676,48665080947283352,31666495082073020,43811307276514936,45090132260749072,51326301301081360⟩,⟨19400519926282840,32404894070122472,31468382347464552,41465077183053408,28477334420798448,38148737352488416,38839336113738632,45503059737177816⟩,⟨19400519755186972,28416309193156556,26188692367101676,34276765798022156,24552225279101232,32497401102940472,30795790327438836,37531375408099432⟩,⟨17894660481699982,26319608615593368,26188687007670948,32395813129075036,24552219919670504,30649680435640156,30795784968008108,35964954913631360⟩,⟨16236464355697710,25695728981285632,25267123306031456,31259706181957164,23803505278022272,29891398531345436,29743779443728992,34730765303769380⟩,⟨12609299081517524,25207898436360616,24138290472950568,30564208567584052,19570945286242508,28588051737390988,28377789037473156,33669224066601172⟩,⟨7000988963227889,21757669638354404,20844290841060452,29033832152896680,15844224979539026,27247285491156928,24681015278176564,31468369911408464⟩,⟨7000986125833021,18214687524647108,19858932150203260,27067575807065608,15844222142144158,24443460409346868,24681012440781696,29838769108459084⟩,⟨10956387100,10638731313221652,17287341707688206,25296996912940896,9502785496638948,20351558483017460,21831670175004524,28093800512138952⟩,⟨10369311072,9333366265184330,17287341120612178,24314216546079264,9502784909562920,19020420106201736,21831669587928496,27325440374494280⟩,⟨10222057746,9333366117931004,17287340973358852,24314216398825936,9502784762309594,19020419958948408,21831669440675168,27325440227240952⟩,⟨7899424296,7995365222812226,9188048796946084,23306864801912248,9502782439676144,17656001401831774,18690823337197932,26537869365274652⟩,⟨7795541520,7995365118929450,9188048693063308,17183406016451238,9050269262448042,17195971003709972,18238310159969832,26384011901231760⟩]
private theorem credit : claim92 p_19_16_16_0_0 mn introIndices startCap (flat92 53349150614239360) qs92 = true := by decide +kernel
private theorem amount : price p_19_16_16_0_0 lg 53349150614239360 ≤ 104343843342721197 := by decide +kernel
theorem cert : Cert p_19_16_16_0_0 vx1 104343843342721197 := approve _ lg mn tickets _ success 53349150614239360 qs92 credit amount
theorem total : totalFee p_19_16_16_0_0 104343843342721197 ≤ 107780115819603657 := by decide +kernel
end p_19_16_16_0_0_v
namespace p_19_17_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118699013799,62830266473,0,455857278],
vx0,
![0,0,3401209121,0],
vx42,
![0,0,28493809504,245531703],
vx43,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,695029064609,217574092,1264057593],
![11697578231578,0,184903913093,0],
![30552689910708,21059293189,0,282575829],
![0,506858133421,0,0],
vx39] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![720380497283,55813530657,13372966744,223248475]
    | 3 => ![1497571716298,71837463527,19493133657,172364555]
    | 4 => ![1113158567564,66741839328,16392474432,197532035]
    | 5 => vx28
    | 7 => ![1515229162174,101591103726,15854077600,477363124]
    | 9 => ![1515229165971,101591103726,23178658168,477363124]
    | 10 => ![1515229165971,101591103726,15341267200,477363124]
    | 12 => ![2602268856813,114771721707,24147809008,400747029]
    | 13 => vx28
    | 15 => ![2183739901172,110553648738,22109741178,418677289]
    | 16 => ![2780426451243,136011207557,28151017528,377172280]
    | 17 => ![2162751615172,107259958483,20346579725,432680149]
    | 18 => vx28
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt1,rt2,rt0,rt0,rt132,rt0,rt0,rt184,rt2,rt4,rt0,rt3,rt2,rt0,rt4,rt1,rt592,rt593,rt16,rt1,rt808,rt809] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt50,rt50,rt50,rt1,rt50,rt50,rt50,rt432,rt50,rt50,(159249759,1657904),(159649709,1653336),rt808,rt809],
quote90 11901 71836604169 6353608195 202924386 1260898 179510101 1454882 [rt0,rt0,rt1,rt1,rt0,rt7,rt2,(154113470,1716577),rt2,rt11,rt2,rt7,rt2,rt11,rt7,rt2,rt3,rt0,rt11,rt596,rt597,rt4,(247884736,1006928),rt810,rt811] [rt75,rt75,rt75,rt75,rt75,rt75,rt130,rt130,rt227,rt227,rt130,rt51,rt51,rt51,rt1,rt51,rt51,rt51,rt2,rt51,rt51,(163334287,1611247),(163841604,1605452),rt810,rt811],
quote90 11901 66741057877 6549655370 215690397 1188786 162301667 1623042 [rt0,rt2,rt0,rt2,rt0,rt1,rt3,rt600,rt1,rt0,rt601,rt1,rt2,rt2,rt0,rt0,rt2,rt0,rt1,rt602,rt603,rt16,rt1,rt812,rt813] [rt72,rt72,rt72,rt72,rt72,rt72,rt131,rt131,rt217,rt217,rt131,rt52,rt52,rt52,rt218,rt52,rt52,rt52,rt218,rt52,rt52,rt814,rt814,rt812,rt813],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt2,rt1,rt2,rt3,rt3,rt7,rt2,rt31,rt11,rt7,rt23,rt3,rt2,rt7,rt0,rt2,rt0,rt0,rt0,rt37,rt34,rt4,rt0,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt2,rt6,rt6,rt6,rt1,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt0,rt4,rt2,rt721,rt190,rt133,rt0,rt0,rt23,rt0,rt4,rt2,rt0,rt0,rt2,rt1,rt3,rt607,rt34,rt16,(241316580,1044030),rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt1,rt6,rt6,rt49,(159500323,1655042),rt42,rt40],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt2,rt0,rt0,rt0,rt1,rt2,rt134,rt16,rt86,rt23,rt1,rt1,rt16,rt1,rt0,rt4,rt4,rt4,rt608,rt34,rt1,(248906819,1001155),rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt1,rt6,rt6,rt49,(164517159,1597735),rt42,rt40],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt1,rt0,rt0,rt108,rt1,rt31,rt0,rt86,rt23,rt2,rt4,rt4,rt4,rt3,rt0,rt4,rt0,rt37,rt34,rt1,rt215,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 114770844440 4059245828 202924386 1260898 0 0 [rt1,rt1,rt2,rt2,rt0,rt7,rt0,(167693057,1561456),rt0,rt3,rt2,rt3,rt2,rt3,rt7,rt2,rt2,rt3,rt17,(153541936,1723105),(127138487,2105081),rt4,rt0,(146448617,1805940),(154320375,1714213)] [rt219,rt219,rt219,rt219,rt219,rt219,(102647043,2640274),(102647043,2640274),rt2,(167981715,1558159),(102647043,2640274),rt350,rt350,rt350,rt4,rt350,rt350,rt350,rt0,rt350,rt350,(162508864,1620676),(165180961,1590152),(146448617,1805940),(154320375,1714213)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt4,rt2,rt4,rt1,rt108,rt93,rt31,rt1,rt0,rt23,rt1,rt16,rt2,rt1,rt4,rt2,rt1,rt0,rt37,rt34,rt0,rt215,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 110552852976 3793915047 202841592 1261584 0 0 [rt0,rt3,rt0,rt2,rt0,rt3,rt3,(153539810,1723129),rt3,rt11,(162486858,1620927),rt3,rt1,rt3,rt1,rt3,rt1,rt1,rt1,(147958190,1786889),(119474804,2252267),rt1,(247799133,1007412),rt815,rt816] [rt220,rt220,rt220,rt220,rt220,rt220,rt615,rt615,rt3,(142143399,1870791),rt615,rt157,rt157,rt157,rt0,rt157,rt157,rt157,rt0,rt157,rt157,(161433686,1632957),(163785024,1606098),rt815,rt816],
quote90 0 136010379135 0 250671290 991188 0 0 [rt4,rt2,rt4,rt0,rt4,rt2,rt0,rt648,rt1,rt0,rt1,rt0,rt1,rt0,rt0,rt3,rt0,rt16,rt0,rt649,rt650,rt4,(254059523,979279),rt817,rt818] [rt87,rt87,rt87,rt87,rt87,rt87,rt168,rt168,rt261,rt261,rt168,rt65,rt65,rt65,rt4,rt65,rt65,rt65,rt807,rt65,rt65,rt819,rt819,rt817,rt818],
quote90 11901 107259122626 4722341708 186665799 1395598 0 0 [rt11,rt3,rt7,rt1,rt0,rt1,rt1,(141295634,1883561),rt1,rt0,rt7,rt0,rt3,rt2,rt11,rt1,rt11,rt7,rt3,(143127611,1855966),(119090489,2259649),rt3,rt1,(145140179,1825650),(153425228,1724438)] [rt618,rt618,rt618,rt618,rt618,rt618,(86066491,3175360),(86066491,3175360),(140847670,1890309),(140847670,1890309),(86066491,3175360),rt433,rt433,rt433,(245351207,1021239),rt433,rt433,rt433,rt1,rt433,(116059991,2317852),(160594104,1642548),(162577379,1619893),(145140179,1825650),(153425228,1724438)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt4,rt0,rt108,rt93,rt31,rt0,rt0,rt23,rt4,rt1,rt1,rt1,rt1,rt0,rt16,rt1,rt37,rt34,rt4,rt1,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt1,rt1,rt0,rt0,rt31,rt3,rt3,rt23,rt0,rt1,rt0,rt0,rt2,rt0,rt4,rt0,rt37,rt34,rt0,rt215,rt42,rt40] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt49,rt49,rt42,rt40]]
private theorem success : checkAll p_19_17_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227226766132880,35807110489457204,33820537595257740,46491778164472416,29493192299262084,41638004493704000,42916829477938136,49152998518270416⟩,⟨17227213973573244,30231588117412876,29295076394754960,39291771230343808,26304028468088852,35975431399778824,36666030161029024,43329753784468224⟩,⟨17227213824123484,26243003262093084,24015386436038196,32103459866958672,22378919348037748,30324095171876996,28622484396375352,35358069477035952⟩,⟨15721352599272662,24146300733166052,24015379125243632,30222505246647716,22378912037243184,28476372553212840,28622477085580788,33791647031204040⟩,⟨14063154587919014,23522419213506904,23093813538252732,29086396414178436,21630195510243544,27718088763566708,27570469675950256,32557455535990648⟩,⟨10435989176778794,23034588531621916,21964980568211884,28390898662845356,17397635381503808,26414741832652272,26204479132734460,31495914161862472⟩,⟨4839349332015800,19580671537310184,18670980204800816,26860521516637044,13670914343279462,25073974854897292,22507704641916932,29295059275148824⟩,⟨4839345492910080,16041375886676910,17682702760970878,24894264169095120,13670910504173742,22270148771376304,22507700802811204,27665457470488596⟩,⟨14178566364,10231320414770390,15114029818777840,23123685024030600,8817218173312774,19048524409516804,19658358286094180,25920488623228592⟩,⟨13449875828,8975944687772613,15114029090087304,22140904515554452,8817217444622238,17793148682519026,19658357557403644,25152128343969420⟩,⟨13217031746,8975944454928531,15114028857243222,22140904282710368,8817217211778156,17793148449674944,19658357324559560,25152128111125336⟩,⟨9548465188,7689181413097050,8124189540580222,21133551339863576,8659351904443895,16506385407843460,16783531896558932,24364555903225920⟩,⟨9447853036,7689181312484898,8124189439968070,15813361304599932,8247002167832756,16086518450338622,16371182159947792,24210698442453656⟩]
private theorem credit : claim92 p_19_17_0_0_0 mn introIndices startCap (flat92 51175836449084880) qs92 = true := by decide +kernel
private theorem amount : price p_19_17_0_0_0 lg 51175836449084880 ≤ 105061199853746809 := by decide +kernel
theorem cert : Cert p_19_17_0_0_0 vx1 105061199853746809 := approve _ lg mn tickets _ success 51175836449084880 qs92 credit amount
theorem total : totalFee p_19_17_0_0_0 105061199853746809 ≤ 108459532670567569 := by decide +kernel
end p_19_17_0_0_0_v
namespace p_19_17_16_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx3,
vx0,
![0,0,3156037022,0],
![0,0,0,245531703],
vx42,
![4222319259482,0,28738981603,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,601931794413,40058772,0],
![6318493667099,0,169129323453,1446406008],
![6410107720793,22786056868,0,286087312],
![26682869846156,598228639938,0,0],
vx40] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229165972,101591074124,15341267573,477363124]
  | some i => match i.val with
    | 1 => ![720380497282,55813593101,13372966744,223248349]
    | 3 => ![1497571716299,71837447716,19493133606,172364117]
    | 4 => ![1113158567563,66741839328,16392474512,197531597]
    | 5 => ![1515229162174,101591074124,15341267573,477363124]
    | 7 => ![1515229165972,101591074124,15854077600,477363124]
    | 9 => ![1515229165972,101591074124,23178658088,477363124]
    | 10 => ![1515229162174,101591074124,15341267573,477363124]
    | 12 => ![2574964773171,114695986132,24116534850,405163274]
    | 13 => ![1515229162174,101591074124,15341267200,477363124]
    | 15 => ![2182844010454,110534956490,22100671633,421510894]
    | 16 => ![2780426451242,124522433919,28151017253,376992262]
    | 17 => ![2118030096288,106957289388,20163374108,435567774]
    | 18 => ![1515229165972,101591074124,15341267573,477363124]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt2,rt0,rt0,rt2,rt132,rt2,rt2,rt184,rt2,rt16,rt0,rt2,rt0,rt1,rt16,rt0,rt592,rt593,(269246189,925901),rt1,rt594,rt595] [rt22,rt22,rt22,rt22,rt22,rt22,rt58,rt58,rt89,rt89,rt58,rt50,rt50,rt50,rt1,rt50,rt50,rt50,rt432,rt50,rt50,(148316049,1782801),(148723629,1778145),rt594,rt595],
quote90 11901 71836604169 6353608195 202924386 1260898 179510101 1454882 [rt0,rt2,rt0,rt1,rt0,rt3,rt3,(154113470,1716577),rt0,rt17,rt0,rt7,rt0,rt7,rt7,rt2,rt4,rt1,rt3,rt596,rt597,rt4,(231354057,1100306),rt598,rt599] [rt75,rt75,rt75,rt75,rt75,rt3,rt130,rt130,rt227,rt227,rt130,rt51,rt51,rt51,rt3,rt51,rt51,rt51,rt2,rt51,rt51,(152091046,1739679),(152915524,1730261),rt598,rt599],
quote90 11901 66741057877 6549655370 202924386 1260898 162301667 1623042 [rt0,rt0,rt2,rt2,rt3,rt1,rt2,rt600,rt0,rt3,rt601,rt1,rt1,rt0,rt0,rt0,rt0,rt1,rt1,rt602,rt603,(277881334,895550),(228140939,1118456),rt604,rt605] [rt72,rt72,rt72,rt72,rt72,rt72,rt131,rt131,rt217,rt217,rt131,rt52,rt52,rt52,rt218,rt52,rt52,rt52,rt218,rt52,rt52,rt606,rt606,rt604,rt605],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt1,rt0,rt0,rt7,rt11,rt31,rt3,rt7,rt23,rt17,rt1,rt7,rt2,rt0,rt1,rt3,rt3,rt37,rt34,rt4,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt0,rt6,rt6,rt6,rt3,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt3,rt0,rt4,rt0,rt0,rt190,rt133,rt1,rt86,rt23,rt0,rt4,rt0,rt1,rt0,rt0,rt16,rt2,rt607,rt34,rt4,(224785901,1137408),rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,(148574243,1779851),rt28,rt29],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt2,rt2,rt3,rt2,rt163,rt0,rt134,rt4,rt86,rt23,rt0,rt4,rt4,rt2,rt4,rt0,rt4,rt4,rt608,rt34,rt4,(224785901,1137408),rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt53,(153591079,1722544),rt28,rt29],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt2,rt0,rt108,rt0,rt31,(298343541,823630),rt0,rt23,rt2,rt4,rt4,rt4,rt1,rt0,rt1,rt3,rt37,rt34,rt4,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 114695145173 4062565578 170456489 1529890 0 0 [rt1,rt1,rt1,rt1,rt1,rt3,rt3,rt2,rt1,rt11,rt0,rt3,rt3,rt3,rt7,rt2,rt0,rt0,rt2,(153456255,1724084),(126638522,2114683),rt4,rt0,rt802,rt803] [rt167,rt167,rt167,rt167,rt167,rt167,rt609,rt609,rt2,(166296070,1577414),rt609,rt156,rt156,rt156,rt0,rt156,rt156,rt156,rt1,rt156,rt156,(151310341,1748597),(154233460,1715206),rt802,rt803],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt639,rt191,rt0,rt93,rt31,rt1,rt3,rt23,rt1,rt1,rt0,rt0,rt16,rt0,rt4,rt0,rt37,rt34,rt4,rt0,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 110534160898 3794807843 202758386 1262274 0 0 [rt2,rt1,rt2,rt0,rt0,rt7,rt3,rt3,rt11,rt3,rt2,rt1,rt0,rt3,rt1,rt3,rt0,rt0,rt1,(147933342,1787172),(119458401,2252582),rt4,rt1,rt820,rt2] [rt221,rt221,rt221,rt221,rt221,rt221,rt616,rt616,rt821,rt821,rt616,rt158,rt158,rt158,rt0,rt158,rt158,rt158,rt0,rt158,rt158,(150330072,1759794),(152852732,1730978),rt820,rt2],
quote90 0 124521590523 0 202924386 1260898 0 0 [rt1,rt2,rt4,rt1,rt4,rt0,rt2,rt648,rt2,rt3,rt804,rt2,rt4,rt0,rt3,rt0,rt1,rt4,rt2,rt649,rt650,rt0,(237528844,1065426),rt805,rt806] [rt87,rt87,rt87,rt87,rt87,rt87,rt168,rt168,rt261,rt261,rt168,rt65,rt65,rt65,rt807,rt65,rt65,rt65,rt0,rt65,rt65,(153625314,1722153),(156996804,1683640),rt805,rt806],
quote90 11901 106956491844 4734711060 184985009 1409523 0 0 [rt3,rt11,rt3,rt0,rt0,rt0,rt2,rt17,rt0,rt0,rt11,rt3,rt11,rt2,rt2,rt3,rt17,rt3,rt11,(142625676,1863527),(118271594,2275376),rt2,rt0,(136555980,1954957),(148084185,1785449)] [rt619,rt619,rt619,rt619,rt619,rt619,(84379397,3244188),(84379397,3244188),(138086744,1931898),(138086744,1931898),(84379397,3244188),rt7,rt7,rt7,(243664114,1030769),rt7,rt7,rt7,rt1,rt7,(115261935,2333179),(149487223,1769422),(151525816,1746135),(136555980,1954957),(148084185,1785449)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt1,rt639,rt0,rt108,rt93,rt31,rt0,rt86,rt23,rt16,rt1,rt1,rt4,rt4,rt2,rt4,rt1,rt37,rt34,rt4,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt24,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt2,rt0,rt3,rt0,rt1,rt31,rt2,rt86,rt23,rt0,rt4,rt0,rt1,rt0,rt1,rt1,rt3,rt37,rt34,rt4,rt166,rt28,rt29] [rt5,rt5,rt5,rt5,rt5,rt5,rt9,rt9,rt14,rt14,rt9,rt6,rt6,rt6,rt1,rt6,rt6,rt6,rt24,rt6,rt6,rt53,rt53,rt28,rt29]]
private theorem success : checkAll p_19_17_16_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227218097881426,35807101821205748,33820528927006284,46491769496220960,29493183631010628,41637995825452544,42916820809686680,49152989850018960⟩,⟨17227208475220438,30231582619060068,29295070896402152,39291765731991008,26304022969736044,35975425901426016,36666024662676224,43329748286115408⟩,⟨17227208304391854,26242997742361452,24015380916306568,32103454347227044,22378913828306116,30324089652145364,28622478876643712,35358063957304320⟩,⟨15721348919154070,24146297053047460,24015375445125040,30222501566529128,22378908357124588,28476368873094244,28622473405462184,33791643351085440⟩,⟨14063152773383202,23522417398970812,23093811723716644,29086394599642352,21630193695707460,27718086949030616,27570467861414160,32557453721454556⟩,⟨10435987499051486,23034586853894700,21964978890484696,28390896985118144,17397633703776584,26414740154925060,26204477455007236,31495912484135248⟩,⟨7719176949866992,18670778922152768,18670973799433248,26860515111269488,13670907937911892,24987083449046508,22507698236549360,29295052869781260⟩,⟨4719758166944638,16041370575207654,17712592953125558,24894258857625776,13670905192704388,22270143459906916,22507695491341856,27665452159019244⟩,⟨258372207721850,10145897516501726,15114024881004138,23123680086256916,8659351596771363,19100710462519356,19658353348320472,25920483685454884⟩,⟨258371670728186,8932703690087219,15114024344010474,22140899769477632,8659351059777699,17819561598440048,19658352811326808,25152123597892584⟩,⟨258371446766795,8932703466125828,15114024120049084,22140899545516240,8659350835816308,17819561374478656,19658352587365416,25152123373931192⟩,⟨7206257204,7689179070889066,8124187198372238,21133548997655592,8659349562235911,16506383065635474,16783529554350948,24364553561017936⟩,⟨7102333796,7689178966965658,8124187094448830,15813358959080692,8246999822313516,16086516104819378,16371179814428552,24210696096934416⟩]
private theorem credit : claim92 p_19_17_16_0_0 mn introIndices startCap (flat92 51175839163176976) qs92 = true := by decide +kernel
private theorem amount : price p_19_17_16_0_0 lg 51175839163176976 ≤ 102170531891702109 := by decide +kernel
theorem cert : Cert p_19_17_16_0_0 vx1 102170531891702109 := approve _ lg mn tickets _ success 51175839163176976 qs92 credit amount
theorem total : totalFee p_19_17_16_0_0 102170531891702109 ≤ 105568864708522869 := by decide +kernel
end p_19_17_16_0_0_v

end
end Band78A1.Early80

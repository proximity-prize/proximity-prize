import ProximityPrize.SubmissionLower.Mid80_Profile0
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

section Prof_p_31_31_7_0_0
def p_31_31_7_0_0 : Profile := ⟨HS227, ML457, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def p_31_31_7_0_0_seedTab (i : ℕ) : Mass := ML458.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 0) i k = p_31_31_7_0_0_seedTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_seedLimit_eq : p_31_31_7_0_0.seedLimit = 1270456080 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 0) p_31_31_7_0_0.history p_31_31_7_0_0_seedTab p_31_31_7_0_0_seedRun]; decide +kernel
private def p_31_31_7_0_0_pointTab (i : ℕ) : Mass := ML459.getD i (fun _ => 0)
private theorem p_31_31_7_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_31_7_0_0.cutWeight 2) i k = p_31_31_7_0_0_pointTab i k := running_eq_table_fast 25 (p_31_31_7_0_0.cutWeight 2) p_31_31_7_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_31_7_0_0_pointLimit_eq : p_31_31_7_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_31_7_0_0.cutWeight 2) (fun _ => p_31_31_7_0_0.initialMass) p_31_31_7_0_0_pointTab p_31_31_7_0_0_pointRun]; decide +kernel
theorem p_31_31_7_0_0_valid : p_31_31_7_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_31_7_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_31_7_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_31_7_0_0
section Prof_p_31_3_0_0_0
def p_31_3_0_0_0 : Profile := ⟨HS320, ML108, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_3_0_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 0) i k = p_31_3_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_seedLimit_eq : p_31_3_0_0_0.seedLimit = 1467776272 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 0) p_31_3_0_0_0.history p_31_3_0_0_0_seedTab p_31_3_0_0_0_seedRun]; decide +kernel
private def p_31_3_0_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem p_31_3_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_0_0_0.cutWeight 2) i k = p_31_3_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_0_0_0.cutWeight 2) p_31_3_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_0_0_0_pointLimit_eq : p_31_3_0_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_0_0_0.cutWeight 2) (fun _ => p_31_3_0_0_0.initialMass) p_31_3_0_0_0_pointTab p_31_3_0_0_0_pointRun]; decide +kernel
theorem p_31_3_0_0_0_valid : p_31_3_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_0_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_0_0_0
section Prof_p_31_3_1_0_0
def p_31_3_1_0_0 : Profile := ⟨HS40, ML108, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_3_1_0_0_seedTab (i : ℕ) : Mass := ML109.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 0) i k = p_31_3_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_seedLimit_eq : p_31_3_1_0_0.seedLimit = 1467776272 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 0) p_31_3_1_0_0.history p_31_3_1_0_0_seedTab p_31_3_1_0_0_seedRun]; decide +kernel
private def p_31_3_1_0_0_pointTab (i : ℕ) : Mass := ML110.getD i (fun _ => 0)
private theorem p_31_3_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_1_0_0.cutWeight 2) i k = p_31_3_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_1_0_0.cutWeight 2) p_31_3_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_1_0_0_pointLimit_eq : p_31_3_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_1_0_0.cutWeight 2) (fun _ => p_31_3_1_0_0.initialMass) p_31_3_1_0_0_pointTab p_31_3_1_0_0_pointRun]; decide +kernel
theorem p_31_3_1_0_0_valid : p_31_3_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_1_0_0 W8 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_1_0_0
section Prof_p_31_3_3_0_0
def p_31_3_3_0_0 : Profile := ⟨HS134, ML314, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_3_3_0_0_seedTab (i : ℕ) : Mass := ML315.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 0) i k = p_31_3_3_0_0_seedTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_seedLimit_eq : p_31_3_3_0_0.seedLimit = 1328592534 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 0) p_31_3_3_0_0.history p_31_3_3_0_0_seedTab p_31_3_3_0_0_seedRun]; decide +kernel
private def p_31_3_3_0_0_pointTab (i : ℕ) : Mass := ML316.getD i (fun _ => 0)
private theorem p_31_3_3_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_3_3_0_0.cutWeight 2) i k = p_31_3_3_0_0_pointTab i k := running_eq_table_fast 25 (p_31_3_3_0_0.cutWeight 2) p_31_3_3_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_3_3_0_0_pointLimit_eq : p_31_3_3_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_3_3_0_0.cutWeight 2) (fun _ => p_31_3_3_0_0.initialMass) p_31_3_3_0_0_pointTab p_31_3_3_0_0_pointRun]; decide +kernel
theorem p_31_3_3_0_0_valid : p_31_3_3_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_3_3_0_0 W26 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_3_3_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_3_3_0_0
section Prof_p_31_8_0_0_0
def p_31_8_0_0_0 : Profile := ⟨HS228, ML460, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_8_0_0_0_seedTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 0) i k = p_31_8_0_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_seedLimit_eq : p_31_8_0_0_0.seedLimit = 1572917052 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 0) p_31_8_0_0_0.history p_31_8_0_0_0_seedTab p_31_8_0_0_0_seedRun]; decide +kernel
private def p_31_8_0_0_0_pointTab (i : ℕ) : Mass := ML113.getD i (fun _ => 0)
private theorem p_31_8_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_0_0_0.cutWeight 2) i k = p_31_8_0_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_0_0_0.cutWeight 2) p_31_8_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_0_0_0_pointLimit_eq : p_31_8_0_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_0_0_0.cutWeight 2) (fun _ => p_31_8_0_0_0.initialMass) p_31_8_0_0_0_pointTab p_31_8_0_0_0_pointRun]; decide +kernel
theorem p_31_8_0_0_0_valid : p_31_8_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_8_0_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_0_0_0
section Prof_p_31_8_8_0_0
def p_31_8_8_0_0 : Profile := ⟨HS321, ML574, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_8_8_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 0) i k = p_31_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_seedLimit_eq : p_31_8_8_0_0.seedLimit = 1550848969 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 0) p_31_8_8_0_0.history p_31_8_8_0_0_seedTab p_31_8_8_0_0_seedRun]; decide +kernel
private def p_31_8_8_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem p_31_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_8_8_0_0.cutWeight 2) i k = p_31_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_8_8_0_0.cutWeight 2) p_31_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_8_8_0_0_pointLimit_eq : p_31_8_8_0_0.pointLimit = 950273449297 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_8_8_0_0.cutWeight 2) (fun _ => p_31_8_8_0_0.initialMass) p_31_8_8_0_0_pointTab p_31_8_8_0_0_pointRun]; decide +kernel
theorem p_31_8_8_0_0_valid : p_31_8_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_8_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_8_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_8_8_0_0
section Prof_p_31_9_1_0_0
def p_31_9_1_0_0 : Profile := ⟨HS41, ML111, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_9_1_0_0_seedTab (i : ℕ) : Mass := ML112.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 0) i k = p_31_9_1_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_seedLimit_eq : p_31_9_1_0_0.seedLimit = 1567925932 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 0) p_31_9_1_0_0.history p_31_9_1_0_0_seedTab p_31_9_1_0_0_seedRun]; decide +kernel
private def p_31_9_1_0_0_pointTab (i : ℕ) : Mass := ML113.getD i (fun _ => 0)
private theorem p_31_9_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_1_0_0.cutWeight 2) i k = p_31_9_1_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_1_0_0.cutWeight 2) p_31_9_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_1_0_0_pointLimit_eq : p_31_9_1_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_1_0_0.cutWeight 2) (fun _ => p_31_9_1_0_0.initialMass) p_31_9_1_0_0_pointTab p_31_9_1_0_0_pointRun]; decide +kernel
theorem p_31_9_1_0_0_valid : p_31_9_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_1_0_0 W19 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_1_0_0
section Prof_p_31_9_8_0_0
def p_31_9_8_0_0 : Profile := ⟨HS135, ML317, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_9_8_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 0) i k = p_31_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_seedLimit_eq : p_31_9_8_0_0.seedLimit = 1545857849 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 0) p_31_9_8_0_0.history p_31_9_8_0_0_seedTab p_31_9_8_0_0_seedRun]; decide +kernel
private def p_31_9_8_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem p_31_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_8_0_0.cutWeight 2) i k = p_31_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_8_0_0.cutWeight 2) p_31_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_8_0_0_pointLimit_eq : p_31_9_8_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_8_0_0.cutWeight 2) (fun _ => p_31_9_8_0_0.initialMass) p_31_9_8_0_0_pointTab p_31_9_8_0_0_pointRun]; decide +kernel
theorem p_31_9_8_0_0_valid : p_31_9_8_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_8_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_8_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_8_0_0
section Prof_p_31_9_9_0_0
def p_31_9_9_0_0 : Profile := ⟨HS229, ML317, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def p_31_9_9_0_0_seedTab (i : ℕ) : Mass := ML294.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 0) i k = p_31_9_9_0_0_seedTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0_seedTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_seedLimit_eq : p_31_9_9_0_0.seedLimit = 1545857849 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 0) p_31_9_9_0_0.history p_31_9_9_0_0_seedTab p_31_9_9_0_0_seedRun]; decide +kernel
private def p_31_9_9_0_0_pointTab (i : ℕ) : Mass := ML295.getD i (fun _ => 0)
private theorem p_31_9_9_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_31_9_9_0_0.cutWeight 2) i k = p_31_9_9_0_0_pointTab i k := running_eq_table_fast 25 (p_31_9_9_0_0.cutWeight 2) p_31_9_9_0_0_pointTab (by decide) (by decide +kernel)
theorem p_31_9_9_0_0_pointLimit_eq : p_31_9_9_0_0.pointLimit = 937188130847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_31_9_9_0_0.cutWeight 2) (fun _ => p_31_9_9_0_0.initialMass) p_31_9_9_0_0_pointTab p_31_9_9_0_0_pointRun]; decide +kernel
theorem p_31_9_9_0_0_valid : p_31_9_9_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_31_9_9_0_0 W18 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_31_9_9_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_31_9_9_0_0
section Prof_p_3_1_0_0_0
def p_3_1_0_0_0 : Profile := ⟨HS322, ML575, [], [], ![0, 0, 0, 0], 0, 0, 320, 8360⟩
private def p_3_1_0_0_0_seedTab (i : ℕ) : Mass := ML576.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 0) i k = p_3_1_0_0_0_seedTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_seedLimit_eq : p_3_1_0_0_0.seedLimit = 1780692837 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 0) p_3_1_0_0_0.history p_3_1_0_0_0_seedTab p_3_1_0_0_0_seedRun]; decide +kernel
private def p_3_1_0_0_0_pointTab (i : ℕ) : Mass := ML577.getD i (fun _ => 0)
private theorem p_3_1_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_3_1_0_0_0.cutWeight 2) i k = p_3_1_0_0_0_pointTab i k := running_eq_table_fast 25 (p_3_1_0_0_0.cutWeight 2) p_3_1_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_3_1_0_0_0_pointLimit_eq : p_3_1_0_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_3_1_0_0_0.cutWeight 2) (fun _ => p_3_1_0_0_0.initialMass) p_3_1_0_0_0_pointTab p_3_1_0_0_0_pointRun]; decide +kernel
theorem p_3_1_0_0_0_valid : p_3_1_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_3_1_0_0_0 W10 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_3_1_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_3_1_0_0_0
section Prof_p_9_0_0_0_0
def p_9_0_0_0_0 : Profile := ⟨HS42, ML114, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_9_0_0_0_0_seedTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 0) i k = p_9_0_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_seedLimit_eq : p_9_0_0_0_0.seedLimit = 2026471688 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 0) p_9_0_0_0_0.history p_9_0_0_0_0_seedTab p_9_0_0_0_0_seedRun]; decide +kernel
private def p_9_0_0_0_0_pointTab (i : ℕ) : Mass := ML116.getD i (fun _ => 0)
private theorem p_9_0_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_0_0_0_0.cutWeight 2) i k = p_9_0_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_0_0_0_0.cutWeight 2) p_9_0_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_0_0_0_0_pointLimit_eq : p_9_0_0_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_0_0_0_0.cutWeight 2) (fun _ => p_9_0_0_0_0.initialMass) p_9_0_0_0_0_pointTab p_9_0_0_0_0_pointRun]; decide +kernel
theorem p_9_0_0_0_0_valid : p_9_0_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_0_0_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_0_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_0_0_0_0
section Prof_p_9_1_1_0_0
def p_9_1_1_0_0 : Profile := ⟨HS136, ML318, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_9_1_1_0_0_seedTab (i : ℕ) : Mass := ML115.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 0) i k = p_9_1_1_0_0_seedTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_seedLimit_eq : p_9_1_1_0_0.seedLimit = 2021480568 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 0) p_9_1_1_0_0.history p_9_1_1_0_0_seedTab p_9_1_1_0_0_seedRun]; decide +kernel
private def p_9_1_1_0_0_pointTab (i : ℕ) : Mass := ML116.getD i (fun _ => 0)
private theorem p_9_1_1_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_1_1_0_0.cutWeight 2) i k = p_9_1_1_0_0_pointTab i k := running_eq_table_fast 25 (p_9_1_1_0_0.cutWeight 2) p_9_1_1_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_1_1_0_0_pointLimit_eq : p_9_1_1_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_1_1_0_0.cutWeight 2) (fun _ => p_9_1_1_0_0.initialMass) p_9_1_1_0_0_pointTab p_9_1_1_0_0_pointRun]; decide +kernel
theorem p_9_1_1_0_0_valid : p_9_1_1_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_1_1_0_0 W5 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_1_1_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_1_1_0_0
section Prof_p_9_8_8_0_0
def p_9_8_8_0_0 : Profile := ⟨HS230, ML461, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_9_8_8_0_0_seedTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 0) i k = p_9_8_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_seedLimit_eq : p_9_8_8_0_0.seedLimit = (49550473197 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 0) p_9_8_8_0_0.history p_9_8_8_0_0_seedTab p_9_8_8_0_0_seedRun]; decide +kernel
private def p_9_8_8_0_0_pointTab (i : ℕ) : Mass := ML119.getD i (fun _ => 0)
private theorem p_9_8_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_8_8_0_0.cutWeight 2) i k = p_9_8_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_8_8_0_0.cutWeight 2) p_9_8_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_8_8_0_0_pointLimit_eq : p_9_8_8_0_0.pointLimit = 1077298685313 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_8_8_0_0.cutWeight 2) (fun _ => p_9_8_8_0_0.initialMass) p_9_8_8_0_0_pointTab p_9_8_8_0_0_pointRun]; decide +kernel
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
def p_9_9_0_0_0 : Profile := ⟨HS323, ML578, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def p_9_9_0_0_0_seedTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 0) i k = p_9_9_0_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_seedLimit_eq : p_9_9_0_0_0.seedLimit = 2001254459 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 0) p_9_9_0_0_0.history p_9_9_0_0_0_seedTab p_9_9_0_0_0_seedRun]; decide +kernel
private def p_9_9_0_0_0_pointTab (i : ℕ) : Mass := ML119.getD i (fun _ => 0)
private theorem p_9_9_0_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_0_0_0.cutWeight 2) i k = p_9_9_0_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_0_0_0.cutWeight 2) p_9_9_0_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_0_0_0_pointLimit_eq : p_9_9_0_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_0_0_0.cutWeight 2) (fun _ => p_9_9_0_0_0.initialMass) p_9_9_0_0_0_pointTab p_9_9_0_0_0_pointRun]; decide +kernel
theorem p_9_9_0_0_0_valid : p_9_9_0_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast p_9_9_0_0_0 W6 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [p_9_9_0_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_p_9_9_0_0_0
section Prof_p_9_9_8_0_0
def p_9_9_8_0_0 : Profile := ⟨HS43, ML117, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def p_9_9_8_0_0_seedTab (i : ℕ) : Mass := ML118.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 0) i k = p_9_9_8_0_0_seedTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0_seedTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_seedLimit_eq : p_9_9_8_0_0.seedLimit = (49425695197 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 0) p_9_9_8_0_0.history p_9_9_8_0_0_seedTab p_9_9_8_0_0_seedRun]; decide +kernel
private def p_9_9_8_0_0_pointTab (i : ℕ) : Mass := ML119.getD i (fun _ => 0)
private theorem p_9_9_8_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (p_9_9_8_0_0.cutWeight 2) i k = p_9_9_8_0_0_pointTab i k := running_eq_table_fast 25 (p_9_9_8_0_0.cutWeight 2) p_9_9_8_0_0_pointTab (by decide) (by decide +kernel)
theorem p_9_9_8_0_0_pointLimit_eq : p_9_9_8_0_0.pointLimit = 1062719163663 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (p_9_9_8_0_0.cutWeight 2) (fun _ => p_9_9_8_0_0.initialMass) p_9_9_8_0_0_pointTab p_9_9_8_0_0_pointRun]; decide +kernel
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
def pk1_10_10_0_0 : Profile := ⟨HS137, ML319, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk1_10_10_0_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 0) i k = pk1_10_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_seedLimit_eq : pk1_10_10_0_0.seedLimit = 1548759161 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 0) pk1_10_10_0_0.history pk1_10_10_0_0_seedTab pk1_10_10_0_0_seedRun]; decide +kernel
private def pk1_10_10_0_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem pk1_10_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_0_0.cutWeight 2) i k = pk1_10_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_0_0.cutWeight 2) pk1_10_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_0_0_pointLimit_eq : pk1_10_10_0_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_0_0.cutWeight 2) (fun _ => pk1_10_10_0_0.initialMass) pk1_10_10_0_0_pointTab pk1_10_10_0_0_pointRun]; decide +kernel
theorem pk1_10_10_0_0_valid : pk1_10_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_0_0 W56 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_0_0
section Prof_pk1_10_10_2_0
def pk1_10_10_2_0 : Profile := ⟨HS231, ML462, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk1_10_10_2_0_seedTab (i : ℕ) : Mass := ML463.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 0) i k = pk1_10_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_seedLimit_eq : pk1_10_10_2_0.seedLimit = 1398204331 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 0) pk1_10_10_2_0.history pk1_10_10_2_0_seedTab pk1_10_10_2_0_seedRun]; decide +kernel
private def pk1_10_10_2_0_pointTab (i : ℕ) : Mass := ML464.getD i (fun _ => 0)
private theorem pk1_10_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_2_0.cutWeight 2) i k = pk1_10_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_2_0.cutWeight 2) pk1_10_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_2_0_pointLimit_eq : pk1_10_10_2_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_2_0.cutWeight 2) (fun _ => pk1_10_10_2_0.initialMass) pk1_10_10_2_0_pointTab pk1_10_10_2_0_pointRun]; decide +kernel
theorem pk1_10_10_2_0_valid : pk1_10_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_2_0 W68 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_2_0
section Prof_pk1_10_10_8_0
def pk1_10_10_8_0 : Profile := ⟨HS324, ML579, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk1_10_10_8_0_seedTab (i : ℕ) : Mass := ML320.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 0) i k = pk1_10_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_seedLimit_eq : pk1_10_10_8_0.seedLimit = (38113657147 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 0) pk1_10_10_8_0.history pk1_10_10_8_0_seedTab pk1_10_10_8_0_seedRun]; decide +kernel
private def pk1_10_10_8_0_pointTab (i : ℕ) : Mass := ML321.getD i (fun _ => 0)
private theorem pk1_10_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_10_8_0.cutWeight 2) i k = pk1_10_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_10_10_8_0.cutWeight 2) pk1_10_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_10_8_0_pointLimit_eq : pk1_10_10_8_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_10_8_0.cutWeight 2) (fun _ => pk1_10_10_8_0.initialMass) pk1_10_10_8_0_pointTab pk1_10_10_8_0_pointRun]; decide +kernel
theorem pk1_10_10_8_0_valid : pk1_10_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_10_8_0 W78 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_10_8_0
section Prof_pk1_10_2_0_0
def pk1_10_2_0_0 : Profile := ⟨HS44, ML120, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk1_10_2_0_0_seedTab (i : ℕ) : Mass := ML121.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 0) i k = pk1_10_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_seedLimit_eq : pk1_10_2_0_0.seedLimit = 1571816238 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 0) pk1_10_2_0_0.history pk1_10_2_0_0_seedTab pk1_10_2_0_0_seedRun]; decide +kernel
private def pk1_10_2_0_0_pointTab (i : ℕ) : Mass := ML122.getD i (fun _ => 0)
private theorem pk1_10_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_10_2_0_0.cutWeight 2) i k = pk1_10_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_10_2_0_0.cutWeight 2) pk1_10_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_10_2_0_0_pointLimit_eq : pk1_10_2_0_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_10_2_0_0.cutWeight 2) (fun _ => pk1_10_2_0_0.initialMass) pk1_10_2_0_0_pointTab pk1_10_2_0_0_pointRun]; decide +kernel
theorem pk1_10_2_0_0_valid : pk1_10_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_10_2_0_0 W22 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_10_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_10_2_0_0
section Prof_pk1_14_10_0_0
def pk1_14_10_0_0 : Profile := ⟨HS138, ML322, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk1_14_10_0_0_seedTab (i : ℕ) : Mass := ML257.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 0) i k = pk1_14_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_seedLimit_eq : pk1_14_10_0_0.seedLimit = 1497129253 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 0) pk1_14_10_0_0.history pk1_14_10_0_0_seedTab pk1_14_10_0_0_seedRun]; decide +kernel
private def pk1_14_10_0_0_pointTab (i : ℕ) : Mass := ML258.getD i (fun _ => 0)
private theorem pk1_14_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_0_0.cutWeight 2) i k = pk1_14_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_0_0.cutWeight 2) pk1_14_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_0_0_pointLimit_eq : pk1_14_10_0_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_0_0.cutWeight 2) (fun _ => pk1_14_10_0_0.initialMass) pk1_14_10_0_0_pointTab pk1_14_10_0_0_pointRun]; decide +kernel
theorem pk1_14_10_0_0_valid : pk1_14_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_0_0
section Prof_pk1_14_10_10_0
def pk1_14_10_10_0 : Profile := ⟨HS232, ML465, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk1_14_10_10_0_seedTab (i : ℕ) : Mass := ML22.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 0) i k = pk1_14_10_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_seedLimit_eq : pk1_14_10_10_0.seedLimit = 1333326241 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 0) pk1_14_10_10_0.history pk1_14_10_10_0_seedTab pk1_14_10_10_0_seedRun]; decide +kernel
private def pk1_14_10_10_0_pointTab (i : ℕ) : Mass := ML23.getD i (fun _ => 0)
private theorem pk1_14_10_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_10_10_0.cutWeight 2) i k = pk1_14_10_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_10_10_0.cutWeight 2) pk1_14_10_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_10_10_0_pointLimit_eq : pk1_14_10_10_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_10_10_0.cutWeight 2) (fun _ => pk1_14_10_10_0.initialMass) pk1_14_10_10_0_pointTab pk1_14_10_10_0_pointRun]; decide +kernel
theorem pk1_14_10_10_0_valid : pk1_14_10_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_10_10_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_10_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_10_10_0
section Prof_pk1_14_14_0_0
def pk1_14_14_0_0 : Profile := ⟨HS325, ML580, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk1_14_14_0_0_seedTab (i : ℕ) : Mass := ML581.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 0) i k = pk1_14_14_0_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_seedLimit_eq : pk1_14_14_0_0.seedLimit = 1482302613 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 0) pk1_14_14_0_0.history pk1_14_14_0_0_seedTab pk1_14_14_0_0_seedRun]; decide +kernel
private def pk1_14_14_0_0_pointTab (i : ℕ) : Mass := ML582.getD i (fun _ => 0)
private theorem pk1_14_14_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_0_0.cutWeight 2) i k = pk1_14_14_0_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_0_0.cutWeight 2) pk1_14_14_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_0_0_pointLimit_eq : pk1_14_14_0_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_0_0.cutWeight 2) (fun _ => pk1_14_14_0_0.initialMass) pk1_14_14_0_0_pointTab pk1_14_14_0_0_pointRun]; decide +kernel
theorem pk1_14_14_0_0_valid : pk1_14_14_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_0_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_0_0
section Prof_pk1_14_14_10_0
def pk1_14_14_10_0 : Profile := ⟨HS45, ML123, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk1_14_14_10_0_seedTab (i : ℕ) : Mass := ML124.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 0) i k = pk1_14_14_10_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_seedLimit_eq : pk1_14_14_10_0.seedLimit = 1312596745 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 0) pk1_14_14_10_0.history pk1_14_14_10_0_seedTab pk1_14_14_10_0_seedRun]; decide +kernel
private def pk1_14_14_10_0_pointTab (i : ℕ) : Mass := ML125.getD i (fun _ => 0)
private theorem pk1_14_14_10_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_10_0.cutWeight 2) i k = pk1_14_14_10_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_10_0.cutWeight 2) pk1_14_14_10_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_10_0_pointLimit_eq : pk1_14_14_10_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_10_0.cutWeight 2) (fun _ => pk1_14_14_10_0.initialMass) pk1_14_14_10_0_pointTab pk1_14_14_10_0_pointRun]; decide +kernel
theorem pk1_14_14_10_0_valid : pk1_14_14_10_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_10_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_10_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_10_0
section Prof_pk1_14_14_12_0
def pk1_14_14_12_0 : Profile := ⟨HS139, ML323, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk1_14_14_12_0_seedTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 0) i k = pk1_14_14_12_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_seedLimit_eq : pk1_14_14_12_0.seedLimit = 1450003631 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 0) pk1_14_14_12_0.history pk1_14_14_12_0_seedTab pk1_14_14_12_0_seedRun]; decide +kernel
private def pk1_14_14_12_0_pointTab (i : ℕ) : Mass := ML325.getD i (fun _ => 0)
private theorem pk1_14_14_12_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_12_0.cutWeight 2) i k = pk1_14_14_12_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_12_0.cutWeight 2) pk1_14_14_12_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_12_0_pointLimit_eq : pk1_14_14_12_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_12_0.cutWeight 2) (fun _ => pk1_14_14_12_0.initialMass) pk1_14_14_12_0_pointTab pk1_14_14_12_0_pointRun]; decide +kernel
theorem pk1_14_14_12_0_valid : pk1_14_14_12_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_12_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_12_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_12_0
section Prof_pk1_14_14_8_0
def pk1_14_14_8_0 : Profile := ⟨HS233, ML466, [], [], ![0, 0, 0, 0], 0, 0, 298, 8360⟩
private def pk1_14_14_8_0_seedTab (i : ℕ) : Mass := ML324.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 0) i k = pk1_14_14_8_0_seedTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_seedLimit_eq : pk1_14_14_8_0.seedLimit = 1456191939 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 0) pk1_14_14_8_0.history pk1_14_14_8_0_seedTab pk1_14_14_8_0_seedRun]; decide +kernel
private def pk1_14_14_8_0_pointTab (i : ℕ) : Mass := ML325.getD i (fun _ => 0)
private theorem pk1_14_14_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_14_8_0.cutWeight 2) i k = pk1_14_14_8_0_pointTab i k := running_eq_table_fast 25 (pk1_14_14_8_0.cutWeight 2) pk1_14_14_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_14_8_0_pointLimit_eq : pk1_14_14_8_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_14_8_0.cutWeight 2) (fun _ => pk1_14_14_8_0.initialMass) pk1_14_14_8_0_pointTab pk1_14_14_8_0_pointRun]; decide +kernel
theorem pk1_14_14_8_0_valid : pk1_14_14_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_14_8_0 W7 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_14_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_14_8_0
section Prof_pk1_14_2_2_0
def pk1_14_2_2_0 : Profile := ⟨HS326, ML583, [], [], ![0, 0, 0, 0], 0, 0, 296, 8360⟩
private def pk1_14_2_2_0_seedTab (i : ℕ) : Mass := ML422.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 0) i k = pk1_14_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_seedLimit_eq : pk1_14_2_2_0.seedLimit = 1378317672 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 0) pk1_14_2_2_0.history pk1_14_2_2_0_seedTab pk1_14_2_2_0_seedRun]; decide +kernel
private def pk1_14_2_2_0_pointTab (i : ℕ) : Mass := ML423.getD i (fun _ => 0)
private theorem pk1_14_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_14_2_2_0.cutWeight 2) i k = pk1_14_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_14_2_2_0.cutWeight 2) pk1_14_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_14_2_2_0_pointLimit_eq : pk1_14_2_2_0.pointLimit = 1073002037103 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_14_2_2_0.cutWeight 2) (fun _ => pk1_14_2_2_0.initialMass) pk1_14_2_2_0_pointTab pk1_14_2_2_0_pointRun]; decide +kernel
theorem pk1_14_2_2_0_valid : pk1_14_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_14_2_2_0 W4 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_14_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_14_2_2_0
section Prof_pk1_18_18_0_0
def pk1_18_18_0_0 : Profile := ⟨HS46, ML126, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_18_18_0_0_seedTab (i : ℕ) : Mass := ML127.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 0) i k = pk1_18_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_seedLimit_eq : pk1_18_18_0_0.seedLimit = 1575985016 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 0) pk1_18_18_0_0.history pk1_18_18_0_0_seedTab pk1_18_18_0_0_seedRun]; decide +kernel
private def pk1_18_18_0_0_pointTab (i : ℕ) : Mass := ML128.getD i (fun _ => 0)
private theorem pk1_18_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_0_0.cutWeight 2) i k = pk1_18_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_0_0.cutWeight 2) pk1_18_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_0_0_pointLimit_eq : pk1_18_18_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_0_0.cutWeight 2) (fun _ => pk1_18_18_0_0.initialMass) pk1_18_18_0_0_pointTab pk1_18_18_0_0_pointRun]; decide +kernel
theorem pk1_18_18_0_0_valid : pk1_18_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_0_0
section Prof_pk1_18_18_18_0
def pk1_18_18_18_0 : Profile := ⟨HS140, ML326, [], [], ![0, 0, 0, 0], 0, 0, 253, 3410⟩
private def pk1_18_18_18_0_seedTab (i : ℕ) : Mass := ML37.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 0) i k = pk1_18_18_18_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_seedLimit_eq : pk1_18_18_18_0.seedLimit = 1416979122 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 0) pk1_18_18_18_0.history pk1_18_18_18_0_seedTab pk1_18_18_18_0_seedRun]; decide +kernel
private def pk1_18_18_18_0_pointTab (i : ℕ) : Mass := ML38.getD i (fun _ => 0)
private theorem pk1_18_18_18_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_18_0.cutWeight 2) i k = pk1_18_18_18_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_18_0.cutWeight 2) pk1_18_18_18_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_18_0_pointLimit_eq : pk1_18_18_18_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_18_0.cutWeight 2) (fun _ => pk1_18_18_18_0.initialMass) pk1_18_18_18_0_pointTab pk1_18_18_18_0_pointRun]; decide +kernel
theorem pk1_18_18_18_0_valid : pk1_18_18_18_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_18_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_18_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_18_0
section Prof_pk1_18_18_2_0
def pk1_18_18_2_0 : Profile := ⟨HS234, ML467, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_18_18_2_0_seedTab (i : ℕ) : Mass := ML468.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 0) i k = pk1_18_18_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_seedLimit_eq : pk1_18_18_2_0.seedLimit = 1425430186 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 0) pk1_18_18_2_0.history pk1_18_18_2_0_seedTab pk1_18_18_2_0_seedRun]; decide +kernel
private def pk1_18_18_2_0_pointTab (i : ℕ) : Mass := ML469.getD i (fun _ => 0)
private theorem pk1_18_18_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_18_2_0.cutWeight 2) i k = pk1_18_18_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_18_2_0.cutWeight 2) pk1_18_18_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_18_2_0_pointLimit_eq : pk1_18_18_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_18_2_0.cutWeight 2) (fun _ => pk1_18_18_2_0.initialMass) pk1_18_18_2_0_pointTab pk1_18_18_2_0_pointRun]; decide +kernel
theorem pk1_18_18_2_0_valid : pk1_18_18_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_18_2_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_18_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_18_2_0
section Prof_pk1_18_2_0_0
def pk1_18_2_0_0 : Profile := ⟨HS327, ML584, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_18_2_0_0_seedTab (i : ℕ) : Mass := ML585.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 0) i k = pk1_18_2_0_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_seedLimit_eq : pk1_18_2_0_0.seedLimit = 1589073124 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 0) pk1_18_2_0_0.history pk1_18_2_0_0_seedTab pk1_18_2_0_0_seedRun]; decide +kernel
private def pk1_18_2_0_0_pointTab (i : ℕ) : Mass := ML586.getD i (fun _ => 0)
private theorem pk1_18_2_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_0_0.cutWeight 2) i k = pk1_18_2_0_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_0_0.cutWeight 2) pk1_18_2_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_0_0_pointLimit_eq : pk1_18_2_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_0_0.cutWeight 2) (fun _ => pk1_18_2_0_0.initialMass) pk1_18_2_0_0_pointTab pk1_18_2_0_0_pointRun]; decide +kernel
theorem pk1_18_2_0_0_valid : pk1_18_2_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_0_0 W23 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_0_0
section Prof_pk1_18_2_2_0
def pk1_18_2_2_0 : Profile := ⟨HS47, ML129, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_18_2_2_0_seedTab (i : ℕ) : Mass := ML130.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 0) i k = pk1_18_2_2_0_seedTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_seedLimit_eq : pk1_18_2_2_0.seedLimit = 1438518294 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 0) pk1_18_2_2_0.history pk1_18_2_2_0_seedTab pk1_18_2_2_0_seedRun]; decide +kernel
private def pk1_18_2_2_0_pointTab (i : ℕ) : Mass := ML131.getD i (fun _ => 0)
private theorem pk1_18_2_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_18_2_2_0.cutWeight 2) i k = pk1_18_2_2_0_pointTab i k := running_eq_table_fast 25 (pk1_18_2_2_0.cutWeight 2) pk1_18_2_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_18_2_2_0_pointLimit_eq : pk1_18_2_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_18_2_2_0.cutWeight 2) (fun _ => pk1_18_2_2_0.initialMass) pk1_18_2_2_0_pointTab pk1_18_2_2_0_pointRun]; decide +kernel
theorem pk1_18_2_2_0_valid : pk1_18_2_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_18_2_2_0 W9 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_18_2_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_18_2_2_0
section Prof_pk1_22_18_0_0
def pk1_22_18_0_0 : Profile := ⟨HS141, ML327, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_22_18_0_0_seedTab (i : ℕ) : Mass := ML328.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 0) i k = pk1_22_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_seedLimit_eq : pk1_22_18_0_0.seedLimit = 1510066868 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 0) pk1_22_18_0_0.history pk1_22_18_0_0_seedTab pk1_22_18_0_0_seedRun]; decide +kernel
private def pk1_22_18_0_0_pointTab (i : ℕ) : Mass := ML329.getD i (fun _ => 0)
private theorem pk1_22_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_18_0_0.cutWeight 2) i k = pk1_22_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_22_18_0_0.cutWeight 2) pk1_22_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_18_0_0_pointLimit_eq : pk1_22_18_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_18_0_0.cutWeight 2) (fun _ => pk1_22_18_0_0.initialMass) pk1_22_18_0_0_pointTab pk1_22_18_0_0_pointRun]; decide +kernel
theorem pk1_22_18_0_0_valid : pk1_22_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_18_0_0 W51 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_18_0_0
section Prof_pk1_22_22_4_0
def pk1_22_22_4_0 : Profile := ⟨HS235, ML470, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_22_22_4_0_seedTab (i : ℕ) : Mass := ML471.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 0) i k = pk1_22_22_4_0_seedTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0_seedTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_seedLimit_eq : pk1_22_22_4_0.seedLimit = 1468920602 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 0) pk1_22_22_4_0.history pk1_22_22_4_0_seedTab pk1_22_22_4_0_seedRun]; decide +kernel
private def pk1_22_22_4_0_pointTab (i : ℕ) : Mass := ML472.getD i (fun _ => 0)
private theorem pk1_22_22_4_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_22_22_4_0.cutWeight 2) i k = pk1_22_22_4_0_pointTab i k := running_eq_table_fast 25 (pk1_22_22_4_0.cutWeight 2) pk1_22_22_4_0_pointTab (by decide) (by decide +kernel)
theorem pk1_22_22_4_0_pointLimit_eq : pk1_22_22_4_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_22_22_4_0.cutWeight 2) (fun _ => pk1_22_22_4_0.initialMass) pk1_22_22_4_0_pointTab pk1_22_22_4_0_pointRun]; decide +kernel
theorem pk1_22_22_4_0_valid : pk1_22_22_4_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_22_22_4_0 W69 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_22_22_4_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_22_22_4_0
section Prof_pk1_26_10_0_0
def pk1_26_10_0_0 : Profile := ⟨HS328, ML587, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_26_10_0_0_seedTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 0) i k = pk1_26_10_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_seedLimit_eq : pk1_26_10_0_0.seedLimit = 1518443642 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 0) pk1_26_10_0_0.history pk1_26_10_0_0_seedTab pk1_26_10_0_0_seedRun]; decide +kernel
private def pk1_26_10_0_0_pointTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem pk1_26_10_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_0_0.cutWeight 2) i k = pk1_26_10_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_0_0.cutWeight 2) pk1_26_10_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_0_0_pointLimit_eq : pk1_26_10_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_0_0.cutWeight 2) (fun _ => pk1_26_10_0_0.initialMass) pk1_26_10_0_0_pointTab pk1_26_10_0_0_pointRun]; decide +kernel
theorem pk1_26_10_0_0_valid : pk1_26_10_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_0_0 W79 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_0_0
section Prof_pk1_26_10_2_0
def pk1_26_10_2_0 : Profile := ⟨HS48, ML132, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_26_10_2_0_seedTab (i : ℕ) : Mass := ML133.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 0) i k = pk1_26_10_2_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_seedLimit_eq : pk1_26_10_2_0.seedLimit = 1367888812 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 0) pk1_26_10_2_0.history pk1_26_10_2_0_seedTab pk1_26_10_2_0_seedRun]; decide +kernel
private def pk1_26_10_2_0_pointTab (i : ℕ) : Mass := ML134.getD i (fun _ => 0)
private theorem pk1_26_10_2_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_2_0.cutWeight 2) i k = pk1_26_10_2_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_2_0.cutWeight 2) pk1_26_10_2_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_2_0_pointLimit_eq : pk1_26_10_2_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_2_0.cutWeight 2) (fun _ => pk1_26_10_2_0.initialMass) pk1_26_10_2_0_pointTab pk1_26_10_2_0_pointRun]; decide +kernel
theorem pk1_26_10_2_0_valid : pk1_26_10_2_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_2_0 W24 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_2_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_2_0
section Prof_pk1_26_10_8_0
def pk1_26_10_8_0 : Profile := ⟨HS142, ML330, [], [], ![0, 0, 0, 0], 0, 0, 251, 4660⟩
private def pk1_26_10_8_0_seedTab (i : ℕ) : Mass := ML58.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 0) i k = pk1_26_10_8_0_seedTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_seedLimit_eq : pk1_26_10_8_0.seedLimit = (37344669147 / 25 : ℚ) := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 0) pk1_26_10_8_0.history pk1_26_10_8_0_seedTab pk1_26_10_8_0_seedRun]; decide +kernel
private def pk1_26_10_8_0_pointTab (i : ℕ) : Mass := ML59.getD i (fun _ => 0)
private theorem pk1_26_10_8_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_10_8_0.cutWeight 2) i k = pk1_26_10_8_0_pointTab i k := running_eq_table_fast 25 (pk1_26_10_8_0.cutWeight 2) pk1_26_10_8_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_10_8_0_pointLimit_eq : pk1_26_10_8_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_10_8_0.cutWeight 2) (fun _ => pk1_26_10_8_0.initialMass) pk1_26_10_8_0_pointTab pk1_26_10_8_0_pointRun]; decide +kernel
theorem pk1_26_10_8_0_valid : pk1_26_10_8_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_10_8_0 W15 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_10_8_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_10_8_0
section Prof_pk1_26_18_0_0
def pk1_26_18_0_0 : Profile := ⟨HS236, ML473, [], [], ![0, 0, 0, 0], 0, 0, 253, 3990⟩
private def pk1_26_18_0_0_seedTab (i : ℕ) : Mass := ML474.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_seedRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 0) i k = pk1_26_18_0_0_seedTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0_seedTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_seedLimit_eq : pk1_26_18_0_0.seedLimit = 1523581368 := by unfold Profile.seedLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 0) pk1_26_18_0_0.history pk1_26_18_0_0_seedTab pk1_26_18_0_0_seedRun]; decide +kernel
private def pk1_26_18_0_0_pointTab (i : ℕ) : Mass := ML475.getD i (fun _ => 0)
private theorem pk1_26_18_0_0_pointRun : ∀ i ≤ 25, ∀ k : Fin 4, P1_7_4.running (pk1_26_18_0_0.cutWeight 2) i k = pk1_26_18_0_0_pointTab i k := running_eq_table_fast 25 (pk1_26_18_0_0.cutWeight 2) pk1_26_18_0_0_pointTab (by decide) (by decide +kernel)
theorem pk1_26_18_0_0_pointLimit_eq : pk1_26_18_0_0.pointLimit = 945969665847 := by unfold Profile.pointLimit; rw [weightedBill_eq_of_table 25 (pk1_26_18_0_0.cutWeight 2) (fun _ => pk1_26_18_0_0.initialMass) pk1_26_18_0_0_pointTab pk1_26_18_0_0_pointRun]; decide +kernel
theorem pk1_26_18_0_0_valid : pk1_26_18_0_0.Valid where
  initial_small := by decide +kernel
  moving_ode_guard := fun i => by fin_cases i <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  moving_seed_small := by decide +kernel
  history_zero := by decide +kernel
  history_step_le := history_step_of_fast pk1_26_18_0_0 W55 (by decide +kernel)
  rank_guard := by decide +kernel
  seed_limit_small := by rw [pk1_26_18_0_0_seedLimit_eq]; decide +kernel
  deg_bound := by decide +kernel
  aux_fee := by decide +kernel
  aux_fit := by decide +kernel
  aux_bound := by decide +kernel
  wid_drop := by decide +kernel
end Prof_pk1_26_18_0_0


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
private def vx2:Vec:=![482621246039,37037720009,1425446510,272923400]
private def vx3:Vec:=![2144254639553,114490952910,16953919375,429532490]
private def vx4:Vec:=![77414909839,24675086942,0,332436242]
private def vx5:Vec:=![867039903889,46172425747,2699214416,231852765]
private def vx6:Vec:=![1515229168906,101591303942,15341267451,477363501]
private def vx7:Vec:=![2144254645114,114490952910,16953919374,429532503]
private def vx8:Vec:=![1264476029099,93416142330,15554623777,470108607]
private def vx9:Vec:=![1264476015910,93416142330,15554623689,470108769]
private def vx10:Vec:=![1164446074752,92504182667,14324132440,512602741]
private def vx11:Vec:=![0,30116033668,0,303547141]
private def vx12:Vec:=![1515229171244,101591029111,15341267248,477363501]
private def vx13:Vec:=![1515229171244,101591184214,15341267248,477363501]
private def vx14:Vec:=![1567778436688,59223334966,4718754320,178676067]
private def vx15:Vec:=![478314692287,31364744823,3624590114,142034207]
private def vx16:Vec:=![2144254643553,114490978433,16953919419,429532490]
private def vx17:Vec:=![1264476019303,93416142330,15554624103,470108136]
private def vx18:Vec:=![1164446074752,92503952590,14324132441,512602741]
private def vx19:Vec:=![1515229168906,101591303942,15341267242,477363501]
private def vx20:Vec:=![1515229162174,101591169990,15341267199,477363124]
private def vx21:Vec:=![1264476010523,93416147471,15554623747,470108770]
private def vx22:Vec:=![1264476011635,93416145112,15554624104,470107671]
private def vx23:Vec:=![0,0,0,1648]
private def vx24:Vec:=![1264476012785,93416142330,15554623672,470108770]
private def vx25:Vec:=![1264476019303,93416142330,15554623769,470108136]
private def vx26:Vec:=![1264476174328,93416214499,15554623677,470108550]
private def vx27:Vec:=![1264476174327,93416178502,15554623672,470108075]
private def vx28:Vec:=![1264476174328,93416142330,15554623979,470107566]
private def vx29:Vec:=![1264476174328,93416147471,15554623770,470107642]
private def vx30:Vec:=![1264476174328,93416212851,15554623777,470108540]
private def vx31:Vec:=![192097386656,75068293107,0,653851517]
private def vx32:Vec:=![1515229168906,101591043920,15341267451,477363501]
private def vx33:Vec:=![2144254643553,114490978433,16953919419,429532575]
private def vx34:Vec:=![2144254643553,114490978433,16953919374,429532575]
private def vx35:Vec:=![26577749408261,0,0,0]
private def rt0:Nat×Nat:=(170456489,1529890)
private def rt1:Nat×Nat:=(202924386,1260898)
private def rt2:Nat×Nat:=(146945252,1798459)
private def rt3:Nat×Nat:=(129133709,2066761)
private def rt4:Nat×Nat:=(250671290,991188)
private def rt5:Nat×Nat:=(94845184,2866505)
private def rt6:Nat×Nat:=(115173309,2334881)
private def rt7:Nat×Nat:=(58375516,4744722)
private def rt8:Nat×Nat:=(93544212,2910746)
private def rt9:Nat×Nat:=(103936890,2602873)
private def rt10:Nat×Nat:=(86836416,3143950)
private def rt11:Nat×Nat:=(103377428,2619096)
private def rt12:Nat×Nat:=(94698056,2870771)
private def rt13:Nat×Nat:=(60295110,4592915)
private def rt14:Nat×Nat:=(327800896,720094)
private def rt15:Nat×Nat:=(98935012,2747912)
private def rt16:Nat×Nat:=(73291532,3754372)
private def rt17:Nat×Nat:=(90234144,3025426)
private def rt18:Nat×Nat:=(95996894,2833108)
private def rt19:Nat×Nat:=(119884698,2244395)
private def rt20:Nat×Nat:=(95425452,2849679)
private def rt21:Nat×Nat:=(103633484,2611671)
private def rt22:Nat×Nat:=(149525600,1768984)
private def rt23:Nat×Nat:=(83918506,3262990)
private def rt24:Nat×Nat:=(139055090,1917312)
private def rt25:Nat×Nat:=(80846704,3388309)
private def rt26:Nat×Nat:=(87342188,3125620)
private def rt27:Nat×Nat:=(126437629,2118541)
private def rt28:Nat×Nat:=(104504932,2589325)
private def rt29:Nat×Nat:=(90224824,3025749)
private def rt30:Nat×Nat:=(83363445,3285635)
private def rt31:Nat×Nat:=(86967603,3138598)
private def rt32:Nat×Nat:=(90528956,3015212)
private def rt33:Nat×Nat:=(112794833,2391608)
private def rt34:Nat×Nat:=(149650802,1767554)
private def rt35:Nat×Nat:=(143395522,1851930)
private def rt36:Nat×Nat:=(152231647,1738073)
private def rt37:Nat×Nat:=(94964308,2863050)
private def rt38:Nat×Nat:=(65219276,4233465)
private def rt39:Nat×Nat:=(55546556,4994366)
private def rt40:Nat×Nat:=(98001004,2774995)
private def rt41:Nat×Nat:=(76011845,3614776)
private def rt42:Nat×Nat:=(60048548,4612414)
private def rt43:Nat×Nat:=(54283065,5116110)
private def rt44:Nat×Nat:=(49554074,5616396)
private def rt45:Nat×Nat:=(57016054,4864689)
private def rt46:Nat×Nat:=(156478065,1689566)
private def rt47:Nat×Nat:=(102966235,2631019)
private def rt48:Nat×Nat:=(61759603,4477099)
private def rt49:Nat×Nat:=(156266565,1691982)
private def rt50:Nat×Nat:=(150595312,1756765)
private def rt51:Nat×Nat:=(156498852,1689328)
private def rt52:Nat×Nat:=(150595411,1756763)
private def rt53:Nat×Nat:=(139573042,1909509)
private def rt54:Nat×Nat:=(139573141,1909508)
private def rt55:Nat×Nat:=(108018162,2505533)
private def rt56:Nat×Nat:=(64733115,4267701)
private def rt57:Nat×Nat:=(74276080,3700611)
private def rt58:Nat×Nat:=(59992582,4616840)
private def rt59:Nat×Nat:=(106932191,2531434)
private def rt60:Nat×Nat:=(139055189,1917310)
private def rt61:Nat×Nat:=(150249421,1760716)
private def rt62:Nat×Nat:=(149906321,1764635)
private def rt63:Nat×Nat:=(162046275,1625960)
private def rt64:Nat×Nat:=(81563199,3359079)
private def rt65:Nat×Nat:=(106536519,2540871)
private def rt66:Nat×Nat:=(102412691,2647070)
private def rt67:Nat×Nat:=(110315244,2450747)
private def rt68:Nat×Nat:=(55222414,5024136)
private def rt69:Nat×Nat:=(142906256,1859300)
private def rt70:Nat×Nat:=(159207835,1658383)
private def rt71:Nat×Nat:=(159207934,1658382)
private def rt72:Nat×Nat:=(90233528,3025447)
private def rt73:Nat×Nat:=(83623078,3275043)
private def rt74:Nat×Nat:=(60296347,4592817)
private def rt75:Nat×Nat:=(57263853,4842821)
private def rt76:Nat×Nat:=(194872559,1327606)
private def rt77:Nat×Nat:=(193397776,1339825)
private def rt78:Nat×Nat:=(29668532,9470750)
private def rt79:Nat×Nat:=(60187886,4601395)
private def rt80:Nat×Nat:=(185078992,1408744)
private def rt81:Nat×Nat:=(79846092,3432843)
private def rt82:Nat×Nat:=(95770931,2839661)
private def rt83:Nat×Nat:=(156373650,1690758)
private def rt84:Nat×Nat:=(57976022,4779975)
private def rt85:Nat×Nat:=(123493420,2175087)
private def rt86:Nat×Nat:=(85542841,3196723)
private def rt87:Nat×Nat:=(193862511,1335974)
private def rt88:Nat×Nat:=(89236132,3060003)
private def rt89:Nat×Nat:=(74781783,3673142)
private def rt90:Nat×Nat:=(93909551,2898089)
private def rt91:Nat×Nat:=(106227428,2548243)
private def rt92:Nat×Nat:=(100807473,2693616)
private def rt93:Nat×Nat:=(98850663,2750358)
private def rt94:Nat×Nat:=(97547943,2788133)
private def rt95:Nat×Nat:=(95023370,2861338)
private def rt96:Nat×Nat:=(94965791,2863007)
private def rt97:Nat×Nat:=(133334488,2003483)
private def rt98:Nat×Nat:=(140385060,1897278)
private def rt99:Nat×Nat:=(158408843,1667510)
private def rt100:Nat×Nat:=(100381971,2705955)
private def rt101:Nat×Nat:=(124250567,2160545)
private def rt102:Nat×Nat:=(124482644,2156088)
private def rt103:Nat×Nat:=(113136710,2383454)
private def rt104:Nat×Nat:=(159357452,1656674)
private def rt105:Nat×Nat:=(82317674,3328299)
private def rt106:Nat×Nat:=(138730102,1922207)
private def rt107:Nat×Nat:=(210384130,1218760)
private def rt108:Nat×Nat:=(61639058,4486632)
private def rt109:Nat×Nat:=(152106445,1739503)
private def rt110:Nat×Nat:=(150077360,1762681)
private def rt111:Nat×Nat:=(150077459,1762680)
private def rt112:Nat×Nat:=(104363720,2592693)
private def rt113:Nat×Nat:=(181103710,1441679)
private def rt114:Nat×Nat:=(129076461,2067860)
private def rt115:Nat×Nat:=(114855172,2342469)
private def rt116:Nat×Nat:=(194962527,1326861)
private def rt117:Nat×Nat:=(125138845,2143485)
private def rt118:Nat×Nat:=(148341687,1782508)
private def rt119:Nat×Nat:=(144842611,1830132)
private def rt120:Nat×Nat:=(100553763,2700973)
private def rt121:Nat×Nat:=(108906094,2484356)
private def rt122:Nat×Nat:=(91570181,2979138)
private def rt123:Nat×Nat:=(150089330,1762544)
private def rt124:Nat×Nat:=(139238099,1914555)
private def rt125:Nat×Nat:=(69859223,3941792)
private def rt126:Nat×Nat:=(55343022,5012327)
private def rt127:Nat×Nat:=(143212513,1854687)
private def rt128:Nat×Nat:=(59251699,4675431)
private def rt129:Nat×Nat:=(75545841,3636888)
private def rt130:Nat×Nat:=(67360524,4097366)
private def rt131:Nat×Nat:=(59249900,4675573)
private def rt132:Nat×Nat:=(80452181,3404404)
private def rt133:Nat×Nat:=(74450395,3691093)
private def rt134:Nat×Nat:=(47881041,5815068)
private def rt135:Nat×Nat:=(138742817,1922015)
private def rt136:Nat×Nat:=(78560986,3493820)
private def rt137:Nat×Nat:=(117781435,2284790)
private def rt138:Nat×Nat:=(69199738,3982853)
private def rt139:Nat×Nat:=(81856405,3347117)
private def rt140:Nat×Nat:=(74447115,3691272)
private def rt141:Nat×Nat:=(166562581,1574370)
private def rt142:Nat×Nat:=(90985153,2999407)
private def rt143:Nat×Nat:=(116615283,2307187)
private def rt144:Nat×Nat:=(72289699,3809077)
private def rt145:Nat×Nat:=(139055228,1917310)
private def rt146:Nat×Nat:=(162136243,1624932)
private def rt147:Nat×Nat:=(189931564,1368542)
private def rt148:Nat×Nat:=(115240505,2333590)
private def rt149:Nat×Nat:=(107010834,2529558)
private def rt150:Nat×Nat:=(101152990,2683597)
private def rt151:Nat×Nat:=(122823282,2187957)
private def rt152:Nat×Nat:=(115273658,2332954)
private def rt153:Nat×Nat:=(88560496,3083411)
private def rt154:Nat×Nat:=(126481024,2117708)
private def rt155:Nat×Nat:=(79933575,3428692)
private def rt156:Nat×Nat:=(88932141,3070535)
private def rt157:Nat×Nat:=(88341336,3091004)
private def rt158:Nat×Nat:=(84809497,3226641)
private def rt159:Nat×Nat:=(81654452,3355356)
private def rt160:Nat×Nat:=(118341867,2274026)
private def rt161:Nat×Nat:=(81565490,3358985)
private def rt162:Nat×Nat:=(81950046,3343297)
private def rt163:Nat×Nat:=(211167768,1214333)
private def rt164:Nat×Nat:=(94028434,2893970)
private def rt165:Nat×Nat:=(110262614,2452002)
private def rt166:Nat×Nat:=(102069006,2657036)
private def rt167:Nat×Nat:=(97885907,2778333)
private def rt168:Nat×Nat:=(139649758,1908354)
private def rt169:Nat×Nat:=(139649857,1908352)
private def rt170:Nat×Nat:=(111461679,2423404)
private def rt171:Nat×Nat:=(59718723,4638497)
private def rt172:Nat×Nat:=(102536472,2643481)
private def rt173:Nat×Nat:=(116166694,2315802)
private def rt174:Nat×Nat:=(109434394,2471756)
private def rt175:Nat×Nat:=(105565564,2564029)
private def rt176:Nat×Nat:=(101709166,2667470)
private def rt177:Nat×Nat:=(113458458,2375781)
private def rt178:Nat×Nat:=(104207061,2596429)
private def rt179:Nat×Nat:=(122241256,2199136)
private def rt180:Nat×Nat:=(76783412,3578165)
private def rt181:Nat×Nat:=(38769500,7215822)
private def rt182:Nat×Nat:=(52992654,5242456)
private def rt183:Nat×Nat:=(55347272,5011952)
private def rt184:Nat×Nat:=(55225548,5023829)
private def rt185:Nat×Nat:=(64379532,4292601)
private def rt186:Nat×Nat:=(134161136,1991031)
private def rt187:Nat×Nat:=(44428106,6279946)
private def rt188:Nat×Nat:=(149581333,1768347)
private def rt189:Nat×Nat:=(100872216,2691739)
private def rt190:Nat×Nat:=(98103397,2772026)
private def rt191:Nat×Nat:=(85415743,3201908)
private def rt192:Nat×Nat:=(105487261,2565896)
private def rt193:Nat×Nat:=(93242934,2921184)
private def rt194:Nat×Nat:=(100178372,2711858)
private def rt195:Nat×Nat:=(106756846,2535616)
private def rt196:Nat×Nat:=(97493789,2789703)
private def rt197:Nat×Nat:=(133932753,1994471)
private def rt198:Nat×Nat:=(100146396,2712786)
private def rt199:Nat×Nat:=(119549719,2250829)
private def rt200:Nat×Nat:=(140131731,1901094)
private def rt201:Nat×Nat:=(114714940,2345813)
private def rt202:Nat×Nat:=(77097652,3563255)
private def rt203:Nat×Nat:=(182289290,1431857)
private def rt204:Nat×Nat:=(219081531,1169630)
private def rt205:Nat×Nat:=(74761624,3674098)
private def rt206:Nat×Nat:=(72289746,3809074)
private def rt207:Nat×Nat:=(216074136,1186619)
private def rt208:Nat×Nat:=(119044011,2260541)
private def rt209:Nat×Nat:=(170096628,1534000)
private def rt210:Nat×Nat:=(134665279,1983437)
private def rt211:Nat×Nat:=(112105746,2408043)
private def rt212:Nat×Nat:=(89752077,3042128)
private def rt213:Nat×Nat:=(90107131,3029827)
private def rt214:Nat×Nat:=(150249559,1760714)
private def rt215:Nat×Nat:=(131646124,2028915)
private def rt216:Nat×Nat:=(149906459,1764633)
private def rt217:Nat×Nat:=(134563752,1984966)
private def rt218:Nat×Nat:=(129531181,2060774)
private def rt219:Nat×Nat:=(190712883,1362069)
private def rt220:Nat×Nat:=(144202607,1839773)
private def rt221:Nat×Nat:=(126743421,2112668)
private def rt222:Nat×Nat:=(118878412,2263722)
private def rt223:Nat×Nat:=(77350167,3551273)
private def rt224:Nat×Nat:=(114316047,2355327)
private def rt225:Nat×Nat:=(160289413,1646028)
private def rt226:Nat×Nat:=(141588529,1879150)
private def rt227:Nat×Nat:=(103921018,2603333)
private def rt228:Nat×Nat:=(48021850,5798347)
private def rt229:Nat×Nat:=(97420851,2791818)
private def rt230:Nat×Nat:=(109270259,2475670)
private def rt231:Nat×Nat:=(123631832,2172429)
private def rt232:Nat×Nat:=(123867710,2167898)
private def rt233:Nat×Nat:=(83199050,3292342)
private def rt234:Nat×Nat:=(111741291,2416736)
private def rt235:Nat×Nat:=(59942202,4620824)
private def rt236:Nat×Nat:=(90255406,3024689)
private def rt237:Nat×Nat:=(106343343,2545478)
private def rt238:Nat×Nat:=(104715028,2584314)
private def rt239:Nat×Nat:=(94980934,2862568)
private def rt240:Nat×Nat:=(187399417,1389520)
private def rt241:Nat×Nat:=(103555174,2613941)
private def rt242:Nat×Nat:=(41521453,6729371)
private def rt243:Nat×Nat:=(84233641,3250134)
private def rt244:Nat×Nat:=(102588778,2641964)
private def rt245:Nat×Nat:=(110095133,2455997)
private def rt246:Nat×Nat:=(112394745,2401151)
private def rt247:Nat×Nat:=(118512567,2270748)
private def rt248:Nat×Nat:=(76889724,3573121)
private def rt249:Nat×Nat:=(159725787,1652467)
private def rt250:Nat×Nat:=(162171477,1624530)
private def rt251:Nat×Nat:=(159725886,1652466)
private def rt252:Nat×Nat:=(94445479,2879521)
private def rt253:Nat×Nat:=(127141142,2105030)
private def rt254:Nat×Nat:=(110034142,2457452)
private def rt255:Nat×Nat:=(108509746,2493809)
private def rt256:Nat×Nat:=(124872085,2148609)
private def rt257:Nat×Nat:=(98897041,2749013)
private def rt258:Nat×Nat:=(50740018,5482029)
private def rt259:Nat×Nat:=(30794189,9119697)
private def rt260:Nat×Nat:=(100323389,2707653)
private def rt261:Nat×Nat:=(62471482,4426968)
private def rt262:Nat×Nat:=(91124797,2994569)
private def rt263:Nat×Nat:=(109245489,2476261)
private def rt264:Nat×Nat:=(129048581,2068396)
private def rt265:Nat×Nat:=(106339508,2545570)
private def rt266:Nat×Nat:=(118672243,2267681)
private def rt267:Nat×Nat:=(200754864,1278872)
private def rt268:Nat×Nat:=(140389817,1897206)
private def rt269:Nat×Nat:=(134284645,1989170)
private def rt270:Nat×Nat:=(159627362,1653591)
private def rt271:Nat×Nat:=(150432430,1758625)
private def rt272:Nat×Nat:=(156603267,1688135)
private def rt273:Nat×Nat:=(148305654,1782919)
private def rt274:Nat×Nat:=(139932016,1904102)
private def rt275:Nat×Nat:=(117414970,2291828)
private def rt276:Nat×Nat:=(143730620,1846882)
private def rt277:Nat×Nat:=(156391767,1690551)
private def rt278:Nat×Nat:=(47036479,5924794)
private def rt279:Nat×Nat:=(167718630,1561164)
private def rt280:Nat×Nat:=(152431964,1735784)
private def rt281:Nat×Nat:=(72289725,3809075)
private def rt282:Nat×Nat:=(240874293,1046528)
private def rt283:Nat×Nat:=(134977128,1978739)
private def rt284:Nat×Nat:=(105386203,2568306)
private def rt285:Nat×Nat:=(200579982,1280321)
private def rt286:Nat×Nat:=(115697856,2324807)
private def rt287:Nat×Nat:=(107143132,2526403)
private def rt288:Nat×Nat:=(124694479,2152020)
private def rt289:Nat×Nat:=(99473083,2732310)
private def rt290:Nat×Nat:=(146256364,1808836)
private def rt291:Nat×Nat:=(114848459,2342629)
private def rt292:Nat×Nat:=(147818004,1788490)
private def rt293:Nat×Nat:=(133375445,2002866)
private def rt294:Nat×Nat:=(128834463,2072508)
private def rt295:Nat×Nat:=(103546039,2614206)
private def rt296:Nat×Nat:=(114783693,2344173)
private def rt297:Nat×Nat:=(227843948,1120134)
private def rt298:Nat×Nat:=(142351975,1867649)
private def rt299:Nat×Nat:=(103305276,2621188)
private def rt300:Nat×Nat:=(148677087,1778677)
private def rt301:Nat×Nat:=(148350106,1782412)
private def rt302:Nat×Nat:=(163251954,1612187)
private def rt303:Nat×Nat:=(179623704,1453941)
private def rt304:Nat×Nat:=(228744424,1115047)
private def rt305:Nat×Nat:=(128005749,2088424)
private def rt306:Nat×Nat:=(219079157,1169644)
private def rt307:Nat×Nat:=(50900109,5464727)
private def rt308:Nat×Nat:=(173565768,1504130)
private def rt309:Nat×Nat:=(226801536,1126022)
private def rt310:Nat×Nat:=(139270002,1914074)
private def rt311:Nat×Nat:=(70358983,3914503)
private def rt312:Nat×Nat:=(183081649,1425292)
private def rt313:Nat×Nat:=(69481067,3965337)
private def rt314:Nat×Nat:=(167678782,1561619)
private def rt315:Nat×Nat:=(79032686,3471438)
private def rt316:Nat×Nat:=(67574883,4084019)
private def rt317:Nat×Nat:=(63438182,4358892)
private def rt318:Nat×Nat:=(60684226,4562143)
private def rt319:Nat×Nat:=(134450059,1986679)
private def rt320:Nat×Nat:=(102766700,2636805)
private def rt321:Nat×Nat:=(164645125,1596273)
private def rt322:Nat×Nat:=(61786933,4475175)
private def rt323:Nat×Nat:=(87666567,3114382)
private def rt324:Nat×Nat:=(61774668,4476038)
private def rt325:Nat×Nat:=(87286772,3127540)
private def rt326:Nat×Nat:=(58312790,4750257)
private def rt327:Nat×Nat:=(74781887,3673137)
private def rt328:Nat×Nat:=(66620760,4143425)
private def rt329:Nat×Nat:=(65879783,4189559)
private def rt330:Nat×Nat:=(62841082,4400940)
private def rt331:Nat×Nat:=(68921131,4000199)
private def rt332:Nat×Nat:=(83018107,3299724)
private def rt333:Nat×Nat:=(78828654,3481120)
private def rt334:Nat×Nat:=(109799496,2463048)
private def rt335:Nat×Nat:=(59695941,4640299)
private def rt336:Nat×Nat:=(104467062,2590228)
private def rt337:Nat×Nat:=(158700086,1664183)
private def rt338:Nat×Nat:=(65560194,4209457)
private def rt339:Nat×Nat:=(117393991,2292231)
private def rt340:Nat×Nat:=(105793185,2558600)
private def rt341:Nat×Nat:=(119662190,2248669)
private def rt342:Nat×Nat:=(112802325,2391430)
private def rt343:Nat×Nat:=(123416029,2176573)
private def rt344:Nat×Nat:=(117212496,2295717)
private def rt345:Nat×Nat:=(127231948,2103286)
private def rt346:Nat×Nat:=(115545679,2327729)
private def rt347:Nat×Nat:=(113507097,2374621)
private def rt348:Nat×Nat:=(108331641,2498057)
private def rt349:Nat×Nat:=(105465783,2566408)
private def rt350:Nat×Nat:=(113507381,2374614)
private def rt351:Nat×Nat:=(108137535,2502686)
private def rt352:Nat×Nat:=(207744717,1233669)
private def rt353:Nat×Nat:=(112270156,2404122)
private def rt354:Nat×Nat:=(96350473,2822856)
private def rt355:Nat×Nat:=(112345044,2402336)
private def rt356:Nat×Nat:=(104276565,2594772)
private def rt357:Nat×Nat:=(121088227,2221280)
private def rt358:Nat×Nat:=(187463822,1388987)
private def rt359:Nat×Nat:=(108456486,2495079)
private def rt360:Nat×Nat:=(93499040,2912312)
private def rt361:Nat×Nat:=(110012012,2457979)
private def rt362:Nat×Nat:=(91984164,2964795)
private def rt363:Nat×Nat:=(101364953,2677451)
private def rt364:Nat×Nat:=(150672028,1755888)
private def rt365:Nat×Nat:=(111600168,2420101)
private def rt366:Nat×Nat:=(150672127,1755887)
private def rt367:Nat×Nat:=(98660791,2755864)
private def rt368:Nat×Nat:=(133945738,1994276)
private def rt369:Nat×Nat:=(117576466,2288726)
private def rt370:Nat×Nat:=(111751142,2416501)
private def rt371:Nat×Nat:=(127316885,2101654)
private def rt372:Nat×Nat:=(113849138,2366463)
private def rt373:Nat×Nat:=(76716697,3581331)
private def rt374:Nat×Nat:=(67374081,4096521)
private def rt375:Nat×Nat:=(63974972,4321091)
private def rt376:Nat×Nat:=(85077525,3215706)
private def rt377:Nat×Nat:=(77109037,3562715)
private def rt378:Nat×Nat:=(96296044,2824434)
private def rt379:Nat×Nat:=(78919500,3476809)
private def rt380:Nat×Nat:=(145790085,1815860)
private def rt381:Nat×Nat:=(150718339,1755359)
private def rt382:Nat×Nat:=(145790184,1815859)
private def rt383:Nat×Nat:=(149645980,1767609)
private def rt384:Nat×Nat:=(106303115,2546438)
private def rt385:Nat×Nat:=(52610033,5279919)
private def rt386:Nat×Nat:=(70951214,3882164)
private def rt387:Nat×Nat:=(61608599,4489041)
private def rt388:Nat×Nat:=(57979320,4779684)
private def rt389:Nat×Nat:=(79125627,3467028)
private def rt390:Nat×Nat:=(71923083,3829096)
private def rt391:Nat×Nat:=(90530561,3015157)
private def rt392:Nat×Nat:=(75421997,3642764)
private def rt393:Nat×Nat:=(74609696,3682394)
private def rt394:Nat×Nat:=(66416088,4156168)
private def rt395:Nat×Nat:=(65742138,4198129)
private def rt396:Nat×Nat:=(62678791,4412369)
private def rt397:Nat×Nat:=(68983857,3996294)
private def rt398:Nat×Nat:=(159802503,1651590)
private def rt399:Nat×Nat:=(159802602,1651589)
private def rt400:Nat×Nat:=(81121636,3377093)
private def rt401:Nat×Nat:=(59793937,4632549)
private def rt402:Nat×Nat:=(76203199,3605696)
private def rt403:Nat×Nat:=(92092149,2961054)
private def rt404:Nat×Nat:=(71715692,3840420)
private def rt405:Nat×Nat:=(59720611,4638348)
private def rt406:Nat×Nat:=(159667035,1653138)
private def rt407:Nat×Nat:=(123952190,2166276)
private def rt408:Nat×Nat:=(115665019,2325437)
private def rt409:Nat×Nat:=(127190696,2104078)
private def rt410:Nat×Nat:=(119163057,2258255)
private def rt411:Nat×Nat:=(104818610,2581844)
private def rt412:Nat×Nat:=(120887288,2225140)
private def rt413:Nat×Nat:=(105332203,2569594)
private def rt414:Nat×Nat:=(118698434,2267178)
private def rt415:Nat×Nat:=(129592857,2059844)
private def rt416:Nat×Nat:=(118407914,2272758)
private def rt417:Nat×Nat:=(101888048,2662283)
private def rt418:Nat×Nat:=(113458516,2375779)
private def rt419:Nat×Nat:=(105999293,2553684)
private def rt420:Nat×Nat:=(105319926,2569887)
private def rt421:Nat×Nat:=(64122264,4310718)
private def rt422:Nat×Nat:=(79521874,3448227)
private def rt423:Nat×Nat:=(73422207,3747237)
private def rt424:Nat×Nat:=(67746453,4073337)
private def rt425:Nat×Nat:=(87927347,3105347)
private def rt426:Nat×Nat:=(82232774,3331762)
private def rt427:Nat×Nat:=(91467808,2982685)
private def rt428:Nat×Nat:=(81007424,3381752)
private def rt429:Nat×Nat:=(54449544,5099809)
private def rt430:Nat×Nat:=(69849154,3942419)
private def rt431:Nat×Nat:=(64045332,4316136)
private def rt432:Nat×Nat:=(57478636,4823868)
private def rt433:Nat×Nat:=(78054488,3517853)
private def rt434:Nat×Nat:=(80040610,3423613)
private def rt435:Nat×Nat:=(71707743,3840854)
private def rt436:Nat×Nat:=(93240514,2921268)
private def rt437:Nat×Nat:=(92680505,2940670)
private def rt438:Nat×Nat:=(98247335,2767853)
private def rt439:Nat×Nat:=(94130079,2890449)
private def rt440:Nat×Nat:=(118134394,2278011)
private def rt441:Nat×Nat:=(111492956,2422658)
private def rt442:Nat×Nat:=(125424975,2137990)
private def rt443:Nat×Nat:=(112418389,2400587)
private def rt444:Nat×Nat:=(44387632,6285677)
private def rt445:Nat×Nat:=(62985512,4390769)
private def rt446:Nat×Nat:=(53675637,5175584)
private def rt447:Nat×Nat:=(53016580,5240113)
private def rt448:Nat×Nat:=(49510149,5621612)
private def rt449:Nat×Nat:=(56671826,4895066)
private def rt450:Nat×Nat:=(71558762,3848989)
private def rt451:Nat×Nat:=(67376512,4096370)
private def rt452:Nat×Nat:=(102364199,2648476)
private def rt453:Nat×Nat:=(54001549,5143673)
private def rt454:Nat×Nat:=(45527685,6124250)
private def rt455:Nat×Nat:=(45875308,6075655)
private def rt456:Nat×Nat:=(227320630,1123090)
private def rt457:Nat×Nat:=(70229602,3921568)
private def rt458:Nat×Nat:=(65878053,4189667)
private def rt459:Nat×Nat:=(65924746,4186760)
private def rt460:Nat×Nat:=(58466232,4737548)
private def rt461:Nat×Nat:=(73159452,3761584)
private def rt462:Nat×Nat:=(82007708,3340944)
private def rt463:Nat×Nat:=(74589039,3683522)
private def rt464:Nat×Nat:=(97580376,2787192)
private def rt465:Nat×Nat:=(75114687,3657346)
private def rt466:Nat×Nat:=(83055774,3298187)
private def rt467:Nat×Nat:=(73414266,3747670)
private def rt468:Nat×Nat:=(69630382,3956040)
private def rt469:Nat×Nat:=(69418846,3969211)
private def rt470:Nat×Nat:=(81788474,3349888)
private def rt471:Nat×Nat:=(73412704,3747756)
private def rt472:Nat×Nat:=(65666959,4202810)
private def rt473:Nat×Nat:=(115308974,2332275)
private def rt474:Nat×Nat:=(107233710,2524243)
private def rt475:Nat×Nat:=(220923774,1159224)
private def rt476:Nat×Nat:=(103139951,2625982)
private def rt477:Nat×Nat:=(106565080,2540190)
private def rt478:Nat×Nat:=(125078307,2144648)
private def rt479:Nat×Nat:=(96776098,2810514)
private def rt480:Nat×Nat:=(92292007,2954130)
private def rt481:Nat×Nat:=(99853384,2721282)
private def rt482:Nat×Nat:=(227060310,1124560)
private def rt483:Nat×Nat:=(101263328,2680398)
private def rt484:Nat×Nat:=(106267040,2547298)
private def rt485:Nat×Nat:=(94111379,2891097)
private def rt486:Nat×Nat:=(110000457,2458255)
private def rt487:Nat×Nat:=(106393258,2544288)
private def rt488:Nat×Nat:=(178788703,1460859)
private def rt489:Nat×Nat:=(97586602,2787012)
private def rt490:Nat×Nat:=(103788576,2607174)
private def rt491:Nat×Nat:=(249845249,995854)
private def rt492:Nat×Nat:=(94214581,2887521)
private def rt493:Nat×Nat:=(87601570,3116633)
private def rt494:Nat×Nat:=(103606567,2612451)
private def rt495:Nat×Nat:=(97960913,2776158)
private def rt496:Nat×Nat:=(102651928,2640133)
private def rt497:Nat×Nat:=(80130146,3419364)
private def rt498:Nat×Nat:=(68713221,4013144)
private def rt499:Nat×Nat:=(68515891,4025430)
private def rt500:Nat×Nat:=(63945957,4323134)
private def rt501:Nat×Nat:=(74513794,3687631)
private def rt502:Nat×Nat:=(86668205,3150812)
private def rt503:Nat×Nat:=(76470760,3593001)
private def rt504:Nat×Nat:=(104390927,2592044)
private def rt505:Nat×Nat:=(73114593,3764034)
private def rt506:Nat×Nat:=(65680727,4201953)
private def rt507:Nat×Nat:=(65483397,4214866)
private def rt508:Nat×Nat:=(60980945,4538678)
private def rt509:Nat×Nat:=(71481300,3853219)
private def rt510:Nat×Nat:=(82722674,3311776)
private def rt511:Nat×Nat:=(74662937,3679487)
private def rt512:Nat×Nat:=(101358432,2677640)
private def rt513:Nat×Nat:=(72433273,3801237)
private def rt514:Nat×Nat:=(69635672,3955711)
private def rt515:Nat×Nat:=(58393876,4743270)
private def rt516:Nat×Nat:=(54667260,5078492)
private def rt517:Nat×Nat:=(76407089,3596022)
private def rt518:Nat×Nat:=(68896580,4001728)
private def rt519:Nat×Nat:=(93470908,2913286)
private def rt520:Nat×Nat:=(70228248,3921642)
private def rt521:Nat×Nat:=(65855856,4191049)
private def rt522:Nat×Nat:=(62887311,4397685)
private def rt523:Nat×Nat:=(83869069,3265007)
private def rt524:Nat×Nat:=(75842700,3622802)
private def rt525:Nat×Nat:=(100932888,2689980)
private def rt526:Nat×Nat:=(78204719,3510725)
private def rt527:Nat×Nat:=(123606666,2172912)
private def rt528:Nat×Nat:=(155275355,1703304)
private def rt529:Nat×Nat:=(217457755,1178803)
private def rt530:Nat×Nat:=(109630690,2467074)
private def rt531:Nat×Nat:=(106778789,2535093)
private def rt532:Nat×Nat:=(108419156,2495969)
private def rt533:Nat×Nat:=(97511592,2789187)
private def rt534:Nat×Nat:=(101119181,2684578)
private def rt535:Nat×Nat:=(90883339,3002934)
private def rt536:Nat×Nat:=(103007859,2629812)
private def rt537:Nat×Nat:=(97592289,2786847)
private def rt538:Nat×Nat:=(100976945,2688702)
private def rt539:Nat×Nat:=(129976471,2054066)
private def rt540:Nat×Nat:=(105333188,2569571)
private def rt541:Nat×Nat:=(103516764,2615055)
private def rt542:Nat×Nat:=(93852698,2900059)
private def rt543:Nat×Nat:=(122299170,2198023)
private def rt544:Nat×Nat:=(152009088,1740615)
private def rt545:Nat×Nat:=(94944039,2863638)
private def rt546:Nat×Nat:=(82876639,3305495)
private def rt547:Nat×Nat:=(83834720,3266409)
private def rt548:Nat×Nat:=(63624533,4345769)
private def rt549:Nat×Nat:=(98306135,2766148)
private def rt550:Nat×Nat:=(80883928,3386791)
private def rt551:Nat×Nat:=(63620705,4346038)
private def rt552:Nat×Nat:=(201748293,1270642)
private def rt553:Nat×Nat:=(98430098,2762553)
private def rt554:Nat×Nat:=(95974511,2833757)
private def rt555:Nat×Nat:=(168071184,1557137)
private def rt556:Nat×Nat:=(120013207,2241927)
private def rt557:Nat×Nat:=(98561532,2758742)
private def rt558:Nat×Nat:=(108019914,2505492)
private def rt559:Nat×Nat:=(100313403,2707943)
private def rt560:Nat×Nat:=(125063652,2144929)
private def rt561:Nat×Nat:=(102570790,2642486)
private def rt562:Nat×Nat:=(100528585,2701703)
private def rt563:Nat×Nat:=(92153628,2958924)
private def rt564:Nat×Nat:=(70460583,3908955)
private def rt565:Nat×Nat:=(106638515,2538438)
private def rt566:Nat×Nat:=(131436274,2032076)
private def rt567:Nat×Nat:=(100652506,2698110)
private def rt568:Nat×Nat:=(80096114,3420979)
private def rt569:Nat×Nat:=(83485313,3280663)
private def rt570:Nat×Nat:=(111612310,2419812)
private def rt571:Nat×Nat:=(150121233,1762180)
private def rt572:Nat×Nat:=(108704467,2489165)
private def rt573:Nat×Nat:=(92281304,2954501)
private def rt574:Nat×Nat:=(110097702,2455936)
private def rt575:Nat×Nat:=(160962844,1638336)
private def rt576:Nat×Nat:=(176336329,1481176)
private def rt577:Nat×Nat:=(152441678,1735673)
private def rt578:Nat×Nat:=(101487185,2673907)
private def rt579:Nat×Nat:=(130501145,2046163)
private def rt580:Nat×Nat:=(128598176,2077046)
private def rt581:Nat×Nat:=(149672629,1767304)
private def rt582:Nat×Nat:=(79503725,3449088)
private def rt583:Nat×Nat:=(140973827,1888409)
private def rt584:Nat×Nat:=(150838274,1753989)
private def rt585:Nat×Nat:=(107187375,2525348)
private def rt586:Nat×Nat:=(91367629,2986156)
private def rt587:Nat×Nat:=(113345887,2378465)
private def rt588:Nat×Nat:=(134661262,1983497)
private def rt589:Nat×Nat:=(127033127,2107104)
private def rt590:Nat×Nat:=(124563723,2154531)
private def rt591:Nat×Nat:=(131295305,2034200)
private def rt592:Nat×Nat:=(113640142,2371447)
private def rt593:Nat×Nat:=(135319095,1973588)
private def rt594:Nat×Nat:=(116412636,2311079)
private def rt595:Nat×Nat:=(146416948,1806417)
private def rt596:Nat×Nat:=(132612161,2014364)
private def rt597:Nat×Nat:=(123973588,2165865)
private def rt598:Nat×Nat:=(130879929,2040457)
private def rt599:Nat×Nat:=(117218452,2295602)
private def rt600:Nat×Nat:=(107494271,2518028)
private def rt601:Nat×Nat:=(140525195,1895167)
private def rt602:Nat×Nat:=(129545502,2060558)
private def rt603:Nat×Nat:=(143467545,1850845)
private def rt604:Nat×Nat:=(123465606,2175621)
private def rt605:Nat×Nat:=(140525796,1895158)
private def rt606:Nat×Nat:=(123064391,2183327)
private def rt607:Nat×Nat:=(152136662,1739158)
private def rt608:Nat×Nat:=(144535954,1834751)
private def rt609:Nat×Nat:=(121604235,2211370)
private def rt610:Nat×Nat:=(141394655,1882070)
private def rt611:Nat×Nat:=(112107136,2408010)
private def rt612:Nat×Nat:=(60123878,4606457)
private def rt613:Nat×Nat:=(113557083,2373428)
private def rt614:Nat×Nat:=(141525607,1880097)
private def rt615:Nat×Nat:=(127416854,2099734)
private def rt616:Nat×Nat:=(156814163,1685726)
private def rt617:Nat×Nat:=(122784765,2188697)
private def rt618:Nat×Nat:=(146054420,1811878)
private def rt619:Nat×Nat:=(156166635,1693123)
private def rt620:Nat×Nat:=(122903090,2186425)
private def rt621:Nat×Nat:=(165424574,1587369)
private def rt622:Nat×Nat:=(100682770,2697232)
private def rt623:Nat×Nat:=(149324767,1771278)
private def rt624:Nat×Nat:=(139382977,1912373)
private def rt625:Nat×Nat:=(161817140,1628577)
private def rt626:Nat×Nat:=(159174826,1658760)
private def rt627:Nat×Nat:=(109861398,2461572)
private def rt628:Nat×Nat:=(161817239,1628576)
private def rt629:Nat×Nat:=(134044034,1992795)
private def rt630:Nat×Nat:=(130195882,2050761)
private def rt631:Nat×Nat:=(152863217,1730858)
private def rt632:Nat×Nat:=(157038371,1683165)
private def rt633:Nat×Nat:=(65305087,4227422)
private def rt634:Nat×Nat:=(152863316,1730857)
private def rt635:Nat×Nat:=(64496709,4284349)
private def rt636:Nat×Nat:=(59664213,4642808)
private def rt637:Nat×Nat:=(147289129,1794531)
private def rt638:Nat×Nat:=(238153788,1061896)
private def rt639:Nat×Nat:=(133156452,2006165)
private def rt640:Nat×Nat:=(105545421,2564509)
private def rt641:Nat×Nat:=(120902264,2224852)
private def rt642:Nat×Nat:=(105810295,2558192)
private def rt643:Nat×Nat:=(64189693,4305970)
private def rt644:Nat×Nat:=(134361656,1988010)
private def rt645:Nat×Nat:=(95017989,2861494)
private def rt646:Nat×Nat:=(218902025,1170644)
private def rt647:Nat×Nat:=(84925202,3221921)
private def rt648:Nat×Nat:=(71323590,3861831)
private def rt649:Nat×Nat:=(155134817,1704910)
private def rt650:Nat×Nat:=(139079656,1916942)
private def rt651:Nat×Nat:=(181980363,1434416)
private def rt652:Nat×Nat:=(156857766,1685228)
private def rt653:Nat×Nat:=(74361534,3695945)
private def rt654:Nat×Nat:=(39895157,7009159)
private def rt655:Nat×Nat:=(60070426,4610684)
private def rt656:Nat×Nat:=(71583164,3847657)
private def rt657:Nat×Nat:=(141199101,1885016)
private def rt658:Nat×Nat:=(96895097,2807063)
private def rt659:Nat×Nat:=(211283835,1213678)
private def rt660:Nat×Nat:=(206377193,1241394)
private def rt661:Nat×Nat:=(50744036,5481595)
private def rt662:Nat×Nat:=(70665038,3897791)
private def rt663:Nat×Nat:=(156023472,1694758)
private def rt664:Nat×Nat:=(67221813,4106002)
private def rt665:Nat×Nat:=(36066071,7767003)
private def rt666:Nat×Nat:=(54304943,5113967)
private def rt667:Nat×Nat:=(132563439,2015098)
private def rt668:Nat×Nat:=(127202527,2103851)
private def rt669:Nat×Nat:=(97081084,2801670)
private def rt670:Nat×Nat:=(58814972,4709968)
private def rt671:Nat×Nat:=(106973387,2530452)
private def rt672:Nat×Nat:=(97223329,2797546)
private def rt673:Nat×Nat:=(61365612,4508257)
private def rt674:Nat×Nat:=(96916005,2806457)
private def rt675:Nat×Nat:=(132668759,2013511)
private def rt676:Nat×Nat:=(132587900,2014729)
private def rt677:Nat×Nat:=(122885658,2186759)
private def rt678:Nat×Nat:=(111685280,2418071)
private def rt679:Nat×Nat:=(70606201,3901004)
private def rt680:Nat×Nat:=(134950898,1979134)
private def rt681:Nat×Nat:=(126285402,2121465)
private def rt682:Nat×Nat:=(103703019,2609654)
private def rt683:Nat×Nat:=(101845547,2663515)
private def rt684:Nat×Nat:=(93402664,2915651)
private def rt685:Nat×Nat:=(144232944,1839316)
private def rt686:Nat×Nat:=(86790357,3145829)
private def rt687:Nat×Nat:=(72558251,3794413)
private def rt688:Nat×Nat:=(143717840,1847075)
private def rt689:Nat×Nat:=(152452156,1735554)
private def rt690:Nat×Nat:=(139145761,1915946)
private def rt691:Nat×Nat:=(198525104,1297346)
private def rt692:Nat×Nat:=(163013528,1614911)
private def rt693:Nat×Nat:=(97443966,2791148)
private def rt694:Nat×Nat:=(94319108,2883900)
private def rt695:Nat×Nat:=(200879721,1277838)
private def rt696:Nat×Nat:=(112885973,2389435)
private def rt697:Nat×Nat:=(200757998,1278846)
private def rt698:Nat×Nat:=(113024362,2386134)
private def rt699:Nat×Nat:=(168751667,1549364)
private def rt700:Nat×Nat:=(134778088,1981738)
private def rt701:Nat×Nat:=(174649872,1495148)
private def rt702:Nat×Nat:=(133977388,1993799)
private def rt703:Nat×Nat:=(121779249,2208009)
private def rt704:Nat×Nat:=(94319230,2883895)
private def rt705:Nat×Nat:=(112990525,2386941)
private def rt706:Nat×Nat:=(96293314,2824513)
private def rt707:Nat×Nat:=(183012411,1425866)
private def rt708:Nat×Nat:=(66922248,4124653)
private def rt709:Nat×Nat:=(154901393,1707576)
private def rt710:Nat×Nat:=(145139146,1825665)
private def rt711:Nat×Nat:=(131822442,2026259)
private def rt712:Nat×Nat:=(172337158,1514309)
private def rt713:Nat×Nat:=(56996959,4866374)
private def rt714:Nat×Nat:=(146752068,1801369)
private def rt715:Nat×Nat:=(120941786,2224093)
private def rt716:Nat×Nat:=(186369584,1398052)
private def rt717:Nat×Nat:=(150424412,1758717)
private def rt718:Nat×Nat:=(140445536,1896367)
private def rt719:Nat×Nat:=(130951933,2039372)
private def rt720:Nat×Nat:=(129989148,2053875)
private def rt721:Nat×Nat:=(116674201,2306055)
private def rt722:Nat×Nat:=(132016926,2023330)
private def rt723:Nat×Nat:=(120669369,2229325)
private def rt724:Nat×Nat:=(139573181,1909507)
private def rt725:Nat×Nat:=(148271532,1783309)
private def rt726:Nat×Nat:=(133345691,2003314)
private def rt727:Nat×Nat:=(106716945,2536568)
private def rt728:Nat×Nat:=(156672521,1687344)
private def rt729:Nat×Nat:=(141512371,1880297)
private def rt730:Nat×Nat:=(140918653,1889240)
private def rt731:Nat×Nat:=(92867766,2934182)
private def rt732:Nat×Nat:=(184935653,1409932)
private def rt733:Nat×Nat:=(231454153,1099741)
private def rt734:Nat×Nat:=(112026836,2409925)
private def rt735:Nat×Nat:=(223296816,1145819)
private def rt736:Nat×Nat:=(114485876,2351276)
private def rt737:Nat×Nat:=(231454003,1099741)
private def rt738:Nat×Nat:=(129414426,2062532)
private def rt739:Nat×Nat:=(150807658,1754339)
private def rt740:Nat×Nat:=(195234544,1324607)
private def rt741:Nat×Nat:=(289838109,853525)
private def rt742:Nat×Nat:=(131140766,2036528)
private def rt743:Nat×Nat:=(133025996,2008130)
private def rt744:Nat×Nat:=(113197138,2382013)
private def rt745:Nat×Nat:=(132328937,2018630)
private def rt746:Nat×Nat:=(140241551,1899440)
private def rt747:Nat×Nat:=(114213467,2357773)
private def rt748:Nat×Nat:=(171350243,1522485)
private def rt749:Nat×Nat:=(99134036,2742141)
private def rt750:Nat×Nat:=(178963832,1459408)
private def rt751:Nat×Nat:=(103538849,2614415)
private def rt752:Nat×Nat:=(178570242,1462668)
private def rt753:Nat×Nat:=(103311139,2621018)
private def rt754:Nat×Nat:=(140381445,1897332)
private def rt755:Nat×Nat:=(120435613,2233814)
private def rt756:Nat×Nat:=(141909757,1874311)
private def rt757:Nat×Nat:=(237237475,1067072)
private def rt758:Nat×Nat:=(149257952,1772041)
private def rt759:Nat×Nat:=(140138397,1900993)
private def rt760:Nat×Nat:=(213107333,1203377)
private def rt761:Nat×Nat:=(136376699,1957657)
private def rt762:Nat×Nat:=(155869703,1696515)
private def rt763:Nat×Nat:=(90935839,3001115)
private def rt764:Nat×Nat:=(216674117,1183229)
private def rt765:Nat×Nat:=(62955559,4392879)
private def rt766:Nat×Nat:=(96545807,2817192)
private def rt767:Nat×Nat:=(114982763,2339426)
private def rt768:Nat×Nat:=(143212668,1854685)
private def rt769:Nat×Nat:=(152233566,1738051)
private def rt770:Nat×Nat:=(150364200,1759405)
private def rt771:Nat×Nat:=(156556590,1688669)
private def rt772:Nat×Nat:=(98662887,2755803)
private def rt773:Nat×Nat:=(126115497,2124728)
private def rt774:Nat×Nat:=(152498723,1735022)
private def rt775:Nat×Nat:=(158016890,1671988)
private def rt776:Nat×Nat:=(151426451,1747270)
private def rt777:Nat×Nat:=(157283312,1680367)
private def rt778:Nat×Nat:=(125427118,2137949)
private def rt779:Nat×Nat:=(143374891,1852241)
private def rt780:Nat×Nat:=(150363965,1759407)
private def rt781:Nat×Nat:=(156556428,1688671)
private def rt782:Nat×Nat:=(98656950,2755975)
private def rt783:Nat×Nat:=(153141450,1727680)
private def rt784:Nat×Nat:=(158456602,1666965)
private def rt785:Nat×Nat:=(108749135,2488099)
private def rt786:Nat×Nat:=(168637836,1550664)
private def rt787:Nat×Nat:=(156605186,1688114)
private def rt788:Nat×Nat:=(156413594,1690302)
private def rt789:Nat×Nat:=(105904570,2555943)
private def rt790:Nat×Nat:=(152085854,1739738)
private def rt791:Nat×Nat:=(157757659,1674949)
private def rt792:Nat×Nat:=(151075070,1751284)
private def rt793:Nat×Nat:=(157066147,1682848)
private def rt794:Nat×Nat:=(121402462,2215245)
private def rt795:Nat×Nat:=(158001090,1672168)
private def rt796:Nat×Nat:=(146121805,1810863)
private def rt797:Nat×Nat:=(151641658,1744812)
private def rt798:Nat×Nat:=(153427358,1724414)
private def rt799:Nat×Nat:=(158675428,1664465)
private def rt800:Nat×Nat:=(159622304,1653649)
private def rt801:Nat×Nat:=(140167606,1900553)
private def rt802:Nat×Nat:=(150286710,1760290)
private def rt803:Nat×Nat:=(94087941,2891909)
private def rt804:Nat×Nat:=(142362683,1867488)
private def rt805:Nat×Nat:=(151788439,1743135)
private def rt806:Nat×Nat:=(159987151,1649481)
private def rt807:Nat×Nat:=(162339359,1622612)
private def rt808:Nat×Nat:=(164786160,1594662)
private def rt809:Nat×Nat:=(159987250,1649480)
private def rt810:Nat×Nat:=(165165446,1590329)
private def rt811:Nat×Nat:=(163770910,1606259)
private def rt812:Nat×Nat:=(165165545,1590328)
private def rt813:Nat×Nat:=(162617630,1619433)
private def rt814:Nat×Nat:=(163033357,1614684)
private def rt815:Nat×Nat:=(149803622,1765808)
private def rt816:Nat×Nat:=(177640892,1470368)
private def rt817:Nat×Nat:=(162617729,1619432)
private def rt818:Nat×Nat:=(163808050,1605835)
private def rt819:Nat×Nat:=(162508370,1620681)
private def rt820:Nat×Nat:=(137376249,1942601)
private def rt821:Nat×Nat:=(167916711,1558902)
private def rt822:Nat×Nat:=(163808149,1605834)
private def rt823:Nat×Nat:=(167512991,1563513)
private def rt824:Nat×Nat:=(164450488,1598496)
private def rt825:Nat×Nat:=(183349614,1423072)
private def rt826:Nat×Nat:=(167513090,1563512)
private def rt827:Nat×Nat:=(139834406,1905572)
private def rt828:Nat×Nat:=(149818684,1765636)
private def rt829:Nat×Nat:=(139834505,1905571)
private def rt830:Nat×Nat:=(145732540,1816727)
private def rt831:Nat×Nat:=(151139805,1750545)
private def rt832:Nat×Nat:=(164648730,1596232)
private def rt833:Nat×Nat:=(145732639,1816725)
private def rt834:Nat×Nat:=(141941831,1873828)
private def rt835:Nat×Nat:=(150611240,1756583)
private def rt836:Nat×Nat:=(141941929,1873826)
private def rt837:Nat×Nat:=(143749627,1846596)
private def rt838:Nat×Nat:=(149774539,1766140)
private def rt839:Nat×Nat:=(132330460,2018607)
private def rt840:Nat×Nat:=(143749726,1846595)
private def rt841:Nat×Nat:=(144088966,1841485)
private def rt842:Nat×Nat:=(150381235,1759210)
private def rt843:Nat×Nat:=(146692033,1802274)
private def rt844:Nat×Nat:=(144089065,1841483)
private def rt845:Nat×Nat:=(121174332,2219627)
private def rt846:Nat×Nat:=(155641526,1699121)
private def rt847:Nat×Nat:=(146397360,1806712)
private def rt848:Nat×Nat:=(139894685,1904664)
private def rt849:Nat×Nat:=(133557294,2000127)
private def rt850:Nat×Nat:=(173059708,1508322)
private def rt851:Nat×Nat:=(109370408,2473282)
private def rt852:Nat×Nat:=(121682841,2209860)
private def rt853:Nat×Nat:=(120874463,2225386)
private def rt854:Nat×Nat:=(160273507,1646210)
private def rt855:Nat×Nat:=(116041967,2318198)
private def rt856:Nat×Nat:=(54169363,5127242)
private def rt857:Nat×Nat:=(227960016,1119478)
private def rt858:Nat×Nat:=(156494030,1689383)
private def rt859:Nat×Nat:=(209429109,1224155)
private def rt860:Nat×Nat:=(111725026,2417124)
private def rt861:Nat×Nat:=(161923175,1627366)
private def rt862:Nat×Nat:=(154498603,1712177)
private def rt863:Nat×Nat:=(167688298,1561511)
private def rt864:Nat×Nat:=(111603302,2420027)
private def rt865:Nat×Nat:=(83223753,3291334)
private def rt866:Nat×Nat:=(150887335,1753429)
private def rt867:Nat×Nat:=(108446780,2495311)
private def rt868:Nat×Nat:=(272888070,913101)
private def rt869:Nat×Nat:=(149861062,1765152)
private def rt870:Nat×Nat:=(127628292,2095673)
private def rt871:Nat×Nat:=(89437423,3053029)
private def rt872:Nat×Nat:=(149921627,1764460)
private def rt873:Nat×Nat:=(120265720,2237077)
private def rt874:Nat×Nat:=(152339395,1736842)
private def rt875:Nat×Nat:=(135342864,1973230)
private def rt876:Nat×Nat:=(156089755,1694001)
private def rt877:Nat×Nat:=(164233759,1600972)
private def rt878:Nat×Nat:=(163501201,1609340)
private def rt879:Nat×Nat:=(164233858,1600971)
private def rt880:Nat×Nat:=(161697108,1629948)
private def rt881:Nat×Nat:=(162766881,1617728)
private def rt882:Nat×Nat:=(141812611,1875774)
private def rt883:Nat×Nat:=(169437323,1541532)
private def rt884:Nat×Nat:=(161697207,1629947)
private def rt885:Nat×Nat:=(241657931,1042102)
private def rt886:Nat×Nat:=(162493265,1620854)
private def rt887:Nat×Nat:=(155755589,1697819)
private def rt888:Nat×Nat:=(157728507,1675282)
private def rt889:Nat×Nat:=(155755687,1697817)
private def rt890:Nat×Nat:=(153298103,1725890)
private def rt891:Nat×Nat:=(111004375,2434311)
private def rt892:Nat×Nat:=(40392085,6919895)
private def rt893:Nat×Nat:=(81942517,3343604)
private def rt894:Nat×Nat:=(142255530,1869102)
private def rt895:Nat×Nat:=(150112202,1762283)
private def rt896:Nat×Nat:=(142255629,1869101)
private def rt897:Nat×Nat:=(142194439,1870022)
private def rt898:Nat×Nat:=(150081565,1762633)
private def rt899:Nat×Nat:=(142194538,1870021)
private def rt900:Nat×Nat:=(144051324,1842052)
private def rt901:Nat×Nat:=(150410412,1758877)
private def rt902:Nat×Nat:=(144051423,1842050)
private def rt903:Nat×Nat:=(120160268,2239103)
private def rt904:Nat×Nat:=(74029579,3714071)
private def rt905:Nat×Nat:=(74668372,3679190)
private def rt906:Nat×Nat:=(30750830,9132841)
private def rt907:Nat×Nat:=(78870822,3479119)
private def rt908:Nat×Nat:=(62383521,4433162)
private def rt909:Nat×Nat:=(149652721,1767532)
private def rt910:Nat×Nat:=(153300957,1725858)
private def rt911:Nat×Nat:=(152048482,1740165)
private def rt912:Nat×Nat:=(153301056,1725857)
private def rt913:Nat×Nat:=(149646149,1767607)
private def rt914:Nat×Nat:=(106311534,2546237)
private def rt915:Nat×Nat:=(137800872,1936204)
private def rt916:Nat×Nat:=(84897785,3223039)
private def rt917:Nat×Nat:=(165783629,1583268)
private def rt918:Nat×Nat:=(87513754,3119676)
private def rt919:Nat×Nat:=(70913064,3884247)
private def rt920:Nat×Nat:=(101465959,2674522)
private def rt921:Nat×Nat:=(90985704,2999388)
private def rt922:Nat×Nat:=(71146155,3871520)
private def rt923:Nat×Nat:=(142309748,1868286)
private def rt924:Nat×Nat:=(150101986,1762400)
private def rt925:Nat×Nat:=(142309847,1868284)
private def rt926:Nat×Nat:=(196477759,1314308)
private def rt927:Nat×Nat:=(147886442,1787708)
private def rt928:Nat×Nat:=(151089594,1751118)
private def rt929:Nat×Nat:=(147833993,1788307)
private def rt930:Nat×Nat:=(147886540,1787707)
private def rt931:Nat×Nat:=(153169213,1727363)
private def rt932:Nat×Nat:=(152025150,1740431)
private def rt933:Nat×Nat:=(153169312,1727362)
private def rt934:Nat×Nat:=(74668419,3679188)
private def rt935:Nat×Nat:=(241773998,1041446)
private def rt936:Nat×Nat:=(162166655,1624585)
private def rt937:Nat×Nat:=(127109543,2105636)
private def rt938:Nat×Nat:=(174468750,1496649)
private def rt939:Nat×Nat:=(163337807,1611207)
private def rt940:Nat×Nat:=(159149083,1659055)
private def rt941:Nat×Nat:=(144363255,1837353)
private def rt942:Nat×Nat:=(152893707,1730510)
private def rt943:Nat×Nat:=(144267487,1838795)
private def rt944:Nat×Nat:=(161284604,1634660)
private def rt945:Nat×Nat:=(159293073,1657410)
private def rt946:Nat×Nat:=(241568808,1042605)
private def rt947:Nat×Nat:=(147325440,1794116)
private def rt948:Nat×Nat:=(154920240,1707361)
private def rt949:Nat×Nat:=(134937408,1979338)
private def rt950:Nat×Nat:=(146976865,1798098)
private def rt951:Nat×Nat:=(148476181,1780971)
private def rt952:Nat×Nat:=(148817671,1777071)
private def rt953:Nat×Nat:=(143388472,1852036)
private def rt954:Nat×Nat:=(152226825,1738128)
private def rt955:Nat×Nat:=(159423020,1655925)
private def rt956:Nat×Nat:=(159743751,1652262)
private def rt957:Nat×Nat:=(168233715,1555280)
private def rt958:Nat×Nat:=(151400163,1747571)
private def rt959:Nat×Nat:=(157265327,1680573)
private def rt960:Nat×Nat:=(170369236,1530886)
private def rt961:Nat×Nat:=(168388240,1553515)
private def rt962:Nat×Nat:=(150425380,1758706)
private def rt963:Nat×Nat:=(156598445,1688191)
private def rt964:Nat×Nat:=(168527694,1551922)
private def rt965:Nat×Nat:=(168828383,1548488)
private def rt966:Nat×Nat:=(131705603,2028019)
private def rt967:Nat×Nat:=(145781544,1815989)
private def rt968:Nat×Nat:=(153864008,1719426)
private def rt969:Nat×Nat:=(126713721,2113238)
private def rt970:Nat×Nat:=(130951017,2039386)
private def rt971:Nat×Nat:=(150082280,1762625)
private def rt972:Nat×Nat:=(156386945,1690607)
private def rt973:Nat×Nat:=(150501128,1757840)
private def rt974:Nat×Nat:=(150082528,1762622)
private def rt975:Nat×Nat:=(136758810,1951901)

namespace p_31_31_7_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,21483328443,0,353035080],
vx0,
![0,0,3648767489,0],
vx0,
![0,197251687886,3338004148,1932409271],
![812144163971,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![123890027382,216078422241,147793404834,567804350],
![10969556283163,339173857221,0,0],
![5351611949139,105318067595,41215660761,0],
![30051517869147,405627086846,0,0],
![26577749408260,149254023416,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![851753293459,81024756119,13748904301,550778602]
  | some i => match i.val with
    | 1 => ![720380378382,55813587535,13372966966,223247960]
    | 3 => ![1394925612929,71240751702,21482716546,148581655]
    | 4 => ![1057256457099,69254808813,17274653446,154034342]
    | 5 => ![1110767334678,88053240424,16976759426,486469982]
    | 7 => ![983589193938,84726427410,15391852967,516909522]
    | 9 => ![1243343015099,92868211711,20057074044,442414482]
    | 10 => ![834646798938,80345920000,13094769806,562986998]
    | 12 => ![1783292186938,105645784853,25357826107,325506442]
    | 13 => ![860211695938,80345920000,13094769806,562986998]
    | 15 => ![1631601985597,95550652656,23467449306,417871882]
    | 16 => ![2900605418617,136400732680,39281883606,206788018]
    | 17 => ![1146492191938,83515874859,17421965986,527986542]
    | 18 => ![839145134118,80852829140,13591779056,552351022]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt1,rt3,rt288,rt0,rt731,(174955105,1492619),(91385484,2985537),(56301713,4927727),rt1,(127530057,2097560),rt0,(178594159,1462470),rt0,(137565765,1939746),(115906367,2320802),(201581508,1272024),(55780049,4973761),(31748140,8841564),rt4,(216962404,1181601),rt127,rt109] [rt25,rt25,rt25,rt25,rt25,rt25,(63296991,4368835),(63296991,4368835),rt25,rt25,(63296991,4368835),rt444,rt444,rt444,(97883295,2778409),rt444,rt444,rt444,(97883295,2778409),rt444,(47803403,5825154),rt6,(143403214,1851814),rt127,rt109],
quote90 11901 71239956543 6376563747 250671290 991188 177552375 1471101 [rt0,rt2,rt2,rt1,rt1,rt6,rt3,(149185473,1772869),rt0,rt9,(103905460,2603784),rt3,rt2,rt6,rt12,rt2,rt0,(164469729,1598277),rt3,(77998542,3520508),(44099731,6326442),rt1,rt0,(145220626,1824438),(153480264,1723810)] [rt539,rt539,rt539,rt539,rt539,rt539,(103282229,2621856),(103282229,2621856),rt3,rt2,(116815326,2303345),rt445,rt445,rt445,rt3,rt445,rt445,rt445,rt3,rt445,(66401283,4157090),(120207244,2238200),(148957837,1775470),(145220626,1824438),(153480264,1723810)],
quote90 11901 69254022128 6452971027 227298009 1123218 171036108 1525088 [rt1,rt1,rt0,rt0,rt2,(177347797,1472796),rt0,(119962809,2242895),rt0,(129973792,2054106),(80075596,3421953),rt1,(154215412,1715412),rt1,rt0,rt1,rt2,(140159493,1900676),rt1,(66469600,4152836),(37916673,7380684),rt4,(221005603,1158762),(144215389,1839580),(152792547,1731665)] [rt540,rt540,rt540,rt540,rt540,rt540,(83051154,3298375),(83051154,3298375),(114984921,2339374),(114984921,2339374),(90024691,3032683),rt446,rt446,rt446,(116641402,2306685),rt446,rt446,rt446,(116641402,2306685),rt446,(57091408,4858039),(117845697,2283556),(146075602,1811559),(144215389,1839580),(152792547,1731665)],
quote90 11901 88052445908 5613957116 149096271 1773888 0 0 [rt3,rt0,rt0,rt1,rt0,rt31,rt2,(117894104,2282626),rt3,rt6,(78388653,3501997),rt2,(152321877,1737042),rt3,rt2,rt1,(161915715,1627451),(138438544,1926599),rt1,(65653454,4203651),(37478967,7468599),rt0,rt0,(144144227,1840652),(152743862,1732222)] [rt541,rt541,rt541,rt541,rt541,rt541,(81618973,3356803),(81618973,3356803),(112562548,2397148),(112562548,2397148),(88128151,3098390),rt447,rt447,rt447,rt6,rt447,rt447,rt447,(115209222,2334191),rt447,(56432351,4916198),(117641660,2287474),(145871565,1814633),(144144227,1840652),(152743862,1732222)],
quote90 11901 84725615336 5641942433 132025366 2023203 0 0 [rt2,rt1,rt0,rt0,rt2,(153733819,1720913),(216786605,1182594),(106887807,2532493),rt0,(112667694,2394641),(69413477,3969545),rt3,(142247555,1869222),rt0,(196303684,1315750),rt1,(151206886,1749779),(129282443,2064520),rt0,(61311243,4512557),(35150207,7971528),rt1,(219054514,1169783),(143765619,1846355),(152484844,1735180)] [rt542,rt542,rt542,rt542,rt542,rt542,(73999229,3715729),(73999229,3715729),(99674602,2726466),(99674602,2726466),(78037843,3518643),rt448,rt448,rt448,(107589477,2515758),rt448,rt448,rt448,(107589477,2515758),rt448,(52925920,5248990),(116556108,2308323),(144786012,1830985),(143765619,1846355),(152484844,1735180)],
quote90 11901 92867425774 5395755175 166891675 1570611 0 0 [rt2,rt0,rt2,rt1,rt1,rt2,rt0,rt3,rt0,(142421876,1866597),(87744741,3111673),rt0,rt3,rt1,rt2,rt1,rt0,rt2,(267760789,931122),(74092672,3710626),(39906561,7007110),rt4,(223766242,1143168),(144538903,1834707),(153013874,1729137)] [rt543,rt543,rt543,rt543,rt543,rt543,(96428179,2820602),(96428179,2820602),(125997464,2126995),(125997464,2126995),(98646697,2756272),rt449,rt449,rt449,rt3,rt449,rt449,rt449,(130018427,2053434),rt449,(60087597,4609326),(119212799,2257299),(147981369,1786624),(144538903,1834707),(153013874,1729137)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt1,rt2,rt0,rt0,rt3,(130454294,2046868),(184433319,1414094),rt763,rt0,(95606709,2844423),(58902369,4703057),rt1,(130449202,2046945),rt2,(176153830,1482688),rt0,(135686052,1968061),(118559448,2269848),(198827078,1294844),(55017864,5044164),(32422924,8654989),rt1,rt764,rt127,(152181499,1738645)] [rt81,rt81,rt81,rt81,rt81,rt81,rt765,rt765,(84581128,3235958),(84581128,3235958),(66220769,4168329),rt187,rt187,rt187,rt766,rt187,rt187,rt187,rt766,rt187,(48819430,5703635),rt767,rt768,rt127,(152181499,1738645)],
quote90 11901 105644892157 4459459400 202924386 1260898 0 0 [rt0,rt1,rt0,rt0,rt2,rt3,rt2,rt0,rt1,rt3,(125849834,2129830),rt3,rt6,rt3,rt2,rt0,rt3,(186856466,1394018),rt6,(88615279,3081513),(49793567,5587956),rt0,rt1,(146146325,1810494),(154113567,1716575)] [rt544,rt544,rt544,rt544,rt544,rt544,(121912561,2205448),(121912561,2205448),rt0,rt3,(141486207,1880691),rt450,rt450,rt450,rt3,rt450,rt450,rt450,rt6,rt450,(74974533,3663996),(123382117,2177225),(151612021,1745151),(146146325,1810494),(154113567,1716575)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt2,(229732738,1109464),rt0,(229732727,1109464),(192570092,1346682),rt319,(184433319,1414094),rt763,rt0,(98535106,2759508),(60706526,4560379),(215930506,1187430),(132474306,2016440),rt1,(176153830,1482688),rt0,(135686052,1968061),(120399974,2234499),rt0,(55017864,5044164),(32891043,8528945),rt1,rt764,rt127,rt769] [rt81,rt81,rt81,rt81,rt81,rt81,rt765,rt765,(87171816,3131523),(87171816,3131523),(68249085,4042042),rt187,rt187,rt187,rt766,rt187,rt187,rt187,rt766,rt187,(49524280,5619934),rt767,rt768,rt127,rt769],
quote90 11901 95549828326 4510509592 202924386 1260898 0 0 [rt2,rt3,rt1,rt2,rt3,rt1,rt6,rt2,rt3,rt9,(115144810,2335561),rt0,rt3,rt9,rt0,rt6,rt0,(175935646,1484496),rt0,(83436164,3282668),(47015969,5927459),rt0,rt1,(145694745,1817296),rt109] [rt3,rt3,rt3,rt3,rt3,rt3,(112824210,2390908),(112824210,2390908),(165342720,1588304),(165342720,1588304),rt9,rt451,rt451,rt451,rt9,rt451,rt451,rt451,rt12,rt451,(70792284,3890843),(120088074,2240489),(150317243,1759941),(145694745,1817296),rt109],
quote90 0 136399880376 0 202924386 1260898 0 0 [rt4,rt2,rt4,rt0,rt4,rt2,rt4,rt0,rt2,rt2,rt3,rt1,rt0,rt1,rt14,rt1,rt1,rt2,rt1,(126763382,2112285),(70252683,3920307),rt4,(243811023,1029940),(149472553,1769590),(156389154,1690581)] [rt1,rt1,(214052252,1198040),(214052252,1198040),rt1,(214052252,1198040),(188855146,1377460),(188855146,1377460),rt0,rt0,(222445394,1150629),rt452,rt452,rt452,(222445394,1150629),rt452,rt452,rt452,rt0,rt452,(105779971,2558915),(132861738,2010604),(161149047,1636209),(149472553,1769590),(156389154,1690581)],
quote90 11901 83515025059 5692828243 153891552 1719111 0 0 [rt9,rt2,rt3,rt1,rt2,rt3,rt3,(120985813,2223247),rt1,(131327842,2033710),(80909814,3385735),rt0,rt3,rt0,rt2,rt3,rt9,rt3,rt31,(66873197,4127707),(38133125,7338841),rt2,(221158258,1157900),(144250579,1839050),(152816622,1731390)] [rt545,rt545,rt545,rt545,rt545,rt545,(83759388,3269482),(83759388,3269482),(116182819,2315493),(116182819,2315493),(90962556,3000190),rt453,rt453,rt453,(117349636,2293083),rt453,rt453,rt453,(117349636,2293083),rt453,(57417321,4829279),(116161089,2315910),(146176501,1810039),(144250579,1839050),(152816622,1731390)],
quote90 11901 80852042148 6006756874 112636913 2395375 0 0 [rt2,rt2,rt0,(232321431,1094842),rt2,(131157394,2036277),(191433454,1356099),(94387295,2881537),rt0,(96121993,2829481),(59219830,4677951),rt2,rt3,rt1,(180513564,1446568),rt0,(139044225,1917475),(118883309,2263628),(203747965,1256246),(56379534,4920859),(32505295,8632810),rt1,(217189153,1180320),(143335611,1852833),(152190660,1738541)] [rt546,rt546,rt546,rt546,rt546,rt546,(65345029,4224610),(65345029,4224610),(85036988,3217360),(85036988,3217360),(66577674,4146107),rt454,rt454,rt454,(98935277,2747904),rt454,rt454,rt454,(98935277,2747904),rt454,(48943456,5688907),(115292152,2332598),(143553085,1849557),(143335611,1852833),(152190660,1738541)],
quote90 11901 81023940708 6000143232 114329298 2355011 0 0 [rt2,rt0,rt1,rt0,(202189725,1266985),(133128051,2006593),rt0,(95478443,2848142),rt2,(97566239,2787602),(60109616,4607585),rt1,rt3,rt1,(181891856,1435149),rt0,(140105883,1901483),(119791032,2246194),rt2,(56810015,4882871),(32736164,8570647),rt1,rt1,(143373145,1852267),(152216339,1738248)] [rt547,rt547,rt547,rt547,rt547,rt547,(66100439,4175821),(66100439,4175821),(86314681,3165235),(86314681,3165235),(67578012,4083824),rt455,rt455,rt455,(99690687,2726000),rt455,rt455,rt455,(99690687,2726000),rt455,(49291079,5647627),(115348243,2331521),(143660705,1847936),(143373145,1852267),(152216339,1738248)]]
private theorem success : checkAll p_31_31_7_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353977059260787,26933860782585104,24947287888385640,37618528457600320,20619942592389984,32764754786831904,34043579771066036,40279748811398320⟩,⟨8353974016219861,21358348160059488,20421836437401568,30418531272990424,17430788510735464,27102191442425432,27792790203675648,34456513827114832⟩,⟨8353973104417433,17651637278516552,15142145716332144,23230219147252616,13505678628331692,21450854452170936,19749243676669312,26484828757329896⟩,⟨8353972685495133,15489389377245618,15142145297409844,21349271418813928,13505678209409392,19603138725379048,19749243257747008,24918413203370248⟩,⟨8353971879011027,14979715949922192,14387903089601880,20247439070703320,13137698436931410,18868470090970328,18722112293458632,23686675857687836⟩,⟨5830817611007088,14979715228758712,13633660967114544,19588972959442200,11230665603038292,18369911146595552,17461188189829928,22636267818730504⟩,⟨4199292668519670,13198288503392166,11404256472733666,18272021500896740,9744558568699606,17533921852127456,14674721323736280,20677225364068988⟩,⟨36832515488,11037681394652608,9810294513187820,16623108501926590,9027547303377452,15663739341986496,14674712282576832,19236055679193296⟩,⟨15704694774,8610730005816197,6496665673583767,12720699527788402,6818644525839685,13850670442656114,12449674253207858,17941654104838888⟩,⟨12343751634,7554197282772270,6496662312640627,11957011031360032,6818641164896545,12911678330696876,12449670892264718,17267788185413412⟩,⟨9725300628,7554194664321264,6496659694189621,11957008412909026,5673934061060066,12911675712245870,12449668273813712,17267785566962406⟩,⟨4892032374,6471247234899702,5640138129790454,11174226315768410,5673929227791812,11874092530381050,11314062465549892,16577071611249758⟩,⟨3683417648,6471246026284976,4702982764286356,11174225107153684,5010831371123019,11616812974362452,9713810451991728,16319792055231160⟩]
private theorem credit : claim92 p_31_31_7_0_0 mn introIndices startCap (flat92 42302593494118592) qs92 = true := by decide +kernel
private theorem amount : price p_31_31_7_0_0 lg 42302593494118592 ≤ 78327055571798807 := by decide +kernel
theorem cert : Cert p_31_31_7_0_0 vx1 78327055571798807 := approve _ lg mn tickets _ success 42302593494118592 qs92 credit amount
theorem total : totalFee p_31_31_7_0_0 78327055571798807 ≤ 81725388388619567 := by decide +kernel
end p_31_31_7_0_0_v
namespace p_31_3_0_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![112371998364,45634216425,0,418635165],
vx0,
![0,0,12061645247,0],
vx0,
![0,164341282658,0,1213378495],
![1291938176952,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,606318054257,601811338,1280747884],
![12792741846116,0,140691296789,0],
![4745092268716,112989163312,51685606329,0],
![30363692990127,504903756994,0,0],
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx18
  | some i => match i.val with
    | 1 => ![720380592705,55813600653,13372966654,223247959]
    | 3 => ![1437387892705,69078160550,20659673128,154519344]
    | 4 => ![1077201123001,68351420313,16959909547,157445920]
    | 5 => ![1202922538785,92793359892,14719354395,498909738]
    | 7 => vx18
    | 9 => ![1314562227285,94116737962,16142549929,482602119]
    | 10 => vx18
    | 12 => ![2135907730744,109874265222,24302785178,313631939]
    | 13 => vx18
    | 15 => ![1871805065336,103667626315,21589977868,380187499]
    | 16 => ![2453369672744,118577180154,27563687878,255371214]
    | 17 => ![1744662236744,99737171057,19682179769,422334779]
    | 18 => ![1164446074752,92503952590,14324132548,512602741]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt0,rt3,rt1,rt209,rt1,rt320,rt1,(150672808,1755879),(92828060,2935558),rt2,rt0,rt0,rt0,rt4,rt0,(187711431,1386935),rt0,(73589145,3738121),(47742469,5833071),(273865017,909667),(227812113,1120314),rt770,rt771] [rt17,rt17,rt17,rt17,rt17,rt17,rt548,rt548,rt772,rt772,rt548,rt128,rt128,rt128,rt773,rt128,rt128,rt128,rt773,rt128,rt128,rt6,(150574409,1757003),rt770,rt771],
quote90 11901 69077374201 6459767419 202924386 1260898 170456489 1529890 [rt1,rt0,rt1,rt3,rt1,rt6,rt0,(153368826,1725083),rt0,rt9,(143428443,1851434),rt3,rt2,rt2,rt6,rt1,rt2,rt3,rt12,(93552724,2910452),(60871588,4547326),rt1,(235363104,1077660),rt774,rt775] [rt210,rt210,rt210,rt210,rt210,rt210,rt549,rt549,(152443822,1735649),rt2,rt549,rt129,rt129,rt129,rt6,rt129,rt129,rt129,rt3,rt129,rt129,(120164204,2239027),(155565304,1699992),rt774,rt775],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt0,rt0,rt2,rt0,rt0,(211325855,1213440),rt2,(127676024,2094757),rt2,rt2,(118009480,2280410),rt3,rt0,rt1,rt0,rt2,rt0,rt1,rt4,(83416386,3283475),(54276212,5116781),(279706943,889134),(231529152,1099317),rt776,rt777] [rt211,rt211,rt211,rt211,rt211,rt211,rt550,rt550,rt778,rt778,rt550,rt130,rt130,rt130,rt779,rt130,rt130,rt130,rt779,rt130,rt130,(117630119,2287696),(153031219,1728939),rt776,rt777],
quote90 11901 92792567205 5425665449 135039876 1977794 0 0 [rt1,rt0,rt1,rt0,rt1,rt6,rt3,(102217679,2652725),rt6,rt6,(92822474,2935752),rt12,rt0,rt3,rt3,rt2,(180952664,1442930),rt0,rt1,(73372545,3749948),(47741020,5833259),rt1,(227730187,1120776),rt780,rt781] [rt212,rt212,rt212,rt212,rt212,rt212,rt551,rt551,rt782,rt782,rt551,rt131,rt131,rt131,rt6,rt131,rt131,rt131,rt6,rt131,rt131,(115119159,2336172),(150520259,1757622),rt780,rt781],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt2,rt0,rt0,rt4,rt0,rt321,rt552,rt289,rt0,rt290,rt213,rt0,rt1,rt0,rt1,rt0,rt2,rt732,rt2,rt206,rt278,rt1,rt456,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46],
quote90 11901 94115886152 5345817767 148096716 1785306 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt0,(112100981,2408157),rt1,(163451783,1609905),(100701063,2696702),rt0,rt1,rt4,rt0,rt1,(190568850,1363262),(195743142,1320394),rt4,(77271711,3554996),(49785252,5588944),rt1,rt1,(150696315,1755611),(156783800,1686073)] [rt553,rt553,rt553,rt553,rt553,rt553,(69020705,3994000),(69020705,3994000),(107030758,2529083),(107030758,2529083),(69020705,3994000),rt322,rt322,rt322,(131511668,2030941),rt322,rt322,rt322,(131511668,2030941),rt322,rt322,(115657225,2325587),(151495051,1746487),(150696315,1755611),(156783800,1686073)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt1,rt2,rt0,rt1,rt3,rt0,rt289,(280003960,888090),rt3,rt213,rt0,rt0,rt4,rt733,rt1,rt3,rt2,rt1,rt206,rt278,rt4,rt1,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46],
quote90 11901 109873437856 4274018876 202924386 1260898 0 0 [rt1,rt2,rt3,rt2,rt4,rt2,rt2,rt2,rt2,rt3,(158664759,1664587),rt3,rt3,rt12,rt6,rt2,rt1,rt3,rt6,(99628520,2727802),(64824906,4261237),rt0,(237661203,1064678),rt783,rt784] [rt292,rt292,rt2,rt292,rt292,rt292,rt785,rt785,rt786,rt786,rt12,rt132,rt132,rt132,rt9,rt132,rt132,rt132,rt3,rt132,rt132,(121683153,2209854),(157084253,1682641),rt783,rt784],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt4,rt4,rt0,rt1,rt1,rt321,rt552,rt289,rt4,rt290,rt213,rt4,rt0,rt4,rt0,rt4,rt2,rt732,rt0,rt206,rt278,rt4,rt456,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46],
quote90 11901 103666757171 4122817972 198073122 1301090 0 0 [rt2,rt0,rt0,rt0,rt0,rt0,rt9,rt2,rt3,rt3,(140026609,1902677),rt1,rt2,rt9,rt2,rt6,rt0,rt3,rt2,(92196172,2957450),(59988925,4617129),rt0,(234850004,1080558),rt61,rt46] [rt215,rt215,rt215,rt215,rt215,rt215,rt554,rt554,rt3,rt2,rt554,rt133,rt133,rt133,(158465474,1666863),rt133,rt133,rt133,rt2,rt133,rt133,(119309624,2255440),(155226166,1703866),rt61,rt46],
quote90 4622 118576392496 53344679 250671290 991188 0 0 [rt4,rt1,rt1,rt0,rt4,rt0,rt1,(191414439,1356256),rt2,rt2,rt2,rt2,rt2,rt3,rt3,rt1,rt2,rt3,rt0,(108562500,2492551),(70637948,3899270),rt0,(241040377,1045590),(154086530,1716884),(159103164,1659579)] [rt555,rt555,rt555,rt555,rt555,rt555,(124104744,2163346),(124104744,2163346),(192449856,1347678),(192449856,1347678),(124104744,2163346),rt323,rt323,rt323,rt0,rt323,rt323,rt323,(186595707,1396179),rt323,rt323,(123916648,2166958),(159317748,1657128),(154086530,1716884),(159103164,1659579)],
quote90 11901 99736269865 5029821379 180570384 1446098 0 0 [rt6,rt6,rt6,rt2,rt0,rt0,rt0,rt31,rt0,rt1,rt3,rt1,rt12,rt0,rt12,rt0,rt3,rt12,rt9,(86969327,3138538),(57660810,4807792),rt4,(232873011,1091726),(151976717,1740985),(157659768,1676067)] [rt556,rt556,rt556,rt556,rt556,rt556,(89824610,3039615),(89824610,3039615),(139291479,1913751),(139291479,1913751),(89824610,3039615),rt457,rt457,rt457,rt2,rt457,rt457,rt457,(152315574,1737114),rt457,(71561043,3848865),(117806546,2284308),(153919455,1718793),(151976717,1740985),(157659768,1676067)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt2,rt0,rt4,rt0,rt321,rt0,rt289,(280003960,888090),rt290,rt213,rt4,rt2,rt14,rt733,rt4,rt2,rt0,rt2,rt206,rt278,(273092573,912382),rt456,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt3,rt0,rt0,rt0,rt321,rt0,rt289,rt2,rt290,rt213,rt3,rt2,rt2,rt0,rt4,rt2,rt732,rt0,rt206,rt278,rt4,rt1,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46]]
private theorem success : checkAll p_31_3_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨13707775881069564,32287659604393884,30301086710194416,42972327279409104,25973741414198760,38118553608640688,39397378592874816,45633547633207104⟩,⟨13707775273185860,26712149417025492,25775637694367572,35772332529956420,22784589767701464,32455992699391436,33146591460641648,39810315084080832⟩,⟨13707775027884712,23005439201983832,20495947639799424,28584021070719892,18859480551798976,26804656375638220,25103045600136588,31838630680797180⟩,⟨13707774713407176,20843191405157664,20495947325321888,26703073446725968,18859480237321440,24956940753291092,25103045285659052,30272215231282300⟩,⟨13322364195835470,20333518635216140,19741705774895832,25601241755997264,18463971810191828,24222272776264280,24075914978752580,29040478542981752⟩,⟨8694160236519521,20333518154212584,18939287596509732,24942775884896064,15155875618809116,23723714072049424,22805814677939284,27990070744184344⟩,⟨6769109107979049,17413311625746548,16012102928927100,23625839682829640,11833914238817232,22612800445964136,19535874863653572,26031043546001876⟩,⟨3993514473014971,14857707200194516,15051398143929386,21797829601515584,11833910883964624,19926769714172176,19535871508800964,24471594097252128⟩,⟨16049977144,9709300467534936,12839820751916100,20409804463420964,7449375149935612,17158659567493400,17004006038678834,22956316236000968⟩,⟨13050717916,8517974226857573,12839817752656872,19480969106921876,7449372150676384,15967333326816040,17004003039419606,22225968427254360⟩,⟨12807372292,8517973983511949,12839817509311248,19480968863576252,7449371907330760,15967333083470416,17004002796073982,22225968183908736⟩,⟨5017192324,7296859870878394,6945472060034888,18528907907225428,7301968795495671,14746218970836862,14247435838338236,21477356964004204⟩,⟨4915125372,7296859768811442,6945471957967936,14242326811654008,6954256132557131,14391487483057600,13899723175399696,21336954525900168⟩]
private theorem credit : claim92 p_31_3_0_0_0 mn introIndices startCap (flat92 47656397621679920) qs92 = true := by decide +kernel
private theorem amount : price p_31_3_0_0_0 lg 47656397621679920 ≤ 89187917724607465 := by decide +kernel
theorem cert : Cert p_31_3_0_0_0 vx1 89187917724607465 := approve _ lg mn tickets _ success 47656397621679920 qs92 credit amount
theorem total : totalFee p_31_3_0_0_0 89187917724607465 ≤ 92586250541428225 := by decide +kernel
end p_31_3_0_0_0_v
namespace p_31_3_1_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![112371998364,45634216425,0,418635165],
vx0,
![0,0,3401327698,0],
![0,0,8660317550,0],
vx0,
![1291938176952,164341282658,0,1213378495],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,606318054257,141293108127,0],
![12792741846116,0,0,1280747884],
![35108785258842,112989163312,51685606329,0],
![0,348397966467,0,0],
![26360447061981,156505790528,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx10
  | some i => match i.val with
    | 1 => ![720380592706,55813600653,13372966632,223247959]
    | 3 => ![1437387892706,71788653518,20659673127,147077361]
    | 4 => ![1077201123001,68351420313,16959909546,157445920]
    | 5 => ![1202922538786,92793359892,14719354124,498909738]
    | 7 => vx10
    | 9 => ![1314022419916,94142373820,16172214977,482326179]
    | 10 => vx10
    | 12 => ![2135907730745,109874265222,24302785177,313631939]
    | 13 => vx10
    | 15 => ![1871805213745,103667626315,21589977878,380187499]
    | 16 => ![2436657014745,119602170660,27954877797,250902706]
    | 17 => ![1500100100326,96270890686,17715279487,459503459]
    | 18 => vx10
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt0,rt3,rt3,rt209,rt1,rt320,rt0,(150672808,1755879),(92828060,2935558),rt2,rt0,rt4,rt0,rt4,rt3,rt0,rt0,(73589145,3738121),(47742469,5833071),rt4,(227812113,1120314),rt770,rt771] [rt17,rt17,rt17,rt17,rt17,rt17,rt548,rt548,rt772,rt772,rt548,rt128,rt128,rt128,rt773,rt128,rt128,rt128,rt773,rt128,rt128,rt6,(150574409,1757003),rt770,rt771],
quote90 11901 71787867688 6355483293 250671290 991188 179350187 1456207 [rt2,rt2,rt1,rt3,rt1,rt3,rt2,rt2,rt2,rt3,(143428443,1851434),rt2,rt0,rt12,rt9,rt0,rt0,rt1,rt12,(93552724,2910452),(60871588,4547326),rt2,(235363104,1077660),rt774,rt775] [rt210,rt210,rt210,rt210,rt210,rt210,rt549,rt549,(152443822,1735649),rt3,rt549,rt129,rt129,rt129,rt9,rt129,rt129,rt129,rt6,rt129,rt129,(120164204,2239027),(155565304,1699992),rt774,rt775],
quote90 11901 68350635511 6487728124 223156647 1146611 167919836 1558866 [rt1,rt0,rt0,rt0,rt0,(211325855,1213440),rt3,(127676024,2094757),rt0,rt0,(118009480,2280410),rt1,rt0,rt1,rt2,rt2,rt0,rt2,rt4,(83416386,3283475),(54276212,5116781),rt1,(231529152,1099317),rt776,rt777] [rt211,rt211,rt211,rt211,rt211,rt211,rt550,rt550,rt778,rt778,rt550,rt130,rt130,rt130,rt779,rt130,rt130,rt130,rt779,rt130,rt130,(117630119,2287696),(153031219,1728939),rt776,rt777],
quote90 11901 92792567205 5425665449 135039876 1977794 0 0 [rt2,rt2,rt0,rt2,rt1,rt6,rt2,(102217679,2652725),rt6,rt3,(92822474,2935752),rt3,rt2,rt3,rt1,rt2,rt0,rt2,rt0,(73372545,3749948),(47741020,5833259),rt2,rt2,rt780,rt781] [rt212,rt212,rt212,rt212,rt212,rt212,rt551,rt551,rt782,rt782,rt551,rt131,rt131,rt131,(126111668,2124801),rt131,rt131,rt131,rt12,rt131,rt131,(115119159,2336172),(150520259,1757622),rt780,rt781],
quote90 11901 92503130820 5323931673 131413989 2032412 0 0 [rt2,rt0,rt0,rt1,rt0,rt321,rt552,rt289,rt1,rt290,rt213,rt1,(203481957,1257749),rt2,rt0,rt0,rt2,rt732,rt0,rt206,rt278,rt1,rt1,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46],
quote90 11901 94141569991 5344790434 148368874 1782197 0 0 [rt0,rt2,rt1,rt2,rt2,rt0,rt0,(112306990,2403244),rt4,(163389960,1610611),(100662974,2697806),rt0,rt2,rt4,rt3,rt0,(190769291,1361601),rt3,(279543111,889709),(77352986,3551139),(49775370,5590117),rt4,rt0,(150694708,1755629),(156782701,1686086)] [rt557,rt557,rt557,rt557,rt557,rt557,(68994599,3995625),(68994599,3995625),(106990275,2530049),(106990275,2530049),(68994599,3995625),rt324,rt324,rt324,(131485562,2031334),rt324,rt324,rt324,(131485562,2031334),rt324,rt324,(115667047,2325398),(151515369,1746255),(150694708,1755629),(156782701,1686086)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt3,rt0,rt2,rt0,rt0,rt321,rt0,rt289,rt4,rt290,rt213,rt0,rt2,rt4,rt733,rt0,rt0,rt3,rt0,rt206,rt278,rt4,rt456,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46],
quote90 11901 109873437856 4274018876 222961262 1147715 0 0 [rt2,rt0,rt1,rt3,rt2,rt2,rt1,(168769283,1549163),rt3,rt3,(158664759,1664587),rt6,rt3,rt2,rt2,rt0,rt0,rt1,rt9,(99628520,2727802),(64824906,4261237),rt0,(237661203,1064678),rt783,rt784] [rt292,rt292,rt292,rt2,rt292,rt292,rt785,rt785,rt786,rt786,rt9,rt132,rt132,rt132,rt3,rt132,rt132,rt132,rt6,rt132,rt132,(121683153,2209854),(157084253,1682641),rt783,rt784],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt0,rt4,rt1,(251300503,988976),(210648963,1217264),rt321,rt552,rt289,rt4,rt290,rt213,rt4,rt0,rt1,rt2,rt14,rt0,rt2,rt0,rt206,rt278,rt4,rt456,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46],
quote90 11901 103666757171 4122817972 198073122 1301090 0 0 [rt1,rt2,rt1,rt1,rt0,rt0,rt6,(149930344,1764361),rt3,rt9,rt3,rt1,rt0,rt3,rt0,rt6,rt1,(235861427,1074845),rt1,(92196172,2957450),(59988925,4617129),rt3,(234850004,1080558),(152355220,1736661),(157918715,1673109)] [rt215,rt215,rt215,rt215,rt215,rt215,rt554,rt554,rt12,rt6,rt554,rt133,rt133,rt133,(158465474,1666863),rt133,rt133,rt133,(158465474,1666863),rt133,rt133,(119309624,2255440),(155226166,1703866),(152355220,1736661),(157918715,1673109)],
quote90 3310 119601377538 27356140 202924386 1260898 0 0 [rt1,rt1,rt4,rt1,rt4,rt2,rt0,(194131037,1333750),rt1,rt2,(179889130,1451742),rt4,rt1,rt1,rt1,rt14,rt0,rt3,rt1,(109634254,2466989),(70331925,3915980),rt4,(241445755,1043300),(154036777,1717453),(159069126,1659968)] [rt0,rt0,rt0,rt0,rt0,rt0,(123296361,2178872),(123296361,2178872),(191196292,1358064),(191196292,1358064),(123296361,2178872),rt325,rt325,rt325,rt0,rt325,rt325,rt325,rt2,rt325,rt325,(124184586,2161812),(159585686,1654067),(154036777,1717453),(159069126,1659968)],
quote90 11901 96270015835 5171496709 162525430 1620486 0 0 [rt3,rt9,rt6,rt0,rt1,rt2,rt1,rt6,rt0,rt2,(113794776,2367759),rt1,rt6,rt1,rt6,rt2,rt3,rt6,rt3,(81580560,3358370),(53182636,5223854),rt1,(230834772,1103239),(151248659,1749301),(157161678,1681757)] [rt558,rt558,rt558,rt558,rt558,rt558,(77995161,3520668),(77995161,3520668),(120947493,2223983),(120947493,2223983),(77995161,3520668),rt458,rt458,rt458,(140486125,1895755),rt458,rt458,rt458,(140486125,1895755),rt458,(66003321,4181867),(116480997,2309766),(152572263,1734182),(151248659,1749301),(157161678,1681757)],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt2,rt0,rt2,rt4,rt0,rt321,rt552,rt289,rt4,rt290,rt213,rt1,rt3,rt4,rt733,rt4,rt0,rt732,rt2,rt206,rt278,rt4,rt1,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46],
quote90 11901 92503130820 5558491761 131413989 2032412 0 0 [rt4,rt1,rt1,rt2,rt0,rt2,rt552,rt289,rt1,rt3,rt213,rt0,rt1,rt1,rt0,rt4,rt0,rt0,rt2,rt206,rt278,rt4,rt456,rt61,rt46] [rt26,rt26,rt26,rt26,rt26,rt26,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt291,rt214,rt61,rt46]]
private theorem success : checkAll p_31_3_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨11228617522697112,29808501246021432,27821928351821968,40493168921036648,23494583055826312,35639395250268232,36918220234502368,43154389274834640⟩,⟨11228615721077172,24232989864916804,23296478142258884,33293172977847732,20305430215592776,29976833147282748,30667431908532952,37331155531972144⟩,⟨11228615476043308,20526279650142424,18016788087958020,26104861518878484,16380320999957568,24325496823796820,22623886048295176,29359471128955772⟩,⟨11228615193159344,18364031884909832,18016787805074056,24223913926478136,16380320717073604,22477781233043260,22623885765411212,27793055711034460⟩,⟨10843204675731780,17854359115112452,17262546254792144,23122082235893576,15984812290088134,21743113256160592,21596755458648884,26561319022878064⟩,⟨8068706875028205,17854358863535520,15718645934158372,22463616594219004,12676716328132058,21244554781372364,20326655387262216,25510911453507288⟩,⟨4289928947218767,14934131464986134,13532922768166814,21146659522069356,9354734078056948,20133620285203696,17056694702893284,23551863385241592⟩,⟨1514334312522032,12378527039701422,12572217983436372,19318649441022588,9354730723471628,17447589553679172,17056691348307964,21992413936759128⟩,⟨45177430128,9179596096074030,10360637687259276,17930621398764128,6550227968039129,15657418623048292,14524822974022020,20477133171344144⟩,⟨41994917080,8053267647469706,10360634504746228,17001785859011220,6550224785526081,14539968734399150,14524819791508972,19746785179343716⟩,⟨41869014850,8053267521567476,10360634378843998,17001785733108990,6550224659623851,14539968608496920,14524819665606742,19746785053441488⟩,⟨35957538244,6898778212347312,6732515521176505,16049726655461540,6550218748147245,13394579823230818,13282698311785504,18998175712240320⟩,⟨20746852824,6898763001661892,5772538186057788,12671280440866854,6046121974689384,13085240726312852,11818639413894348,18857758165517816⟩]
private theorem credit : claim92 p_31_3_1_0_0 mn introIndices startCap (flat92 45177239244016896) qs92 = true := by decide +kernel
private theorem amount : price p_31_3_1_0_0 lg 45177239244016896 ≤ 86708759346990320 := by decide +kernel
theorem cert : Cert p_31_3_1_0_0 vx1 86708759346990320 := approve _ lg mn tickets _ success 45177239244016896 qs92 credit amount
theorem total : totalFee p_31_3_1_0_0 86708759346990320 ≤ 90107092163811080 := by decide +kernel
end p_31_3_1_0_0_v
namespace p_31_3_3_0_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,147065405771,9115462011,937583053],
vx0,
vx0,
![1576103373343,0,4175546444,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69320763068,957989942,1261814132],
![12834057597633,537201724461,140531201487,0],
![4753910504826,112114909817,51489523027,0],
![30316319196624,349077140987,0,0],
![26360447061981,144338236436,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![858659644937,80962111657,13691601801,550607781]
  | some i => match i.val with
    | 1 => ![720380385326,55813600653,13372967021,223247959]
    | 3 => ![1445086555098,71887990764,20510449448,146804560]
    | 4 => ![1085964328589,67959146675,16821619912,159025560]
    | 5 => ![1130773317937,86065591894,16486698208,495882601]
    | 7 => ![997058305937,83605598243,15113205261,522261881]
    | 9 => ![1264604735997,90071472128,18888432785,457791201]
    | 10 => ![834646798937,80345752795,13094769268,562986998]
    | 12 => ![1884928204937,103269330658,24233220821,347104221]
    | 13 => ![860211695937,80345752795,13094769268,562986998]
    | 15 => ![1700575390269,96548549396,22339587681,383472821]
    | 16 => ![3063416326538,139532228436,36338408728,206788018]
    | 17 => ![1193549409493,85204737754,16507021193,505112721]
    | 18 => ![897811502721,80374366020,13135773368,561341701]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt1,rt1,rt2,rt2,rt288,(188351593,1381632),rt731,rt1,(113389767,2377419),(69858339,3941847),rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt0,(73051931,3767455),(46985937,5931361),rt0,(227608918,1121461),rt61,rt46] [rt25,rt25,rt25,rt25,rt25,rt25,rt134,rt134,rt559,rt559,rt134,rt326,rt326,rt326,(124117056,2163109),rt326,rt326,rt326,(124117056,2163109),rt326,rt326,rt6,(150440106,1758537),rt61,rt46],
quote90 11901 71887207968 6351661253 250671290 991188 179676143 1453506 [rt1,rt2,rt0,rt2,rt1,rt2,rt2,(142433616,1866420),rt0,rt6,(121002034,2222936),rt6,rt1,rt3,rt6,rt1,rt2,rt2,rt2,(92606677,2943228),(60256027,4596006),rt1,(235005273,1079681),(152406862,1736071),(157954045,1672705)] [rt560,rt560,rt560,rt560,rt560,rt560,(82935030,3303113),(82935030,3303113),rt0,rt0,(82935030,3303113),rt327,rt327,rt327,rt6,rt327,rt327,rt327,rt3,rt327,rt327,(120061996,2240990),(155328792,1702694),(152406862,1736071),(157954045,1672705)],
quote90 11901 67958364891 6502820431 202924386 1260898 166550630 1574506 [rt0,rt1,rt0,rt4,rt3,(181834825,1435622),rt3,(116816745,2303317),rt2,(155266505,1703405),(95658192,2842930),rt1,rt0,rt2,rt2,rt1,rt0,(211056873,1214960),rt4,(82500295,3320848),(53680142,5175143),rt1,(231182652,1101274),(151337760,1748284),(157222635,1681060)] [rt561,rt561,rt561,rt561,rt561,rt561,(65564312,4209201),(65564312,4209201),(137360822,1942833),rt3,(65564312,4209201),rt328,rt328,rt328,(141800327,1875959),rt328,rt328,rt328,(141800327,1875959),rt328,rt328,(117535400,2289515),(152802197,1731555),(151337760,1748284),(157222635,1681060)],
quote90 11901 86064735529 5692914864 151254041 1749240 0 0 [rt2,rt2,rt2,rt0,rt3,rt3,rt3,(114490900,2351157),rt6,rt6,(93357137,2917228),rt9,rt0,rt9,rt2,rt2,rt0,rt2,rt2,(81582702,3358283),(53083095,5233601),rt0,rt2,(151240692,1749392),(157156228,1681819)] [rt562,rt562,rt562,rt562,rt562,rt562,(63987164,4320232),(63987164,4320232),(134056611,1992605),(134056611,1992605),(63987164,4320232),rt329,rt329,rt329,rt6,rt329,rt329,rt329,(140223179,1899716),rt329,rt329,(117306002,2293921),(152572798,1734176),(151240692,1749392),(157156228,1681819)],
quote90 11901 83604716767 5687774268 133833321 1995969 0 0 [rt2,rt1,rt1,rt4,rt0,rt3,rt1,(104952755,2578644),rt2,(136214849,1960095),(83920651,3262903),rt0,(219047766,1169821),rt0,rt3,rt1,rt2,(199082721,1292726),rt2,(77819707,3528994),(50634640,5493418),rt1,(229412274,1111275),(150842624,1753940),(156883896,1684930)] [rt563,rt563,rt563,rt563,rt563,rt563,(57519378,4820272),(57519378,4820272),(120506245,2232458),(120506245,2232458),(57519378,4820272),rt330,rt330,rt330,(133755393,1997143),rt330,rt330,rt330,rt3,rt330,rt330,(116365253,2311989),(151632050,1744922),(150842624,1753940),(156883896,1684930)],
quote90 11901 90070685530 5507622528 169745599 1538010 0 0 [rt0,rt3,rt1,rt3,rt1,rt2,rt0,(131169614,2036093),rt4,(166861638,1570954),(102801841,2635786),rt0,rt2,rt4,rt0,rt1,rt1,rt0,(318608270,752404),(88162797,3097189),(55533682,4995502),rt4,rt1,(151639107,1744841),(157428797,1678705)] [rt6,rt6,rt6,rt6,rt6,rt6,rt564,rt564,rt2,(147618777,1790766),rt564,rt331,rt331,rt331,(146696598,1802205),rt331,rt331,rt331,(146696598,1802205),rt331,rt331,(118664465,2267831),(154217822,1715384),(151639107,1744841),(157428797,1678705)],
quote90 11901 80344931026 6026267517 112033097 2409776 0 0 [rt0,rt0,rt2,rt3,rt0,(130454294,2046868),rt0,rt763,rt1,(117610992,2288063),(72458995,3799832),rt1,rt0,rt4,rt733,rt2,rt0,rt0,rt0,rt206,(47660721,5843692),rt1,rt1,rt61,(156553119,1688708)] [rt81,rt81,rt81,rt81,rt81,rt81,(49663536,5603398),(49663536,5603398),(104047827,2600227),(104047827,2600227),(49663536,5603398),rt7,rt7,rt7,(125899551,2128875),rt7,rt7,rt7,(125899551,2128875),rt7,(59150243,4683454),rt767,rt214,rt61,(156553119,1688708)],
quote90 11901 103268548125 4563672649 202924386 1260898 0 0 [rt1,rt2,rt0,rt0,rt0,rt3,rt1,(168286195,1554681),rt0,rt6,(146579071,1803975),rt9,rt3,rt9,rt6,rt2,rt2,rt0,rt2,(102806051,2635664),(66892419,4126511),rt1,(238863067,1057889),(153485802,1723746),(158692185,1664274)] [rt2,rt2,rt2,rt2,rt2,rt2,(100465581,2703530),(100465581,2703530),rt1,rt0,(100465581,2703530),rt332,rt332,rt332,rt2,rt332,rt332,rt332,rt3,rt332,rt332,(122611839,2192018),(157878636,1673567),(153485802,1723746),(158692185,1664274)],
quote90 11901 80344931026 6026267517 115464628 2329286 0 0 [rt3,(229732738,1109464),rt0,(229732727,1109464),rt0,rt319,(184433319,1414094),rt763,rt1,(120539389,2231821),(74263152,3701317),rt1,rt2,rt4,rt1,rt1,rt0,rt0,rt0,rt206,(48128840,5785642),rt4,rt456,rt61,rt787] [rt81,rt81,rt81,rt81,rt81,rt81,rt307,rt307,rt565,rt565,rt307,rt7,rt7,rt7,(126854599,2110533),rt7,rt7,rt7,(126854599,2110533),rt7,(59731211,4637510),rt767,rt214,rt61,rt787],
quote90 11901 96547656326 4462849996 204950275 1249454 0 0 [rt3,rt2,rt1,rt3,rt1,rt2,rt12,rt2,rt2,rt9,(133569001,1999950),rt1,rt0,rt9,rt3,rt12,rt0,rt0,rt0,(97618015,2786101),(63516738,4353360),rt0,(236900753,1068974),(152936986,1730016),rt46] [rt566,rt566,rt566,rt566,rt566,rt566,(91548454,2979891),(91548454,2979891),(191799021,1353070),(191799021,1353070),(91548454,2979891),rt333,rt333,rt333,(167784469,1560412),rt333,rt333,rt333,rt2,rt333,rt333,(121314830,2216928),(156581627,1688383),(152936986,1730016),rt46],
quote90 0 139531442561 0 327800896 720094 0 0 [rt4,rt1,rt4,rt0,rt14,rt0,rt2,rt4,rt3,rt2,rt3,rt0,rt2,rt0,rt0,rt4,rt0,rt2,rt2,(135970949,1963769),(88471710,3086487),(311268017,778203),rt1,(156994147,1683670),(161092364,1636856)] [(220002873,1164426),rt1,rt1,(220002873,1164426),rt1,(220002873,1164426),(157468980,1678246),(157468980,1678246),rt1,rt4,(157468980,1678246),rt334,rt334,rt334,rt0,rt334,rt334,rt334,rt0,rt334,rt334,(130903064,2040108),(166169860,1578856),(156994147,1683670),(161092364,1636856)],
quote90 11901 85203921940 5623798385 151440490 1747110 0 0 [rt9,rt1,rt9,rt2,rt3,rt9,rt1,(114632032,2347791),rt1,rt2,(97787352,2781191),rt3,rt3,rt1,rt6,rt1,rt2,rt12,rt31,(81638381,3356012),(54232588,5121052),rt0,rt1,(151427576,1747258),rt46] [rt567,rt567,rt567,rt567,rt567,rt567,(67023642,4118340),(67023642,4118340),(140418198,1896779),(140418198,1896779),(67023642,4118340),rt459,rt459,rt459,rt3,rt459,rt459,rt459,(143259657,1853977),rt459,(67306384,4100736),(116976814,2300243),(152586718,1734017),(151427576,1747258),rt46],
quote90 11901 80373375542 6025173140 120511607 2232355 0 0 [rt3,rt1,rt0,(230452089,1105401),rt0,(140326895,1898154),(185010834,1409309),(91220586,2991250),rt1,(124846376,2149102),(76916645,3571844),rt4,rt2,rt4,(231813834,1097709),rt14,rt3,(191937525,1351923),rt1,(72402085,3802940),(48817333,5703884),rt1,rt1,(150277506,1760395),(156681764,1687239)] [rt568,rt568,rt568,rt568,rt568,rt568,(52718818,5269268),(52718818,5269268),(110448810,2447562),(110448810,2447562),(52718818,5269268),rt460,rt460,rt460,(127051732,2106747),rt460,rt460,rt460,(127051732,2106747),rt460,(60585679,4569936),(115010848,2338756),(150277644,1760393),(150277506,1760395),(156681764,1687239)],
quote90 11901 80961250189 6002555194 115256304 2333287 0 0 [rt1,rt1,(279420382,890141),rt1,rt0,(134207481,1990333),rt3,(95080507,2859681),rt0,(120361609,2235236),(74153623,3707298),rt0,rt0,rt3,rt1,rt4,rt3,rt2,rt0,(73924903,3719787),(48100421,5789016),rt4,(227939109,1119596),(150430613,1758646),(156602025,1688150)] [rt569,rt569,rt569,rt569,rt569,rt569,(50825038,5472840),(50825038,5472840),(106481237,2542189),(106481237,2542189),(50825038,5472840),rt335,rt335,rt335,(127061053,2106568),rt335,rt335,rt335,(127061053,2106568),rt335,rt335,(115354351,2331404),(150658349,1756044),(150430613,1758646),(156602025,1688150)]]
private theorem success : checkAll p_31_3_3_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨8353957474978631,26933841198302948,24947268304103484,37618508873318160,20619923008107828,32764735202549748,34043560186783888,40279729227116160⟩,⟨8353956700803833,21358330844643464,20421819121985544,30418513957574392,17430771195319440,27102174127009408,27792772888259616,34456496511698800⟩,⟨8353956414292383,17651620588391500,15142129026207096,23230202457127568,13505661938206648,21450837762045892,19749226986544244,26484812067204844⟩,⟨8353956124711439,15489372816461924,15142128736626152,21349254858030236,13505661648625704,19603122164595360,19749226696963300,24918396642586556⟩,⟨8353955821179987,14979699892091154,14387887031770842,20247423012872276,13137682379100376,18868454033139292,18722096235627580,23686659799856784⟩,⟨6190976126074824,14979699746420826,13633645484776656,19588957477104308,11119827352267886,18369895664257664,17461172707492034,22636252336392604⟩,⟨4199292585679576,13080834783732988,11507163246295190,18272021418056656,9744558485859514,17533921769287374,14674721240896192,20677225281228900⟩,⟨44419066152,10948435168608812,10020550016916020,16647823329058518,9077613917827534,15663746928537164,14674719869127496,19236063265743960⟩,⟨39054201514,8594620296470831,6656249504038140,12668134705528864,6818667875346425,13726906619437390,12490129894479510,17942045729335264⟩,⟨32526920196,7540063923512297,6656242976756822,11930473552297764,6818661348065107,12830953379040638,12490123367198192,17273092473850788⟩,⟨32172770380,7540063569362481,6656242622607006,11930473198147948,6143027665066544,12830953024890822,12490123013048376,17273092119700972⟩,⟨30029564846,6459147834337800,5693824281371276,11174375063343888,5660445570483562,11872192351081108,11354239822289992,16587419580087198⟩,⟨9014890482,6459126819663436,4715236243896571,11174354048669524,5021111814178386,11614407311799920,9736339043184474,16329634540806010⟩]
private theorem credit : claim92 p_31_3_3_0_0 mn introIndices startCap (flat92 42302576582892560) qs92 = true := by decide +kernel
private theorem amount : price p_31_3_3_0_0 lg 42302576582892560 ≤ 82295910007348232 := by decide +kernel
theorem cert : Cert p_31_3_3_0_0 vx1 82295910007348232 := approve _ lg mn tickets _ success 42302576582892560 qs92 credit amount
theorem total : totalFee p_31_3_3_0_0 82295910007348232 ≤ 85694242824168992 := by decide +kernel
end p_31_3_3_0_0_v
namespace p_31_8_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![0,134076708946,4982393018,0],
vx0,
![0,0,6062109694,0],
![602050830346,0,0,1363705759],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,747524205428,192477796190,0],
![17883539341979,0,0,450435892],
![30354213288522,522469525604,0,0],
vx0,
![26371851282980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx12
  | some i => match i.val with
    | 1 => ![720380497284,55813594193,13372966725,223247886]
    | 3 => ![1380316412284,69953782930,21765885454,190482566]
    | 4 => ![1040784020284,70039192470,17534601170,207339726]
    | 5 => vx12
    | 7 => ![1515229171244,101591029111,15854077648,477363501]
    | 9 => ![1515229171244,101591029111,23178658266,477363501]
    | 10 => vx12
    | 12 => ![2366881021098,110468583514,25954629830,416400431]
    | 13 => vx12
    | 15 => ![2098146213843,108767636640,22605630730,429743371]
    | 16 => ![2697980895173,132348096485,30080823430,399962291]
    | 17 => ![2184899002263,108488194245,22023606341,425436371]
    | 18 => vx12
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt0,rt0,rt2,rt0,rt0,rt570,rt2,rt3,rt734,rt0,(173437191,1505195),rt0,rt0,rt4,rt0,rt2,rt0,(74292228,3699729),(40091391,6973909),rt4,(227558960,1121744),rt571,rt788] [rt40,rt40,rt40,rt40,rt40,rt40,rt180,rt180,rt40,rt40,rt180,rt58,rt58,rt58,rt789,rt58,rt58,rt58,rt789,rt58,(60365897,4587317),rt571,(150407085,1758915),rt571,rt788],
quote90 11901 69952904014 6426082091 249502813 997788 173329286 1506089 [rt1,rt3,rt2,rt2,rt2,rt6,rt0,(169896468,1536287),rt0,rt2,(158599588,1665331),rt6,rt2,rt9,rt6,rt4,rt0,rt2,rt6,(97286526,2795713),(52175473,5326886),rt0,(236256285,1072614),rt790,rt791] [rt135,rt135,rt135,rt135,rt135,rt135,rt572,rt572,rt135,rt135,rt572,rt136,rt136,rt136,rt9,rt136,rt136,rt136,rt6,rt136,rt136,(153989312,1717995),(156155660,1693249),rt790,rt791],
quote90 11901 70038411223 6422792268 230718381 1103897 173609853 1503764 [rt2,rt0,rt0,rt2,rt2,(232572517,1093423),rt0,(140512550,1895357),rt0,rt0,(134638227,1983844),rt2,rt0,rt0,rt1,rt0,rt2,(180696509,1445053),rt1,(85693967,3190558),(45958296,6064873),rt4,rt1,rt792,rt793] [rt137,rt137,rt137,rt137,rt137,rt137,rt573,rt573,rt137,rt137,rt573,rt138,rt138,rt138,rt794,rt138,rt138,rt138,rt794,rt138,rt138,(152517453,1734808),(153257520,1726354),rt792,rt793],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt2,rt0,rt4,rt0,rt3,rt12,rt65,rt6,rt3,rt59,rt3,rt279,rt3,rt0,rt2,rt2,rt280,rt3,rt281,rt181,rt2,rt2,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt3,rt0,rt2,rt1,rt1,rt2,rt735,rt574,rt0,rt0,rt59,rt3,rt279,rt0,rt1,rt2,rt0,rt280,rt0,(73694685,3732358),rt181,rt4,(227332946,1123020),rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,(150257699,1760621),rt62,rt49],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt0,rt1,rt1,rt1,rt1,rt2,rt575,rt1,rt308,rt59,rt3,rt2,rt4,rt1,rt0,rt1,rt280,rt1,(93762028,2903200),rt181,rt1,(234923185,1080145),rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,(155274535,1703314),rt62,rt49],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt0,rt2,rt1,rt576,rt2,rt65,rt1,rt0,rt59,rt2,rt2,rt1,(231454085,1099741),rt0,rt0,rt2,rt2,rt281,rt181,rt0,rt309,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49],
quote90 11901 110467796807 4247953594 202924386 1260898 0 0 [rt2,rt0,rt1,rt0,rt2,rt3,rt0,rt2,rt1,rt6,(167034651,1568977),rt2,rt12,rt6,rt2,rt0,rt0,rt0,rt9,(101367429,2677379),(54364092,5108176),rt1,(237799839,1063895),rt577,rt795] [rt217,rt217,rt217,rt217,rt217,rt217,rt736,rt736,rt796,rt796,rt736,rt139,rt139,rt139,(143607034,1848744),rt139,rt139,rt139,rt6,rt139,rt139,rt577,(157175886,1681594),rt577,rt795],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt4,rt0,rt1,(225606828,1132771),rt3,rt207,rt65,rt1,rt308,rt59,(283717916,875036),rt279,rt0,rt1,rt4,rt0,rt280,rt0,rt281,rt181,rt1,rt309,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49],
quote90 11901 108766768064 3879224425 207391033 1235667 0 0 [rt1,rt1,rt0,rt2,rt0,rt6,rt3,(156983485,1683792),rt31,rt6,(148069589,1785616),rt0,rt1,rt3,rt0,rt6,rt1,(194398625,1331533),rt1,(92192089,2957592),(49443288,5629552),rt1,(234329374,1083499),rt797,rt49] [rt218,rt218,rt218,rt218,rt218,rt218,rt578,rt578,rt9,rt9,rt578,rt140,rt140,rt140,(130608343,2044548),rt140,rt140,rt140,rt3,rt140,rt140,(151976357,1740989),(154882051,1707797),rt797,rt49],
quote90 0 132347200876 0 250671290 991188 0 0 [rt4,rt0,rt4,rt1,rt14,rt1,rt0,(208894547,1227174),rt1,rt2,rt3,rt0,rt0,rt0,rt0,rt1,rt1,rt0,rt0,(112672070,2394536),(60426856,4582496),rt1,(242075687,1039742),rt798,rt799] [rt141,rt141,rt141,rt141,rt141,rt141,rt579,rt579,rt141,rt141,rt579,rt142,rt142,rt142,rt800,rt142,rt142,rt142,rt800,rt142,rt142,(158426848,1667305),(160002046,1649311),rt798,rt799],
quote90 11901 108487342546 4672140984 202051364 1268131 0 0 [rt3,rt6,rt3,rt0,rt2,rt2,rt1,rt6,rt2,rt0,rt6,rt3,rt2,rt0,rt6,rt0,rt9,rt2,rt3,(90597503,3012837),(51031818,5450492),rt1,(233726240,1086906),(151899920,1741862),(157630454,1676402)] [rt580,rt580,rt580,rt580,rt580,rt580,(105683412,2561218),(105683412,2561218),(134886953,1980098),(134886953,1980098),(105683412,2561218),rt461,rt461,rt461,(134804571,1981339),rt461,rt461,rt461,(134804571,1981339),rt461,(76838977,3575529),(151899920,1741862),(154483404,1712351),(151899920,1741862),(157630454,1676402)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt3,rt1,rt4,rt0,rt0,rt207,rt65,rt14,rt0,rt59,rt4,rt3,rt4,(231454085,1099741),rt1,rt2,rt280,rt1,rt281,rt181,rt4,rt309,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt4,rt1,rt1,rt576,rt207,rt65,rt3,rt308,rt59,rt1,rt279,rt1,rt1,rt1,rt0,rt280,rt1,rt281,rt181,rt4,rt309,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49]]
private theorem success : checkAll p_31_8_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400531902377144,37980415625701456,35993842731501996,48665083300716672,31666497435506340,43811309629948256,45090134614182392,51326303654514680⟩,⟨19400517295933280,32404891439772904,31468379717114988,41465074552703840,28477331790448880,38148734722138848,38839333483389064,45503057106828248⟩,⟨19400516215364008,28416305653333600,26188688827278720,34276762258199188,24552221739278268,32497397563117512,30795786787615868,37531371868276464⟩,⟨17894659219560270,26319607353453660,26188685745531244,32395811866935328,24552218657530792,30649679173500444,30795783705868392,35964953651491644⟩,⟨16236465301490572,25695729927078076,25267124251823908,31259707127749616,23803506223814724,29891399477137880,29743780389521448,34730766249561792⟩,⟨12609300227057472,25207899581900660,24138291618490680,30564209713124112,19570946431782568,28588052882931016,28377790183013220,33669225212141192⟩,⟨9892492452530770,20844094424815992,20844289302097064,29033830613933280,16005279334832224,27109513193709132,24681013739213180,31468368372445044⟩,⟨7859555231024283,18214688105396056,19644290599841720,27067576387814620,15844222722893198,24443460990095852,24681013021530720,29838769689208076⟩,⟨12205941540,10638732562776092,17287342957242662,25296998162495336,9502786746193388,20351559732571900,21831671424558992,28093801761693380⟩,⟨9442697724,9333365338570982,17287340193998846,24314215619465916,9502783982949572,19020419179588388,21831668661315176,27325439447880928⟩,⟨9179219810,9333365075093068,17287339930520932,24314215355988000,9502783719471658,19020418916110472,21831668397837264,27325439184403016⟩,⟨5029462776,7995362352850706,9188045926984564,23306861931950728,9502779569714624,17655998531870254,18690820467236412,26537866495313132⟩,⟨4928312960,7995362251700890,9188045825834748,17183403149222678,9050266395219482,17195968136481412,18238307292741272,26384009034003200⟩]
private theorem credit : claim92 p_31_8_0_0_0 mn introIndices startCap (flat92 53349150713208784) qs92 = true := by decide +kernel
private theorem amount : price p_31_8_0_0_0 lg 53349150713208784 ≤ 94667094993103709 := by decide +kernel
theorem cert : Cert p_31_8_0_0_0 vx1 94667094993103709 := approve _ lg mn tickets _ success 53349150713208784 qs92 credit amount
theorem total : totalFee p_31_8_0_0_0 94667094993103709 ≤ 98103367469986169 := by decide +kernel
end p_31_8_0_0_0_v
namespace p_31_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![0,0,200357475,0],
![0,0,0,1363705759],
![0,89713566794,0,0],
![56239748734,0,10844135887,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,768503615212,4949232552,620844068],
![16929621610831,0,171685775728,51357498],
![761249467789,9966377104,0,0],
![27398866614996,364875913853,0,0],
![26707074473190,171010967016,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx19
  | some i => match i.val with
    | 1 => ![720380497282,55813530657,13372966658,223247452]
    | 3 => ![1292712203952,69030605830,23463908242,185776552]
    | 4 => ![1021894507842,70622233655,17832688640,203506792]
    | 5 => vx19
    | 7 => ![1515229168906,101591303942,15854077508,477363501]
    | 9 => ![1515229168906,101591303942,23178657878,477363501]
    | 10 => vx6
    | 12 => ![2397382903681,108633292839,26023018234,402071557]
    | 13 => vx6
    | 15 => ![2095603039231,108633213898,22669779638,421829737]
    | 16 => ![2570624119351,119319893589,33061864570,390728817]
    | 17 => ![2175252338881,104851268858,22907373310,416614617]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt3,rt1,rt0,rt0,rt0,rt0,rt570,rt0,rt2,rt734,rt0,(130201205,2050681),rt2,rt0,rt1,rt0,(118334054,2274176),rt1,(74292203,3699731),(30990423,9060209),rt4,(211141553,1214481),rt310,rt581] [rt40,rt40,rt40,rt40,rt40,rt40,rt180,rt180,rt40,rt40,rt180,rt58,rt58,rt58,rt582,rt58,rt58,rt58,rt582,rt58,(62869577,4398934),rt310,(139555854,1909768),rt310,rt581],
quote90 11901 69029824458 6461596858 202924386 1260898 170290519 1531785 [rt3,rt0,rt0,rt0,rt0,rt2,rt2,rt2,rt0,rt3,rt3,rt3,(175538006,1487790),rt2,rt6,rt1,rt0,(159538646,1654605),rt6,(101938618,2660817),(41470387,6737871),rt2,rt2,rt583,rt584] [rt97,rt97,rt97,rt97,rt97,rt97,rt336,rt336,rt97,rt97,rt12,rt105,rt105,rt105,rt585,rt105,rt105,rt105,rt585,rt105,(84130044,3254360),(143550334,1849598),(146467458,1805657),rt583,rt584],
quote90 11901 70621449524 6400360323 234640582 1081741 175522924 1487915 [rt2,rt0,rt0,rt0,rt2,(235998809,1074069),rt2,(142582601,1864175),rt0,rt1,(133305177,2003925),rt1,(154085402,1716897),rt0,rt0,rt0,rt2,(140041332,1902455),rt4,(86510619,3157241),(36511446,7669357),rt1,(215763027,1188376),rt801,rt802] [rt143,rt143,rt143,rt143,rt143,rt143,rt586,rt586,rt143,rt143,rt586,rt125,rt125,rt125,rt803,rt125,rt125,rt125,rt803,rt125,(74069952,3711867),(141524954,1880107),(142610458,1863756),rt801,rt802],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt0,rt0,rt1,rt9,rt3,rt65,rt9,rt6,rt59,rt9,rt102,rt6,rt3,rt0,rt0,rt103,rt0,rt144,rt78,rt2,rt1,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt0,rt1,rt4,rt2,rt0,rt1,rt574,rt0,rt0,rt59,rt0,rt102,rt3,rt2,rt2,rt0,rt103,rt1,(73694659,3732359),rt78,rt4,rt1,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,(139406468,1912019),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt1,rt0,rt0,rt1,rt1,rt0,rt575,rt4,rt0,rt59,rt1,rt102,rt4,rt0,rt0,rt0,rt103,rt4,(78691482,3487628),rt78,rt4,rt1,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,(144423304,1836448),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt1,rt0,rt1,rt0,rt0,rt65,rt4,rt0,rt59,rt1,rt102,rt4,rt737,rt1,rt0,rt103,rt0,rt144,rt78,rt4,rt107,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 108632420905 4328442985 202924386 1260898 0 0 [rt1,rt0,rt0,rt2,rt0,rt6,rt1,(180715346,1444897),rt0,rt3,rt3,rt2,rt12,rt6,rt9,rt0,rt0,rt0,rt12,(101554770,2671947),(45821642,6082628),rt1,rt0,(141681251,1877753),(151322247,1748461)] [rt3,rt3,rt3,rt3,rt3,rt3,(115961245,2319748),(115961245,2319748),(148004864,1786355),rt2,rt31,rt462,rt462,rt462,rt31,rt462,rt462,rt462,(118681558,2267502),rt462,(92957338,2931079),(145327518,1822828),(146371496,1807102),(141681251,1877753),(151322247,1748461)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt4,rt0,rt1,rt1,rt576,rt207,rt65,rt4,rt0,rt59,rt1,rt102,rt1,rt2,rt4,(178282131,1465055),rt103,rt1,rt144,rt78,rt4,rt107,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 108632420905 3885641294 207979559 1232343 0 0 [rt1,rt0,rt2,rt3,rt2,rt6,rt3,(157428966,1678703),rt9,rt6,(147890118,1787666),rt2,rt0,rt3,rt2,rt6,rt2,(154920282,1707360),rt2,(92367815,2951504),(40295754,6937199),rt1,(217978443,1175862),(140782856,1891286),(150707624,1755482)] [rt3,rt3,rt3,rt3,rt3,rt3,(101364175,2677474),(101364175,2677474),rt6,rt3,(101364175,2677474),rt463,rt463,rt463,(104084488,2599353),rt463,rt463,rt463,(104084488,2599353),rt463,(81747092,3351577),(143070579,1856825),(144074757,1841699),(140782856,1891286),(150707624,1755482)],
quote90 3671 119319104393 33663919 250671290 991188 0 0 [rt4,rt0,rt1,rt0,rt4,rt1,rt2,(229596220,1110236),rt1,rt0,rt0,rt1,rt1,rt1,rt3,rt4,rt1,rt2,rt2,(120839279,2226062),(48993860,5682921),rt4,(228747442,1115030),(142196988,1869984),(151675080,1744430)] [rt337,rt337,rt337,rt337,rt337,rt337,(124340910,2158810),(124340910,2158810),rt337,rt337,(124340910,2158810),rt464,rt464,rt464,(127061223,2106564),rt464,rt464,rt464,(127061223,2106564),rt464,(99392747,2734639),(146623147,1803311),(151192624,1749941),(142196988,1869984),(151675080,1744430)],
quote90 11901 104850478713 4820789606 210159313 1220030 0 0 [rt6,rt12,rt6,rt1,rt1,rt3,rt0,rt12,rt2,rt1,rt2,rt0,rt0,rt0,rt2,rt0,rt0,rt6,rt6,(93018755,2928951),(41754210,6690629),rt2,rt1,(141019971,1887714),(150869842,1753629)] [rt6,rt6,rt6,rt6,rt6,rt6,(105216803,2572347),(105216803,2572347),rt3,(134291406,1989069),(105216803,2572347),rt465,rt465,rt465,(107937116,2507466),rt465,rt465,rt465,(107937116,2507466),rt465,(84705830,3230870),(143666256,1847852),(144237493,1839247),(141019971,1887714),(150869842,1753629)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt2,rt2,rt4,rt2,rt576,rt207,rt65,rt1,rt0,rt59,rt4,rt102,rt4,rt737,rt1,rt2,rt103,rt0,rt144,rt78,rt14,rt1,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt1,rt2,rt0,rt2,rt2,rt0,rt65,rt1,rt0,rt59,rt0,rt102,rt0,rt737,rt4,rt0,rt103,rt0,rt144,rt78,rt4,rt0,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22]]
private theorem success : checkAll p_31_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨19400633429243336,37980517152567656,35993944258368192,48665184827582872,31666598962372540,43811411156814456,45090236141048592,51326405181380872⟩,⟨19400630538419328,32405004682258960,31468492959601040,41465187795189888,28477445032934932,38148847964624904,38839446725875112,45503170349314296⟩,⟨19400630217649056,28416419655618652,26188802829563768,34276876260484244,24552335741563320,32497511565402568,30795900789900920,37531485870561520⟩,⟨17894755118426644,26319703252320016,26188781644397592,32395907765801680,24552314556397144,30649775072366804,30795879604734744,35965049550357992⟩,⟨16236543749288214,25695808374875736,25267202699621560,31259785575547268,23803584671612380,29891477924935540,29743858837319084,34730844697359472⟩,⟨14198199527375016,25207957901631900,23502813545987360,30564268032855336,19571004751513784,28588111202662248,28377848502744436,33669283531872440⟩,⟨9892525763962018,20844127736247356,20844322613528276,29033863925364512,16072269608986682,27088391391151128,24681047050644392,31468401683876284⟩,⟨7846402158088563,18214714810167020,19647612249039204,27067603092585476,15844249427664034,24443487694866716,24681039726301560,29838796393978944⟩,⟨35376276368,10638755733110920,17287366127577468,25297021332830176,9502809916528216,20351582902906728,21831694594893800,28093824932028216⟩,⟨33315287844,9333389211161102,17287364066588944,24314239492056048,9502807855539692,19020443052178508,21831692533905276,27325463320471048⟩,⟨33107591630,9333389003464888,17287363858892730,24314239284359832,9502807647843478,19020442844482296,21831692326209064,27325463112774832⟩,⟨31295395536,7995388618783466,9188072192917324,23306888197883488,9502805835647384,17656024797803014,18690846733169172,26537892761245892⟩,⟨31194328584,7995388517716514,9188072091850372,17183429415238302,9050292661235106,17195994402497036,18238333558756896,26384035300018824⟩]
private theorem credit : claim92 p_31_8_8_0_0 mn introIndices startCap (flat92 53349237626695848) qs92 = true := by decide +kernel
private theorem amount : price p_31_8_8_0_0 lg 53349237626695848 ≤ 90968755504362042 := by decide +kernel
theorem cert : Cert p_31_8_8_0_0 vx1 90968755504362042 := approve _ lg mn tickets _ success 53349237626695848 qs92 credit amount
theorem total : totalFee p_31_8_8_0_0 90968755504362042 ≤ 94405027981244502 := by decide +kernel
end p_31_8_8_0_0_v
namespace p_31_9_1_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![0,0,570493931,0],
vx0,
![0,134076708946,0,0],
![602050830346,0,10474008781,1363705759],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,747524205428,192060451740,450435892],
![17883539341979,0,0,0],
![30354213288522,19233382588,417344450,0],
![0,337181494932,0,0],
![26371851282980,166054648085,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx13
  | some i => match i.val with
    | 1 => ![720380497284,55813594193,13372966725,223247886]
    | 3 => ![1380316412284,69953782930,21765885454,190482566]
    | 4 => ![1040784020284,70039192470,17534601170,207339726]
    | 5 => vx13
    | 7 => ![1515229171244,101591184214,15854077648,477363501]
    | 9 => ![1515229171244,101591184214,23178658266,477363501]
    | 10 => vx13
    | 12 => ![2366881021098,110468583514,25954629830,416400431]
    | 13 => vx13
    | 15 => ![2098146326173,108767636640,22605630730,429743371]
    | 16 => ![2697980895173,132348096485,30080823430,399962291]
    | 17 => ![1892323545173,104493775159,18588741963,443660091]
    | 18 => vx13
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt2,rt1,(184737638,1411573),rt1,rt570,rt1,(181835083,1435620),rt734,rt0,rt3,rt0,rt1,rt4,(183220802,1424139),rt2,rt0,(74292228,3699729),(40091391,6973909),rt1,(227558960,1121744),rt571,rt788] [rt40,rt40,rt40,rt40,rt40,rt40,rt180,rt180,rt40,rt40,rt180,rt58,rt58,rt58,rt789,rt58,rt58,rt58,rt789,rt58,(60365897,4587317),rt571,(150407085,1758915),rt571,rt788],
quote90 11901 69952904014 6426082091 249502813 997788 170456489 1529890 [rt0,rt0,rt0,rt0,rt1,rt3,rt4,(169896468,1536287),rt1,rt3,rt3,rt3,rt0,rt9,rt3,rt0,rt1,rt0,rt6,(97286526,2795713),(52175473,5326886),rt0,rt1,rt790,rt791] [rt135,rt135,rt135,rt135,rt135,rt135,rt572,rt572,rt135,rt135,rt572,rt136,rt136,rt136,rt3,rt136,rt136,rt136,rt6,rt136,rt136,(153989312,1717995),(156155660,1693249),rt790,rt791],
quote90 11901 70038411223 6422792268 230718381 1103897 173609853 1503764 [rt1,rt2,rt2,rt0,rt0,(232572517,1093423),rt1,(140512550,1895357),rt2,rt0,(134638227,1983844),rt1,rt0,rt1,rt1,rt0,rt3,rt3,rt4,(85693967,3190558),(45958296,6064873),rt4,(231871534,1097383),rt792,rt793] [rt137,rt137,rt137,rt137,rt137,rt137,rt573,rt573,rt137,rt137,rt573,rt138,rt138,rt138,rt794,rt138,rt138,rt138,rt794,rt138,rt138,(152517453,1734808),(153257520,1726354),rt792,rt793],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt0,rt3,rt0,rt2,rt6,rt6,rt65,rt3,rt6,rt59,rt12,rt279,rt6,rt1,rt0,rt0,rt2,rt0,rt281,rt181,rt0,rt1,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt1,rt0,rt3,rt1,rt0,rt0,rt735,rt574,rt2,rt2,rt59,rt0,rt279,rt0,rt1,rt0,rt0,rt280,rt0,(73694685,3732358),rt181,rt14,(227332946,1123020),rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,(150257699,1760621),rt62,rt49],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt0,rt2,rt3,rt0,rt1,(236828565,1069382),rt0,rt575,rt14,rt308,rt59,rt0,rt279,rt1,rt2,rt2,(231237537,1100964),rt2,rt14,(93762028,2903200),rt181,rt1,(234923185,1080145),rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,(155274535,1703314),rt62,rt49],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt1,rt0,rt1,rt0,rt2,rt65,rt1,rt308,rt59,rt0,rt279,rt1,rt1,rt0,rt0,rt2,rt0,rt281,rt181,rt4,rt309,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49],
quote90 11901 110467796807 4247953594 238115794 1062111 0 0 [rt0,rt0,rt2,rt2,rt0,rt3,rt4,rt2,rt0,rt6,(167034651,1568977),rt6,rt6,rt2,rt3,rt2,rt1,rt2,rt9,(101367429,2677379),(54364092,5108176),rt0,(237799839,1063895),rt577,rt795] [rt217,rt217,rt217,rt217,rt217,rt217,rt736,rt736,rt796,rt796,rt12,rt139,rt139,rt139,rt6,rt139,rt139,rt139,rt6,rt139,rt139,rt577,(157175886,1681594),rt577,rt795],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt3,rt4,(225606828,1132771),rt0,rt207,rt65,rt4,rt0,rt59,(283717916,875036),rt2,rt4,rt3,rt4,rt2,rt280,rt0,rt281,rt181,rt1,rt309,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49],
quote90 11901 108766768064 3879224425 207391033 1235667 0 0 [rt0,rt0,rt2,rt3,rt0,rt2,rt2,rt2,rt9,rt12,(148069589,1785616),rt2,rt0,rt6,rt2,rt3,rt1,rt3,rt2,(92192089,2957592),(49443288,5629552),rt0,rt1,rt797,(157453769,1678420)] [rt218,rt218,rt218,rt218,rt218,rt218,rt578,rt578,rt3,rt6,rt578,rt140,rt140,rt140,(130608343,2044548),rt140,rt140,rt140,(130608343,2044548),rt140,rt140,(151976357,1740989),(154882051,1707797),rt797,(157453769,1678420)],
quote90 0 132347200876 0 250671290 991188 0 0 [rt1,rt0,rt14,rt2,rt4,rt0,rt0,(208894547,1227174),rt0,rt0,rt2,rt0,rt3,rt0,rt0,rt4,rt1,rt1,rt0,(112672070,2394536),(60426856,4582496),rt4,(242075687,1039742),rt798,rt799] [rt141,rt141,rt141,rt141,rt141,rt141,rt579,rt579,rt141,rt141,rt579,rt142,rt142,rt142,rt800,rt142,rt142,rt142,rt800,rt142,rt142,(158426848,1667305),(160002046,1649311),rt798,rt799],
quote90 11901 104492901681 4835404762 170538846 1529207 0 0 [rt6,rt9,rt3,rt0,rt1,rt1,rt2,rt6,rt2,rt2,(133544346,2000322),rt1,rt12,rt0,rt2,rt2,rt3,rt3,rt3,(81186916,3374430),(45674470,6103466),rt0,(230166795,1107013),(151028926,1751811),(157034578,1683209)] [rt587,rt587,rt587,rt587,rt587,rt587,(89368851,3055405),(89368851,3055405),(116824508,2303168),(116824508,2303168),(91531556,2980476),rt338,rt338,rt338,(120652714,2229645),rt338,rt338,rt338,(120652714,2229645),rt338,(68772379,4009461),(150807230,1754344),(152130757,1739225),(151028926,1751811),(157034578,1683209)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt1,rt1,rt1,rt1,rt0,rt207,rt65,rt4,rt2,rt59,rt4,rt279,rt14,rt1,rt4,rt0,rt280,rt0,rt281,rt181,rt4,rt309,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt65,rt2,rt0,rt59,rt0,rt279,rt0,rt0,rt1,rt0,rt280,rt1,rt281,rt181,rt4,rt309,rt62,rt49] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt188,rt216,rt62,rt49]]
private theorem success : checkAll p_31_9_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595721657443522,33175605380767840,31189032486568376,43860273055783056,26861687190572724,39006499385014640,40285324369248776,46521493409581056⟩,⟨14595707050999654,27600081194839284,26663569472181364,36660264307770224,23672521545515264,33343924477205228,34034523238455440,40698246861894624⟩,⟨14595705970430394,23611495408399992,21383878582345104,29471952013265580,19747411494344660,27692587318183904,25990976542682256,32726561623342860⟩,⟨13089838750236908,21514786884130300,21383865276207876,27590991397611964,19747398188207432,25844858704177088,25990963236545028,31160133182168280⟩,⟨11431634953657138,20890899579244884,20462293903990712,26454876779916412,18998675875981524,25086569129304692,24938950041688236,29925935901728628⟩,⟨7804469171954610,20403068526797792,19333460563387768,25759378658021224,14766115376679670,23783221827828156,23572959127910328,28864394157038348⟩,⟨5087647327879692,16039249300165486,16039444177445938,24228985489282168,11200434210181116,22304668069057916,19876168614562052,26663523247793956⟩,⟨3054710106373196,13409842980745444,14839445475190622,22262731263163536,11039377598242100,19638615865444696,19876167896879624,25033924564557012⟩,⟨34436863296,9738359060133564,12482495874571296,20492151079824076,7795718552355406,17534043175625674,17026824341887626,23288954679022048⟩,⟨31536801576,8543469703228866,12482492974509576,19509368399976736,7795715652293686,16339153818720978,17026821441825906,22520592228391680⟩,⟨31273323590,8543469439750880,12482492711031590,19509368136498752,7795715388815700,16339153555242992,17026821178347920,22520591964913696⟩,⟨25388393016,7318453210146062,7717254595043004,18502012977287920,7638099591527623,15114389052048366,15355328798177610,21733017540650264⟩,⟨14793851372,7318442615604418,6836020962383743,14154448784136790,7274371177789092,14743143417416138,14110377346321466,21579149585948508⟩]
private theorem credit : claim92 p_31_9_1_0_0 mn introIndices startCap (flat92 48544340468275160) qs92 = true := by decide +kernel
private theorem amount : price p_31_9_1_0_0 lg 48544340468275160 ≤ 89862284748175962 := by decide +kernel
theorem cert : Cert p_31_9_1_0_0 vx1 89862284748175962 := approve _ lg mn tickets _ success 48544340468275160 qs92 credit amount
theorem total : totalFee p_31_9_1_0_0 89862284748175962 ≤ 93260617564996722 := by decide +kernel
end p_31_9_1_0_0_v
namespace p_31_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![0,0,1441302813,0],
![0,0,9603190549,0],
![0,0,0,1363705759],
![56239748734,89713566794,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,766465924256,6558651852,672201566],
![16929621610831,0,170076356428,0],
![28160116082784,7377996383,0,0],
![0,369501985530,0,0],
![26707074473190,171010967016,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx6
  | some i => match i.val with
    | 1 => ![720380497283,55813530657,13372966658,223247452]
    | 3 => ![1292712203953,69030606346,23463908242,185776552]
    | 4 => ![1021894507843,70622233655,17832688640,203506792]
    | 5 => vx6
    | 7 => ![1515229168906,101591303942,15854077508,477363501]
    | 9 => ![1515229168906,101591303942,23178657878,477363501]
    | 10 => vx6
    | 12 => ![2311401028712,108633252273,26496743890,407701317]
    | 13 => vx6
    | 15 => ![2181243293732,110501539472,22138782590,416221877]
    | 16 => ![2626283111172,120684053089,31759055470,387084657]
    | 17 => ![2160038349172,107395180506,20428467050,417610337]
    | 18 => vx19
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt3,rt0,rt0,rt2,rt2,rt3,rt570,rt1,(181835083,1435620),rt734,rt3,(130201205,2050681),rt0,rt1,rt4,rt3,(118334054,2274176),rt2,(74292203,3699731),(30990423,9060209),rt4,(211141553,1214481),rt310,rt581] [rt40,rt40,rt40,rt40,rt40,rt40,rt180,rt180,rt40,rt40,rt180,rt58,rt58,rt58,rt582,rt58,rt58,rt58,rt582,rt58,(62869577,4398934),rt310,(139555854,1909768),rt310,rt581],
quote90 11901 69029824458 6461596858 245670603 1019435 170290519 1531785 [rt2,rt2,rt1,rt1,rt3,rt2,rt0,rt3,rt2,rt3,(152417223,1735953),rt6,rt3,rt6,rt6,rt0,rt0,(159538646,1654605),rt3,(101938618,2660817),(41470387,6737871),rt1,rt3,rt583,rt584] [rt97,rt97,rt97,rt97,rt97,rt97,rt336,rt336,rt97,rt97,rt336,rt105,rt105,rt105,rt585,rt105,rt105,rt105,rt585,rt105,(84130044,3254360),(143550334,1849598),(146467458,1805657),rt583,rt584],
quote90 11901 70621449524 6400360323 202924386 1260898 175522924 1487915 [rt0,rt1,rt2,rt1,rt0,(235998809,1074069),rt0,(142582601,1864175),rt2,rt2,(133305177,2003925),rt0,(154085402,1716897),rt0,rt1,rt0,rt3,(140041332,1902455),rt4,(86510619,3157241),(36511446,7669357),rt1,(215763027,1188376),rt801,rt802] [rt143,rt143,rt143,rt143,rt143,rt143,rt586,rt586,rt143,rt143,rt586,rt125,rt125,rt125,rt803,rt125,rt125,rt125,rt803,rt125,(74069952,3711867),(141524954,1880107),(142610458,1863756),rt801,rt802],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt1,rt0,rt0,rt1,rt0,rt3,rt3,rt65,rt6,rt6,rt59,rt6,rt102,rt3,rt0,rt3,rt0,rt103,rt0,rt144,rt78,rt1,rt107,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt3,rt0,rt3,rt1,rt2,(182230701,1432342),rt735,rt574,rt0,rt2,rt59,rt1,rt102,rt4,rt1,rt2,(181747066,1436349),rt103,rt1,(73694659,3732359),rt78,rt4,rt1,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,(139406468,1912019),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt3,rt0,rt1,rt2,rt0,(236828565,1069382),rt3,rt575,rt4,rt2,rt59,rt2,rt102,rt1,rt2,rt1,(231237474,1100965),rt103,rt1,(78691482,3487628),rt78,rt1,(218505778,1172883),rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,(144423304,1836448),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt3,rt3,rt0,rt2,rt576,rt1,rt65,rt4,rt0,rt59,rt1,rt102,rt1,rt1,rt3,rt3,rt103,rt0,rt144,rt78,rt4,rt107,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 108632420905 4328442985 202924386 1260898 0 0 [rt1,rt2,rt0,rt2,rt0,rt6,rt0,rt0,rt2,rt2,(163119329,1613702),rt3,rt12,rt3,rt2,rt2,rt0,rt0,rt6,(102852649,2634313),(44247228,6305557),rt0,rt0,(141425284,1881609),(151147131,1750461)] [rt3,rt3,rt3,rt3,rt3,rt3,(111802306,2415280),(111802306,2415280),(142696684,1862457),(142696684,1862457),rt9,rt466,rt466,rt466,rt31,rt466,rt466,rt466,(114522619,2350400),rt466,(89763359,3041737),(144684480,1832514),(146695966,1802214),(141425284,1881609),(151147131,1750461)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt0,rt4,rt1,rt2,rt207,rt65,rt4,rt308,rt59,rt1,rt102,rt4,rt0,rt1,rt2,rt103,rt2,rt144,rt78,rt4,rt107,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 110500755589 3796403392 170456489 1529890 0 0 [rt0,rt0,rt1,rt0,rt0,rt6,rt3,rt2,rt3,rt9,(153933883,1718628),rt2,rt2,rt3,rt1,rt6,rt3,(161085880,1636930),rt1,(90913029,3001906),(41863910,6672369),rt0,rt1,(141037806,1887445),(150882044,1753489)] [rt588,rt588,rt588,rt588,rt588,rt588,(105506584,2565435),(105506584,2565435),rt6,rt3,(105506584,2565435),rt467,rt467,rt467,(108226897,2500555),rt467,rt467,rt467,(108226897,2500555),rt467,(84928376,3221791),(143711061,1847177),(143711061,1847177),(141037806,1887445),(150882044,1753489)],
quote90 1925 120683154698 9253583 202924386 1260898 0 0 [rt0,rt0,rt4,rt1,rt1,rt0,rt2,rt1,rt0,rt1,(185341064,1406573),rt3,rt0,rt0,rt0,rt1,rt2,rt0,rt1,(117269941,2294614),(50013030,5561895),rt4,rt1,rt804,rt805] [rt146,rt146,rt146,rt146,rt146,rt146,rt589,rt589,rt146,rt146,rt589,rt12,rt12,rt12,(129753440,2057426),rt12,rt12,rt12,rt3,rt12,(101460313,2674686),(147039407,1797384),(150300289,1760135),rt804,rt805],
quote90 11901 107394388773 4716813009 187417058 1389374 0 0 [rt3,rt9,rt12,rt2,rt1,rt2,rt0,rt3,rt0,rt2,rt12,rt3,rt3,rt0,rt6,rt2,rt3,rt3,rt3,(86227233,3168802),(41475627,6736999),rt1,rt1,(140974679,1888396),(150838857,1753983)] [rt590,rt590,rt590,rt590,rt590,rt590,(98213683,2768828),(98213683,2768828),(133352154,2003217),(133352154,2003217),(104480903,2589898),rt468,rt468,rt468,(107201216,2525018),rt468,rt468,rt468,(107201216,2525018),rt468,(84140674,3253927),(142539612,1864823),(142539612,1864823),(140974679,1888396),(150838857,1753983)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt0,rt2,rt4,rt3,rt2,rt1,rt65,rt1,rt0,rt59,rt4,rt102,rt1,rt1,rt14,rt2,rt103,rt2,rt144,rt78,rt14,rt1,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt3,rt2,rt1,rt2,rt1,rt2,rt0,rt65,rt0,rt308,rt59,rt1,rt102,rt2,rt3,rt14,rt0,rt103,rt2,rt144,rt78,rt4,rt107,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22]]
private theorem success : checkAll p_31_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227288001631808,35807171724956132,33820598830756668,46491839399971344,29493253534761012,41638065729202928,42916890713437064,49153059753769344⟩,⟨17227285051684584,30231659195524216,29295147472866296,39291842308455152,26304099546200192,35975502477890164,36666101239140368,43329824862579560⟩,⟨17227284730910098,26243074168879696,24015457342824808,32103530773745284,22378990254824360,30324166078663608,28622555303161964,35358140383822564⟩,⟨15721409569071292,24146357702964688,24015436095042264,30222562216446348,22378969007041816,28476429523011472,28622534055379420,33791704001002672⟩,⟨14063198199932894,23522462825520636,23093857150266464,29086440026192168,21630239122257284,27718132375580440,27570513287964000,32557499148004380⟩,⟨12024853978019924,23034612352276864,21329467996632376,28390922483500304,17397659202158754,26414765653307240,26204502953389420,31495937982517416⟩,⟨5882196111776836,19251210849530608,18671001263307104,26860542575143324,13944369554775704,24900719140656664,22507725700423216,29295080333655104⟩,⟨5882190397293316,16041395069805508,17422015513785682,24894283352223600,13670929687302180,22270167954504756,22507719985939696,27665476653617076⟩,⟨30747004116,10231336983208142,15114046387215602,23123701592468376,8817234741750525,19048540977954556,19658374854531936,25920505191666344⟩,⟨29897605748,8975961135502533,15114045537817234,22140920963284388,8817233892352157,17793165130248946,19658374005133568,25152144791699340⟩,⟨29620404606,8975960858301391,15114045260616092,22140920686083248,8817233615151015,17793164853047804,19658373727932424,25152144514498200⟩,⟨27882983332,7689199747615194,8124207875098366,21133569674381720,8659370238962039,16506403742361604,16783550231077076,24364574237744064⟩,⟨27781916376,7689199646548238,8124207774031410,15813379638663272,8247020501896096,16086536784401962,16371200494011132,24210716776516996⟩]
private theorem credit : claim92 p_31_9_8_0_0 mn introIndices startCap (flat92 51175892199098568) qs92 = true := by decide +kernel
private theorem amount : price p_31_9_8_0_0 lg 51175892199098568 ≤ 88795410076764476 := by decide +kernel
theorem cert : Cert p_31_9_8_0_0 vx1 88795410076764476 := approve _ lg mn tickets _ success 51175892199098568 qs92 credit amount
theorem total : totalFee p_31_9_8_0_0 88795410076764476 ≤ 92193742893585236 := by decide +kernel
end p_31_9_8_0_0_v
namespace p_31_9_9_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx11,
vx0,
![0,89713566794,506866379,1363705759],
vx0,
![0,0,10537626983,0],
![56239748734,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,326117195344,5526652637,672201566],
![16929621610831,447726725295,171108355643,0],
![761249467789,0,0,0],
![27398866614996,540512952546,0,0],
![26707074473190,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229168906,101591043920,15341267242,477363501]
  | some i => match i.val with
    | 1 => ![720380497282,55813530657,13372966658,223247452]
    | 3 => ![1292712203952,69030606346,23463908242,185776552]
    | 4 => ![1034508058282,70338039456,17633638694,202681892]
    | 5 => vx32
    | 7 => ![1515229168906,101591043920,15854077508,477363501]
    | 9 => ![1515229168906,101591043920,23178657878,477363501]
    | 10 => vx32
    | 12 => ![2415368660171,108633213898,25923924570,400893337]
    | 13 => ![1515229168906,101591043920,15341267242,477363501]
    | 15 => ![2200395112171,109363839692,22138076218,414967737]
    | 16 => ![2626283111171,120684053089,31759055470,387084657]
    | 17 => ![1890805430431,104551261732,18637000330,435236917]
    | 18 => vx32
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt2,rt0,rt0,(184737638,1411573),rt2,rt570,rt2,(181835083,1435620),rt734,rt2,(130201205,2050681),rt2,rt0,rt4,rt0,(118334054,2274176),rt4,(74292203,3699731),(30990423,9060209),rt1,(211141553,1214481),rt310,rt581] [rt40,rt40,rt40,rt40,rt40,rt40,rt180,rt180,rt40,rt40,rt180,rt58,rt58,rt58,rt582,rt58,rt58,rt58,rt582,rt58,(62869577,4398934),rt310,(139555854,1909768),rt310,rt581],
quote90 11901 69029824458 6461596858 245670603 1019435 170290519 1531785 [rt0,rt2,rt2,rt1,rt2,rt3,rt1,rt2,rt0,rt12,rt2,rt0,(175538006,1487790),rt3,rt9,rt0,rt2,(159538646,1654605),rt3,(101938618,2660817),(41470387,6737871),rt0,rt0,rt583,rt584] [rt97,rt97,rt97,rt97,rt97,rt97,rt336,rt336,rt3,rt97,rt336,rt105,rt105,rt105,rt585,rt105,rt105,rt105,rt585,rt105,(84130044,3254360),(143550334,1849598),(146467458,1805657),rt583,rt584],
quote90 11901 70337253539 6411294543 232021499 1096536 174590417 1495641 [rt0,rt0,rt0,rt0,rt2,(233710874,1086993),rt2,(141200307,1884997),rt1,rt0,(134195333,1990516),rt0,rt2,rt0,rt1,rt0,rt3,(140949432,1888776),rt1,(85965275,3179489),(36742412,7621432),rt1,(215556757,1189541),(140205156,1899988),(150312400,1759996)] [rt339,rt339,rt339,rt339,rt339,rt339,(91977743,2965018),(91977743,2965018),rt339,rt339,(91977743,2965018),rt469,rt469,rt469,rt12,rt469,rt469,rt469,rt12,rt469,(74538507,3686281),(141619287,1878686),(142474123,1865810),(140205156,1899988),(150312400,1759996)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt1,rt2,rt2,rt0,rt6,rt2,rt65,rt9,rt9,rt59,rt3,rt102,rt6,rt0,rt1,rt0,rt103,rt0,rt144,rt78,rt3,rt107,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt2,rt0,rt1,rt4,rt0,(182230701,1432342),rt735,rt574,rt0,rt308,rt59,rt1,rt102,rt2,rt0,rt0,rt0,rt103,rt0,(73694659,3732359),rt78,rt4,(210915539,1215758),rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,(139406468,1912019),rt24,rt22],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt2,rt0,rt1,rt0,(236828565,1069382),rt2,rt575,rt4,rt0,rt59,rt0,rt102,rt14,rt3,rt0,(231237474,1100965),rt103,rt4,(78691482,3487628),rt78,rt4,rt1,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,(144423304,1836448),rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt1,rt0,rt3,rt0,rt0,rt65,rt1,rt0,rt59,rt0,rt102,rt1,rt737,rt0,rt0,rt103,rt0,rt144,rt78,rt4,rt107,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 108632420905 4328442985 237834099 1063702 0 0 [rt0,rt0,rt1,rt2,rt2,rt9,rt0,(180027195,1450598),rt2,rt31,rt0,rt2,rt9,rt31,rt2,rt0,rt2,(177941555,1467877),rt9,(101283281,2679819),(46150977,6039840),rt0,rt0,(141734794,1876946),(151358878,1748042)] [rt3,rt3,rt3,rt3,rt3,rt3,(116831210,2303040),(116831210,2303040),rt3,(149115227,1773672),rt12,rt470,rt470,rt470,rt6,rt470,rt470,rt470,(119551523,2250794),rt470,(93625453,2907932),(145462028,1820802),(146303624,1808124),(141734794,1876946),(151358878,1748042)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt1,rt1,rt4,rt1,rt0,rt207,rt65,rt1,rt2,rt59,rt4,rt102,rt4,rt0,rt14,(178282131,1465055),rt103,rt2,rt144,rt78,rt1,rt1,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 109363049030 3850744056 203101545 1259898 0 0 [rt2,rt2,rt1,rt3,rt0,rt12,rt3,rt2,rt3,rt6,(155285460,1703189),rt2,(178757503,1461117),rt12,rt2,rt3,rt3,(162464702,1621180),rt0,(90911093,3001973),(42214599,6614281),rt0,(217427455,1178974),(141094820,1886586),(150921050,1753044)] [rt591,rt591,rt591,rt591,rt591,rt591,(106432957,2543341),(106432957,2543341),rt6,rt9,(106432957,2543341),rt471,rt471,rt471,(109153270,2478461),rt471,rt471,rt471,(109153270,2478461),rt471,(85639811,3192767),(143710577,1847184),(143710577,1847184),(141094820,1886586),(150921050,1753044)],
quote90 1925 120683154698 9253583 250671290 991188 0 0 [rt4,rt0,rt1,rt0,rt4,rt0,rt2,(220548937,1161341),rt0,rt3,(185341064,1406573),rt2,rt1,rt1,rt0,rt14,rt1,rt2,rt1,(117269941,2294614),(50013030,5561895),rt4,rt1,rt804,rt805] [rt146,rt146,rt146,rt146,rt146,rt146,rt589,rt589,rt146,rt146,rt589,rt12,rt12,rt12,(129753440,2057426),rt12,rt12,rt12,(129753440,2057426),rt12,(101460313,2674686),(147039407,1797384),(150300289,1760135),rt804,rt805],
quote90 11901 104550479463 4833051400 170981579 1525539 0 0 [rt3,rt6,rt6,rt3,rt0,rt0,rt0,rt12,rt0,rt0,rt6,rt1,rt9,rt1,rt6,rt0,rt3,rt9,rt6,(81319103,3369037),(36545706,7662248),rt0,rt1,(140173176,1900469),rt22] [rt592,rt592,rt592,rt592,rt592,rt592,(89600859,3047367),(89600859,3047367),(116730791,2304968),(116730791,2304968),(91458128,2983020),rt472,rt472,rt472,(94178441,2888773),rt472,rt472,rt472,(94178441,2888773),rt472,(74139454,3708072),(141312580,1883306),(141312580,1883306),(140173176,1900469),rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt0,rt0,(269144973,926257),rt1,rt0,rt207,rt65,rt4,rt2,rt59,rt4,rt102,rt4,rt737,rt4,rt2,rt103,rt1,rt144,rt78,rt4,rt107,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt1,rt3,rt1,rt2,rt1,rt0,rt1,rt65,rt2,rt308,rt59,rt0,rt102,rt4,rt3,rt4,rt0,rt103,rt0,rt144,rt78,rt1,rt1,rt24,rt22] [rt8,rt8,rt8,rt8,rt8,rt8,rt16,rt16,rt8,rt8,rt16,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt106,rt145,rt24,rt22]]
private theorem success : checkAll p_31_9_9_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨14595652180443594,33175535903767912,31188963009568444,43860203578783128,26861617713572792,39006429908014712,40285254892248856,46521423932581128⟩,⟨14595649230505078,27600023374344708,26663511651686792,36660206487275632,23672463725020680,33343866656710656,34034465417960860,40698189041400048⟩,⟨14595648615945330,23611438053914920,21383821227860044,29471894658780512,19747354139859588,27692529963698840,25990919188197188,32726504268857800⟩,⟨13089790594756770,21514738728650152,21383817120727736,27590943242131816,19747350032727280,25844810548696932,25990915081064880,31160085026688144⟩,⟨11431595786419550,20890860412007076,20462254736752920,26454837612678620,18998636708743732,25086529962066888,24938910874450440,29925896734490828⟩,⟨7804430653881278,20403030008724520,19333422045314524,25759340139947952,14766076858606400,23783183309754892,23572920609837060,28864355638965080⟩,⟨5087621457910296,16039223430196156,16039418307476540,24228959619312768,11257864090620938,22286489001873336,19876142744592652,26663497377824556⟩,⟨2997761922867340,13409815715885216,14853648439991740,22262703998303256,11039350333381820,19638588600584420,19876140632019344,25033897299696740⟩,⟨8946703804,9737998619730304,12482470384411794,20492125589664584,7795944788606108,17533934461632606,17026798851728126,23288929188862556⟩,⟨8300829144,8543152615202087,12482469738537134,19509345164004308,7795944142731448,16339088457104390,17026798205853466,22520568992419248⟩,⟨8023628746,8543152338001689,12482469461336736,19509344886803912,7795943865531050,16339088179903992,17026797928653068,22520568715218848⟩,⟨7408928740,7318435230681786,7717236615578728,18501994997823644,7638081612063347,15114371072584090,15355310818713334,21732999561185988⟩,⟨4612320120,7318432434073166,6836010780852491,14154438602605538,7274360996257840,14743133235884886,14110367164790214,21579139404417256⟩]
private theorem credit : claim92 p_31_9_9_0_0 mn introIndices startCap (flat92 48544256377896104) qs92 = true := by decide +kernel
private theorem amount : price p_31_9_9_0_0 lg 48544256377896104 ≤ 86163774255562298 := by decide +kernel
theorem cert : Cert p_31_9_9_0_0 vx1 86163774255562298 := approve _ lg mn tickets _ success 48544256377896104 qs92 credit amount
theorem total : totalFee p_31_9_9_0_0 86163774255562298 ≤ 89562107072383058 := by decide +kernel
end p_31_9_9_0_0_v
namespace p_3_1_0_0_0_v
private def lg : Ledger := ⟨vx1,vx5,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![118699013798,62830266473,0,455857278],
vx0,
![0,0,2950460109,0],
![0,148409715954,309761349,0],
vx0,
![4222319259482,0,28634797168,245531703],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,936671525067,0,0],
![30693495357378,0,231204716534,838988350],
![1028780999003,194740311484,0,0],
![26221388207316,0,0,0],
![25122010101851,91534654669,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1515229165972,101591169990,15341267199,477363124]
  | some i => match i.val with
    | 1 => ![720380497283,55813633076,13372966807,223247607]
    | 3 => ![1497571716299,71229680907,19493133621,195262327]
    | 4 => ![1113158567564,66741839328,16392474432,209104587]
    | 5 => vx20
    | 7 => ![1515229162174,101591169990,15854077713,477363124]
    | 9 => ![1515229192419,101591169990,23178658088,477363124]
    | 10 => vx20
    | 12 => ![2574969231106,114475162539,24012395904,419539152]
    | 13 => vx20
    | 15 => ![2227335633606,109808994919,21748411428,457700632]
    | 16 => ![2788805726193,123986984284,27954880624,411839112]
    | 17 => ![2133930706143,107235310068,20331684804,435421032]
    | 18 => vx20
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt2,rt1,rt0,(184737638,1411573),rt0,rt570,rt1,rt2,(120403619,2234429),rt0,rt4,rt0,rt2,rt0,rt3,rt4,rt1,(131416930,2032368),(108555601,2492715),rt1,(289297236,855426),(190146476,1366761),(181250739,1440461)] [rt40,rt40,rt40,rt40,rt40,rt40,(64362429,4293805),(64362429,4293805),(105329008,2569670),(105329008,2569670),(64362429,4293805),rt340,rt340,rt340,(223647145,1143840),rt340,rt340,rt340,(223647145,1143840),rt340,rt340,(190822739,1361158),(191213509,1357921),(190146476,1366761),(181250739,1440461)],
quote90 11901 71228763008 6376994410 202924386 1260898 177515647 1471406 [rt0,rt0,rt1,rt0,rt2,rt9,rt1,(154113470,1716577),rt0,rt9,rt0,rt31,rt1,rt3,rt2,rt0,rt0,rt1,rt2,(148184510,1784303),(122786747,2188659),rt4,rt1,(192460165,1347593),(182833613,1427347)] [rt593,rt593,rt593,rt593,rt593,rt593,(93681553,2905988),(93681553,2905988),(153309706,1725758),(153309706,1725758),(93681553,2905988),rt341,rt341,rt341,rt1,rt341,rt341,rt341,rt0,rt341,rt341,(195110651,1325634),(195405404,1323192),(192460165,1347593),(182833613,1427347)],
quote90 11901 66741057877 6549655370 215690397 1188786 162301667 1623042 [rt1,rt2,rt0,rt0,rt0,(219444624,1167579),rt1,(132581114,2014831),rt3,rt0,(148122616,1785010),rt3,rt2,rt0,rt0,rt2,rt3,rt0,rt1,(139689553,1907754),(115747760,2323848),(459595078,471936),(292426259,844428),(191315772,1357074),(182050694,1433833)] [rt594,rt594,rt594,rt594,rt594,rt594,(79179774,3464459),(79179774,3464459),(129577569,2060075),(129577569,2060075),(79179774,3464459),rt342,rt342,rt342,(238464490,1060141),rt342,rt342,rt342,(238464490,1060141),rt342,rt342,(193139046,1341968),(193281665,1340787),(191315772,1357074),(182050694,1433833)],
quote90 11901 101590214412 5076196826 140745501 1891848 0 0 [rt0,rt2,rt2,rt1,rt2,rt3,rt9,rt65,rt3,rt6,rt473,rt2,rt2,rt6,rt1,rt0,rt0,rt3,rt0,rt738,rt474,rt14,rt1,rt147,rt113] [rt8,rt8,rt8,rt8,rt8,rt8,rt108,rt108,rt189,rt189,rt108,rt28,rt28,rt28,rt1,rt28,rt28,rt28,rt2,rt28,rt28,rt219,rt219,rt147,rt113],
quote90 11901 101590214412 4952374668 145450183 1820980 0 0 [rt0,rt0,rt2,rt4,rt2,(182230701,1432342),rt735,rt574,rt0,rt0,rt473,rt1,rt1,rt1,rt3,rt0,rt0,rt1,rt0,(130819386,2041369),rt474,(454322095,481865),(289071222,856220),rt147,rt113] [rt8,rt8,rt8,rt8,rt8,rt8,rt108,rt108,rt189,rt189,rt108,rt28,rt28,rt28,rt475,rt28,rt28,rt28,rt475,rt28,rt28,rt219,(191064123,1359159),rt147,rt113],
quote90 11901 101590214412 5046850665 203386464 1258288 0 0 [rt2,rt1,rt1,rt0,rt2,rt1,rt0,rt575,rt4,rt0,rt473,rt1,rt4,rt1,rt1,rt2,rt4,rt4,rt1,(150886729,1753436),rt474,rt14,(296661460,829542),rt147,rt113] [rt8,rt8,rt8,rt8,rt8,rt8,rt108,rt108,rt189,rt189,rt108,rt28,rt28,rt28,rt475,rt28,rt28,rt28,rt475,rt28,rt28,rt219,(196080959,1317595),rt147,rt113],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt0,rt0,rt2,rt0,rt576,rt1,rt65,rt4,rt0,rt473,rt2,rt1,rt1,rt1,rt0,rt1,rt4,rt0,rt738,rt474,rt4,rt1,rt147,rt113] [rt8,rt8,rt8,rt8,rt8,rt8,rt108,rt108,rt189,rt189,rt108,rt28,rt28,rt28,rt475,rt28,rt28,rt28,rt1,rt28,rt28,rt219,rt219,rt147,rt113],
quote90 11901 114474223527 4072253974 220297140 1162764 0 0 [rt2,rt0,rt0,rt1,rt3,rt2,rt2,(166752691,1572198),rt0,rt2,rt2,rt6,rt6,rt6,rt6,rt0,rt1,rt2,rt6,(153170943,1727343),(126638604,2114681),rt1,rt4,(193086397,1342404),(183262040,1423798)] [rt595,rt595,rt595,rt595,rt595,rt595,(101617180,2670137),(101617180,2670137),rt3,(166296347,1577411),(101617180,2670137),rt343,rt343,rt343,rt2,rt343,rt343,rt343,rt1,rt343,rt343,(194296526,1332379),(196652012,1312864),(193086397,1342404),(183262040,1423798)],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt4,rt2,rt4,(225606828,1132771),rt2,rt207,rt65,rt2,rt2,rt473,rt1,rt4,rt1,rt0,rt14,rt0,rt1,rt1,rt738,rt474,rt4,(288539812,858088),rt147,rt113] [rt8,rt8,rt8,rt8,rt8,rt8,rt108,rt108,rt189,rt189,rt108,rt28,rt28,rt28,rt1,rt28,rt28,rt28,rt1,rt28,rt28,rt219,rt219,rt147,rt113],
quote90 11901 109808151479 3829484477 199526635 1289048 0 0 [rt2,rt2,rt0,rt0,rt4,rt0,rt2,(151030572,1751793),rt9,rt3,rt2,rt0,rt3,rt12,rt1,rt2,rt0,rt1,rt1,(146968244,1798197),(120273087,2236936),rt4,rt4,rt147,rt113] [rt596,rt596,rt596,rt596,rt596,rt596,(88502890,3085407),(88502890,3085407),(144834833,1830249),(144834833,1830249),(88502890,3085407),rt344,rt344,rt344,rt0,rt344,rt344,rt344,rt2,rt344,rt344,(192998674,1343131),(195101338,1325711),rt147,rt113],
quote90 0 123986039673 0 250671290 991188 0 0 [rt4,rt0,rt1,rt0,rt1,rt0,rt3,(194131057,1333750),rt1,rt2,rt1,rt3,rt4,rt1,rt1,rt2,rt0,rt4,rt0,(163972271,1603959),(130554162,2045364),rt4,(301610914,812146),(193722986,1337130),(183697552,1420189)] [rt0,rt0,rt0,rt0,rt0,rt0,(109684045,2465802),(109684045,2465802),(179497758,1454984),(179497758,1454984),(109684045,2465802),rt345,rt345,rt345,rt4,rt345,rt345,rt345,rt4,rt345,rt345,(196942205,1310460),(199352344,1290492),(193722986,1337130),(183697552,1420189)],
quote90 11901 107234518354 4723347352 186529149 1396730 0 0 [rt3,rt3,rt12,rt0,rt0,rt3,rt0,rt6,rt0,rt0,rt6,rt2,rt0,rt1,rt3,rt0,rt6,rt3,rt6,(143086803,1856580),(118562747,2269784),rt0,rt4,(191773431,1353282),rt113] [rt597,rt597,rt597,rt597,rt597,rt597,(84979234,3219716),(84979234,3219716),(139068375,1917111),(139068375,1917111),(84979234,3219716),rt346,rt346,rt346,rt1,rt346,rt346,rt346,rt1,rt346,rt346,(191773431,1353282),(194130977,1333750),(191773431,1353282),rt113],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt0,rt2,rt0,rt1,rt2,rt0,rt207,rt65,rt2,rt0,rt473,rt4,rt1,rt1,rt4,rt14,rt1,rt4,rt1,rt738,rt474,rt4,rt4,rt147,rt113] [rt8,rt8,rt8,rt8,rt8,rt8,rt108,rt108,rt189,rt189,rt108,rt28,rt28,rt28,rt1,rt28,rt28,rt28,rt475,rt28,rt28,rt219,rt219,rt147,rt113],
quote90 11901 101590214412 5208874427 140745501 1891848 0 0 [rt2,rt3,rt0,rt0,rt1,rt0,rt207,rt65,rt3,(187162448,1391483),rt473,rt0,rt14,rt1,rt0,rt3,rt1,rt14,rt2,rt738,rt474,rt4,rt4,rt147,rt113] [rt8,rt8,rt8,rt8,rt8,rt8,rt108,rt108,rt189,rt189,rt108,rt28,rt28,rt28,rt0,rt28,rt28,rt28,rt475,rt28,rt28,rt219,rt219,rt147,rt113]]
private theorem success : checkAll p_3_1_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17227271729442742,35807155452767060,33820582558567596,46491823127782272,29493237262571940,41638049457013856,42916874441247992,49153043481580272⟩,⟨17227252018042582,30231626161882208,29295114439224292,39291809274813144,26304066512558184,35975469444248156,36666068205498360,43329791828937552⟩,⟨17227251868592818,26243041306562412,24015424480507528,32103497911428004,22378957392507080,30324133216346324,28622522440844680,35358107521505280⟩,⟨15721386275918714,24146334409812104,24015412801889684,30222538923293772,22378945713889236,28476406229858888,28622510762226836,33791680707850088⟩,⟨14063184011321118,23522448636908644,23093842961654476,29086425837580184,21630224933645276,27718118186968448,27570499099351996,32557484959392376⟩,⟨12024848816180146,23034607190437016,21329462834792468,28390917321660452,17397654040318898,26414760491467376,26204497791549552,31495932820677544⟩,⟨7719188751699286,18670790723985108,18670985601265556,26860526913101792,13670919739744154,24987095250878852,22507710038381672,29295064671613560⟩,⟨4680906119067668,16041382194920104,17722320489735336,24894270477338200,13670916812416770,22270155079619360,22507707111054288,27665463778731668⟩,⟨19650620924,10231325886824950,15114035290832410,23123690496085184,8726114008476449,19078651843155692,19658363758148740,25920494095283152⟩,⟨16667353740,8975947905250525,15114032307565226,22140907733032380,8726111025209265,17808398818823568,19658360774881556,25152131561447332⟩,⟨16532372831,8975947770269616,15114032172584316,22140907598051472,8726110890228356,17808398683842660,19658360639900648,25152131426466424⟩,⟨15209910752,7689187074542614,8124195202025786,21133557001309140,8659357565889459,16506391069289022,16783537558004496,24364561564671484⟩,⟨15109307348,7689186973939210,8124195101422382,15813366966054244,8247007829287068,16086524111792930,16371187821402104,24210704103907968⟩]
private theorem credit : claim92 p_3_1_0_0_0 mn introIndices startCap (flat92 51175896639306840) qs92 = true := by decide +kernel
private theorem amount : price p_3_1_0_0_0 lg 51175896639306840 ≤ 118749387891652326 := by decide +kernel
theorem cert : Cert p_3_1_0_0_0 vx1 118749387891652326 := approve _ lg mn tickets _ success 51175896639306840 qs92 credit amount
theorem total : totalFee p_3_1_0_0_0 118749387891652326 ≤ 122147846239505902 := by decide +kernel
end p_3_1_0_0_0_v
namespace p_9_0_0_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx15,
vx0,
![0,133034571072,157282875,709000306],
![0,0,22654848458,0],
vx0,
![1601678042976,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1269787157750,189053135926,0],
![75340474148420,0,0,1155290791],
vx0,
vx0,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![720380439629,55813535033,13372966673,223247532]
    | 3 => ![1423272071353,71606508849,20933277115,147577412]
    | 4 => ![1061133623149,69070655199,17213465819,179377452]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![2371143485213,116040237048,23670233604,386274374]
    | 10 => vx3
    | 12 => ![2914773633029,122272398879,27612854957,310808134]
    | 13 => vx3
    | 15 => ![2687032839305,119397469743,22529224850,351233859]
    | 16 => ![3324723215317,129010913148,29079447135,276410319]
    | 17 => ![2560923637991,117805485057,21233857100,716920059]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt2,rt2,rt0,rt1,rt739,rt0,rt1,rt740,rt1,rt14,rt2,rt2,rt0,rt2,rt4,rt1,(121995677,2203852),(79985195,3426242),rt4,(242053362,1039868),rt806,rt807] [rt67,rt67,rt67,rt67,rt67,rt67,rt112,rt112,rt293,rt293,rt112,rt190,rt190,rt190,rt808,rt190,rt190,rt190,rt808,rt190,(99267146,2738281),rt809,rt809,rt806,rt807],
quote90 11901 71605725690 6362491064 250671290 991188 178752540 1461158 [rt0,rt1,rt3,rt2,rt0,rt1,rt1,rt1,rt1,rt6,rt3,rt9,rt0,rt12,rt3,rt2,rt0,rt1,rt3,(142708856,1862274),(92855841,2934596),rt2,(249887881,995613),rt810,rt811] [rt220,rt220,rt220,rt220,rt220,rt220,rt598,rt598,(167262808,1566371),(167262808,1566371),rt598,rt148,rt148,rt148,rt3,rt148,rt148,rt148,rt0,rt148,rt148,rt812,rt812,rt810,rt811],
quote90 11901 69069869986 6460056138 202924386 1260898 170430296 1530189 [rt1,rt0,rt3,rt1,rt1,rt1,rt1,(177477791,1471719),rt0,rt2,rt0,rt1,rt0,rt2,rt0,rt0,rt2,rt0,rt4,(132517592,2015788),(86224726,3168904),rt14,(246033154,1017387),rt813,rt814] [rt221,rt221,rt221,rt221,rt221,rt221,rt599,rt599,rt815,rt815,rt599,rt149,rt149,rt149,rt816,rt149,rt149,rt149,rt816,rt149,rt149,rt817,rt817,rt813,rt814],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt1,rt2,rt2,rt0,rt0,rt76,rt9,rt69,rt9,rt3,rt3,rt9,rt0,rt3,rt1,rt0,rt2,rt1,rt1,rt222,rt223,rt1,rt282,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt0,rt1,rt1,rt0,rt76,rt1,rt69,rt2,rt1,rt80,rt0,rt4,rt4,rt0,rt0,rt2,rt4,rt0,rt222,rt223,rt4,rt282,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 116039453354 4468892763 217158036 1180496 0 0 [rt2,rt0,rt0,rt3,rt0,rt4,rt2,(189547329,1371725),rt4,rt2,(201090907,1276088),rt1,rt1,rt4,rt1,rt1,rt4,rt4,rt14,(137279273,1944061),(81504727,3361464),rt14,rt1,rt818,rt819] [rt224,rt224,rt224,rt224,rt224,rt224,rt600,rt600,rt820,rt820,rt600,rt150,rt150,rt150,rt821,rt150,rt150,rt150,rt821,rt150,rt150,rt822,rt822,rt818,rt819],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt2,rt2,rt2,rt0,rt76,rt1,rt69,rt4,rt0,rt80,rt2,rt1,rt1,rt4,rt0,rt0,rt4,rt0,rt222,rt223,rt4,rt282,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 122271578055 3730305319 250671290 991188 0 0 [rt2,rt1,rt0,rt0,rt3,rt2,rt1,rt0,rt0,rt2,rt1,rt6,rt0,rt9,rt9,rt0,rt2,rt2,rt2,(148080974,1785486),(91459135,2982985),rt2,(251919822,986799),(166508476,1574988),(163615560,1608034)] [rt601,rt601,rt601,rt601,rt601,rt601,(128002425,2088488),(128002425,2088488),(163585397,1608378),rt3,(128002425,2088488),rt347,rt347,rt347,(188424865,1381024),rt347,rt347,rt347,rt2,rt347,rt347,(166508574,1574987),(166508574,1574987),(166508476,1574988),(163615560,1608034)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt4,rt1,rt4,rt0,rt76,rt4,rt69,rt0,rt2,rt80,rt4,rt4,rt2,rt0,rt1,rt3,rt4,rt0,rt222,rt223,rt4,rt282,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 119396655483 3371505514 206690064 1239627 0 0 [rt1,rt2,rt0,rt2,rt2,rt0,rt2,(181623655,1437371),rt2,rt3,rt2,rt2,rt1,rt3,rt0,rt9,rt2,rt1,rt2,(134153221,1991150),(87288975,3127464),rt3,(246651812,1013893),(163026537,1614762),rt63] [rt602,rt602,rt602,rt602,rt602,rt602,(119411026,2253492),(119411026,2253492),(152605703,1733800),rt3,(119411026,2253492),rt348,rt348,rt348,(179833467,1452203),rt348,rt348,rt348,rt3,rt348,rt348,(163026636,1614761),(163026636,1614761),(163026537,1614762),rt63],
quote90 0 129010125799 0 202924386 1260898 0 0 [rt4,rt0,rt4,rt0,rt14,rt0,rt4,(227111308,1124272),rt2,rt1,rt1,rt0,rt4,rt0,rt2,rt0,rt1,rt4,rt2,(152099035,1739587),(98965716,2747022),rt1,rt1,rt823,rt824] [rt225,rt225,rt225,rt225,rt225,rt225,rt603,rt603,rt825,rt825,rt603,rt151,rt151,rt151,rt1,rt151,rt151,rt151,(203889985,1255444),rt151,rt151,rt826,rt826,rt823,rt824],
quote90 11901 117804695859 4291315143 194805958 1328158 0 0 [rt0,rt9,rt6,rt2,rt4,rt1,rt2,rt2,rt2,rt1,rt9,rt2,rt3,rt3,rt12,rt0,rt6,rt6,rt9,(130604269,2044609),(84979790,3219694),rt1,(245309462,1021475),(162139299,1624897),(162894888,1616266)] [rt604,rt604,rt604,rt604,rt604,rt604,(114653625,2347276),(114653625,2347276),(146525808,1804778),(146525808,1804778),(114653625,2347276),rt349,rt349,rt349,(175076065,1491617),rt349,rt349,rt349,(175076065,1491617),rt349,rt349,(142512470,1865232),rt2,(162139299,1624897),(162894888,1616266)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt3,rt1,rt4,rt0,rt76,rt4,rt69,rt0,rt0,rt0,rt1,rt1,rt14,rt4,rt14,rt0,rt4,rt2,rt222,rt223,rt1,rt282,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt1,rt0,rt3,rt76,rt1,rt69,rt1,rt1,rt80,rt2,rt4,rt2,rt1,rt0,rt1,rt4,rt0,rt222,rt223,rt14,rt282,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63]]
private theorem success : checkAll p_9_0_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686133146135136,44266016869459456,42279443975259992,54950684544474664,37952098679264336,50096910873706248,51375735857940392,57611904898272672⟩,⟨25686132567003064,38690506710842696,37753994988184776,47750689823773624,34762947061518672,44434349993208640,45124948754458848,51788672377898032⟩,⟨24829674055610608,32620212037659420,32474305078917768,40562378509838248,30837837990917320,38783013814756568,37081403039254928,43816988119915520⟩,⟨19794147974635896,30808457240666204,32474303301005672,38681429422409760,29666562946970612,36935296728974880,37081401261342832,42250571206966080⟩,⟨18182129300343152,30021719144604796,31065395433714856,37325134616924544,28147041761063756,35959358267893148,35829757338727412,40992025290824600⟩,⟨15392590022120820,29053847137421476,29454987002082048,36412207517923224,23501322318455584,33557592860170052,34175259941368876,39856437359525872⟩,⟨11838301131092576,24664037495504216,25437156674297440,34309816218555612,19129637699174240,31638832323846696,29787112815123892,37175129903392880⟩,⟨8953645066378203,21584663827737904,24329931578224152,32179549572877428,19129636631721212,28584612779038420,29787111747670864,35401315875353124⟩,⟨4998195948,11384857333188446,21254673831112392,30060571979106956,15191616283251638,22523922296199636,26424665808848760,33273089651301332⟩,⟨4853040328,9987942791101232,21254673685956772,28980093533583904,15191616138096018,21624252701602544,26424665663693140,32432792102163808⟩,⟨4587274352,9987942525335256,21254673420190796,28980093267817928,15191615872330042,21624252435836568,26424665397927164,32432791836397832⟩,⟨2826677664,8556103507883683,11271641525944676,27872601249344624,11971532980837928,20702089489562368,23243171680104940,31571485236719680⟩,⟨2724161244,8556103405367263,11271641423428256,19827742104634276,11401460013837684,20123709102204104,22673098713104696,31395347801471116⟩]
private theorem credit : claim92 p_9_0_0_0_0 mn introIndices startCap (flat92 59634737802739072) qs92 = true := by decide +kernel
private theorem amount : price p_9_0_0_0_0 lg 59634737802739072 ≤ 112114241910509847 := by decide +kernel
theorem cert : Cert p_9_0_0_0_0 vx1 112114241910509847 := approve _ lg mn tickets _ success 59634737802739072 qs92 credit amount
theorem total : totalFee p_9_0_0_0_0 112114241910509847 ≤ 115550641412628323 := by decide +kernel
end p_9_0_0_0_0_v
namespace p_9_1_1_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx15,
vx0,
![0,0,157282875,709000306],
![0,0,22654848458,0],
vx0,
![1601678042976,133034571072,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,829795341,189053135926,0],
![26942368153916,876761293059,0,1155290791],
![48398105994505,230402344636,0,0],
vx0,
![0,161793724715,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx3
  | some i => match i.val with
    | 1 => ![720380439628,55813535033,13372966673,223247532]
    | 3 => ![1423272071353,71606508849,20933277115,147577412]
    | 4 => ![1061133623149,69070655199,17213465819,179377452]
    | 5 => vx3
    | 7 => vx3
    | 9 => ![2371143485213,116040414252,23670233604,386274374]
    | 10 => vx3
    | 12 => ![2914786106117,122272574210,27323178353,310806658]
    | 13 => vx3
    | 15 => ![2678491601316,119289624129,22652766575,349823499]
    | 16 => ![3324723215316,129010913148,29079447135,276410319]
    | 17 => ![2555722943316,116910044778,20182581275,378039459]
    | 18 => vx3
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt0,rt2,rt1,rt0,rt1,rt739,rt0,rt0,rt740,rt2,rt4,rt3,rt0,rt0,rt1,rt1,rt0,(121995677,2203852),(79985195,3426242),rt4,(242053362,1039868),rt806,rt807] [rt67,rt67,rt67,rt67,rt67,rt67,rt112,rt112,rt293,rt293,rt112,rt190,rt190,rt190,rt808,rt190,rt190,rt190,rt808,rt190,(99267146,2738281),rt809,rt809,rt806,rt807],
quote90 11901 71605725690 6362491064 202924386 1260898 178752540 1461158 [rt0,rt0,rt1,rt1,rt0,rt1,rt1,rt1,rt0,rt6,rt1,rt6,rt2,rt12,rt9,rt2,rt1,rt0,rt3,(142708856,1862274),(92855841,2934596),rt3,(249887881,995613),rt810,rt811] [rt220,rt220,rt220,rt220,rt220,rt220,rt598,rt598,rt3,rt2,rt598,rt148,rt148,rt148,rt0,rt148,rt148,rt148,(191302369,1357185),rt148,rt148,rt812,rt812,rt810,rt811],
quote90 11901 69069869986 6460056138 202924386 1260898 170430296 1530189 [rt0,rt0,rt1,rt0,rt2,rt2,rt0,(177477791,1471719),rt1,rt2,rt2,rt0,rt1,rt3,rt1,rt0,rt2,rt1,rt4,(132517592,2015788),(86224726,3168904),rt1,(246033154,1017387),rt813,rt814] [rt221,rt221,rt221,rt221,rt221,rt221,rt599,rt599,rt815,rt815,rt599,rt149,rt149,rt149,rt816,rt149,rt149,rt149,rt816,rt149,rt149,rt817,rt817,rt813,rt814],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt2,rt1,rt1,rt0,rt0,rt76,rt12,rt3,rt2,rt2,rt80,rt0,rt1,rt9,rt0,rt0,rt3,rt0,rt1,rt222,rt223,rt2,rt1,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt2,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt1,rt0,rt2,rt4,rt1,rt76,rt741,rt69,rt0,rt0,rt80,rt1,rt4,rt0,rt0,rt0,rt2,rt4,rt0,rt222,rt223,rt4,rt1,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 116039453354 4468892763 217158036 1180496 0 0 [rt2,rt2,rt0,rt1,rt1,rt1,rt0,(189547329,1371725),rt4,rt0,(201090907,1276088),rt3,rt1,rt0,rt0,rt0,rt1,(320456170,745909),rt0,(137279273,1944061),(81504727,3361464),rt0,(247834204,1007214),rt818,rt819] [rt224,rt224,rt224,rt224,rt224,rt224,rt600,rt600,rt820,rt820,rt600,rt150,rt150,rt150,rt821,rt150,rt150,rt150,rt821,rt150,rt150,rt822,rt822,rt818,rt819],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt0,rt1,rt0,rt1,rt76,rt1,rt69,rt4,rt1,rt0,rt1,rt1,rt4,rt4,rt0,rt0,rt4,rt0,rt222,rt223,rt4,rt282,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 122271735335 3730298421 250671290 991188 0 0 [rt0,rt0,rt0,rt3,rt2,rt2,rt0,rt1,rt3,rt3,rt3,rt3,rt9,rt3,rt6,rt2,rt0,rt2,rt2,(147287341,1794552),(91459364,2982977),rt1,rt4,(166310067,1577254),(163615585,1608033)] [rt605,rt605,rt605,rt605,rt605,rt605,(128002895,2088479),(128002895,2088479),(163585997,1608371),(163585997,1608371),(128002895,2088479),rt350,rt350,rt350,rt2,rt350,rt350,rt350,(188425335,1381021),rt350,rt350,(166310166,1577253),(166310166,1577253),(166310067,1577254),(163615585,1608033)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt0,rt4,rt0,rt76,rt741,rt69,rt0,rt0,rt80,rt1,rt4,rt0,rt1,rt14,rt0,rt4,rt0,rt222,rt223,rt4,rt1,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 119288831539 3376655546 202924386 1260898 0 0 [rt1,rt1,rt0,rt0,rt0,rt1,rt6,(182481583,1430264),rt31,rt6,rt2,rt0,rt1,rt2,rt0,rt12,rt3,rt3,rt1,(134491691,1986052),(87132573,3132882),rt0,rt0,(163111155,1613796),(163134334,1613531)] [rt3,rt3,rt3,rt3,rt3,rt3,(119088806,2259681),(119088806,2259681),rt2,rt2,(119088806,2259681),rt351,rt351,rt351,rt2,rt351,rt351,rt351,(179511246,1454872),rt351,rt351,(163111254,1613794),(163111254,1613794),(163111155,1613796),(163134334,1613531)],
quote90 0 129010125799 0 250671290 991188 0 0 [rt4,rt0,rt14,rt1,rt4,rt2,rt4,(227111308,1124272),rt0,rt0,rt1,rt0,rt1,rt2,rt0,rt1,rt2,rt4,rt2,(152099035,1739587),(98965716,2747022),rt4,rt4,rt823,rt824] [rt225,rt225,rt225,rt225,rt225,rt225,rt603,rt603,rt825,rt825,rt603,rt151,rt151,rt151,(203889985,1255444),rt151,rt151,rt151,rt1,rt151,rt151,rt826,rt826,rt823,rt824],
quote90 11901 116909246400 4327914624 185161224 1408063 0 0 [rt6,rt3,rt12,rt0,rt1,rt0,rt1,(165327519,1588478),rt2,rt0,rt6,rt0,rt3,rt1,rt6,rt0,rt6,rt6,rt2,(127724060,2093834),(84884557,3223579),rt1,(244220057,1027629),(161419247,1633122),(162884296,1616387)] [rt606,rt606,rt606,rt606,rt606,rt606,(114457425,2351955),(114457425,2351955),(146124592,1810821),(146275066,1808555),(114457425,2351955),rt476,rt476,rt476,(174879865,1493243),rt476,rt476,rt476,(174879865,1493243),rt476,(105347592,2569227),(161419346,1633121),(161419346,1633121),(161419247,1633122),(162884296,1616387)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt1,rt4,rt2,rt76,rt741,rt69,rt2,rt0,rt80,rt1,rt1,rt4,rt1,rt4,rt2,rt1,rt1,rt222,rt223,rt1,rt282,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt2,rt2,rt0,rt2,rt1,rt76,rt0,rt69,rt0,rt1,rt80,rt0,rt4,rt0,rt0,rt2,rt1,rt4,rt1,rt222,rt223,rt4,rt282,rt70,rt63] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt18,rt18,rt18,rt104,rt18,rt18,rt18,rt104,rt18,rt18,rt71,rt71,rt70,rt63]]
private theorem success : checkAll p_9_1_1_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨20463751501678368,39043635225002688,37057062330803224,49728302900017904,32729717034807572,44874529229249488,46153354213483624,52389523253815904⟩,⟨20463750922546304,33468125066385936,32531613343728016,42528308179316872,29540565417061908,39211968348751880,39902567110002088,46566290733441280⟩,⟨19607292411153844,27397830393202656,27251923434461016,35339996865381488,25615456346460568,33560632170299812,31859021394798168,38594606475458768⟩,⟨14571766330179150,25586075596209460,27251921656548936,33459047777953016,24444181302513864,31712915084518140,31859019616886088,37028189562509344⟩,⟨12959747655886424,24799337500148052,25843013789258128,32102752972467800,22924660116607024,30736976623436412,30607375694270676,35769643646367880⟩,⟨10170206778575030,23831463893875860,24232603758536232,31189824274377396,18278939074909776,28335209616624164,28952876697823068,34634054115980036⟩,⟨6615917887546739,19441654251959128,20214773430751628,29087432975009840,13907254455628426,26416449080300860,24564729571578076,31952746659847044⟩,⟨3623158462378249,16362281496766694,19134575315509444,26957167241905700,13907254300749454,23362230448066460,24564729416699104,30178933544381348⟩,⟨5049591132,10574377977490498,16032291500140636,24838189648135332,10021674282199032,20680676531397780,21202283477877000,28050707320329556⟩,⟨4683643856,9276908540635324,16032291134193360,23757710981820608,10021673916251756,19372823128739000,21202283111929724,27210409550400376⟩,⟨4417878496,9276908274869964,16032290868428000,23757710716055248,10021673650486396,19372822862973640,21202282846164364,27210409284635016⟩,⟨3219543384,7947001278854258,9294459805724576,22650219259843508,9910818415179942,18032272302009240,19205275001361136,26349103247218448⟩,⟨2015136472,7947000074447346,8620946628716160,16567944688027034,9438873630028434,17552020096499708,18059818243608120,26172964710079396⟩]
private theorem credit : claim92 p_9_1_1_0_0 mn introIndices startCap (flat92 54412356158268064) qs92 = true := by decide +kernel
private theorem amount : price p_9_1_1_0_0 lg 54412356158268064 ≤ 106891860266045930 := by decide +kernel
theorem cert : Cert p_9_1_1_0_0 vx1 106891860266045930 := approve _ lg mn tickets _ success 54412356158268064 qs92 credit amount
theorem total : totalFee p_9_1_1_0_0 106891860266045930 ≤ 110290318613899506 := by decide +kernel
end p_9_1_1_0_0_v
namespace p_9_8_8_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx15,
vx0,
![0,0,157282875,0],
![0,76886018778,17195399998,0],
vx0,
![0,0,0,903306918],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,142995916052,10838578145,218244938],
![25565494164602,726683479330,154250998542,1116630275],
![0,0,0,2174],
![45229006601795,456256314663,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx33
  | some i => match i.val with
    | 1 => ![720380439628,55813533913,13372966688,223247898]
    | 3 => ![1369050869797,70906877263,21984242054,149498331]
    | 4 => ![1109525541121,66904467106,16449806636,176900944]
    | 5 => vx33
    | 7 => vx34
    | 9 => ![2266483736033,121020914618,23807943756,406010626]
    | 10 => vx33
    | 12 => ![2997964780913,131168106204,27190170634,300899910]
    | 13 => vx34
    | 15 => ![2564371480086,125538742424,24303378731,356279102]
    | 16 => ![3047938659316,150233844899,35558149228,294948022]
    | 17 => ![2522315303316,122733912174,22765551296,362665426]
    | 18 => vx34
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt0,rt2,rt0,rt0,rt739,rt3,rt2,rt740,rt2,rt1,rt1,rt2,rt2,rt2,rt2,rt2,(107038284,2528904),(50656879,5491015),rt0,(211563199,1212100),rt827,rt828] [rt67,rt67,rt67,rt67,rt67,rt67,rt112,rt112,rt293,rt293,rt112,rt191,rt191,rt191,rt112,rt191,rt191,rt191,rt112,rt191,(102766474,2636811),rt829,rt829,rt827,rt828],
quote90 11901 70906084225 6389409225 250671290 991188 176456870 1480177 [rt0,rt2,rt0,rt1,rt1,rt0,rt2,rt0,rt1,rt6,rt0,rt2,rt1,rt12,rt6,rt0,rt3,rt1,rt9,(130630819,2044209),(62534680,4422518),rt1,rt0,rt830,rt831] [rt226,rt226,rt226,rt226,rt226,rt226,rt294,rt294,rt832,rt832,rt294,rt192,rt192,rt192,rt294,rt192,rt192,rt192,rt294,rt192,(126862702,2110377),rt833,rt833,rt830,rt831],
quote90 11901 66903684524 6543398436 202924386 1260898 162869309 1616558 [rt2,rt2,rt3,rt2,rt0,rt2,rt0,(172174599,1515655),rt2,rt2,rt0,rt0,rt0,rt1,rt0,rt1,rt0,rt2,rt14,(115467981,2329222),(57782513,4797052),rt4,(214751634,1194089),rt834,rt835] [rt114,rt114,rt114,rt114,rt114,rt114,rt208,rt208,rt607,rt607,rt208,rt193,rt193,rt193,rt208,rt193,rt193,rt193,rt208,rt193,(117222089,2295533),rt836,rt836,rt834,rt835],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt3,rt0,rt0,rt3,rt2,rt9,rt3,rt9,rt2,rt0,rt2,rt352,rt2,rt1,rt3,rt0,rt0,rt1,rt227,rt228,rt0,rt107,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt1,rt0,rt0,rt0,rt2,rt76,rt4,rt69,rt2,rt0,rt80,rt0,rt352,rt1,rt0,rt3,rt0,(188809886,1377835),rt0,rt227,rt228,rt1,rt1,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 121019972268 4269676024 218421433 1173359 0 0 [rt1,rt1,rt2,rt2,rt1,rt4,rt1,(190503649,1363802),rt14,rt0,(193704898,1337280),rt0,(217426996,1178977),rt4,rt1,rt1,rt4,rt0,rt4,(122699168,2190341),(50259986,5533911),rt1,rt1,rt837,rt838] [rt230,rt230,rt230,rt230,rt230,rt230,rt295,rt295,rt839,rt839,rt295,rt12,rt12,rt12,rt295,rt12,rt12,rt12,rt295,rt12,(101961307,2660159),rt840,rt840,rt837,rt838],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt1,rt0,rt0,rt76,rt1,rt69,rt4,rt1,rt80,rt2,rt352,rt1,rt14,rt0,rt1,rt0,rt4,rt227,rt228,rt1,rt107,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 131167305056 3340188149 202924386 1260898 0 0 [rt0,rt1,rt2,rt2,rt1,rt4,rt2,rt2,rt2,rt3,rt2,rt6,rt3,rt2,rt6,rt2,rt0,rt2,rt6,(131965543,2024104),(63654131,4343685),rt0,rt0,(146066221,1811700),(151264317,1749122)] [rt608,rt608,rt608,rt608,rt608,rt608,rt742,rt742,(167596155,1562563),rt2,rt742,rt477,rt477,rt477,rt742,rt477,rt477,rt477,rt742,rt477,rt3,(146066320,1811699),(146066320,1811699),(146066221,1811700),(151264317,1749122)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt4,rt0,rt1,rt2,rt76,rt4,rt69,rt0,rt2,rt80,rt4,rt1,rt0,rt0,rt4,rt2,rt3,rt2,rt227,rt228,rt4,rt1,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 125537958449 3078176382 222966708 1147684 0 0 [rt3,rt1,rt2,rt0,rt2,rt2,rt9,(193944170,1335298),rt0,rt12,rt2,rt1,rt0,rt6,rt0,rt6,rt2,rt2,rt1,(124056524,2164272),(55714607,4979536),rt0,(218000150,1175739),rt841,rt842] [rt231,rt231,rt231,rt231,rt231,rt231,rt296,rt296,rt843,rt843,rt296,rt194,rt194,rt194,rt296,rt194,rt194,rt194,rt296,rt194,(113026974,2386072),rt844,rt844,rt841,rt842],
quote90 0 150233047101 0 250671290 991188 0 0 [rt4,rt0,rt4,rt0,rt4,rt0,rt1,rt1,rt1,rt2,(248853431,1001456),rt0,rt1,rt2,rt2,rt3,rt1,rt0,rt2,(154891512,1707689),(64569199,4279244),rt1,rt1,(151797713,1743029),(151366097,1747960)] [rt2,rt2,rt2,rt2,rt2,rt2,rt743,rt743,(170005454,1535042),(170005454,1535042),rt743,rt478,rt478,rt478,rt743,rt478,rt478,rt478,rt743,rt478,(130990086,2038798),(151797812,1743028),(151797812,1743028),(151797713,1743029),(151366097,1747960)],
quote90 11901 122733115211 4089877097 202924386 1260898 0 0 [rt3,rt6,rt2,rt0,rt1,rt2,rt3,(183264809,1423775),rt1,rt0,rt6,rt0,rt3,rt0,rt9,rt2,rt9,rt6,rt2,(119843297,2245190),(54944512,5051346),rt1,(216406546,1184741),(143035660,1857351),(150295581,1760188)] [rt609,rt609,rt609,rt609,rt609,rt609,rt744,rt744,(144664436,1832816),(144664436,1832816),rt744,rt479,rt479,rt479,rt744,rt479,rt479,rt479,rt744,rt479,(111464700,2423332),(143035758,1857349),(143035758,1857349),(143035660,1857351),(150295581,1760188)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt3,rt1,rt0,rt0,rt4,rt69,rt1,rt1,rt80,rt1,rt1,rt4,rt1,rt0,rt1,(188809886,1377835),rt1,rt227,rt228,rt14,rt1,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt2,rt2,rt0,rt76,rt2,rt69,rt0,rt4,rt80,rt0,rt352,rt2,rt0,rt0,rt2,rt0,rt0,rt227,rt228,rt1,rt107,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22]]
private theorem success : checkAll p_9_8_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨25686143289984596,44266027013308912,42279454119109448,54950694688324120,37952108823113792,50096921017555704,51375746001789848,57611915042122128⟩,⟨25686141577879708,38690515721719336,37754003999061424,47750698834650264,34762956072395316,44434359004085280,45124957765335488,51788681388774672⟩,⟨24829682999868472,32620220981917284,32474314023175644,40562387454096112,30837846935175188,38783022759014432,37081411983512792,43816997064173392⟩,⟨19794155061267288,30808464327297596,32474310387637076,38681436509041152,29666570033601996,36935303815606272,37081408347974224,42250578293597472⟩,⟨18182134606111092,30021724450372728,31065400739482800,37325139922692480,28147047066831688,35959363573661080,35829762644495344,40992030596592544⟩,⟨15392594654152256,29431646030616888,29454991634113484,36412212149954648,23501326950487012,33441353104151024,34175264573400312,39856441991557272⟩,⟨11838303094336526,24232274588847608,25437158637541420,34417759399275008,19129639662418208,31571924224378280,29787114778367872,37175131866636840⟩,⟨9342629853345914,21256565342876676,24232688579565340,32261577392176056,19129639190187696,28584615337504676,29787114306137360,35401318433819600⟩,⟨7231948308,11384859566940806,21254676064864764,30060574212859488,11971537386108572,23588522781390888,26424668042601124,33273091885053688⟩,⟨6863870624,9987944801931528,21254675696787080,28980095544414356,11971537018030888,22163125432296968,26424667674523440,32432794112994096⟩,⟨6602241524,9987944540302428,21254675435157980,28980095282785256,11971536756401788,22163125170667868,26424667412894340,32432793851364996⟩,⟨5621265964,8556106302471983,11271644320532976,27872604043933036,11971535775426228,20702092284150668,23243174474693240,31571488031307976⟩,⟨5518706284,8556106199912303,11271644217973296,19827744899179316,11401462808382724,20123711896749144,22673101507649736,31395350596016156⟩]
private theorem credit : claim92 p_9_8_8_0_0 mn introIndices startCap (flat92 59634749679180432) qs92 = true := by decide +kernel
private theorem amount : price p_9_8_8_0_0 lg 59634749679180432 ≤ 104384527080243834 := by decide +kernel
theorem cert : Cert p_9_8_8_0_0 vx1 104384527080243834 := approve _ lg mn tickets _ success 59634749679180432 qs92 credit amount
theorem total : totalFee p_9_8_8_0_0 104384527080243834 ≤ 107820926582362310 := by decide +kernel
end p_9_8_8_0_0_v
namespace p_9_9_0_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx15,
vx0,
![0,0,157282875,0],
![0,0,20183332748,0],
![0,108873343828,0,0],
![660915945787,0,0,791311171],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,1293948384994,2428267390,0],
![26183321340108,0,175765890747,1225254657],
vx0,
![47312656030503,0,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx7
  | some i => match i.val with
    | 1 => ![720380439627,55813544323,13372966660,223247881]
    | 3 => ![1365029560627,70854979372,22062187303,149640842]
    | 4 => ![1109525541121,66904467106,16449806636,188101301]
    | 5 => vx7
    | 7 => vx7
    | 9 => ![2355401053906,116789409239,23690947754,389242938]
    | 10 => vx7
    | 12 => ![2935524209315,127208435294,27182257894,308336654]
    | 13 => vx7
    | 15 => ![2642880410746,121238180219,23167838594,344357122]
    | 16 => ![3252639505315,134674342889,30766709657,276459810]
    | 17 => ![2546801621261,119507589854,21805855614,359497808]
    | 18 => vx7
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt3,rt1,rt2,rt0,rt2,rt739,rt0,rt1,rt740,rt0,rt1,rt0,rt2,rt0,rt0,(246752299,1013325),rt2,(115224401,2333900),(62758906,4406727),rt4,(228239379,1117900),(150856676,1753779),(156666734,1687410)] [rt67,rt67,rt67,rt67,rt67,rt67,rt112,rt112,rt293,rt293,rt112,rt480,rt480,rt480,(129296417,2064310),rt480,rt480,rt480,(129296417,2064310),rt480,(94496537,2877753),(150856775,1753778),(150856775,1753778),(150856676,1753779),(156666734,1687410)],
quote90 11901 70854195132 6391405617 250671290 991188 176286611 1481588 [rt2,rt0,rt0,rt2,rt0,rt0,rt2,rt2,rt1,rt3,rt0,rt3,rt2,rt6,rt12,rt3,rt2,rt3,rt2,(139030485,1917682),(74563073,3684940),rt2,(237243753,1067037),(156808197,1685795),(157979665,1672413)] [rt610,rt610,rt610,rt610,rt610,rt610,(128682761,2075422),(128682761,2075422),(164454856,1598446),(164454856,1598446),(128682761,2075422),rt353,rt353,rt353,(153615458,1722265),rt353,rt353,rt353,(153615458,1722265),rt353,rt353,(156808296,1685793),(156808296,1685793),(156808197,1685795),(157979665,1672413)],
quote90 11901 66903684524 6543398436 202924386 1260898 162869309 1616558 [rt2,rt1,rt1,rt2,rt0,rt1,rt0,(172174599,1515655),rt0,rt1,rt1,rt1,rt0,rt1,rt2,rt2,rt0,rt2,rt4,(123654098,2172001),(69884541,3940410),rt1,(231427814,1099889),(152964101,1729706),(157459290,1678357)] [rt114,rt114,rt114,rt114,rt114,rt114,rt208,rt208,rt607,rt607,rt208,rt481,rt481,rt481,(143976708,1843176),rt481,rt481,rt481,(143976708,1843176),rt481,(105225657,2572135),(152964199,1729705),(152964199,1729705),(152964101,1729706),(157459290,1678357)],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt2,rt2,rt0,rt3,rt2,rt6,rt69,rt12,rt3,rt80,rt6,rt0,rt3,rt2,rt1,rt1,rt0,rt0,rt611,rt612,rt0,rt0,rt110,rt83] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt32,rt32,rt32,rt232,rt32,rt32,rt32,rt232,rt32,rt32,rt111,rt111,rt110,rt83],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt2,rt0,rt0,rt1,rt1,rt76,rt1,rt69,rt2,rt0,rt80,rt0,rt1,rt1,rt2,rt3,rt1,(236392027,1071848),rt2,rt611,rt612,rt4,rt482,rt110,rt83] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt32,rt32,rt32,rt232,rt32,rt32,rt32,rt232,rt32,rt32,rt111,rt111,rt110,rt83],
quote90 11901 116788600077 4438927498 217348071 1179422 0 0 [rt1,rt0,rt2,rt0,rt2,(272309664,915133),rt1,(189691174,1370533),rt1,rt1,rt0,rt0,rt1,rt1,rt2,rt0,(322001000,740479),rt0,rt14,(130564747,2045205),(63990178,4320020),rt4,rt1,(154691763,1709971),(156803683,1685846)] [rt613,rt613,rt613,rt613,rt613,rt613,(106900396,2532192),(106900396,2532192),(136617284,1954033),(136617284,1954033),(106900396,2532192),rt354,rt354,rt354,(131833094,2026099),rt354,rt354,rt354,(131833094,2026099),rt354,rt354,(154691862,1709970),(154691862,1709970),(154691763,1709971),(156803683,1685846)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt1,rt1,rt0,rt0,rt76,rt3,rt69,rt4,rt0,rt80,rt0,rt1,rt4,rt1,rt3,rt1,rt0,rt0,rt611,rt612,rt4,rt482,rt110,rt83] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt32,rt32,rt32,rt232,rt32,rt32,rt32,rt232,rt32,rt32,rt111,rt111,rt110,rt83],
quote90 11901 127207632697 3513837382 249378439 998491 0 0 [rt0,rt3,rt0,rt1,rt2,rt2,rt2,rt0,rt0,rt9,rt0,rt6,rt2,rt3,rt9,rt2,rt1,rt0,rt3,(140129980,1901120),(74612809,3682224),rt3,(237659625,1064687),(157083071,1682655),(157985197,1672350)] [rt614,rt614,rt614,rt614,rt614,rt614,(128785228,2073454),(128785228,2073454),(164585808,1596951),rt2,(128785228,2073454),rt355,rt355,rt355,rt2,rt355,rt355,rt355,(153717925,1721095),rt355,rt355,(157083170,1682654),(157083170,1682654),(157083071,1682655),(157985197,1672350)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt4,rt0,rt4,rt0,rt76,rt4,rt69,rt0,rt0,rt80,rt4,rt0,rt3,rt0,rt4,rt2,(236392027,1071848),rt0,rt611,rt612,rt4,rt482,rt110,rt83] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt32,rt32,rt32,rt232,rt32,rt32,rt32,rt232,rt32,rt32,rt111,rt111,rt110,rt83],
quote90 11901 121237363138 3283587172 202924386 1260898 0 0 [rt0,rt2,rt3,rt0,rt3,rt2,rt9,(186058472,1400630),rt9,rt9,rt0,rt0,rt2,rt0,rt0,rt6,rt1,rt2,rt2,(129131571,2066802),(69254211,3979461),rt3,(233499605,1088186),(154333469,1714063),(157389181,1679158)] [rt615,rt615,rt615,rt615,rt615,rt615,(117745400,2285482),(117745400,2285482),rt2,(150477055,1758115),(117745400,2285482),rt356,rt356,rt356,(142678097,1862737),rt356,rt356,rt356,(142678097,1862737),rt356,rt356,(154333568,1714062),(154333568,1714062),(154333469,1714063),(157389181,1679158)],
quote90 0 134673558691 0 282263322 880149 0 0 [rt4,rt0,rt4,rt3,rt4,rt0,rt3,(238828412,1058085),rt2,rt0,rt0,rt0,rt4,rt1,rt2,rt2,rt1,rt4,rt4,(149950397,1764131),(80419504,3405738),rt4,rt1,(159538175,1654610),(158631053,1664972)] [rt616,rt616,rt616,rt616,rt616,rt616,(140748229,1891807),(140748229,1891807),(179874364,1451864),(179874364,1451864),(140748229,1891807),rt357,rt357,rt357,(165680927,1584441),rt357,rt357,rt357,(165680927,1584441),rt357,rt357,(159538274,1654609),(159538274,1654609),(159538175,1654610),(158631053,1664972)],
quote90 11901 119506789990 4221745877 200053650 1284682 0 0 [rt12,rt3,rt3,rt3,rt0,rt0,rt0,(176600258,1478989),rt0,rt1,rt6,rt2,rt3,rt1,rt9,rt0,rt12,rt6,rt12,(125400112,2138467),(67494913,4088998),rt2,(232088223,1096159),(153400604,1724720),rt83] [rt617,rt617,rt617,rt617,rt617,rt617,(114120880,2359982),(114120880,2359982),(145844966,1815033),(145844966,1815033),(114120880,2359982),rt483,rt483,rt483,(139053577,1917334),rt483,rt483,rt483,(139053577,1917334),rt483,(101627577,2669836),(153400703,1724718),(153400703,1724718),(153400604,1724720),rt83],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt2,rt0,rt4,rt2,rt76,rt1,rt69,rt2,rt2,rt80,rt4,rt4,rt14,rt4,rt4,rt0,rt2,rt0,rt611,rt612,rt4,rt482,rt110,rt83] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt32,rt32,rt32,rt232,rt32,rt32,rt32,rt232,rt32,rt32,rt111,rt111,rt110,rt83],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt1,rt1,rt0,rt76,rt1,rt69,rt2,rt1,rt80,rt1,(260098642,958053),rt2,rt0,rt0,rt4,(236392027,1071848),rt3,rt611,rt612,rt4,rt1,rt110,rt83] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt32,rt32,rt32,rt232,rt32,rt32,rt32,rt232,rt32,rt32,rt111,rt111,rt110,rt83]]
private theorem success : checkAll p_9_9_0_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23323971856589528,41903855579913856,39917282685714392,52588523254929064,35589937389718736,47734749584160656,49013574568394784,55249743608727072⟩,⟨23323970753215652,36328344897055280,35391833174397364,45388528009986224,32400785247731256,42072188179421232,42762786940671440,49426510564110640⟩,⟨22467512175204412,30258050157253228,30112143198511576,38200216629432056,28475676110511128,36420851934350368,34719241158848728,41454826239509336⟩,⟨17431986045110558,28446295311140860,30112141371480328,36319267492884416,27304401017445260,34573134799449532,34719239331817480,39888409277440736⟩,⟨15819967321551272,27659557165812912,28703233454922980,34962972638132656,25784879782271868,33597196289101260,33467595359935524,38629863312032720⟩,⟨13030427767203432,26749407431540496,27092824747164700,34050045263005868,21139160063538216,31177669820933812,31813097686451520,37494275104608512⟩,⟨9476138805336312,22235906542277760,23074994348541180,31964146049666888,16767475373417984,29276669998090432,27424950489367628,34812967577636616⟩,⟨6512721571479076,19172371897417916,21987460046494416,29829920150002896,16767474707357604,26222450854674816,27424949823307248,33039153950989508⟩,⟨5661269028,11018265894020714,18892511903128692,27698410051123248,11039443251259448,22289836544300948,24062503880865056,30910927723317628⟩,⟨5510716024,9666331972577934,18892511752575688,26617931600202812,11039443100706444,20909420038773524,24062503730312052,30070630168782720⟩,⟨5324776006,9666331786637916,18892511566635672,26617931414262792,11039442914766426,20909419852833504,24062503544372032,30070629982842704⟩,⟨2573386820,8280596920086708,10072692220074458,25510438404997000,11039440163377240,19494490337595548,21112129810064876,29209322392372056⟩,⟨2470806856,8280596817506744,10072692117494494,18353286464194384,10513752556512016,18960495310372304,20586442203199656,29033184957059944⟩]
private theorem credit : claim92 p_9_9_0_0_0 mn introIndices startCap (flat92 57272580139929072) qs92 = true := by decide +kernel
private theorem amount : price p_9_9_0_0_0 lg 57272580139929072 ≤ 106096721039217736 := by decide +kernel
theorem cert : Cert p_9_9_0_0_0 vx1 106096721039217736 := approve _ lg mn tickets _ success 57272580139929072 qs92 credit amount
theorem total : totalFee p_9_9_0_0_0 106096721039217736 ≤ 109495179387071312 := by decide +kernel
end p_9_9_0_0_0_v
namespace p_9_9_8_0_0_v
private def lg : Ledger := ⟨vx1,vx14,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx15,
vx0,
![0,76886018778,2297552182,903306918],
vx0,
vx0,
![0,0,15055130691,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,142995916052,10864567910,1334875213],
![24804549308641,726683479330,154225008777,0],
![21438236964820,0,0,0],
![0,456256314663,0,2174],
![24551714492937,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx16
  | some i => match i.val with
    | 1 => ![720380439627,55813533913,13372966688,223247898]
    | 3 => ![1369050869797,70906877263,21984242054,149498331]
    | 4 => ![1109525541121,66904467106,16449806636,176900944]
    | 5 => vx16
    | 7 => vx16
    | 9 => ![2266483736033,121020914618,23807943756,406010626]
    | 10 => ![2144254643553,114490978433,16953919374,429532490]
    | 12 => ![3029460856315,130881099364,27055456708,297148738]
    | 13 => vx16
    | 15 => ![2564371480086,125538742424,24303378731,356279102]
    | 16 => ![3239208519012,139457395469,31081090796,277672918]
    | 17 => ![2549255982315,120626332539,21561098294,358574446]
    | 18 => vx16
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt1,rt2,rt1,rt0,rt739,rt1,rt2,rt740,rt0,rt1,rt0,rt0,rt2,rt0,rt0,rt1,(107038284,2528904),(50656879,5491015),rt1,(211563199,1212100),rt827,rt828] [rt67,rt67,rt67,rt67,rt67,rt67,rt112,rt112,rt293,rt293,rt112,rt191,rt191,rt191,rt112,rt191,rt191,rt191,rt112,rt191,(102766474,2636811),rt829,rt829,rt827,rt828],
quote90 11901 70906084225 6389409225 253362381 981729 176456870 1480177 [rt2,rt0,rt0,rt0,rt0,rt0,rt1,rt2,rt0,rt6,rt3,rt9,rt0,rt3,rt2,rt0,rt2,(245870696,1018305),rt9,(130630819,2044209),(62534680,4422518),rt0,rt0,rt830,rt831] [rt226,rt226,rt226,rt226,rt226,rt226,rt294,rt294,rt832,rt832,rt294,rt192,rt192,rt192,rt294,rt192,rt192,rt192,rt294,rt192,(126862702,2110377),rt833,rt833,rt830,rt831],
quote90 11901 66903684524 6543398436 216444763 1184525 162869309 1616558 [rt0,rt2,rt2,rt0,rt2,rt2,rt2,(172174599,1515655),rt2,rt2,rt0,rt2,rt3,rt0,rt2,rt2,rt0,rt0,rt14,(115467981,2329222),(57782513,4797052),rt4,rt1,rt834,rt835] [rt114,rt114,rt114,rt114,rt114,rt114,rt208,rt208,rt607,rt607,rt208,rt193,rt193,rt193,rt208,rt193,rt193,rt193,rt208,rt193,(117222089,2295533),rt836,rt836,rt834,rt835],
quote90 11901 114490152072 4563773067 155540473 1700276 0 0 [rt0,rt0,rt1,rt1,rt0,rt76,rt6,rt69,rt9,rt3,rt3,rt9,rt0,rt31,rt1,rt0,rt3,rt0,rt2,rt227,rt228,rt2,rt107,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 114490152072 4424915869 155540473 1700276 0 0 [rt0,rt1,rt1,rt4,rt0,rt76,rt741,rt69,rt0,rt2,rt80,rt2,rt352,rt1,rt0,rt1,rt3,(188809886,1377835),rt0,rt227,rt228,rt4,rt107,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 121019972268 4269676024 218421433 1173359 0 0 [rt3,rt0,rt1,rt3,rt2,rt4,rt4,(190503649,1363802),rt1,rt1,(193704898,1337280),rt2,(217426996,1178977),rt4,rt0,rt2,rt4,rt2,rt1,(122699168,2190341),(50259986,5533911),rt4,rt1,rt837,rt838] [rt230,rt230,rt230,rt230,rt230,rt230,rt295,rt295,rt839,rt839,rt295,rt12,rt12,rt12,rt295,rt12,rt12,rt12,rt295,rt12,(101961307,2660159),rt840,rt840,rt837,rt838],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt0,rt0,rt1,rt2,rt76,rt2,rt69,rt4,rt2,rt80,rt0,rt352,rt1,rt1,rt3,rt0,rt0,rt1,rt227,rt228,rt4,rt0,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 130880307771 3352774255 248215129 1005062 0 0 [rt2,rt0,rt1,rt3,rt3,rt0,rt0,rt0,rt1,rt3,rt1,rt9,rt9,rt0,rt3,rt0,rt1,rt0,rt2,(131596464,2029663),(64230855,4303071),rt1,rt1,(145973951,1813090),(151328464,1748390)] [rt618,rt618,rt618,rt618,rt618,rt618,rt745,rt745,(169114621,1545218),(169114621,1545218),rt745,rt484,rt484,rt484,rt745,rt484,rt484,rt484,rt745,rt484,(130303695,2049137),(145974050,1813089),(145974050,1813089),(145973951,1813090),(151328464,1748390)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt4,rt0,(297437113,826816),rt2,rt76,rt4,rt69,rt0,rt0,rt80,rt14,rt352,rt0,rt1,rt4,rt0,rt0,rt0,rt227,rt228,rt4,rt107,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 125537958449 3078176382 222966708 1147684 0 0 [rt2,rt4,rt3,rt0,rt0,rt0,rt6,(193944170,1335298),rt6,rt3,rt3,rt0,rt0,rt9,rt0,rt3,rt1,rt0,rt0,(124056524,2164272),(55714607,4979536),rt0,rt1,rt841,rt842] [rt231,rt231,rt231,rt231,rt231,rt231,rt296,rt296,rt843,rt843,rt296,rt194,rt194,rt194,rt296,rt194,rt194,rt194,rt296,rt194,(113026974,2386072),rt844,rt844,rt841,rt842],
quote90 0 139456599439 0 202924386 1260898 0 0 [rt4,rt1,rt4,rt2,rt1,rt3,rt1,(241011610,1045753),rt0,rt0,rt0,rt0,rt4,rt0,rt0,rt0,rt0,rt0,rt0,(142625597,1863528),(68071541,4053096),rt4,rt1,(148731235,1778058),(151755648,1743510)] [rt619,rt619,rt619,rt619,rt619,rt619,rt746,rt746,(179226836,1457229),(179226836,1457229),rt746,rt6,rt6,rt6,rt746,rt6,rt6,rt6,rt746,rt6,(138095209,1931771),(148731333,1778057),(148731333,1778057),(148731235,1778058),(151755648,1743510)],
quote90 11901 120625527178 4176020013 197808167 1303285 0 0 [rt6,rt9,rt3,rt0,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt1,rt2,rt1,rt3,rt1,rt3,rt12,rt6,(116543426,2308567),(55437826,5003961),rt2,(215158408,1191791),(142210692,1869778),(150350450,1759562)] [rt620,rt620,rt620,rt620,rt620,rt620,rt747,rt747,(145963291,1813251),(145963291,1813251),rt747,rt485,rt485,rt485,rt747,rt485,rt485,rt485,rt747,rt485,(112465475,2399464),(142210791,1869776),(142210791,1869776),(142210692,1869778),(150350450,1759562)],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt0,rt1,rt0,rt4,rt0,rt76,rt741,rt69,rt3,rt0,rt80,rt4,rt1,rt4,rt14,rt1,rt2,rt0,rt0,rt227,rt228,rt4,rt107,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22],
quote90 11901 114490152072 4712560976 155540473 1700276 0 0 [rt1,rt0,rt0,rt0,rt1,rt76,rt2,rt69,rt2,rt1,rt80,rt2,rt352,rt2,rt2,rt1,rt0,rt0,rt0,rt227,rt228,rt4,rt107,rt24,rt22] [rt11,rt11,rt11,rt11,rt11,rt11,rt15,rt15,rt27,rt27,rt15,rt23,rt23,rt23,rt15,rt23,rt23,rt23,rt15,rt23,rt229,rt60,rt60,rt24,rt22]]
private theorem success : checkAll p_9_9_8_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨23323975615759208,41903859339083536,39917286444884072,52588527014098744,35589941148888416,47734753343330336,49013578327564464,55249747367896752⟩,⟨23323973903654332,36328348047493968,35391836324836044,45388531160424896,32400788398169936,42072191329859904,42762790091110112,49426513714549312⟩,⟨22467515325643092,30258053307691908,30112146348950256,38200219779870736,28475679260949808,36420855084789048,34719244309287408,41454829389948016⟩,⟨17431987529089832,28446296795120132,30112142855459600,36319268976863688,27304402501424532,34573136283428804,34719240815796752,39888410761420008⟩,⟨15819967195610576,27659557039872216,28703233328982284,34962972512191960,25784879656331172,33597196163160564,33467595233994828,38629863186092024⟩,⟨13030427243651708,27069478620116256,27092824223612976,34050044739454144,21139159539986492,31079185693650548,31813097162899796,37494274581056784⟩,⟨6916884009801647,22678710768435144,23074995534600748,32055596296334308,16767476559477558,29209761121437656,27424951675427196,34812968763696180⟩,⟨6916883606548291,18894402308913140,21886421348810352,29899414358212532,16767476156224202,26222452303541200,27424951272173840,33039155399856100⟩,⟨6774271496,11018267007023182,18892513016131160,27698411164125872,11039444364261916,22289837657303416,24062504993867516,30910928836320096⟩,⟨6406193828,9666332868055738,18892512648053492,26617932495680756,11039443996184248,20909420934251328,24062504625789848,30070631064260520⟩,⟨6163871310,9666332625733220,18892512405730976,26617932253358240,11039443753861730,20909420691928808,24062504383467328,30070630821938000⟩,⟨4718480532,8280599065180420,10072694365168170,25510440550090820,11039442308470952,19494492482689260,21112131955158588,29209324537465760⟩,⟨4615527328,8280598962227216,10072694262214966,18353288608914856,10513754701232488,18960497455092776,20586444347920128,29033187101780416⟩]
private theorem credit : claim92 p_9_9_8_0_0 mn introIndices startCap (flat92 57272582004940800) qs92 = true := by decide +kernel
private theorem amount : price p_9_9_8_0_0 lg 57272582004940800 ≤ 102022359406004500 := by decide +kernel
theorem cert : Cert p_9_9_8_0_0 vx1 102022359406004500 := approve _ lg mn tickets _ success 57272582004940800 qs92 credit amount
theorem total : totalFee p_9_9_8_0_0 102022359406004500 ≤ 105420817753858076 := by decide +kernel
end p_9_9_8_0_0_v
namespace pk1_10_10_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,13924290336,897532963],
vx0,
vx0,
![0,0,11306677467,0],
vx0,
![1675260808506,84495981043,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,63334615701,179083902056,1197241810],
![49768529017780,812861129246,0,0],
vx0,
![0,396852115816,0,0],
![23798844397031,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx21
  | some i => match i.val with
    | 1 => ![720380379204,55813561946,13372966879,223247466]
    | 3 => ![1388992401324,71164180732,21597717461,148791836]
    | 4 => ![1048628114099,69665670846,17410815601,159698410]
    | 5 => ![1264476010523,93419163851,15554623747,470108770]
    | 7 => vx21
    | 9 => ![1382122840138,94557042330,22711302482,442346794]
    | 10 => vx21
    | 12 => ![2429222075138,110521693272,24489275809,368047470]
    | 13 => vx21
    | 15 => ![1971510461633,106616650032,22858822269,386672690]
    | 16 => ![2578379210479,130420053114,31938492189,282954290]
    | 17 => ![1981048119761,104581571310,24494498343,367987610]
    | 18 => ![1264476010523,93419163851,15554623747,470108770]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt1,rt2,rt2,rt2,rt2,rt358,rt2,rt0,rt359,rt1,rt4,rt2,rt3,rt2,rt2,rt0,rt0,(109669481,2466149),(58816545,4709844),rt4,rt482,rt110,rt83] [rt17,rt17,rt17,rt17,rt17,rt17,rt84,rt84,rt152,rt152,rt84,rt153,rt153,rt153,rt845,rt153,rt153,rt153,rt845,rt153,rt153,rt111,rt111,rt110,rt83],
quote90 11901 71163399204 6379509231 202924386 1260898 177301175 1473182 [rt0,rt3,rt0,rt1,rt0,rt3,rt2,rt2,rt2,rt3,rt846,rt3,rt2,rt9,rt12,rt0,rt1,rt0,rt6,(132203043,2020526),(71059496,3876252),rt2,(235583367,1076416),(155710751,1698331),(157735385,1675203)] [rt98,rt98,rt98,rt98,rt98,rt98,rt233,rt233,rt621,rt621,rt233,rt195,rt195,rt195,rt847,rt195,rt195,rt195,rt847,rt195,(106994795,2529941),(155710849,1698330),(155710849,1698330),(155710751,1698331),(157735385,1675203)],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt2,rt0,rt2,rt2,rt1,(216508680,1184164),rt2,(227503775,1122055),rt0,rt2,(131621450,2029287),rt0,rt1,rt0,rt3,rt0,rt2,rt1,rt1,(120732080,2228120),(64827084,4261084),rt14,(231244609,1100924),(152843010,1731089),(157042179,1683122)] [rt115,rt115,rt115,rt115,rt115,rt115,rt311,rt311,rt848,rt3,rt311,rt196,rt196,rt196,rt849,rt196,rt196,rt196,rt849,rt196,(97610607,2786316),(152843108,1731088),(152843108,1731088),(152843010,1731089),(157042179,1683122)],
quote90 11901 93418380334 5400806296 142702900 1862363 0 0 [rt1,rt0,rt0,rt1,rt2,rt9,rt6,rt0,rt0,rt2,rt33,rt9,rt0,rt12,rt0,rt2,rt2,rt1,rt0,rt234,rt235,rt2,rt2,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt72,rt72,rt72,rt85,rt72,rt72,rt72,rt85,rt72,rt236,rt52,rt52,rt50,rt51],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt3,rt0,rt0,rt4,rt0,rt2,rt4,rt0,rt2,rt312,rt33,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,rt234,rt235,rt4,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt29,rt29,rt29,rt85,rt29,rt29,rt29,rt85,rt29,rt236,rt52,rt52,rt50,rt51],
quote90 11901 94556087026 5328210087 185519813 1405092 0 0 [rt0,rt1,rt0,rt4,rt1,rt0,rt0,rt0,rt1,(196557778,1313645),(121097346,2221105),rt3,rt0,rt1,rt2,rt2,rt1,rt3,rt4,(131348630,2033397),(62096429,4453380),rt0,(235260195,1078241),(155497147,1700771),(156738459,1686591)] [rt622,rt622,rt622,rt622,rt622,rt622,(64733265,4267691),(64733265,4267691),(128709076,2074916),(128709076,2074916),(64733265,4267691),rt360,rt360,rt360,(127931575,2089849),rt360,rt360,rt360,(127931575,2089849),rt360,rt360,(155497246,1700770),(155497246,1700770),(155497147,1700771),(156738459,1686591)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt2,rt0,rt3,rt0,rt0,rt1,rt2,rt1,rt0,rt33,rt0,rt1,rt4,rt4,rt3,rt0,rt2,rt2,rt234,rt235,rt4,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt29,rt29,rt29,rt85,rt29,rt29,rt29,rt85,rt29,rt236,rt52,rt52,rt50,rt51],
quote90 11901 110520906257 4245624508 202924386 1260898 0 0 [rt2,rt2,rt0,rt2,rt1,rt3,rt0,rt0,rt2,rt3,rt0,rt6,rt6,rt12,rt3,rt1,rt1,rt0,rt2,(136219788,1960021),(81269860,3371046),rt2,rt1,(156714937,1686860),(158871044,1662231)] [rt623,rt623,rt623,rt623,rt623,rt623,(104234525,2595774),(104234525,2595774),rt1,rt2,(104234525,2595774),rt486,rt486,rt486,(167432835,1564429),rt486,rt486,rt486,rt3,rt486,(122368613,2196690),(156715036,1686859),(156715036,1686859),(156714937,1686860),(158871044,1662231)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt4,rt2,rt1,rt1,rt3,rt0,rt116,rt1,rt0,rt33,rt4,rt4,rt4,rt2,rt1,rt3,(235677725,1075883),rt0,rt234,rt235,rt1,rt1,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt29,rt29,rt29,rt85,rt29,rt29,rt29,rt85,rt29,rt236,rt52,rt52,rt50,rt51],
quote90 11901 106615855572 3981959187 209713891 1222546 0 0 [rt2,rt0,rt2,rt0,rt3,rt1,rt6,rt1,rt6,rt9,(162691407,1618590),rt2,rt2,rt6,rt2,rt3,rt0,rt2,rt2,(131752792,2027309),(72888706,3776368),rt0,rt0,(155598188,1699617),(157938841,1672879)] [rt624,rt624,rt624,rt624,rt624,rt624,rt31,rt31,(172917584,1509500),rt0,rt31,rt487,rt487,rt487,(150165913,1761670),rt487,rt487,rt487,(150165913,1761670),rt487,(109749049,2464251),(155598287,1699615),(155598287,1699615),(155598188,1699617),(157938841,1672879)],
quote90 0 130419261221 0 250671290 991188 0 0 [rt0,rt1,rt14,rt1,rt4,rt2,rt3,rt4,rt0,rt0,(205519121,1246241),rt0,rt4,rt0,rt0,rt1,rt0,rt14,rt1,(156628601,1687846),(84001075,3259622),rt4,(244822050,1024229),rt625,rt626] [rt77,rt77,rt77,rt77,rt77,rt77,rt627,rt627,(218437290,1173270),rt1,rt627,rt154,rt154,rt154,rt850,rt154,rt154,rt154,rt850,rt154,rt154,rt628,rt628,rt625,rt626],
quote90 11901 104580781577 4831812869 224720098 1137780 0 0 [rt2,rt3,rt6,rt2,rt2,rt1,rt3,rt9,rt2,rt0,rt3,rt1,rt3,rt1,rt0,rt1,rt9,rt6,rt2,(136234098,1959805),(73063350,3766832),rt0,rt1,(156718514,1686819),(157958266,1672657)] [rt629,rt629,rt629,rt629,rt629,rt629,(87327406,3126132),(87327406,3126132),rt0,rt0,(87327406,3126132),rt361,rt361,rt361,(150525716,1757560),rt361,rt361,rt361,(150525716,1757560),rt361,rt361,(156718613,1686818),(156718613,1686818),(156718514,1686819),(157958266,1672657)],
quote90 11901 93418380334 5615766153 142702900 1862363 0 0 [rt3,rt0,rt0,rt1,rt3,rt488,rt4,rt3,rt0,rt0,rt33,rt4,rt4,rt1,rt4,rt1,rt1,rt0,rt0,rt234,rt235,rt1,rt1,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt72,rt72,rt72,rt85,rt72,rt72,rt72,rt85,rt72,rt236,rt52,rt52,rt50,rt51],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt1,rt2,rt2,rt3,rt0,rt116,rt1,rt3,rt33,rt2,(259312706,960815),rt1,rt0,rt1,rt1,(235677725,1075883),rt1,rt234,rt235,rt4,rt1,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt29,rt29,rt29,rt85,rt29,rt29,rt29,rt85,rt29,rt236,rt52,rt52,rt50,rt51]]
private theorem success : checkAll pk1_10_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164907419690914,35744791143015228,33758218248815764,46429458818030440,29430872952820112,41575685147262032,42854510131496160,49090679171828440⟩,⟨17164906852147530,30169280995987160,29232769273329244,39229464108918088,26241721346663136,35913124278353100,36603723039603312,43267446663042504⟩,⟨17164905781033466,26462569955132584,23953078392948180,32041151823868648,22316611304947728,30261787128786980,28560176353285332,35295761433945936⟩,⟨16891723026983816,24300322352321384,23953078272485612,30160204393889692,22316611184485160,28414071700454816,28560176232822764,33729346178446016⟩,⟨15925348279472310,23771133205269096,23168479764250892,29056201255166864,21887123908834044,27678006602626584,27530874477922168,32497451292852396⟩,⟨10793282655357830,23336917559572676,22263087376626816,28395566796902892,18363256226947132,27104020141578608,26240492226793680,31446371939464772⟩,⟨9364600778300168,19758573870151084,18985993378194964,26950231508167832,14892881566183830,25744969997814376,22812469244767804,29439702108156704⟩,⟨6048836287106381,17263048971110808,18025294733789460,25038069548692680,14892879344207994,23139454702509996,22812467022791968,27848546075157424⟩,⟨10629105412,10888429788867524,15630002684911404,23483065073634868,10191170999438056,19356667076879672,20151905580875592,26248330831961184⟩,⟨8264874088,9552425073745144,15630000320680080,22519496772136856,10191168635206732,18232063966949992,20151903216644268,25500300829559848⟩,⟨8118454636,9552424927325692,15630000174260628,22519496625717404,10191168488787280,18232063820530540,20151903070224816,25500300683140396⟩,⟨6527895836,8183020927103559,7925402003080833,21531839949460260,8736274988838320,17079346465630924,16661670464023316,24733570763457336⟩,⟨6427186624,8183020826394347,7925401902371621,16108416301579348,8320262104274704,16655711815468030,16245657579459702,24581107290653024⟩]
private theorem credit : claim92 pk1_10_10_0_0 mn introIndices startCap (flat92 51113516240006376) qs92 = true := by decide +kernel
private theorem amount : price pk1_10_10_0_0 lg 51113516240006376 ≤ 95240343162283077 := by decide +kernel
theorem cert : Cert pk1_10_10_0_0 vx1 95240343162283077 := approve _ lg mn tickets _ success 51113516240006376 qs92 credit amount
theorem total : totalFee pk1_10_10_0_0 95240343162283077 ≤ 98676935273584781 := by decide +kernel
end pk1_10_10_0_0_v
namespace pk1_10_10_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,12203970659,534748284],
vx0,
vx0,
![0,0,10553075362,0],
![0,74576428332,0,0],
![1494461502780,0,0,467906491],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,864848632437,509790366,0],
![73880271839480,0,182473479983,1045339558],
![0,252452372515,0,0],
vx0,
![0,144722066597,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984855040,81563293294,14241182713,515608790]
  | some i => match i.val with
    | 1 => ![720380380651,55813642781,13372966878,223247268]
    | 3 => ![1401562965241,71335826512,21352135240,148320671]
    | 4 => ![1046758386101,69754696789,17440318433,152661752]
    | 5 => ![1102744785600,86446170686,17173275338,482116390]
    | 7 => ![974645137940,83526725194,15576883603,500351790]
    | 9 => ![1234870227940,93982718352,20522781058,443854170]
    | 10 => ![856901864940,81563293294,14241182713,515650990]
    | 12 => ![1698403243724,103430705568,24155427698,402358050]
    | 13 => ![860211695940,81563293294,14241182713,515608790]
    | 15 => ![1477031427940,97293891866,21837668738,428833690]
    | 16 => ![2190864035780,122778244636,30733514585,327216230]
    | 17 => ![1324313311200,92319957766,19827981698,451790730]
    | 18 => ![856901864940,81563293294,14241182713,515650990]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt1,rt0,rt0,rt288,rt1,rt748,rt0,(160908281,1638959),rt749,rt0,rt1,rt1,rt2,rt0,rt2,rt1,rt2,(98986280,2746425),(53087064,5233212),rt4,rt0,rt110,rt83] [rt25,rt25,rt25,rt25,rt25,rt25,rt182,rt182,rt298,rt298,rt182,rt155,rt155,rt155,rt851,rt155,rt155,rt155,rt851,rt155,rt155,rt111,rt111,rt110,rt83],
quote90 11901 71335039620 6372905500 202924386 1260898 177864363 1468517 [rt0,rt0,rt2,rt0,rt3,rt2,rt0,rt0,rt2,rt9,rt3,rt2,rt3,rt9,rt6,rt1,rt1,rt0,rt2,(120847015,2225913),rt338,rt0,(235328878,1077853),(155542544,1700252),(157760987,1674911)] [rt630,rt630,rt630,rt630,rt630,rt630,(78689899,3487703),(78689899,3487703),rt0,rt1,(78689899,3487703),rt489,rt489,rt489,(135067653,1977376),rt489,rt489,rt489,(135067653,1977376),rt489,(98714457,2754307),(155542642,1700251),(155542642,1700251),(155542544,1700252),(157760987,1674911)],
quote90 11901 69753914440 6433738060 202924386 1260898 172676360 1511498 [rt2,rt2,rt0,rt1,rt1,(175706979,1486390),rt0,rt0,rt2,rt0,(122167061,2200561),rt2,rt0,rt1,rt0,rt1,rt1,(232222373,1095401),rt4,(110129709,2455172),(59063369,4690324),rt4,rt0,rt631,rt632] [rt237,rt237,rt237,rt237,rt237,rt237,rt633,rt633,rt0,(175426354,1488715),rt633,rt156,rt156,rt156,rt852,rt156,rt156,rt156,rt852,rt156,rt156,rt634,rt634,rt631,rt632],
quote90 11901 86445371770 5677794864 148019432 1786189 0 0 [rt0,rt0,rt4,rt2,rt1,rt9,rt3,rt0,rt3,rt0,(120654819,2229604),rt2,rt2,rt2,rt2,rt0,rt3,rt2,rt1,(109398083,2472622),(58670992,4721355),rt2,rt0,(152680311,1732948),(156994728,1683664)] [rt238,rt238,rt238,rt238,rt238,rt238,rt635,rt635,(173254842,1506706),(173254842,1506706),rt635,rt157,rt157,rt157,rt853,rt157,rt157,rt157,rt853,rt157,rt157,(152680410,1732946),(152680410,1732946),(152680311,1732948),(156994728,1683664)],
quote90 11901 83525940758 5690995299 130824826 2041287 0 0 [rt0,rt2,rt2,(269835260,923830),rt0,rt2,rt4,(192922538,1343762),rt0,rt0,(111614606,2419757),rt0,rt1,rt0,rt3,rt0,rt0,(221457197,1156211),rt1,(105024408,2576935),(56325357,4925640),rt4,(229344162,1111659),(151586892,1745438),(156733833,1686644)] [rt239,rt239,rt239,rt239,rt239,rt239,rt636,rt636,rt854,rt854,rt636,rt158,rt158,rt158,rt855,rt158,rt158,rt158,rt855,rt158,rt158,(151586991,1745437),(151586991,1745437),(151586892,1745438),(156733833,1686644)],
quote90 11901 93981934159 5351175738 165754379 1583602 0 0 [rt1,rt0,rt1,rt1,rt1,rt2,rt0,rt2,rt1,rt1,(129979120,2054026),rt2,rt0,rt1,rt0,rt0,rt4,rt0,rt1,(118574812,2269552),(61090339,4530026),rt14,rt1,(154974493,1706741),(157263823,1680590)] [rt117,rt117,rt117,rt117,rt117,rt117,rt313,rt313,rt2,rt0,rt313,rt362,rt362,rt362,(125858821,2129658),rt362,rt362,rt362,(125858821,2129658),rt362,rt362,(154974592,1706740),(154974592,1706740),(154974493,1706741),(157263823,1680590)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt0,rt3,rt1,rt2,rt3,rt0,rt0,rt4,rt314,rt299,rt2,rt0,rt4,(324545826,731535),rt2,rt0,rt1,rt1,rt363,rt856,rt4,rt857,rt364,rt858] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt118,rt118,rt68,rt64,rt64,rt64,rt365,rt64,rt64,rt64,rt365,rt64,rt64,rt366,rt366,rt364,rt858],
quote90 11901 103429921817 4556595695 221609355 1155351 0 0 [rt2,rt1,rt2,rt0,rt0,rt6,rt3,rt0,rt0,rt9,(162691407,1618590),rt6,rt6,rt6,rt3,rt0,rt0,rt4,rt6,(128527268,2078408),(69578091,3959296),rt0,(238233845,1061444),(157462607,1678319),(158207882,1669806)] [rt637,rt637,rt637,rt637,rt637,rt637,rt31,rt31,rt0,rt0,rt31,rt490,rt490,rt490,(143345357,1852686),rt490,rt490,rt490,(143345357,1852686),rt490,(104764232,2583141),(157462706,1678318),(157462706,1678318),(157462607,1678319),(158207882,1669806)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt3,rt491,rt2,rt638,rt859,rt6,rt4,rt750,rt0,(168057903,1557289),rt751,rt1,rt2,rt2,rt2,rt4,rt0,rt0,rt2,rt363,(54229967,5121308),rt4,rt857,rt364,(156500771,1689306)] [rt10,rt10,rt10,rt10,rt10,rt10,rt183,rt183,rt300,rt300,rt183,rt159,rt159,rt159,rt860,rt159,rt159,rt159,rt860,rt159,rt159,rt366,rt366,rt364,(156500771,1689306)],
quote90 11901 97293103968 4427244927 198259248 1299548 0 0 [rt0,rt1,rt1,rt1,rt1,rt0,rt3,rt1,rt12,rt3,(147068836,1797048),rt3,rt1,rt3,rt1,rt3,rt2,rt3,rt2,(122177243,2200365),(65524553,4211967),rt0,(235832022,1075011),(155875101,1696453),(157757023,1674956)] [rt639,rt639,rt639,rt639,rt639,rt639,(78616470,3491188),(78616470,3491188),rt3,rt0,(78616470,3491188),rt367,rt367,rt367,(134994224,1978482),rt367,rt367,rt367,(134994224,1978482),rt367,rt367,(155875200,1696452),(155875200,1696452),(155875101,1696453),(157757023,1674956)],
quote90 0 122777460037 0 250671290 991188 0 0 [rt4,rt1,rt4,rt2,rt1,rt2,rt2,rt4,rt1,rt0,(197445168,1306293),rt3,rt3,rt1,rt1,rt4,rt2,rt0,rt1,(146549425,1804422),(78595537,3492181),rt4,(245050515,1022938),(161968146,1626852),(159210857,1658349)] [rt240,rt240,rt240,rt240,rt240,rt240,rt640,rt640,rt4,rt4,rt640,rt160,rt160,rt160,rt861,rt160,rt160,rt160,rt861,rt160,rt160,(161968245,1626851),(161968245,1626851),(161968146,1626852),(159210857,1658349)],
quote90 11901 92319171526 5332978576 177760175 1469380 0 0 [rt3,rt1,rt9,rt2,rt2,rt6,rt0,rt2,rt2,rt0,rt6,rt1,rt6,rt0,rt6,rt2,rt12,rt3,rt6,(116671252,2306112),(62728132,4408894),rt3,(233749445,1086775),rt862,rt83] [rt641,rt641,rt641,rt641,rt641,rt641,(72855262,3778194),(72855262,3778194),rt0,rt2,(72855262,3778194),rt492,rt492,rt492,(129233016,2065265),rt492,rt492,rt492,(129233016,2065265),rt492,(94450201,2879358),rt862,rt862,rt862,rt83],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt0,rt1,rt1,rt1,rt197,rt4,rt3,rt4,rt314,rt299,rt4,rt0,rt1,(324545826,731535),rt4,rt0,rt0,rt0,rt363,rt856,rt1,rt857,rt364,rt858] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt118,rt118,rt68,rt64,rt64,rt64,rt365,rt64,rt64,rt64,rt365,rt64,rt64,rt366,rt366,rt364,rt858],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt1,rt491,rt1,rt0,rt2,rt368,rt0,rt752,rt0,rt863,rt753,rt0,rt3,rt1,rt0,rt0,rt0,rt2,rt2,rt363,(54170884,5127093),rt4,rt857,rt364,(156494199,1689381)] [rt10,rt10,rt10,rt10,rt10,rt10,rt184,rt184,rt301,rt301,rt184,rt161,rt161,rt161,rt864,rt161,rt161,rt161,rt864,rt161,rt161,rt366,rt366,rt364,(156494199,1689381)]]
private theorem success : checkAll pk1_10_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163294474871760,28743178198196080,26756605303996616,39427845873211296,22429260008000964,34574072202442884,35852897186677020,42089066227009296⟩,⟨10163293068734592,23167667212574224,22231155489916308,32227850325505156,19240107563250200,28911510494940172,29602109256190380,36265832879629568⟩,⟨10163292757356480,19460956931455600,16951465369271196,25039538800191668,15314998281270744,23260174105109992,21558563329608356,28294148410268952⟩,⟨10163292555389048,17298709247139538,16951465167303764,23158591288707848,15314998079303312,21412458595272968,21558563127640924,26727733073264172⟩,⟨10163291867895400,16789035938806570,16197223078486258,22056759059587692,14947018425815790,20677790079854708,20531432282343008,25495995846572204⟩,⟨7463654059013388,16789033737745766,15126688691368678,21398291468429248,12816587838809258,20179229655582604,19270506698816976,24445586327717556⟩,⟨5490378626575845,15041174867670534,12937247443982424,20081357907234940,11094265578827842,19298121782703928,16370226004981012,22486561770407188⟩,⟨2487382531764573,12748092147844250,11947556907618292,18366104173697104,9845611983404010,17328430260624766,16370224900149488,21018069794156320⟩,⟨633143457588376,9341246292998606,10055521526696920,17242501262775904,6157935284995488,15587727767579148,14101882525597296,19695979820367944⟩,⟨633142766264244,8272766726164016,10055520835372788,16360662567024904,6157934593671356,14430697323790764,14101881834273164,19009586822936984⟩,⟨633142657060314,8272766616960086,10055520726168858,16360662457820974,6157934484467426,14430697214586834,14101881725069234,19009586713733056⟩,⟨2706470810,7177574589192004,5703900423873909,15456777322913568,5920626889805678,13244740537941112,11624524607208776,18306033419603688⟩,⟨1997221348,7177573879942542,5214528681362927,12392100564084120,5638691695635508,12955827164465502,10853218379777086,18170353848607080⟩]
private theorem credit : claim92 pk1_10_10_2_0 mn introIndices startCap (flat92 44111917865100680) qs92 = true := by decide +kernel
private theorem amount : price pk1_10_10_2_0 lg 44111917865100680 ≤ 85863954744277581 := by decide +kernel
theorem cert : Cert pk1_10_10_2_0 vx1 85863954744277581 := approve _ lg mn tickets _ success 44111917865100680 qs92 credit amount
theorem total : totalFee pk1_10_10_2_0 85863954744277581 ≤ 89300546855579285 := by decide +kernel
end pk1_10_10_2_0_v
namespace pk1_10_10_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,12519988531,498065172],
vx0,
vx0,
vx0,
![0,0,0,516936234],
![669266847556,52188848077,9723046522,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,876571964409,165979320606,509244035],
![25320021846062,0,0,793535271],
vx0,
![45890952979699,428783029319,0,1648],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx22
  | some i => match i.val with
    | 1 => ![720380380892,55813531813,13372966879,223247495]
    | 3 => ![1388992415636,69960895789,21597717461,152095647]
    | 4 => ![1142626136099,65422777705,15927455879,170096831]
    | 5 => ![1264476011635,93547719437,15554624104,470107611]
    | 7 => vx22
    | 9 => ![1367713642861,95242589054,22730261969,433282842]
    | 10 => vx22
    | 12 => ![2441431992955,110778168216,24587160603,334048563]
    | 13 => vx22
    | 15 => ![2184910090303,104702633694,22035325329,372487443]
    | 16 => ![2584575028219,130639187352,31793466009,245429671]
    | 17 => ![2061994431619,106997246487,24155664349,340547211]
    | 18 => ![1264476011635,93547719437,15554624104,470107611]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt4,rt1,rt2,rt0,rt209,rt1,rt358,rt0,rt2,rt359,rt0,(174754060,1494285),rt1,rt0,rt0,rt1,(158826152,1662743),rt1,(101483364,2674018),(40395796,6919229),rt4,rt1,rt24,rt22] [rt17,rt17,rt17,rt17,rt17,rt17,rt84,rt84,rt152,rt152,rt84,rt162,rt162,rt162,rt865,rt162,rt162,rt162,rt865,rt162,rt162,rt60,rt60,rt24,rt22],
quote90 11901 69960105182 6425805032 249532709 997619 173352915 1505893 [rt0,rt1,rt2,rt1,rt0,rt0,rt2,rt0,rt2,rt3,rt846,rt2,rt1,rt2,rt9,rt2,rt3,rt0,rt3,(124016926,2165033),(52638747,5277108),rt0,rt2,(144688481,1832454),rt866] [rt98,rt98,rt98,rt98,rt98,rt98,rt233,rt233,rt2,rt621,rt233,rt198,rt198,rt198,rt867,rt198,rt198,rt198,rt867,rt198,(106787045,2534896),(144688579,1832452),(144688579,1832452),(144688481,1832454),rt866],
quote90 11901 65421992348 6600405389 209571727 1223349 157697520 1675636 [rt0,rt1,rt1,rt0,rt1,(199458569,1289612),rt2,(207450570,1235331),rt2,rt0,(138255053,1929363),rt2,rt2,rt0,rt0,rt2,rt0,rt0,rt14,(108481963,2494472),(48127534,5785797),rt4,(213031268,1203807),(140804740,1890956),(150385571,1759160)] [rt642,rt642,rt642,rt642,rt642,rt642,(73905013,3720873),(73905013,3720873),rt2,rt2,(73905013,3720873),rt493,rt493,rt493,(99152744,2741598),rt493,rt493,rt493,(99152744,2741598),rt493,(97635250,2785601),(140804839,1890955),(140804839,1890955),(140804740,1890956),(150385571,1759160)],
quote90 11901 93546918820 5395700367 142702900 1862363 0 0 [rt3,rt0,rt1,rt0,rt0,rt6,rt2,rt116,rt12,rt3,rt33,rt3,rt0,rt2,rt0,rt2,rt0,rt302,rt0,rt241,rt242,rt0,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt73,rt73,rt73,rt86,rt73,rt73,rt73,rt86,rt73,rt243,rt54,rt54,rt53,rt34],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt0,rt0,rt868,rt2,rt0,rt0,rt116,rt1,rt2,rt33,rt2,rt303,rt1,rt0,rt0,rt0,rt302,rt2,rt241,rt242,rt14,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt30,rt30,rt30,rt86,rt30,rt30,rt30,rt86,rt30,rt243,rt54,rt54,rt53,rt34],
quote90 11901 95241779009 5300782960 183585717 1421116 0 0 [rt0,rt0,rt2,rt2,rt0,rt0,rt2,rt2,rt4,(194907261,1327319),(120080479,2240635),rt2,(187801587,1386188),rt4,rt0,rt0,rt1,rt2,rt4,(118718439,2266794),(43411836,6430180),rt4,(218603662,1172330),(144487863,1835476),rt869] [rt244,rt244,rt244,rt244,rt244,rt244,rt643,rt643,rt870,rt870,rt643,rt31,rt31,rt31,rt871,rt31,rt31,rt31,rt871,rt31,(88068619,3100452),(144487962,1835474),(144487962,1835474),(144487863,1835476),rt869],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt4,rt3,rt6,rt0,rt3,rt0,rt3,rt4,rt0,rt33,rt0,rt303,rt4,rt1,rt0,rt3,rt302,rt0,rt241,rt242,rt4,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt30,rt30,rt30,rt86,rt30,rt30,rt30,rt86,rt30,rt243,rt54,rt54,rt53,rt34],
quote90 11901 110777381902 4234376911 202924386 1260898 0 0 [rt2,rt0,rt2,rt2,rt1,rt2,rt3,rt0,rt0,rt6,(195854534,1319471),rt9,rt9,rt2,rt31,rt1,rt3,rt0,rt9,(128301850,2082737),(63072687,4384630),rt0,rt0,(145759711,1816318),(152047861,1740172)] [rt872,rt872,(131118115,2036869),rt2,rt872,rt872,(104695139,2584788),(104695139,2584788),rt1,rt2,(104695139,2584788),rt494,rt494,rt494,(129942869,2054572),rt494,rt494,rt494,(129942869,2054572),rt494,(127954145,2089415),(145759810,1816316),(145759810,1816316),(145759711,1816318),(152047861,1740172)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt4,rt0,rt4,rt304,rt0,rt1,rt2,rt1,rt0,rt33,rt4,rt303,rt1,rt3,rt1,rt2,rt302,rt0,rt241,rt242,rt14,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt30,rt30,rt30,rt86,rt30,rt30,rt30,rt86,rt30,rt243,rt54,rt54,rt53,rt34],
quote90 11901 104701851054 4073378433 202158876 1267240 0 0 [rt0,rt0,rt1,rt0,rt0,rt0,rt12,rt2,rt6,rt9,(177751366,1469453),rt2,rt3,rt9,rt1,rt9,rt0,rt0,rt3,(121310520,2217011),rt7,rt2,(217883520,1176398),(144011879,1842646),rt22] [rt644,rt644,rt644,rt644,rt644,rt644,rt645,rt645,rt3,rt2,rt645,rt495,rt495,rt495,rt873,rt495,rt495,rt495,rt873,rt495,(118425100,2272428),(144011978,1842644),(144011978,1842644),(144011879,1842646),rt22],
quote90 0 130638405416 0 250671290 991188 0 0 [rt4,rt1,rt1,rt1,rt14,rt0,rt1,rt1,rt0,rt0,rt0,rt2,rt4,rt2,rt0,rt0,rt0,rt0,rt1,(148045151,1785895),(65693778,4201140),rt4,rt1,(150695537,1755620),rt874] [rt87,rt87,rt87,rt87,rt87,rt87,rt245,rt245,rt646,rt646,rt245,rt199,rt199,rt199,rt875,rt199,rt199,rt199,rt875,rt199,(133271495,2004432),(150695636,1755619),(150695636,1755619),(150695537,1755620),rt874],
quote90 11901 106996447086 4733077980 221611524 1155339 0 0 [rt2,rt9,rt3,rt2,rt0,rt0,rt1,rt6,rt2,rt0,rt9,rt0,rt6,rt0,rt6,rt2,rt3,rt12,rt2,(127119667,2105442),(56124808,4943338),rt0,(220080762,1163986),(145464166,1820769),(151275076,1749000)] [rt754,rt754,rt754,rt754,rt3,rt754,(90381062,3020336),(90381062,3020336),rt3,rt0,(90381062,3020336),rt496,rt496,rt496,(115628793,2326133),rt496,rt496,rt496,(115628793,2326133),rt496,(113859140,2366224),(145464265,1820768),(145464265,1820768),(145464166,1820769),(151275076,1749000)],
quote90 11901 93546918820 5610941977 142702900 1862363 0 0 [rt2,rt2,rt4,rt1,rt1,rt0,rt4,rt2,rt1,rt0,rt33,rt4,rt303,rt4,rt4,rt4,rt0,rt2,rt0,rt241,rt242,rt1,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt73,rt73,rt73,rt86,rt73,rt73,rt73,rt86,rt73,rt243,rt54,rt54,rt53,rt34],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt1,rt0,rt1,rt0,rt2,rt116,rt1,rt3,rt33,rt0,rt303,rt1,rt1,rt1,rt2,rt302,rt0,rt241,rt242,rt1,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt30,rt30,rt30,rt86,rt30,rt30,rt30,rt86,rt30,rt243,rt54,rt54,rt53,rt34]]
private theorem success : checkAll pk1_10_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164895995234874,35744779718559188,33758206824359724,46429447393574400,29430861528364072,41575673722805992,42854498707040120,49090667747372400⟩,⟨17164895617606874,30169269761446504,29232758038788588,39229452874377432,26241710112122480,35913113043812444,36603711805062656,43267435428501848⟩,⟨17164895143070746,26462559317169864,23953067754985460,32041141185905928,22316600666985008,30261776490824260,28560165715322612,35295750795983220⟩,⟨16891712344221880,24300311669559448,23953067589723676,30160193711127756,22316600501723224,28414061017692880,28560165550060828,33729335495684084⟩,⟨15925339379815524,23771124305612304,23168470864594100,29056192355510072,21887115009177252,27677997702969792,27530865578265376,32497442393195608⟩,⟨10793274458063418,23370916297252020,22263079179332404,28395558599608480,18363248029652728,27093548271984588,26240484029499268,31446363742170364⟩,⟨9364596752364220,19719704775673632,18985989352259012,26959943749367236,14892877540247878,25744965971878444,22812465218831852,29439698082220760⟩,⟨6010612976806014,17233510644535492,18034844938531560,25045448507503520,14892874845941602,23139450204243620,22812462524525576,27848541576891040⟩,⟨6042653548,10888425202415660,15629998098459540,23483060487183004,8896331581180913,19784750740943024,20151900994423724,26248326245509328⟩,⟨4396166336,9552421205037392,15629996451972328,22519492903429104,8896329934693701,18448746743564760,20151899347936512,25500296960852096⟩,⟨4267097084,9552421075968140,15629996322903076,22519492774359852,8896329805624449,18448746614495508,20151899218867260,25500296831782844⟩,⟨2824390108,8183017223597831,7925398299575105,21531836245954532,8736271285332592,17079342762125196,16661666760517588,24733567059951608⟩,⟨2720544472,8183017119752195,7925398195729469,16108412594937196,8320258397632552,16655708108825878,16245653872817550,24581103584010872⟩]
private theorem credit : claim92 pk1_10_10_8_0 mn introIndices startCap (flat92 51113499178741592) qs92 = true := by decide +kernel
private theorem amount : price pk1_10_10_8_0 lg 51113499178741592 ≤ 91044045099903148 := by decide +kernel
theorem cert : Cert pk1_10_10_8_0 vx1 91044045099903148 := approve _ lg mn tickets _ success 51113499178741592 qs92 credit amount
theorem total : totalFee pk1_10_10_8_0 91044045099903148 ≤ 94480637211204852 := by decide +kernel
end pk1_10_10_8_0_v
namespace pk1_10_2_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,2243041425,498065172],
![0,0,10276947106,0],
![0,0,0,319883943],
![0,108768006428,15182494982,0],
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
vx0,
![75427094262260,1109133683570,189942879846,1124549281],
vx23,
vx0,
![0,139642151808,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx8
  | some i => match i.val with
    | 1 => ![720380379204,55813535777,13372966879,223247218]
    | 3 => ![1434749238540,71754604128,20710816022,147170786]
    | 4 => ![1074197921100,68485859116,17007305459,164307467]
    | 5 => vx8
    | 7 => vx8
    | 9 => ![1372745864219,95003111863,22723640869,437859458]
    | 10 => vx8
    | 12 => ![2239209245507,113018324196,25442124091,357163007]
    | 13 => vx8
    | 15 => ![1982871663971,106501031118,22809077149,387240467]
    | 16 => ![2667826635375,125036205960,29844793789,306871659]
    | 17 => ![2075191926139,107579793408,23757371969,376408539]
    | 18 => vx8
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt2,rt0,rt0,rt0,rt209,rt2,rt358,rt1,rt2,rt359,rt1,rt1,rt0,rt2,rt0,rt3,rt1,rt0,(116440757,2310539),(75764066,3626533),rt1,rt282,rt70,rt63] [rt17,rt17,rt17,rt17,rt17,rt17,rt84,rt84,rt152,rt152,rt84,rt164,rt164,rt164,rt876,rt164,rt164,rt164,rt876,rt164,rt164,rt71,rt71,rt70,rt63],
quote90 11901 71753820976 6356793214 256758619 969792 179238472 1457132 [rt3,rt3,rt1,rt0,rt1,rt3,rt0,rt0,rt0,rt2,(158870661,1662235),rt3,rt0,rt3,rt3,rt1,rt2,rt1,rt6,(136544454,1955130),(88844870,3073558),rt1,(248478282,1003575),rt877,rt878] [rt283,rt283,rt3,rt283,rt283,rt283,rt647,rt647,(168856680,1548164),(168856680,1548164),rt647,rt165,rt165,rt165,rt3,rt165,rt165,rt165,rt0,rt165,rt165,rt879,rt879,rt877,rt878],
quote90 11901 68485077700 6482555565 202924386 1260898 168389101 1553505 [rt1,rt1,rt3,rt1,rt2,(211870634,1210363),rt0,rt1,rt2,rt0,(133425952,2002105),rt0,rt0,rt0,rt0,rt2,rt0,rt0,rt1,(126397849,2119305),(82242813,3331353),rt14,(244640447,1025254),rt880,rt881] [rt246,rt246,rt246,rt246,rt246,rt246,rt648,rt648,rt882,rt882,rt648,rt166,rt166,rt166,rt883,rt166,rt166,rt166,rt883,rt166,rt166,rt884,rt884,rt880,rt881],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt3,rt2,rt2,rt3,rt3,rt116,rt3,rt3,rt33,rt2,rt0,rt3,rt0,rt0,rt1,rt0,rt1,rt247,rt248,rt1,rt885,rt249,rt250] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt251,rt251,rt249,rt250],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt3,rt0,rt4,rt2,rt488,rt4,rt0,rt0,rt0,rt33,rt2,rt0,rt2,rt0,rt2,rt3,rt4,rt1,rt247,rt248,rt1,rt1,rt249,rt250] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt251,rt251,rt249,rt250],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt0,rt1,rt1,rt0,rt0,rt2,rt1,rt2,rt14,rt0,rt755,rt1,rt2,rt14,rt1,rt0,rt1,rt4,rt4,(138153708,1930889),(78872252,3479051),rt4,rt1,(164636073,1596376),(162391986,1622011)] [rt47,rt47,rt47,rt47,rt47,rt47,rt185,rt185,rt305,rt305,rt185,rt167,rt167,rt167,rt886,rt167,rt167,rt167,rt886,rt167,rt167,(164636172,1596375),(164636172,1596375),(164636073,1596376),(162391986,1622011)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt2,rt0,rt1,rt0,rt2,rt3,rt4,rt0,rt33,rt2,rt4,rt4,rt4,rt0,rt1,rt4,rt1,rt247,rt248,rt1,rt885,rt249,rt250] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt251,rt251,rt249,rt250],
quote90 11901 113017531666 4136136387 233413908 1088670 0 0 [rt1,rt2,rt1,rt0,rt0,rt9,rt2,rt0,rt0,rt9,(181583345,1437705),rt3,rt12,rt6,rt9,rt0,rt1,rt0,rt3,(145601607,1818699),(94738058,2869611),rt1,rt4,(166498048,1575107),(164156677,1601853)] [rt649,rt649,rt649,rt649,rt649,rt649,(97066395,2802096),(97066395,2802096),rt0,rt2,(97066395,2802096),rt369,rt369,rt369,(195180128,1325058),rt369,rt369,rt369,(195180128,1325058),rt369,rt369,(166498146,1575106),(166498146,1575106),(166498048,1575107),(164156677,1601853)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt4,rt2,rt868,rt304,rt2,rt0,rt2,rt2,rt3,rt33,rt4,rt0,rt0,rt1,rt4,rt2,rt4,rt3,rt247,rt248,rt4,rt885,rt249,rt250] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt251,rt251,rt249,rt250],
quote90 11901 106500237087 3987481512 202924386 1260898 0 0 [rt2,rt1,rt0,rt2,rt1,rt1,rt6,rt1,rt9,rt6,rt2,rt2,rt0,rt6,rt0,rt6,rt3,rt0,rt1,(138387781,1927363),(90044262,3032005),rt2,(249175499,999637),(164694591,1595708),rt63] [rt650,rt650,rt650,rt650,rt650,rt650,(87396198,3123749),(87396198,3123749),(173769760,1502440),rt0,(87396198,3123749),rt370,rt370,rt370,rt0,rt370,rt370,rt370,rt0,rt370,rt370,(164694690,1595707),(164694690,1595707),(164694591,1595708),rt63],
quote90 0 125035419978 0 250671290 991188 0 0 [rt4,rt0,rt1,rt0,rt4,rt1,rt0,rt0,rt0,rt2,(211831575,1210584),rt2,rt1,rt1,rt1,rt1,rt2,rt4,rt4,(157663716,1676022),(102586468,2642031),rt4,rt1,(169513575,1540661),(165029625,1591881)] [rt651,rt651,rt651,rt651,rt651,rt651,(113235755,2381092),(113235755,2381092),rt0,(225146521,1135371),(113235755,2381092),rt371,rt371,rt371,(211349488,1213307),rt371,rt371,rt371,(211349488,1213307),rt371,rt371,(169513674,1540659),(169513674,1540659),(169513575,1540661),(165029625,1591881)],
quote90 11901 107579002099 4709267355 217957467 1175980 0 0 [rt6,rt0,rt2,rt1,rt2,rt0,rt3,rt6,rt2,rt2,rt2,rt0,rt3,rt2,rt6,rt2,rt2,rt12,rt12,(140985848,1888228),(91734737,2973437),rt4,(250158188,994086),(165344108,1588289),(163822630,1605668)] [rt756,rt756,rt756,rt756,rt3,rt756,(90878929,3003087),(90878929,3003087),rt0,rt2,(90878929,3003087),rt372,rt372,rt372,(188992662,1376320),rt372,rt372,rt372,(188992662,1376320),rt372,rt372,(165344207,1588287),(165344108,1588289),(165344108,1588289),(163822630,1605668)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt1,rt868,rt2,rt2,rt4,rt0,rt0,rt0,rt33,rt4,rt0,rt14,rt4,rt4,rt1,rt1,rt0,rt247,rt248,rt4,rt885,rt249,rt250] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt251,rt251,rt249,rt250],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt1,rt2,rt3,rt0,rt3,rt116,rt2,rt3,rt33,rt0,rt1,rt0,rt3,rt1,rt2,rt0,rt2,rt247,rt248,rt14,rt1,rt249,rt250] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt251,rt251,rt249,rt250]]
private theorem success : checkAll pk1_10_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164904863534252,35744788586858576,33758215692659112,46429456261873792,29430870396663460,41575682591105376,42854507575339512,49090676615671792⟩,⟨17164904410482808,30169278554322444,29232766831664512,39229461667253376,26241718904998416,35913121836688388,36603720597938592,43267444221377792⟩,⟨17164903312273424,26462567486372544,23953075924188132,32041149355108604,22316608836187688,30261784660026936,28560173884525276,35295758965185892⟩,⟨16891720501672962,24300319827010536,23953075747174752,30160201868578836,22316608659174308,28414069175143964,28560173707511896,33729343653135160⟩,⟨15925346234622058,23771131160418852,23168477719400636,29056199210316612,21887121863983796,27678004557776340,27530872433071904,32497449248002144⟩,⟨10793281331265500,23359046460463020,22263086052534460,28395565472810536,18363254902854772,27097209517491576,26240490902701332,31446370615372416⟩,⟨9364600442632858,19733281848789188,18985993042527664,26956554093924156,14892881230516540,25744969662147080,22812468909100500,29439701772489400⟩,⟨6427969087915294,17243829157610498,17930510920372796,25042873888853308,14892878853636456,23139454211938452,22812466532220416,27848545584585872⟩,⟨10180398160,10888429340160272,15630002236204156,23483064624927608,8896335718925524,19784754878687636,20151905132168344,26248330383253932⟩,⟨8554553960,9552425363425016,15630000610359956,22519497061816728,8896334093081324,18448750901952384,20151903506324144,25500301119239720⟩,⟨8425836332,9552425234707388,15630000481642328,22519496933099100,8896333964363696,18448750773234756,20151903377606516,25500300990522092⟩,⟨5622540036,8183020021747759,7925401097725033,21531839044104460,8736274083482520,17079345560275124,16661669558667516,24733569858101536⟩,⟨5521326984,8183019920534707,7925400996511981,16108415395719708,8320261198415064,16655710909608390,16245656673600062,24581106384793384⟩]
private theorem credit : claim92 pk1_10_2_0_0 mn introIndices startCap (flat92 51113507322968600) qs92 = true := by decide +kernel
private theorem amount : price pk1_10_2_0_0 lg 51113507322968600 ≤ 98873487244363628 := by decide +kernel
theorem cert : Cert pk1_10_2_0_0 vx1 98873487244363628 := approve _ lg mn tickets _ success 51113507322968600 qs92 credit amount
theorem total : totalFee pk1_10_2_0_0 98873487244363628 ≤ 102310079355665332 := by decide +kernel
end pk1_10_2_0_0_v
namespace pk1_14_10_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![73816440972,45286882020,0,435066951],
vx0,
![0,127645609781,11587356729,0],
![0,0,0,1213378495],
vx0,
![840461930408,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,864771796580,192727513130,0],
![74662182648481,0,0,446327680],
![0,396482185265,0,0],
vx23,
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx9
  | some i => match i.val with
    | 1 => ![720380384171,55813559915,13372966879,223247555]
    | 3 => ![1385615162100,71120602567,21663180941,148911521]
    | 4 => ![1046758386100,69754696789,17440318306,159361337]
    | 5 => vx9
    | 7 => vx9
    | 9 => ![1406093951139,93416142330,22302980544,470107566]
    | 10 => vx9
    | 12 => ![2171483507224,102710004566,26867721293,340878517]
    | 13 => vx9
    | 15 => ![1882466570139,107308910676,23265965169,382021317]
    | 16 => ![2578379180770,130420053114,31938492189,282954477]
    | 17 => ![1948131929890,102709876872,24084294309,372672937]
    | 18 => vx9
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt2,rt2,rt209,rt1,rt320,rt0,rt290,rt213,rt0,rt279,rt0,rt2,rt1,rt0,rt280,rt4,rt281,rt181,rt4,rt482,rt110,rt83] [rt17,rt17,rt17,rt17,rt17,rt17,rt48,rt48,rt82,rt82,rt48,rt7,rt7,rt7,rt66,rt7,rt7,rt7,rt66,rt7,rt7,rt111,rt111,rt110,rt83],
quote90 11901 71119819265 6381185936 250671290 991188 177158180 1474367 [rt1,rt0,rt2,rt0,rt2,rt9,rt0,(160337629,1645478),rt0,rt3,(137053824,1947457),rt3,rt0,rt6,rt3,rt3,rt0,rt0,rt12,(95002639,2861939),(50950607,5459269),rt1,(235651205,1076032),rt887,rt888] [rt200,rt200,rt200,rt200,rt200,rt200,(93936958,2897140),(93936958,2897140),(145668518,1817691),rt3,(93936958,2897140),rt373,rt373,rt373,rt6,rt373,rt373,rt373,rt3,rt373,rt373,rt889,rt889,rt887,rt888],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt0,rt0,rt1,rt0,rt0,(216847796,1182248),rt2,(131012197,2038464),rt0,(183642157,1420648),(113140157,2383372),rt0,rt0,rt2,rt3,rt0,rt1,(175929298,1484548),rt1,(83433154,3282791),(44745805,6234961),rt4,rt1,rt631,rt632] [rt201,rt201,rt201,rt201,rt201,rt201,(77546484,3541958),(77546484,3541958),(120251727,2237346),(120251727,2237346),(77546484,3541958),rt374,rt374,rt374,(118199572,2276759),rt374,rt374,rt374,(118199572,2276759),rt374,rt374,rt634,rt634,rt631,rt632],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt1,rt1,rt1,rt2,rt9,rt2,rt55,rt2,rt6,rt252,rt12,rt0,rt2,rt2,rt1,rt0,rt652,rt0,rt653,rt654,rt2,rt0,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt12,rt100,rt56,rt42,rt42,rt42,rt284,rt42,rt42,rt42,rt9,rt42,rt655,rt52,rt52,rt50,rt51],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt1,rt0,rt4,rt0,rt0,rt1,rt55,rt0,rt890,rt252,rt0,(172588274,1512228),rt0,rt0,rt1,(183391725,1422723),rt652,rt0,rt653,rt654,rt14,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt42,rt42,rt42,rt284,rt42,rt42,rt42,rt284,rt42,rt655,rt52,rt52,rt50,rt51],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt0,rt2,rt1,rt1,rt1,rt0,rt1,(154881749,1707800),rt0,rt3,(104439685,2590881),rt0,(183806421,1419288),rt14,rt2,rt1,(228988729,1113667),(167053438,1568763),rt4,(92850182,2934792),(42488322,6572190),rt1,(234837064,1080631),(155217474,1703965),(156787280,1686033)] [rt5,rt5,rt5,rt5,rt5,rt5,rt656,rt656,rt891,rt891,rt656,rt375,rt375,rt375,(112236251,2404931),rt375,rt375,rt375,(112236251,2404931),rt375,rt375,(155217573,1703964),(155217573,1703964),(155217474,1703965),(156787280,1686033)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt2,rt0,rt1,rt2,rt0,rt0,rt55,rt4,rt2,rt252,rt2,rt0,rt4,(238087511,1062270),rt0,rt0,rt652,rt2,rt653,rt654,rt14,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt42,rt42,rt42,rt284,rt42,rt42,rt42,rt284,rt42,rt655,rt52,rt52,rt50,rt51],
quote90 11901 102709085939 4588207553 246492786 1014791 0 0 [rt2,rt0,rt1,rt1,rt0,rt3,rt1,rt0,rt0,rt6,(158454476,1666989),rt3,rt2,rt12,rt3,rt0,rt0,rt0,rt3,(105356322,2569019),(56503366,4909931),rt2,rt1,(158344009,1668251),(158346118,1668227)] [rt3,rt3,rt3,rt3,rt3,rt3,(108605007,2491537),(108605007,2491537),(168414336,1553217),rt2,(108605007,2491537),rt376,rt376,rt376,rt6,rt376,rt376,rt376,rt3,rt376,rt376,(158344108,1668250),(158344108,1668250),(158344009,1668251),(158346118,1668227)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt4,rt2,rt4,rt304,rt0,rt306,rt55,rt4,rt2,rt252,rt4,rt0,rt4,rt0,rt1,rt2,rt652,rt2,rt653,rt654,rt1,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt42,rt42,rt42,rt284,rt42,rt42,rt42,rt284,rt42,rt655,rt52,rt52,rt50,rt51],
quote90 11901 107308117401 3948894451 202924386 1260898 0 0 [rt1,rt1,rt0,rt1,rt0,rt1,rt6,rt2,rt6,rt6,(138058070,1932330),rt0,rt1,rt6,rt0,rt6,rt0,rt2,rt1,(95488496,2847850),(51211176,5431107),rt0,(235834975,1074994),(155877053,1696431),(157757489,1674951)] [rt657,rt657,rt657,rt657,rt657,rt657,(94625270,2873292),(94625270,2873292),(146735887,1801613),rt12,(94625270,2873292),rt377,rt377,rt377,(135278358,1974202),rt377,rt377,rt377,(135278358,1974202),rt377,rt377,(155877152,1696430),(155877152,1696430),(155877053,1696431),(157757489,1674951)],
quote90 0 130419261221 0 250671290 991188 0 0 [rt4,rt0,rt1,rt0,rt4,rt0,rt3,rt1,rt2,rt0,(187169767,1391423),rt2,rt0,rt1,rt0,rt4,rt0,rt1,rt2,(119248844,2256607),(63954030,4322565),rt1,(244822050,1024229),rt625,rt626] [rt77,rt77,rt77,rt77,rt77,rt77,(128286524,2083032),(128286524,2083032),(198934563,1293953),(198934563,1293953),(128286524,2083032),rt378,rt378,rt378,(168939611,1547217),rt378,rt378,rt378,(168939611,1547217),rt378,rt378,rt628,rt628,rt625,rt626],
quote90 11901 102709085939 4908314215 202924386 1260898 0 0 [rt9,rt3,rt2,rt0,rt0,rt1,rt0,rt9,rt0,rt0,rt12,rt3,rt6,rt2,rt6,rt1,rt2,rt9,rt3,(97730494,2782839),(52413576,5301152),rt0,(236682985,1070204),(156437552,1690028),(157891227,1673423)] [rt3,rt3,rt3,rt3,rt3,rt3,(97801506,2780780),(97801506,2780780),(151661292,1744588),rt2,(97801506,2780780),rt379,rt379,rt379,(138454594,1926357),rt379,rt379,rt379,(138454594,1926357),rt379,rt379,(156437651,1690027),(156437651,1690027),(156437552,1690028),(157891227,1673423)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt1,rt2,rt1,rt0,rt0,rt306,rt55,rt4,rt3,rt252,rt4,(172588274,1512228),rt4,(238087511,1062270),rt4,rt0,rt652,rt0,rt653,rt654,rt4,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt42,rt42,rt42,rt284,rt42,rt42,rt42,rt284,rt42,rt655,rt52,rt52,rt50,rt51],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt1,rt1,rt3,rt0,rt0,rt55,rt0,rt2,rt252,rt0,rt2,rt0,rt0,rt14,rt0,rt652,rt0,rt653,rt654,rt4,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt42,rt42,rt42,rt284,rt42,rt42,rt42,rt284,rt42,rt655,rt52,rt52,rt50,rt51]]
private theorem success : checkAll pk1_14_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164906368431402,35744790091755720,33758217197556260,46429457766770936,29430871901560604,41575684096002520,42854509080236656,49090678120568936⟩,⟨17164904269288346,30169278413127976,29232766690470060,39229461526058904,26241718763803952,35913121695493920,36603720456744136,43267444080183328⟩,⟨17164903991860026,26462568165959144,23953076603774740,32041150034695208,22316609515774288,30261785339613532,28560174564111896,35295759644772484⟩,⟨16891721229187438,24300320554525008,23953076474689236,30160202596093316,22316609386688784,28414069902658440,28560174435026392,33729344380649632⟩,⟨15925346799533944,23771131725330740,23168478284312528,29056199775228500,21887122428895684,27678005122688232,27530872997983812,32497449812914036⟩,⟨10793281894921270,23296917128742484,22263086616190240,28395566036466308,18363255466510552,27116326972032392,26240491466357108,31446371179028216⟩,⟨6935298097401391,20571835870128756,18985999209241968,26938808861959512,14892887397230850,25744975828861384,22812475075814808,29439707939203724⟩,⟨6935288359271303,17297785594490700,17803679609364174,25029383286463672,14892877659100762,23139453017402752,22812465337684720,27848544390050192⟩,⟨9024110384,10888428183872496,15630001079916364,23483063468639844,11950368787746384,18775052611241500,20151903975880552,26248329226966156⟩,⟨7241508592,9552424050379648,15629999297314572,22519495748771364,11950367005144592,17937666310419448,20151902193278760,25500299806194352⟩,⟨7117549136,9552423926420192,15629999173355108,22519495624811908,11950366881185136,17937666186459992,20151902069319320,25500299682234896⟩,⟨6045831980,8183020445039703,7925401521016977,21531839467396404,8736274506774464,17079345983567068,16661669981959460,24733570281393480⟩,⟨5945559944,8183020344767667,7925401420744941,16108415819952668,8320261622648024,16655711333841350,16245657097833022,24581106809026344⟩]
private theorem credit : claim92 pk1_14_10_0_0 mn introIndices startCap (flat92 51113515338297696) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_10_0_0 lg 51113515338297696 ≤ 92644546442884889 := by decide +kernel
theorem cert : Cert pk1_14_10_0_0 vx1 92644546442884889 := approve _ lg mn tickets _ success 51113515338297696 qs92 credit amount
theorem total : totalFee pk1_14_10_0_0 92644546442884889 ≤ 96081138554186593 := by decide +kernel
end pk1_14_10_0_0_v
namespace pk1_14_10_10_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,0,3247544184,0],
vx0,
![0,0,0,935081087],
![581576239313,65863689609,9765249706,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![48789013289,872407433768,6364350467,681659934],
![71796812166804,0,170270657813,0],
vx23,
![0,420847057162,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984862778,81563293294,14241182326,515609297]
  | some i => match i.val with
    | 1 => ![720380381832,55813551367,13372966923,223247555]
    | 3 => ![1306015224099,70093494324,23206059645,151731643]
    | 4 => ![1008402018708,69915940320,18045609374,152219069]
    | 5 => ![1070774186671,87761579966,17956416418,459644765]
    | 7 => ![959470782938,84093044720,15890806680,490760285]
    | 9 => ![1232237976938,93878027664,20667468585,418808377]
    | 10 => ![856901864938,81563293294,14241182326,515609297]
    | 12 => ![1559434497990,95550660420,26161262142,340670825]
    | 13 => ![860211695938,81563293294,14241182326,515609297]
    | 15 => ![1615175180182,95550616768,21552017002,405483145]
    | 16 => ![2036530346938,132361602900,34171932698,250902706]
    | 17 => ![1342013367426,90071472128,20035030098,428334877]
    | 18 => ![856901864938,81563293294,14241182326,515609297]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt1,rt2,rt0,rt288,(188351593,1381632),rt731,rt2,(113389767,2377419),(69858339,3941847),rt4,rt102,rt0,rt0,rt0,(178282131,1465055),rt103,rt0,rt144,rt78,rt14,rt107,rt24,rt22] [rt25,rt25,rt25,rt25,rt25,rt25,rt134,rt134,rt559,rt559,rt134,rt7,rt7,rt7,rt41,rt7,rt7,rt7,rt41,rt7,rt79,rt60,rt60,rt24,rt22],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt2,rt1,rt1,rt3,rt0,rt12,rt3,rt2,rt0,rt6,(111187531,2429943),rt12,rt3,rt3,rt12,rt0,rt0,(155299032,1703034),rt6,(99229680,2739368),rt892,rt0,rt0,rt380,rt381] [rt253,rt253,rt253,rt253,rt253,rt253,(76208151,3605461),(76208151,3605461),rt2,rt3,(76208151,3605461),rt497,rt497,rt497,(104338955,2593283),rt497,rt497,rt497,rt31,rt497,rt893,rt382,rt382,rt380,rt381],
quote90 11901 69915156494 6427534398 237442172 1065916 173205429 1507115 [rt0,rt3,rt0,rt0,rt0,(169711928,1538395),rt0,(125316673,2140070),rt3,(146381936,1806945),(90184495,3027146),rt1,(147298046,1794429),rt2,rt2,rt0,rt0,rt3,rt4,(85091460,3215138),(34942494,8020834),rt1,(215226246,1191408),rt894,rt895] [rt254,rt254,rt254,rt254,rt254,rt254,(61812629,4473365),(61812629,4473365),(129500841,2061231),(129500841,2061231),(61812629,4473365),rt498,rt498,rt498,(89943433,3035498),rt498,rt498,rt498,(89943433,3035498),rt498,(70887055,3885668),rt896,rt896,rt894,rt895],
quote90 11901 87760792737 5625542445 143728077 1846921 0 0 [rt0,rt2,rt1,rt2,rt1,rt9,rt2,(124697276,2151966),rt2,rt9,(89122904,3063926),rt9,(146106448,1811095),rt9,rt2,rt2,rt2,rt3,rt1,(84847095,3225107),(34667047,8086217),rt1,rt1,rt897,rt898] [rt255,rt255,rt255,rt255,rt255,rt255,(61085012,4530448),(61085012,4530448),(127976445,2088987),(127976445,2088987),(61085012,4530448),rt499,rt499,rt499,(89215816,3060707),rt499,rt499,rt499,(89215816,3060707),rt499,(70328261,3916180),rt899,rt899,rt897,rt898],
quote90 11901 84092261727 5667839297 128787993 2073401 0 0 [rt2,rt0,rt2,rt4,rt0,rt2,(223814119,1142897),(110352761,2449852),rt2,(131909270,2024952),(81268026,3371121),rt0,(137289620,1943905),rt1,rt0,rt2,rt0,(124776398,2150446),rt1,(79187889,3464074),(32628967,8599510),rt4,rt1,(140779638,1891334),(149854878,1765223)] [rt658,rt658,rt658,rt658,rt658,rt658,(55701263,4980714),(55701263,4980714),(116697196,2305614),(116697196,2305614),(55701263,4980714),rt500,rt500,rt500,(83832067,3266517),rt500,rt500,rt500,(83832067,3266517),rt500,(66193654,4170017),(140779736,1891333),(140779736,1891333),(140779638,1891334),(149854878,1765223)],
quote90 11901 93877236894 5355363544 165401039 1587638 0 0 [rt2,rt1,rt0,rt0,rt0,rt2,rt1,(143524029,1849994),rt1,(163154080,1613305),(100517651,2702020),rt2,(158896654,1661938),rt4,rt2,rt1,(227569306,1121685),(144414065,1836587),rt4,(92274636,2954732),(37623605,7438587),rt1,(217943199,1176061),rt900,rt901] [rt256,rt256,rt256,rt256,rt256,rt256,(68894994,4001827),(68894994,4001827),(144338784,1837721),rt3,(68894994,4001827),rt501,rt501,rt501,(97025798,2803273),rt501,rt501,rt501,(97025798,2803273),rt501,(76326165,3599862),rt902,rt902,rt900,rt901],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt0,rt1,rt2,rt2,rt197,rt285,rt257,(230043672,1107708),rt903,rt904,rt1,(129164716,2066294),rt4,(239069930,1056721),rt2,rt0,(117392036,2292269),rt2,rt905,rt906,rt4,rt659,rt168,rt383] [rt10,rt10,rt10,rt10,rt10,rt10,rt258,rt258,rt384,rt384,rt258,rt74,rt74,rt74,rt907,rt74,rt74,rt74,rt907,rt74,rt908,rt169,rt169,rt168,rt383],
quote90 11901 95549828326 4902172821 209320062 1224771 0 0 [rt2,rt0,rt3,rt2,rt1,rt6,rt0,rt3,rt3,rt2,(123608458,2172877),rt6,rt6,rt6,rt6,rt1,rt2,(167970344,1558289),rt6,(107326125,2522039),(43614903,6398954),rt0,rt0,(147814196,1788533),(151076800,1751265)] [rt3,rt3,rt3,rt3,rt3,rt3,(84721478,3230232),(84721478,3230232),(177496134,1471567),rt0,(84721478,3230232),rt502,rt502,rt502,(112852282,2390238),rt502,rt502,rt502,(112852282,2390238),rt502,(88480575,3086180),(147814295,1788532),(147814295,1788532),(147814196,1788533),(151076800,1751265)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt1,rt491,rt2,rt638,rt859,rt3,rt285,rt257,(230769489,1103608),(120539389,2231821),(74263152,3701317),rt0,(129426893,2062344),rt0,rt2,rt1,rt0,(117630317,2287692),rt1,rt905,(30811435,9114469),rt4,rt1,rt168,rt909] [rt10,rt10,rt10,rt10,rt10,rt10,rt307,rt307,rt565,rt565,rt307,rt74,rt74,rt74,(79030913,3471522),rt74,rt74,rt74,(79030913,3471522),rt74,(62506467,4424504),rt169,rt169,rt168,rt909],
quote90 11901 95549828326 4510509592 197724856 1303976 0 0 [rt1,rt0,rt1,rt1,rt1,rt2,rt6,(149666726,1767372),rt3,rt3,(127542170,2097327),rt2,rt0,rt12,rt2,rt3,rt2,rt2,rt2,rt12,(44635570,6250570),rt0,(218859829,1170883),(144657179,1832925),rt22] [rt3,rt3,rt3,rt3,rt3,rt3,(87417652,3123005),(87417652,3123005),(151216774,1749666),(151216774,1749666),(87417652,3123005),rt503,rt503,rt503,(115548456,2327676),rt503,rt503,rt503,(115548456,2327676),rt503,(90551181,3014442),(144657278,1832924),(144657278,1832924),(144657179,1832925),rt22],
quote90 0 132360818231 0 202924386 1260898 0 0 [rt1,rt1,rt4,rt1,rt4,rt3,rt0,(237305028,1066690),rt1,rt1,(157277877,1680429),rt0,rt1,rt1,rt1,rt4,rt2,rt0,rt2,(129273167,2064660),(52350999,5307915),rt4,(231937462,1097010),rt910,rt911] [rt660,rt660,rt1,rt1,rt0,rt660,(107798564,2510771),(107798564,2510771),rt1,rt1,(107798564,2510771),rt504,rt504,rt504,(135929368,1964395),rt504,rt504,rt504,rt3,rt504,(106203297,2548818),rt912,rt912,rt910,rt911],
quote90 11901 90070685530 5424880379 180136020 1449696 0 0 [rt6,rt0,rt12,rt1,rt1,rt2,rt0,(139132092,1916152),rt0,rt0,rt12,rt0,rt9,rt1,rt2,rt0,rt9,rt9,rt9,(90541926,3014763),(39633706,7056123),rt0,(217287822,1179763),(143618147,1848577),rt22] [rt6,rt6,rt6,rt6,rt6,rt6,(74204833,3704502),(74204833,3704502),(141966852,1873451),rt3,(74204833,3704502),rt505,rt505,rt505,(102335637,2649304),rt505,rt505,rt505,(102335637,2649304),rt505,(80404011,3406370),(143618246,1848575),(143618246,1848575),(143618147,1848577),rt22],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt3,rt0,rt1,rt1,rt197,rt285,rt257,rt1,rt903,rt904,rt4,(129164716,2066294),rt4,rt1,rt4,(184148453,1416454),(117392036,2292269),rt3,rt905,rt906,rt4,rt659,rt168,rt383] [rt10,rt10,rt10,rt10,rt10,rt10,rt258,rt258,rt384,rt384,rt258,rt74,rt74,rt74,rt907,rt74,rt74,rt74,rt907,rt74,rt908,rt169,rt169,rt168,rt383],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt0,rt1,rt2,rt3,rt368,rt285,rt257,rt2,(120169784,2238920),(74035442,3713751),rt0,(129171297,2066195),rt3,rt1,rt4,rt2,(117398017,2292154),rt0,rt905,(30752352,9132380),rt14,rt659,rt168,rt913] [rt10,rt10,rt10,rt10,rt10,rt10,rt661,rt661,rt914,rt914,rt661,rt74,rt74,rt74,(78874840,3478928),rt74,rt74,rt74,(78874840,3478928),rt74,(62386607,4432945),rt169,rt169,rt168,rt913]]
private theorem success : checkAll pk1_14_10_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163301444573224,28743185167897544,26756612273698076,39427852842912760,22429266977702424,34574079172144344,35852904156378484,42089073196710752⟩,⟨10163298317071560,23167672460911192,22231160738253272,32227855573842120,19240112811587164,28911515743277136,29602114504527340,36265838127966536⟩,⟨10163298158319108,19460962332418224,16951470770233822,25039544201154296,15315003682233370,23260179506072612,21558568730570980,28294153811231576⟩,⟨10163298002093538,17298714693844024,16951470614008252,23158596735412336,15315003526007800,21412464041977448,21558568574345408,26727738519968664⟩,⟨10163297113204764,16789041184115928,16197228323795620,22056764304897060,14947023671125150,20677795325164064,20531437527652368,25496001091881572⟩,⟨6672933878371947,16789040518936660,15442986257292494,21398298249620152,12816594620000130,20179236436773500,19270513480007860,24445593108908456⟩,⟨5490541722148241,15114215472405714,12937252356040374,20081362819292904,11039194372728868,19298126694761888,16370230917038960,22486566682465164⟩,⟨3053662313169704,12803632653723546,11763993174887602,18366106384204000,9885610908685212,17315209067471604,16370227110656370,21018072004663232⟩,⟨552647379686402,9367862505032242,10021926708489498,17253611344053382,6234272100096634,15562493104783184,14101884947800284,19695982242570956⟩,⟨552646618003808,8286240255577152,10021925946806904,16366287314203440,6234271338414040,14417925348660520,14101884186117690,19009589174781536⟩,⟨552646338260146,8286239975833490,10021925667063242,16366287034459778,6234271058670378,14417925068916858,14101883906374034,19009588895037872⟩,⟨3855300922,7177575738022116,5703901572704021,15456778471743680,5920628038635790,13244741686771224,11624525756038888,18306034568433800⟩,⟨3146054196,7177575028775390,5214529830195775,12392101712916968,5638692844468356,12955828313298350,10853219528609934,18170354997439928⟩]
private theorem credit : claim92 pk1_14_10_10_0 mn introIndices startCap (flat92 44111908770369400) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_10_10_0 lg 44111908770369400 ≤ 80540102834342286 := by decide +kernel
theorem cert : Cert pk1_14_10_10_0 vx1 80540102834342286 := approve _ lg mn tickets _ success 44111908770369400 qs92 credit amount
theorem total : totalFee pk1_14_10_10_0 80540102834342286 ≤ 83976694945643990 := by decide +kernel
end pk1_14_10_10_0_v
namespace pk1_14_14_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,25655534385,0,314570786],
vx0,
![0,157434967228,8981358517,0],
vx0,
![0,0,0,1575783884],
![705164311279,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,197828056990,195333511342,0],
![74871296708582,657660161555,0,204420103],
vx0,
![0,395607753489,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx24
  | some i => match i.val with
    | 1 => ![720380386662,55813545078,13372966879,223247375]
    | 3 => ![1385615162100,71120602567,21663180941,148911521]
    | 4 => ![1046758386100,69754696789,17440318443,159361150]
    | 5 => vx24
    | 7 => ![1264476012785,93416142330,15554623699,470108770]
    | 9 => ![1397745676470,93416186574,22761837389,470107566]
    | 10 => ![1264476012785,93416142330,15554623699,470108770]
    | 12 => ![2164722339139,104017208616,26783461609,341840470]
    | 13 => vx24
    | 15 => ![1903485945869,102709876872,23527912251,379029590]
    | 16 => ![2578379185061,130420053114,31938492189,282954290]
    | 17 => ![2030391613139,102080412828,25109421029,360963550]
    | 18 => vx24
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt0,rt0,rt1,rt209,rt2,rt320,rt1,rt915,rt916,rt1,(151153828,1750385),rt4,rt0,rt2,(160674098,1641634),(137376956,1942590),rt3,(65150004,4238343),(34940414,8021327),rt1,rt482,rt110,rt83] [rt17,rt17,rt17,rt17,rt17,rt17,rt662,rt662,rt17,rt17,rt662,rt385,rt385,rt385,(112086814,2408495),rt385,rt385,rt385,(112086814,2408495),rt385,rt385,rt111,rt111,rt110,rt83],
quote90 11901 71119819265 6381185936 250671290 991188 177158180 1474367 [rt2,rt0,rt2,rt2,rt0,rt6,rt0,(160337629,1645478),rt0,rt12,(131844477,2025928),rt6,rt0,rt6,rt2,rt0,rt0,rt0,rt6,(87862918,3107579),(47121521,5913746),rt1,rt1,rt887,rt888] [rt200,rt200,rt200,rt200,rt200,rt200,(109741320,2464435),(109741320,2464435),rt200,rt200,rt9,rt386,rt386,rt386,rt6,rt386,rt386,rt386,rt3,rt386,rt386,rt889,rt889,rt887,rt888],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt0,rt0,rt1,rt2,rt0,(216847796,1182248),rt0,(131012197,2038464),rt0,(175186665,1490701),(107930810,2507617),rt3,rt0,rt0,rt0,rt0,rt2,(160874290,1639347),rt4,(76293433,3601415),(40916719,6830029),rt1,(231275182,1100752),rt631,rt632] [rt201,rt201,rt201,rt201,rt201,rt201,(89836676,3039197),(89836676,3039197),rt201,rt201,(89836676,3039197),rt387,rt387,rt387,(131258452,2034755),rt387,rt387,rt387,(131258452,2034755),rt387,rt387,rt634,rt634,rt631,rt632],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt3,rt0,rt0,rt1,rt12,rt6,rt55,rt3,rt3,rt88,rt2,rt663,rt3,rt2,rt0,rt2,rt3,rt0,rt664,rt665,rt0,rt0,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt43,rt43,rt43,rt286,rt43,rt43,rt43,rt6,rt43,rt666,rt52,rt52,rt50,rt51],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt2,rt2,rt4,rt1,rt2,rt0,rt55,rt1,rt119,rt88,rt1,rt663,rt2,(215227878,1191399),rt2,rt917,(141802758,1875923),rt0,rt664,rt665,rt4,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt43,rt43,rt43,rt286,rt43,rt43,rt43,rt286,rt43,rt666,rt52,rt52,rt50,rt51],
quote90 11901 93415347954 5373838729 187616868 1387719 0 0 [rt0,rt2,rt0,rt1,rt0,rt3,rt2,(158068254,1671401),rt1,rt2,(98641190,2756432),rt0,(166580321,1574167),rt1,rt0,rt2,rt1,rt2,rt1,rt31,(38506371,7266688),rt4,rt1,(155531760,1700375),(156770277,1686228)] [rt5,rt5,rt5,rt5,rt5,rt5,(82104420,3336999),(82104420,3336999),(104841408,2581300),(104841408,2581300),(82104420,3336999),rt388,rt388,rt388,(123526196,2174457),rt388,rt388,rt388,(123526196,2174457),rt388,rt388,(155531859,1700374),(155531859,1700374),(155531760,1700375),(156770277,1686228)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt0,rt3,rt1,rt2,rt0,rt0,rt55,rt1,rt119,rt88,rt2,rt663,rt1,(215227878,1191399),rt0,rt917,(141802758,1875923),rt0,rt664,rt665,rt4,rt1,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt43,rt43,rt43,rt286,rt43,rt43,rt43,rt286,rt43,rt666,rt52,rt52,rt50,rt51],
quote90 11901 104016415021 4530875361 245719760 1019158 0 0 [rt0,rt1,rt0,rt2,rt0,rt3,rt3,(185996202,1401146),rt2,rt2,(152767974,1731946),rt3,rt0,rt2,rt9,rt1,rt0,rt1,rt3,(97985752,2775438),(52550473,5286356),rt3,(239480049,1054404),(158286297,1668910),(158332348,1668384)] [rt667,rt667,rt667,rt667,rt667,rt667,(127157083,2104723),(127157083,2104723),(162370401,1622257),rt3,rt6,rt389,rt389,rt389,rt6,rt389,rt389,rt389,rt3,rt389,rt389,(158286396,1668909),(158286396,1668909),(158286297,1668910),(158332348,1668384)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt4,rt0,rt4,rt1,rt0,rt306,rt55,rt4,rt119,rt88,rt1,rt663,rt4,rt2,rt0,rt2,(141802758,1875923),rt0,rt664,rt665,rt1,rt1,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt43,rt43,rt43,rt286,rt43,rt43,rt43,rt286,rt43,rt666,rt52,rt52,rt50,rt51],
quote90 11901 102709085939 4168559547 202924386 1260898 0 0 [rt1,rt1,rt0,rt1,rt0,rt0,rt9,rt2,rt2,rt3,(134332105,1988456),rt0,rt0,rt6,rt0,rt2,rt2,rt0,rt0,(89066438,3065882),(47766978,5829887),rt1,rt1,(156056469,1694382),(157800298,1674462)] [rt3,rt3,rt3,rt3,rt3,rt3,(111811908,2415051),(111811908,2415051),rt6,rt3,(111811908,2415051),rt390,rt390,rt390,(153233684,1726626),rt390,rt390,rt390,(153233684,1726626),rt390,rt390,(156056567,1694380),(156056567,1694380),(156056469,1694382),(157800298,1674462)],
quote90 0 130419261221 0 202924386 1260898 0 0 [rt1,rt1,rt4,rt1,rt1,rt2,rt4,(221795024,1154303),rt4,rt2,(181960420,1434581),rt1,rt0,rt4,rt1,rt0,rt1,rt1,rt2,(112109123,2407963),(60124944,4606372),rt4,(244822050,1024229),rt625,rt626] [rt77,rt77,rt77,rt77,rt77,rt77,(151455542,1746938),(151455542,1746938),rt77,rt77,(151455542,1746938),rt391,rt391,rt391,(192877318,1344137),rt391,rt391,rt391,(192877318,1344137),rt391,rt391,rt628,rt628,rt625,rt626],
quote90 11901 102079619642 4934042232 202924386 1260898 0 0 [rt2,rt3,rt6,rt2,rt1,rt0,rt0,rt6,rt0,rt2,rt6,rt2,rt0,rt1,rt3,rt2,rt12,rt12,rt9,(93399340,2915766),(50090746,5552667),rt2,(237745292,1064203),(157139694,1682008),(158058762,1671509)] [rt668,rt668,rt668,rt668,rt668,rt668,(119266420,2256270),(119266420,2256270),(152294595,1737354),rt2,(119266420,2256270),rt392,rt392,rt392,(160688196,1641473),rt392,rt392,rt392,rt2,rt392,rt392,(157139793,1682007),(157139793,1682007),(157139694,1682008),(158058762,1671509)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt0,rt4,rt0,rt488,rt0,rt55,rt1,rt119,rt88,rt1,rt663,rt4,rt1,rt2,rt917,rt3,rt2,rt664,rt665,rt4,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt43,rt43,rt43,rt286,rt43,rt43,rt43,rt286,rt43,rt666,rt52,rt52,rt50,rt51],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt3,rt0,rt0,rt0,rt0,rt1,rt55,rt4,rt119,rt88,rt1,rt663,(322841816,737524),rt2,rt0,rt917,rt3,rt0,rt664,rt665,rt14,rt297,rt50,rt51] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt43,rt43,rt43,rt286,rt43,rt43,rt43,rt286,rt43,rt666,rt52,rt52,rt50,rt51]]
private theorem success : checkAll pk1_14_14_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164900262183700,35744783985508020,33758211091308556,46429451660523232,29430865795312904,41575677989754824,42854502973988952,49090672014321232⟩,⟨17164898163040640,30169272306880272,29232760584222352,39229455419811200,26241712657556248,35913115589246216,36603714350496416,43267437973935616⟩,⟨17164897848993864,26462562023092984,23953070460908576,32041143891829048,22316603372908128,30261779196747372,28560168421245740,35295753501906300⟩,⟨16891715097228346,24300314422565916,23953070342730140,30160196464134224,22316603254729692,28414063770699348,28560168303067304,33729338248690528⟩,⟨15925340679344284,23771125605141092,23168472164122880,29056193655038852,21887116308706036,27677999002498580,27530866877794168,32497443692724376⟩,⟨10793275872556072,23296911106377232,22263080593825012,28395560014101092,18363249444145328,27116320949667160,26240485443991892,31446365156662976⟩,⟨6908285149297861,20580362710170824,18985993186396052,26938802839113584,14892881374384914,25744969806015476,22812469052968888,29439701916357788⟩,⟨6908282947102069,17297787107578960,17810432853766954,25029384799552044,14892879172189122,23139454530491132,22812466850773096,27848545903138552⟩,⟨10544997300,10888429704759412,15630002600803296,23483064989526748,8896336083524665,19784755243286776,20151905496767484,26248330747853072⟩,⟨8352326792,9552425161197848,15630000408132788,22519496859589560,8896333890854157,18448750699725216,20151903304096976,25500300917012552⟩,⟨8225123344,9552425033994400,15630000280929340,22519496732386112,8896333763650709,18448750572521768,20151903176893528,25500300789809104⟩,⟨6023574984,8183020422782707,7925401498759981,21531839445139408,8736274484517468,17079345961310072,16661669959702464,24733570259136484⟩,⟨5923492240,8183020322699963,7925401398677237,16108415797884964,8320261600580320,16655711311773646,16245657075765318,24581106786958640⟩]
private theorem credit : claim92 pk1_14_14_0_0 mn introIndices startCap (flat92 51113505452803104) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_0_0 lg 51113505452803104 ≤ 91998471049025952 := by decide +kernel
theorem cert : Cert pk1_14_14_0_0 vx1 91998471049025952 := approve _ lg mn tickets _ success 51113505452803104 qs92 credit amount
theorem total : totalFee pk1_14_14_0_0 91998471049025952 ≤ 95435063160327656 := by decide +kernel
end pk1_14_14_0_0_v
namespace pk1_14_14_10_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![144364331335,45684389393,0,486881543],
vx0,
![0,0,5403646601,0],
![0,0,0,1223008859],
![0,0,6238459921,0],
![547674551378,97584386925,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![130423756545,869224395130,178005695648,499886270],
![48636331993761,0,0,60815867],
vx23,
![0,271784717436,0,0],
![23160480173044,149908584762,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984862778,81563293294,14241182406,515609296]
  | some i => match i.val with
    | 1 => ![720380386608,55813834747,13372966923,223247400]
    | 3 => ![1306015224098,70093494324,23206059638,151731643]
    | 4 => ![1008402015914,69915940320,18045609454,152219069]
    | 5 => ![1070774191447,87761579966,17956416418,459644764]
    | 7 => ![957996309937,84148071030,15921308043,490300384]
    | 9 => ![1232237976937,93878027664,20667468533,418808376]
    | 10 => ![856901864937,81563293294,14241182406,515609296]
    | 12 => ![1625057314818,95550678970,25748569658,345385164]
    | 13 => ![860211695937,81563293294,14241182406,515609296]
    | 15 => ![1510884895937,95550616768,22105568533,397145084]
    | 16 => ![2036530346937,132361602900,34171932698,249165324]
    | 17 => ![1257864874553,90071472128,21097761178,412326164]
    | 18 => ![856901864937,81563293294,14241182406,515609296]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt4,rt0,rt0,rt3,(196661232,1312787),rt288,rt2,rt731,(206613950,1240057),(107922063,2507825),(66489739,4151582),(268979241,926839),(118016014,2280285),rt4,rt0,rt0,(169020730,1546290),(107259478,2523628),rt3,(68534391,4024278),rt78,rt14,rt107,rt24,rt22] [rt25,rt25,rt25,rt25,rt25,rt25,rt126,rt126,(95476247,2848206),(95476247,2848206),rt126,rt126,rt126,rt126,rt918,rt126,rt126,rt126,rt918,rt126,rt79,rt60,rt60,rt24,rt22],
quote90 11901 70092703896 6420703400 202924386 1260898 173787999 1502289 [rt2,rt2,rt2,rt6,rt0,rt6,rt1,(161153134,1636162),rt1,rt9,(107818931,2510285),rt6,rt2,rt9,rt6,rt0,rt1,(149421801,1770170),rt2,(95474372,2848260),rt892,rt1,rt1,rt380,rt381] [rt253,rt253,rt253,rt253,rt253,rt253,(89743554,3042423),(89743554,3042423),rt3,(154823091,1708470),(89743554,3042423),rt202,rt202,rt202,rt9,rt202,rt202,rt202,rt6,rt202,rt893,rt382,rt382,rt380,rt381],
quote90 11901 69915156494 6427534398 202924386 1260898 173205429 1507115 [rt0,rt2,rt0,rt0,rt2,(169711928,1538395),rt0,(125316673,2140070),rt0,(140914232,1889307),(86815895,3144787),rt3,(140831416,1890554),rt1,rt1,rt2,rt0,(127995377,2088623),rt4,(81336152,3368341),(34942494,8020834),rt4,(215226246,1191408),rt894,rt895] [rt254,rt254,rt254,rt254,rt254,rt254,(72261586,3810612),(72261586,3810612),(124663685,2152611),(124663685,2152611),(72261586,3810612),rt506,rt506,rt506,(104432318,2591057),rt506,rt506,rt506,(104432318,2591057),rt506,(70887055,3885668),rt896,rt896,rt894,rt895],
quote90 11901 87760792737 5625542445 143728077 1846921 0 0 [rt0,rt1,rt0,rt0,rt1,rt9,rt9,(124697276,2151966),rt2,rt3,(85754305,3188096),rt6,(139639817,1908504),rt6,rt0,rt0,rt3,(126912387,2109423),rt0,(81091787,3378311),(34667047,8086217),rt1,rt1,rt897,rt898] [rt255,rt255,rt255,rt255,rt255,rt255,(71377966,3858862),(71377966,3858862),(123139289,2181888),(123139289,2181888),(71377966,3858862),rt507,rt507,rt507,(103548699,2614129),rt507,rt507,rt507,(103548699,2614129),rt507,(70328261,3916180),rt899,rt899,rt897,rt898],
quote90 11901 84147287561 5665589375 128590086 2077201 0 0 [rt2,rt0,rt3,rt1,rt1,(149733689,1766607),(224243724,1140470),(110564580,2444800),rt0,(126272677,2121709),(77795375,3530148),rt0,(130706196,2043074),rt1,rt2,rt1,(186239252,1399132),(118793018,2265362),rt0,(75516148,3638296),(32601969,8606780),rt4,(213024898,1203843),(140800529,1891019),(149851875,1765257)] [rt669,rt669,rt669,rt669,rt669,rt669,(64753317,4266279),(64753317,4266279),(111710628,2417467),(111710628,2417467),(64753317,4266279),rt508,rt508,rt508,(96924049,2806224),rt508,rt508,rt508,(96924049,2806224),rt508,(66138884,4173427),(140800628,1891018),(140800628,1891018),(140800529,1891019),(149851875,1765257)],
quote90 11901 93877236894 5355363544 165401039 1587638 0 0 [rt2,rt0,rt2,rt0,rt0,rt0,rt2,(143524029,1849994),rt1,(157686377,1675763),(97149052,2799699),rt1,rt3,rt0,rt2,rt0,(218307905,1174000),(138536833,1925118),rt4,(88519328,3084837),(37623605,7438587),rt0,(217943199,1176061),rt900,rt901] [rt256,rt256,rt256,rt256,rt256,rt256,(80862433,3387668),(80862433,3387668),(139501628,1910585),(139501628,1910585),(80862433,3387668),rt509,rt509,rt509,(113033166,2385924),rt509,rt509,rt509,(113033166,2385924),rt509,(76326165,3599862),rt902,rt902,rt900,rt901],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt3,rt1,rt0,rt3,rt197,rt285,rt257,(219575897,1166838),(114692564,2346347),(70660980,3898012),rt3,(122698086,2190362),rt0,rt1,rt0,(174887052,1493183),(111514804,2422137),rt2,rt919,rt906,rt4,rt659,rt168,rt383] [rt10,rt10,rt10,rt10,rt10,rt10,rt670,rt670,rt920,rt920,rt670,rt75,rt75,rt75,rt921,rt75,rt75,rt75,rt921,rt75,rt908,rt169,rt169,rt168,rt383],
quote90 11901 95549828326 4902172821 218128495 1175014 0 0 [rt1,rt2,rt0,rt0,rt2,rt2,rt1,rt0,rt0,rt31,(124870968,2148630),rt6,rt2,rt6,rt2,rt2,rt1,(166817579,1571457),rt2,(102440153,2646274),(44816522,6224948),rt0,rt2,(147531530,1791762),(151210451,1749738)] [rt3,rt3,rt3,rt3,rt3,rt3,rt9,rt9,(179309041,1456548),rt0,rt9,rt510,rt510,rt510,rt3,rt510,rt510,rt510,rt6,rt510,(90918273,3001724),(147531629,1791761),(147531629,1791761),(147531530,1791762),(151210451,1749738)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt491,rt0,rt638,rt859,rt319,rt285,rt257,(220301713,1162738),(115071685,2337305),(70894552,3885258),rt1,(122960263,2185327),rt1,rt1,rt0,rt0,(111753085,2416454),rt1,rt919,(30811435,9114469),rt14,rt659,rt168,rt909] [rt10,rt10,rt10,rt10,rt10,rt10,(59009387,4694593),(59009387,4694593),(101801359,2664797),(101801359,2664797),(59009387,4694593),rt75,rt75,rt75,(91180119,2992652),rt75,rt75,rt75,(91180119,2992652),rt75,(62506467,4424504),rt169,rt169,rt168,rt909],
quote90 11901 95549828326 4510509592 202803310 1261901 0 0 [rt2,rt2,rt3,rt2,rt2,rt0,rt6,rt3,rt2,rt6,(116813619,2303378),rt1,rt2,rt12,rt1,rt6,rt1,(158597807,1665352),rt3,(92459328,2948333),(42725907,6535656),rt2,(219433458,1167643),(145036324,1827214),(150977921,1752394)] [rt3,rt3,rt3,rt3,rt3,rt3,(97230321,2797343),(97230321,2797343),rt2,(167739054,1560931),(97230321,2797343),rt511,rt511,rt511,rt3,rt511,rt511,rt511,rt3,rt511,(86677091,3150450),(145036423,1827213),(145036423,1827213),(145036324,1827214),(150977921,1752394)],
quote90 0 132360818231 0 202924386 1260898 0 0 [rt4,rt0,rt1,rt0,rt4,rt0,rt14,(237305028,1066690),rt1,rt0,(153909278,1718909),rt4,rt3,rt14,rt3,rt0,rt2,rt2,rt2,(125517859,2136206),(52350999,5307915),rt1,rt1,rt910,rt911] [rt1,rt660,rt1,rt660,rt1,rt660,(128107052,2086479),(128107052,2086479),rt1,rt1,(128107052,2086479),rt512,rt512,rt512,(160277785,1646161),rt512,rt512,rt512,(160277785,1646161),rt512,(106203297,2548818),rt912,rt912,rt910,rt911],
quote90 11901 90070685530 5424880379 168840921 1548344 0 0 [rt6,rt3,rt6,rt2,rt0,rt9,rt0,(146512168,1804983),rt2,(160621900,1642230),(98957599,2747257),rt2,rt3,rt2,rt2,rt1,rt12,(140381838,1897326),rt12,(89698210,3043994),(38092863,7346625),rt1,(218389097,1173542),(144346045,1837612),rt22] [rt6,rt6,rt6,rt6,rt6,rt6,(82367786,3326254),(82367786,3326254),(142098621,1871466),(142098621,1871466),(82367786,3326254),rt513,rt513,rt513,(114538518,2350021),rt513,rt513,rt513,(114538518,2350021),rt513,(77278138,3554691),(144346144,1837611),(144346144,1837611),(144346045,1837612),rt22],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt2,rt0,rt757,rt2,rt197,rt285,rt257,(219575897,1166838),(114692564,2346347),(70660980,3898012),rt4,(122698086,2190362),rt1,(227046357,1124639),rt2,rt0,(111514804,2422137),rt3,rt919,rt906,rt4,rt659,rt168,rt383] [rt10,rt10,rt10,rt10,rt10,rt10,rt670,rt670,rt920,rt920,rt670,rt75,rt75,rt75,rt921,rt75,rt75,rt75,rt921,rt75,rt908,rt169,rt169,rt168,rt383],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt0,rt4,(237260475,1066942),rt1,rt368,rt285,rt257,(219594115,1166735),(114702080,2346120),(70666842,3897692),rt4,(122704666,2190235),rt4,rt0,rt0,(174887052,1493183),(111520785,2421995),rt1,rt919,(30752352,9132380),rt1,rt1,rt168,rt913] [rt10,rt10,rt10,rt10,rt10,rt10,(58819852,4709582),(58819852,4709582),(101474378,2674278),(101474378,2674278),(58819852,4709582),rt75,rt75,rt75,(90990584,2999219),rt75,rt75,rt75,(90990584,2999219),rt75,(62386607,4432945),rt169,rt169,rt168,rt913]]
private theorem success : checkAll pk1_14_14_10_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163298242597324,28743181965921644,26756609071722184,39427849640936856,22429263775726524,34574075970168444,35852900954402580,42089069994734856⟩,⟨10163295118743436,23167669262583068,22231157539925148,32227852375514000,19240109613259024,28911512544949012,29602111306199224,36265834929638416⟩,⟨10163294950393022,19460959124492144,16951467562307736,25039540993228208,15315000474307274,23260176298146520,21558565522644888,28294150603305488⟩,⟨10163294780527186,17298711472277674,16951467392441900,23158593513845984,15315000304441438,21412460820411096,21558565352779056,26727735298402304⟩,⟨10163294181659112,16789038252570278,16197225392249970,22056761373351404,14947020739579488,20677792393618408,20531434596106712,25495998160335904⟩,⟨6672930949116272,16789037589681006,15442983328036840,21398295320364492,12816591690744484,20179233507517836,19270510550752200,24445590179652788⟩,⟨2894072754876138,15934574005326530,12937253703600186,20081364166852716,11039195720288688,19298128042321696,16370232264598772,22486568030024976⟩,⟨2894067703692690,12803632756482500,11803891955705550,18366106486962952,9885611011444166,17315209170230558,16370227213415324,21018072107422188⟩,⟨7207281492,9550572243065610,10021926806199246,17253611441763130,6082182975609949,15612775761668074,14101885045510032,19695982340280704⟩,⟨5804659020,8378722369794780,10021925403576774,16366286770973310,6082181572987477,14443376471185712,14101883642887560,19009588631551404⟩,⟨5524916114,8378722090051874,10021925123833868,16366286491230404,6082181293244571,14443376191442806,14101883363144660,19009588351808496⟩,⟨3884016266,7177575766737460,5703901601419365,15456778500459024,5920628067351134,13244741715486568,11624525784754232,18306034597149144⟩,⟨3174770908,7177575057492102,5214529858912487,12392101741633680,5638692873185068,12955828342015062,10853219557326646,18170355026156640⟩]
private theorem credit : claim92 pk1_14_14_10_0 mn introIndices startCap (flat92 44111959495479568) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_10_0 lg 44111959495479568 ≤ 80044918747310656 := by decide +kernel
theorem cert : Cert pk1_14_14_10_0 vx1 80044918747310656 := approve _ lg mn tickets _ success 44111959495479568 qs92 credit amount
theorem total : totalFee pk1_14_14_10_0 80044918747310656 ≤ 83481510858612360 := by decide +kernel
end pk1_14_14_10_0_v
namespace pk1_14_14_12_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,8451243265,0,309106369],
vx0,
![0,0,6843844996,0],
vx0,
![0,14310489872,0,0],
![85956041594,117777699769,0,1823135472],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![331300261463,314147112087,6945492076,185538346],
![26507055344500,552279650761,174433018588,0],
![45289756822305,0,0,0],
![0,427220277892,0,2174],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx17
  | some i => match i.val with
    | 1 => ![720380381581,55813574724,13372966878,223247552]
    | 3 => ![1306015224099,70093491698,23206059624,151731643]
    | 4 => ![1003385901099,69653358604,18124767818,152940007]
    | 5 => vx17
    | 7 => vx17
    | 9 => ![1385686632890,93820805071,22819907428,460259694]
    | 10 => vx17
    | 12 => ![1970922821206,109499201245,27692187030,294948022]
    | 13 => ![1264476019303,93416142330,15554623824,470108136]
    | 15 => ![1768739924863,104057348433,24297436599,338412502]
    | 16 => ![2430280850267,136485785397,35405033083,234825294]
    | 17 => ![1886944490138,104026531111,24899350512,330416302]
    | 18 => vx17
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt0,rt1,rt209,rt1,rt320,rt1,rt915,rt916,(232712413,1092633),(102103743,2656029),rt1,(189844333,1369264),rt2,(146231440,1809212),(92797527,2936616),rt2,(59293802,4672101),rt78,rt1,rt1,rt24,rt22] [rt17,rt17,rt17,rt17,rt17,rt17,rt922,rt922,rt17,rt17,(95446018,2849082),rt134,rt134,rt134,(102265761,2651330),rt134,rt134,rt134,(102265761,2651330),rt134,rt79,rt60,rt60,rt24,rt22],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt0,rt1,rt2,rt2,rt1,rt6,rt2,rt2,rt2,rt2,(126226977,2122587),rt3,rt2,rt6,rt9,rt2,rt0,(134959849,1979000),rt3,(86233783,3168535),rt892,rt0,rt3,rt380,rt381] [rt186,rt186,rt186,rt186,rt186,rt186,(117503701,2290124),(117503701,2290124),rt3,rt186,rt3,rt514,rt514,rt514,rt6,rt514,rt514,rt514,rt3,rt514,rt893,rt382,rt382,rt380,rt381],
quote90 11901 69652575373 6437637002 238483730 1060032 172343845 1514253 [rt1,rt2,rt3,rt0,rt0,rt1,rt1,(135765318,1966867),rt1,(170218455,1532609),(104869944,2580619),rt0,(124521795,2155336),rt3,rt0,rt2,(178338203,1464591),(113172293,2382606),rt4,(72312435,3807835),(34850644,8042636),rt1,rt1,rt923,rt924] [rt170,rt170,rt170,rt170,rt170,rt170,(93991353,2895255),(93991353,2895255),rt170,rt170,(117899643,2282520),rt515,rt515,rt515,(124719386,2151541),rt515,rt515,rt515,(124719386,2151541),rt515,(70700720,3895842),rt925,rt925,rt923,rt924],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt1,rt0,rt2,rt2,rt3,rt6,rt9,rt55,rt6,rt3,rt88,rt9,rt671,rt3,rt0,rt2,(151340970,1748247),rt672,rt0,rt673,rt259,rt3,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt44,rt44,rt44,rt9,rt44,rt44,rt44,rt287,rt44,rt261,rt54,rt54,rt53,rt34],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt4,rt0,rt4,rt0,rt2,rt1,rt55,rt2,rt119,rt88,rt2,rt671,rt0,rt0,rt1,rt3,rt672,rt1,rt673,rt259,rt4,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt44,rt44,rt44,rt287,rt44,rt44,rt44,rt287,rt44,rt261,rt54,rt54,rt53,rt34],
quote90 11901 93820012839 5357652460 185998204 1401129 0 0 [rt1,rt2,rt2,rt0,rt1,rt0,rt1,(158471519,1666794),rt2,(158726990,1663876),(97790163,2781109),rt0,(116574989,2307961),rt2,rt0,rt2,(200430723,1281558),(105949795,2554864),rt1,(73692671,3732468),(33013676,8495925),rt4,(218696559,1171805),(144549264,1834551),(149897667,1764734)] [rt674,rt674,rt674,rt674,rt674,rt674,(80404011,3406370),(80404011,3406370),rt9,rt9,(109940226,2459692),rt516,rt516,rt516,(116759970,2304408),rt516,rt516,rt516,(116759970,2304408),rt516,(66974105,4121425),(144549363,1834549),(144549363,1834549),(144549264,1834551),(149897667,1764734)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt0,rt1,rt0,rt0,rt3,rt3,rt55,rt1,rt119,rt88,rt1,rt671,rt3,rt926,rt0,(151340970,1748247),rt672,rt1,rt673,rt259,rt4,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt44,rt44,rt44,rt287,rt44,rt44,rt44,rt287,rt44,rt261,rt54,rt54,rt53,rt34],
quote90 11901 109498409536 4290465535 250671290 991188 0 0 [rt0,rt0,rt2,rt2,rt1,rt3,rt1,(192306792,1348863),rt3,rt6,(139091235,1916767),rt6,rt3,rt6,rt3,rt2,rt0,rt3,rt3,(94619208,2873503),(43729932,6381266),rt0,rt2,rt927,rt928] [rt2,rt2,rt2,rt2,rt2,rt2,(122278534,2198420),(122278534,2198420),rt929,rt929,rt6,rt517,rt517,rt517,rt2,rt517,rt517,rt517,rt3,rt517,(88713933,3078095),rt930,rt930,rt927,rt928],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,(272888081,913100),rt1,rt4,rt304,rt0,rt306,rt55,rt1,rt3,rt88,(240843710,1046701),rt671,rt0,rt926,rt2,rt2,rt672,rt0,rt673,rt259,rt1,rt1,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt44,rt44,rt44,rt287,rt44,rt44,rt44,rt287,rt44,rt261,rt54,rt54,rt53,rt34],
quote90 11901 104056560536 4104199662 222912191 1147992 0 0 [rt2,rt1,rt1,rt0,rt0,rt3,rt3,(168732139,1549587),rt2,rt6,(124822858,2149554),rt2,(146918246,1798866),rt3,rt1,rt3,rt1,(133527425,2000577),rt2,(85318524,3205874),(40027762,6985339),rt2,(220227677,1163156),(145561270,1819307),(150677816,1755822)] [rt675,rt675,rt675,rt675,rt675,rt675,(110787870,2439475),(110787870,2439475),rt6,rt6,rt3,rt518,rt518,rt518,rt6,rt518,rt518,rt518,rt12,rt518,(81203425,3373756),(145561369,1819305),(145561369,1819305),(145561270,1819307),(150677816,1755822)],
quote90 0 136484993862 0 250671290 991188 0 0 [rt4,rt2,rt4,rt2,rt4,rt1,rt0,rt1,rt1,rt2,(171508879,1521171),rt4,rt0,rt0,rt14,rt1,rt0,(181154561,1441258),rt0,(115750294,2323800),(52141234,5330587),rt4,(231738140,1098136),rt931,rt932] [rt203,rt203,rt203,rt203,rt203,rt203,(170216442,1532632),(170216442,1532632),rt0,rt203,(192818218,1344626),rt519,rt519,rt519,(199637961,1288126),rt519,rt519,rt519,rt0,rt519,(105777753,2558968),rt933,rt933,rt931,rt932],
quote90 11901 104025739020 4854498984 202924386 1260898 0 0 [rt9,rt6,rt6,rt3,rt1,rt0,rt0,rt3,rt2,rt3,(133164745,2006040),rt0,rt3,rt1,rt12,rt1,rt6,rt9,rt3,rt31,(42192205,6617724),rt2,(220851422,1159633),(145973540,1813097),(150918559,1753072)] [rt676,rt676,rt676,rt676,rt676,rt676,(110717403,2441156),(110717403,2441156),(141534987,1879956),(141534987,1879956),rt3,rt520,rt520,rt520,rt3,rt520,rt520,rt520,(152611455,1733734),rt520,(85594381,3194620),(145973639,1813095),(145973639,1813095),(145973540,1813097),(150918559,1753072)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt1,rt4,rt2,rt0,rt306,rt55,rt3,rt119,rt88,rt0,rt671,rt2,rt926,rt0,rt2,rt672,rt1,rt673,rt259,rt14,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt44,rt44,rt44,rt287,rt44,rt44,rt44,rt287,rt44,rt261,rt54,rt54,rt53,rt34],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt0,rt1,rt2,rt0,rt2,rt55,rt1,rt119,rt88,(240843710,1046701),rt671,rt1,rt926,rt1,rt2,rt672,rt1,rt673,rt259,rt1,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt44,rt44,rt44,rt287,rt44,rt44,rt44,rt287,rt44,rt261,rt54,rt54,rt53,rt34]]
private theorem success : checkAll pk1_14_14_12_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164899197092068,35744782920416392,33758210026216928,46429450595431608,29430864730221276,41575676924663192,42854501908897328,49090670949229608⟩,⟨17164896381350040,30169270525189676,29232758802531744,39229453638120608,26241710875865648,35913113807555620,36603712568805824,43267436192245024⟩,⟨17164896104492480,26462560278591600,23953068716407188,32041142147327660,22316601628406744,30261777452245992,28560166676744332,35295751757404948⟩,⟨16891713283860402,24300312609197976,23953068529362192,30160194650766276,22316601441361748,28414061957331404,28560166489699336,33729336435322600⟩,⟨15925339719722178,23771124645518972,23168471204500756,29056192695416732,21887115349083916,27677998042876460,27530865918172024,32497442733102264⟩,⟨10793274887930176,23323514265589300,22263079609199176,28395559029475252,18363248459519484,27108134074629664,26240484459366036,31446364172037136⟩,⟨9364595662376728,19773877927434240,18985988262271516,26946399098942752,14892876450260362,25744964881890960,22812464128844356,29439696992233272⟩,⟨7197399820567320,17274678670337810,17738149044197618,25035157317659340,14892875499226690,23139450857528732,22812463177810684,27848542230176156⟩,⟨6817517076,10888425977279188,15629998873323058,23483061262046536,11689735553993894,18861218213627344,20151901769287252,26248327020372856⟩,⟨5076921624,9552421885792680,15629997132727606,22519493584184396,11689733813398442,17981279950377484,20151900028691800,25500297641607384⟩,⟨4953028024,9552421761899080,15629997008834006,22519493460290796,11689733689504842,17981279826483884,20151899904798200,25500297517713784⟩,⟨4153116220,8183018552323943,7925399628301217,21531837574680644,8736272614058704,17079344090851308,16661668089243700,24733568388677720⟩,⟨4049179644,8183018448387367,7925399524364641,16108413923572368,8320259726267724,16655709437461050,16245655201452722,24581104912646044⟩]
private theorem credit : claim92 pk1_14_14_12_0 mn introIndices startCap (flat92 51113510970739552) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_12_0 lg 51113510970739552 ≤ 87845162219400205 := by decide +kernel
theorem cert : Cert pk1_14_14_12_0 vx1 87845162219400205 := approve _ lg mn tickets _ success 51113510970739552 qs92 credit amount
theorem total : totalFee pk1_14_14_12_0 87845162219400205 ≤ 91281754330701909 := by decide +kernel
end pk1_14_14_12_0_v
namespace pk1_14_14_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,25655534385,0,314570786],
vx0,
vx0,
vx0,
vx0,
![286832546512,105250608867,10216660011,1454832458],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![130423756545,875651747206,5736167635,499886270],
![71796812166804,0,172269528013,48490673],
![0,0,0,2174],
![0,427628583189,0,0],
vx0] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx25
  | some i => match i.val with
    | 1 => ![720380386609,55813538372,13372966924,223247400]
    | 3 => ![1306015224100,70093490558,23206059624,151731643]
    | 4 => ![1003385901100,69653358604,18124767814,152940007]
    | 5 => vx25
    | 7 => vx25
    | 9 => ![1406093951139,93416267358,22302980261,470107566]
    | 10 => ![1264476019303,93416142330,15554624104,470108136]
    | 12 => ![1970922817888,109499192634,27692187031,294948022]
    | 13 => vx25
    | 15 => ![1799165393423,104927237706,24064268349,341924516]
    | 16 => ![2430280834623,125181884886,35405033084,234825294]
    | 17 => ![2029646766139,102709876872,25131900739,338949550]
    | 18 => ![1264476019303,93416142330,15554624104,470108136]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt1,rt1,rt2,rt0,rt2,rt1,rt320,rt1,rt915,rt916,rt4,(118016014,2280285),rt4,rt0,rt2,(169020730,1546290),(107259478,2523628),(247673933,1008119),(68534391,4024278),rt78,rt0,rt107,rt24,rt22] [rt17,rt17,rt17,rt17,rt17,rt17,rt662,rt662,rt17,rt17,rt662,rt126,rt126,rt126,rt918,rt126,rt126,rt126,rt918,rt126,rt79,rt60,rt60,rt24,rt22],
quote90 11901 70092703896 6420703400 250083199 994510 173787999 1502289 [rt0,rt0,rt2,rt1,rt0,rt9,rt1,(171052068,1524955),rt2,rt2,(126226977,2122587),rt9,rt2,rt0,rt6,rt2,rt1,rt2,rt9,(95474372,2848260),rt892,rt0,rt0,rt380,rt381] [rt186,rt186,rt186,rt186,rt186,rt186,(105065570,2575954),(105065570,2575954),rt186,rt186,(105065570,2575954),rt202,rt202,rt202,rt9,rt202,rt202,rt202,rt6,rt202,rt893,rt382,rt382,rt380,rt381],
quote90 11901 69652575373 6437637002 238483730 1060032 172343845 1514253 [rt1,rt0,rt0,rt0,rt1,(224715031,1137808),rt0,(135765318,1966867),rt2,(170218455,1532609),(104869944,2580619),rt4,(140434066,1896540),rt1,rt1,rt0,(201127494,1275785),(127634244,2095559),rt1,(81553024,3359494),(34850644,8042636),rt1,(215308276,1190945),rt923,rt924] [rt170,rt170,rt170,rt170,rt170,rt170,(87288951,3127464),(87288951,3127464),rt170,rt170,(87288951,3127464),rt521,rt521,rt521,(104137667,2598084),rt521,rt521,rt521,(104137667,2598084),rt521,(70700720,3895842),rt925,rt925,rt923,rt924],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt3,rt2,rt0,rt2,rt0,rt3,rt3,rt55,rt9,rt3,rt88,rt2,rt677,rt9,rt2,rt2,rt2,rt678,rt0,rt679,rt259,rt0,rt0,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt45,rt45,rt45,rt262,rt45,rt45,rt45,rt262,rt45,rt261,rt54,rt54,rt53,rt34],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt1,rt0,rt0,rt0,rt304,rt3,rt306,rt55,rt1,rt119,rt88,rt4,rt677,rt2,rt1,rt1,rt3,rt678,rt3,rt679,rt259,rt4,rt1,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt45,rt45,rt45,rt262,rt45,rt45,rt45,rt262,rt45,rt261,rt54,rt54,rt53,rt34],
quote90 11901 93415347954 5373838729 188737436 1378435 0 0 [rt1,rt1,rt0,rt1,rt2,rt2,rt3,rt3,rt2,(161064593,1637174),(99230338,2739348),rt2,(134103805,1991895),rt2,rt1,rt0,(219727265,1165983),(121880953,2206056),rt4,(84773482,3228110),(33387354,8401028),rt4,(218160883,1174831),(144195204,1839884),(149939230,1764259)] [rt5,rt5,rt5,rt5,rt5,rt5,(82594801,3316993),(82594801,3316993),(105467588,2566365),(105467588,2566365),(82594801,3316993),rt522,rt522,rt522,(99443517,2733167),rt522,rt522,rt522,(99443517,2733167),rt522,(67732176,4074226),(144195303,1839883),(144195303,1839883),(144195204,1839884),(149939230,1764259)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt2,rt2,rt0,rt0,rt3,rt55,rt4,rt119,rt88,rt0,rt677,rt4,rt1,rt2,rt2,rt678,rt1,rt679,rt259,rt14,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt45,rt45,rt45,rt262,rt45,rt45,rt45,rt262,rt45,rt261,rt54,rt54,rt53,rt34],
quote90 11901 109498409536 4290465535 202924386 1260898 0 0 [rt2,rt0,rt2,rt2,rt2,rt9,rt3,(192306792,1348863),rt0,rt2,(139091235,1916767),rt6,rt9,rt9,rt9,rt2,rt2,(162545381,1620258),rt3,(103859798,2605108),(43729932,6381266),rt0,rt2,rt927,rt928] [rt2,rt2,rt2,rt2,rt2,rt2,(115773190,2323360),(115773190,2323360),rt929,rt929,(115773190,2323360),rt523,rt523,rt523,rt3,rt523,rt523,rt523,rt6,rt523,(88713933,3078095),rt930,rt930,rt927,rt928],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt4,rt1,rt1,rt1,rt0,rt1,rt55,rt4,rt119,rt88,rt1,rt677,rt4,rt0,rt3,(174130261,1499453),rt678,rt2,rt679,rt259,rt14,rt1,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt45,rt45,rt45,rt262,rt45,rt45,rt45,rt262,rt45,rt261,rt54,rt54,rt53,rt34],
quote90 11901 104926455760 4062650562 220773030 1160076 0 0 [rt2,rt0,rt0,rt2,rt1,rt1,rt2,(167112913,1568083),rt6,rt3,(126970033,2108316),rt0,rt2,rt6,rt0,rt3,rt0,rt2,rt0,(93920294,2897717),(40584883,6885263),rt0,(219986052,1164521),(145401566,1821712),rt22] [rt680,rt680,rt680,rt680,rt680,rt680,(105684056,2561202),(105684056,2561202),rt9,rt12,(105684056,2561202),rt524,rt524,rt524,(122532772,2193537),rt524,rt524,rt524,(122532772,2193537),rt524,(82333643,3327647),(145401665,1821711),(145401665,1821711),(145401566,1821712),rt22],
quote90 0 125181093413 0 250671290 991188 0 0 [rt4,rt0,rt4,rt0,rt1,rt0,rt0,rt1,rt4,rt0,(171508879,1521171),rt4,rt2,rt4,rt0,rt1,rt2,rt0,rt3,(124990884,2146327),(52141234,5330587),rt0,(231738140,1098136),rt931,rt932] [rt203,rt203,rt203,rt203,rt203,rt203,(142756157,1861561),(142756157,1861561),rt0,rt203,(142756157,1861561),rt525,rt525,rt525,(159604873,1653848),rt525,rt525,rt525,(159604873,1653848),rt525,(105777753,2558968),rt933,rt933,rt931,rt932],
quote90 11901 102709085939 4908314215 202924386 1260898 0 0 [rt6,rt6,rt6,rt0,rt1,rt2,rt1,rt6,rt2,rt0,rt6,rt0,rt6,rt0,rt6,rt2,rt3,rt6,rt6,(96845315,2808507),(44805225,6226548),rt0,(221092407,1158272),(146132821,1810697),(151209195,1749752)] [rt3,rt3,rt3,rt3,rt3,rt3,(119222666,2257110),(119222666,2257110),(152238725,1737992),rt2,(119222666,2257110),rt526,rt526,rt526,(136071383,1962256),rt526,rt526,rt526,rt3,rt526,(90895355,3002518),(146132920,1810696),(146132920,1810696),(146132821,1810697),(151209195,1749752)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt0,rt3,rt1,rt2,rt0,rt1,rt55,rt4,rt119,rt88,rt1,rt677,rt4,rt1,rt0,rt2,rt678,rt2,rt679,rt259,rt1,rt163,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt45,rt45,rt45,rt262,rt45,rt45,rt45,rt262,rt45,rt261,rt54,rt54,rt53,rt34],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt2,rt2,rt1,rt2,rt2,rt55,rt4,rt119,rt88,(277110538,898259),rt677,rt1,rt1,rt0,rt2,rt678,rt2,rt679,rt259,rt4,rt1,rt53,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt57,rt57,rt5,rt5,rt57,rt45,rt45,rt45,rt262,rt45,rt45,rt45,rt262,rt45,rt261,rt54,rt54,rt53,rt34]]
private theorem success : checkAll pk1_14_14_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164894834084126,35744778557408452,33758205663208988,46429446232423664,29430860367213336,41575672561655256,42854497545889384,49090666586221664⟩,⟨17164892148935218,30169266292774848,29232754570116932,39229449405705792,26241706643450824,35913109575140796,36603708336391008,43267431959830208⟩,⟨17164891873142594,26462556047241712,23953064485057304,32041137915977780,22316597397056856,30261773220896104,28560162445394460,35295747526055060⟩,⟨16891709091452240,24300308416789812,23953064336954032,30160190458358116,22316597248953584,28414057764923240,28560162297291188,33729332242914440⟩,⟨15925335624528060,23771120550324848,23168467109306636,29056188600222612,21887111253889796,27677993947682340,27530861822977916,32497438637908152⟩,⟨10793270211444844,23296905445265996,22263074932713804,28395554352989884,18363243783034132,27116315288555956,26240479782880672,31446359495551780⟩,⟨7197399909213873,20489009020953684,18985987399884404,26938797052601932,14892875587873268,25744964019503828,22812463266457244,29439696129846156⟩,⟨7197399469394253,17297783083443620,17738148693024562,25029380775416568,14892875148053648,23139450506355660,22812462826637624,27848541879003092⟩,⟨6484396336,10888425644158448,15629998540202316,23483060928925796,8896332022923712,19784751182685812,20151901436166504,26248326687252108⟩,⟨5141478772,9552421950349828,15629997197284752,22519493648741544,8896330680006148,18448747488877192,20151900093248940,25500297706164532⟩,⟨5029379740,9552421838250796,15629997085185712,22519493536642512,8896330567907116,18448747376778160,20151899981149924,25500297594065500⟩,⟨3999748824,8183018398956547,7925399474933821,21531837421313248,8736272460691308,17079343937483912,16661667935876304,24733568235310324⟩,⟨3895803504,8183018295011227,7925399370988501,16108413770196228,8320259572891584,16655709284084910,16245655048076582,24581104759269904⟩]
private theorem credit : claim92 pk1_14_14_8_0 mn introIndices startCap (flat92 51113498901709112) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_14_8_0 lg 51113498901709112 ≤ 88448067251020389 := by decide +kernel
theorem cert : Cert pk1_14_14_8_0 vx1 88448067251020389 := approve _ lg mn tickets _ success 51113498901709112 qs92 credit amount
theorem total : totalFee pk1_14_14_8_0 88448067251020389 ≤ 91884659362322093 := by decide +kernel
end pk1_14_14_8_0_v
namespace pk1_14_2_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx31,
vx0,
![0,0,12496138299,935081087],
![0,0,516672675,0],
vx0,
![1578863567468,146922504638,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,69156709910,0,0],
![52933410651287,774145305610,206057998896,306786999],
vx0,
![0,368893660381,0,0],
![24062554625651,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984856324,81563293294,14241182296,515608546]
  | some i => match i.val with
    | 1 => ![720380386105,55813566986,13372966878,223247555]
    | 3 => ![1434749249845,71754604128,20710816074,147170786]
    | 4 => ![1074197921099,68485859116,17007305458,156904459]
    | 5 => ![1121956130432,85557674956,16702679881,487491760]
    | 7 => ![987156799938,83131995098,15318047498,503307940]
    | 9 => ![1264604741576,90071472128,18888433420,462522840]
    | 10 => ![856901864938,81563293294,14241182296,515608546]
    | 12 => ![1798715562776,102093944278,23654212954,408083820]
    | 13 => ![860211695938,81563293294,14241182296,515608546]
    | 15 => ![1582284658676,95550616768,21431079430,433479060]
    | 16 => ![2281462259938,116309745414,28612885032,351440200]
    | 17 => ![1384816402916,90071644735,19402726558,456649260]
    | 18 => ![856901864938,81563293294,14241182296,515608546]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt4,(220873555,1159508),rt0,rt288,(188351593,1381632),rt731,rt1,(113389767,2377419),(69858339,3941847),rt1,rt2,rt0,rt1,rt4,rt0,rt0,rt1,rt206,rt278,rt4,rt282,rt70,rt63] [rt25,rt25,rt25,rt25,rt25,rt25,rt134,rt134,rt559,rt559,rt134,rt7,rt7,rt7,rt101,rt7,rt7,rt7,rt101,rt7,rt7,rt71,rt71,rt70,rt63],
quote90 11901 71753820976 6356793214 256758619 969792 179238472 1457132 [rt3,rt1,rt0,rt0,rt0,rt3,rt1,(143825053,1845460),rt2,rt12,(120272514,2236947),rt2,rt2,rt6,rt9,rt0,rt0,rt1,rt3,(92393443,2950616),(60117283,4606978),rt1,(248478282,1003575),rt877,rt878] [rt681,rt681,rt681,rt681,rt681,rt681,(82435016,3323512),(82435016,3323512),rt2,(172705870,1511254),(82435016,3323512),rt393,rt393,rt393,rt6,rt393,rt393,rt393,(158804541,1662990),rt393,rt393,rt879,rt879,rt877,rt878],
quote90 11901 68485077700 6482555565 170456489 1529890 168389101 1553505 [rt0,rt0,rt0,rt0,rt1,(179995719,1450859),rt2,(118106228,2278552),rt1,rt3,(94827804,2867008),rt1,rt1,rt0,rt1,rt0,(202838588,1261609),rt0,rt1,(82246838,3331189),(53515226,5191290),rt1,(244640447,1025254),rt880,rt881] [rt682,rt682,rt682,rt682,rt682,rt682,(64995162,4249248),(64995162,4249248),(136168422,1960794),rt3,(64995162,4249248),rt394,rt394,rt394,(141364687,1882521),rt394,rt394,rt394,(141364687,1882521),rt394,rt394,rt884,rt884,rt880,rt881],
quote90 11901 85556892984 5713087875 150598136 1756732 0 0 [rt1,rt0,rt0,rt0,rt0,rt9,rt3,(115990774,2319181),rt6,rt2,(92734897,2938786),rt6,rt0,rt6,rt0,rt1,rt0,rt3,rt2,(81412248,3365237),(52972186,5244460),rt1,rt1,(161488460,1632332),(162706480,1618418)] [rt683,rt683,rt683,rt683,rt683,rt683,(63560679,4350266),(63560679,4350266),(133163103,2006065),(133163103,2006065),(63560679,4350266),rt395,rt395,rt395,rt3,rt395,rt395,rt395,rt6,rt395,rt395,(161488559,1632331),(161488559,1632331),(161488460,1632332),(162706480,1618418)],
quote90 11901 83131204246 5707135474 132504240 2015989 0 0 [rt3,rt0,rt1,rt1,rt2,(154291433,1714544),rt1,(106375268,2544717),rt1,(135080639,1977180),(83221875,3291410),rt2,(218482061,1173017),rt1,rt0,rt0,(191424681,1356171),(198568577,1296985),rt2,(77618733,3538530),(50503873,5507552),rt0,rt1,(160540082,1643165),(162431940,1621554)] [rt684,rt684,rt684,rt684,rt684,rt684,(57040435,4862537),(57040435,4862537),(119502835,2251729),(119502835,2251729),(57040435,4862537),rt396,rt396,rt396,(133409961,2002346),rt396,rt396,rt396,(133409961,2002346),rt396,rt396,(160540181,1643164),(160540181,1643164),(160540082,1643165),(162431940,1621554)],
quote90 11901 90070685530 5507622528 169745599 1538010 0 0 [rt2,rt2,rt0,rt1,rt0,rt0,rt1,(131169614,2036093),rt4,(166861638,1570954),(102801841,2635786),rt2,rt1,rt1,rt2,rt0,(215548910,1189585),rt0,rt4,(87400612,3123596),(55584224,4991042),rt4,(246589802,1014243),(162985552,1615230),(162997007,1615100)] [rt6,rt6,rt6,rt6,rt6,rt6,rt564,rt564,(147618777,1790766),(147618777,1790766),rt564,rt397,rt397,rt397,(146830108,1800194),rt397,rt397,rt397,(146830108,1800194),rt397,rt397,(162985650,1615229),(162985650,1615229),(162985552,1615230),(162997007,1615100)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt2,rt2,rt0,rt0,rt197,rt285,rt257,(230043672,1107708),rt903,rt904,rt0,rt0,rt4,(239070080,1056720),rt3,rt0,rt0,rt0,rt934,(48118777,5786837),rt4,rt935,rt398,rt936] [rt10,rt10,rt10,rt10,rt10,rt10,rt258,rt258,rt384,rt384,rt258,rt171,rt171,rt171,rt937,rt171,rt171,rt171,rt937,rt171,rt171,rt399,rt399,rt398,rt936],
quote90 11901 102093156024 4615218817 217011058 1181326 0 0 [rt1,rt0,rt0,rt1,rt0,rt12,rt0,(164265309,1600612),rt1,rt12,(140494913,1895623),rt12,rt3,rt3,rt6,rt1,rt0,rt0,rt6,(100457544,2703763),(65364324,4223251),rt3,rt4,(166249784,1577943),(164084809,1602674)] [rt685,rt685,rt685,rt685,rt685,rt685,(96295488,2824450),(96295488,2824450),rt0,rt0,(96295488,2824450),rt400,rt400,rt400,rt2,rt400,rt400,rt400,rt3,rt400,rt400,(166249883,1577942),(166249883,1577942),(166249784,1577943),(164084809,1602674)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt491,rt0,rt638,rt1,rt319,rt285,rt257,(230769489,1103608),(120539389,2231821),(74263152,3701317),rt4,rt1,rt1,rt3,rt14,rt0,rt2,rt4,rt934,(48179382,5779640),rt4,rt935,rt398,(162173396,1624508)] [rt10,rt10,rt10,rt10,rt10,rt10,rt307,rt307,rt565,rt565,rt307,rt401,rt401,rt401,(127269634,2102562),rt401,rt401,rt401,(127269634,2102562),rt401,rt401,rt399,rt399,rt398,(162173396,1624508)],
quote90 11901 95549828326 4510509592 196615337 1313168 0 0 [rt0,rt2,rt2,rt1,rt0,rt2,rt6,(148826882,1776965),rt3,rt12,(125221032,2141907),rt0,rt1,rt6,rt1,rt6,rt1,rt1,rt0,(94366767,2882249),(61401259,4505438),rt2,rt1,(164727090,1595337),(163644013,1607709)] [rt3,rt3,rt3,rt3,rt3,rt3,(85826739,3185141),(85826739,3185141),rt0,rt0,(85826739,3185141),rt402,rt402,rt402,(162196265,1624246),rt402,rt402,rt402,(162196265,1624246),rt402,rt402,(164727189,1595336),(164727189,1595336),(164727090,1595337),(163644013,1607709)],
quote90 7525 116308955800 141387766 250671290 991188 0 0 [rt14,rt2,rt1,rt1,rt1,rt0,rt3,(198700532,1295892),rt2,rt0,rt0,rt0,rt2,rt1,rt3,rt1,rt0,rt3,rt0,(114042947,2361840),(74203892,3704553),rt4,rt4,(169646135,1539146),(165068000,1591443)] [rt938,rt938,rt0,rt938,rt0,rt938,(119645903,2248981),(119645903,2248981),(250664715,991225),(250664715,991225),(119645903,2248981),rt403,rt403,rt403,rt0,rt403,rt403,rt403,rt0,rt403,rt403,(169646234,1539145),(169646234,1539145),(169646135,1539146),(165068000,1591443)],
quote90 11901 90070685530 5424880379 178006592 1467338 0 0 [rt2,rt0,rt3,rt2,rt0,rt2,rt0,(134741095,1982295),rt0,rt0,rt31,rt1,rt9,rt1,rt2,rt0,rt0,rt2,rt9,(88809635,3074779),(57785419,4796795),rt14,(247122749,1011232),rt939,(163241837,1612303)] [rt6,rt6,rt6,rt6,rt6,rt6,(76275213,3602279),(76275213,3602279),(159800746,1651611),(159800746,1651611),(76275213,3602279),rt404,rt404,rt404,(152644738,1733354),rt404,rt404,rt404,(152644738,1733354),rt404,rt404,rt939,rt939,rt939,(163241837,1612303)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt2,rt0,rt0,rt757,rt3,rt197,rt285,rt257,rt0,rt903,rt904,rt4,rt1,rt1,(239070080,1056720),rt1,rt0,rt0,rt2,rt934,(48118777,5786837),rt1,rt935,rt398,rt936] [rt10,rt10,rt10,rt10,rt10,rt10,rt258,rt258,rt384,rt384,rt258,rt171,rt171,rt171,rt937,rt171,rt171,rt171,rt937,rt171,rt171,rt399,rt399,rt398,rt936],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt2,rt2,rt4,rt0,rt1,rt368,rt0,rt257,rt0,(120169784,2238920),(74035442,3713751),rt2,rt1,rt0,rt0,rt4,rt0,rt2,rt0,rt934,(48120298,5786656),rt4,rt935,rt398,(162166824,1624583)] [rt10,rt10,rt10,rt10,rt10,rt10,rt661,rt661,rt914,rt914,rt661,rt405,rt405,rt405,(127113562,2105559),rt405,rt405,rt405,(127113562,2105559),rt405,rt405,rt399,rt399,rt398,(162166824,1624583)]]
private theorem success : checkAll pk1_14_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163302000512136,28743185723836456,26756612829636992,39427853398851672,22429267533641340,34574079728083260,35852904712317396,42089073752649672⟩,⟨10163301422006328,23167675565845960,22231163843188044,32227858678776892,19240115916521936,28911518848211908,29602117609462116,36265841232901304⟩,⟨10163300324068452,19460964498167572,16951472935983168,25039546366903640,15315005847982716,23260181671821964,21558570896320328,28294155976980924⟩,⟨10163300186783372,17298716878533858,16951472798698088,23158598920102172,15315005710697636,21412466226667292,21558570759035248,26727740704658496⟩,⟨10163299394730808,16789043465641974,16197230605321666,22056766586423100,14947025952651198,20677797606690116,20531439809178416,25496003373407596⟩,⟨8036606693603289,16789042420538774,14897519793442942,21398300151222260,12816596521602268,20179238338375616,19270515381609988,24445595010510552⟩,⟨5490546449318786,15041134528672092,12937257083210954,20081367546463464,11094275218056378,19298131421932452,16370235644209538,22486571409635704⟩,⟨2287860615712558,12748101046709220,11997448510212534,18366113072562088,9845620882269016,17328439159489752,16370233799014474,21018078693021304⟩,⟨709492761705650,9316016301228706,10055530562432734,17242510298511710,6302193386643002,15540046295809456,14101891561333110,19695988856103752⟩,⟨709491006028974,8259999387328343,10055528806756058,16360670538408164,6302191630966326,14406565655572478,14101889805656434,19009594794320248⟩,⟨709490732664394,8259999113963763,10055528533391478,16360670265043584,6302191357601746,14406565382207898,14101889532291854,19009594520955668⟩,⟨1946538474,7177573829259668,5703899663941573,15456776562981232,5920626129873342,13244739778008776,11624523847276440,18306032659671352⟩,⟨1237291748,7177573120012942,5214527921433327,12392099804154520,5638690935705908,12955826404535902,10853217619847486,18170353088677480⟩]
private theorem credit : claim92 pk1_14_2_2_0 mn introIndices startCap (flat92 44111912361420160) qs92 = true := by decide +kernel
private theorem amount : price pk1_14_2_2_0 lg 44111912361420160 ≤ 87274118364151057 := by decide +kernel
theorem cert : Cert pk1_14_2_2_0 vx1 87274118364151057 := approve _ lg mn tickets _ success 44111912361420160 qs92 credit amount
theorem total : totalFee pk1_14_2_2_0 87274118364151057 ≤ 90710710475452761 := by decide +kernel
end pk1_14_2_2_0_v
namespace pk1_18_18_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,15868301122,498065172],
vx0,
vx0,
vx0,
![0,143212504403,15679827601,212304412],
![4209110456290,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,186011231104,0],
![11807886793058,695153659979,0,1239347109],
![2357125949757,17432556172,0,283999855],
![28195563960952,501745121252,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx26
  | some i => match i.val with
    | 1 => ![720380386550,55813634530,13372966611,223247218]
    | 3 => ![1484190777098,72239118512,19752495282,151201795]
    | 4 => ![1106926128136,67020829092,16490827369,175902075]
    | 5 => ![1264476174328,94883266489,15554623677,470107895]
    | 7 => vx26
    | 9 => ![1372746013708,95003154601,22086908592,463361890]
    | 10 => vx26
    | 12 => ![2403095635957,110493039584,24478318231,397511510]
    | 13 => vx26
    | 15 => ![1938699327137,106526248047,22819918831,425966255]
    | 16 => ![2584575025651,130639253630,31793465731,385699455]
    | 17 => ![2134722242248,106904586312,22982711036,413131395]
    | 18 => ![1264476174328,94883266489,15554623677,470107895]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt3,rt1,rt1,rt1,rt209,rt2,rt358,rt2,(176039909,1483632),rt359,rt2,rt1,rt0,rt2,rt2,rt2,rt4,rt2,(126976771,2108186),(105213851,2572417),rt14,(240785170,1047032),rt127,rt109] [rt17,rt17,rt17,rt17,rt17,rt17,rt84,rt84,rt152,rt152,rt84,rt172,rt172,rt172,(216762443,1182730),rt172,rt172,rt172,(216762443,1182730),rt172,rt172,rt940,rt940,rt127,rt109],
quote90 11901 72238300337 6338153247 250671290 991188 180828150 1443962 [rt0,rt3,rt1,rt0,rt0,rt9,rt0,rt0,rt3,rt9,(162359830,1622378),rt3,rt0,rt31,rt3,rt1,rt0,rt0,rt2,(144454932,1835972),(119199978,2257546),rt4,rt1,(145486367,1820435),(153662067,1721733)] [rt3,rt3,rt3,rt3,rt3,rt3,rt686,rt686,rt0,rt0,rt686,rt173,rt173,rt173,rt0,rt173,rt173,rt173,rt0,rt173,rt173,(163336005,1611227),(163518623,1609141),(145486367,1820435),(153662067,1721733)],
quote90 11901 67020043970 6538921597 216984513 1181476 163275457 1611919 [rt0,rt0,rt0,rt1,rt1,(205934105,1243897),rt2,(234615045,1081885),rt1,rt2,(135735648,1967313),rt1,rt0,rt2,rt0,rt1,rt0,rt0,rt4,(135518855,1970579),(112291887,2403604),(383510729,615197),(244016114,1028781),rt941,rt942] [rt263,rt263,rt263,rt263,rt263,rt263,rt687,rt687,rt943,rt943,rt687,rt174,rt174,rt174,(231344672,1100359),rt174,rt174,rt174,(231344672,1100359),rt174,rt174,rt944,rt944,rt941,rt942],
quote90 11901 94882424642 5342650117 142702900 1862363 0 0 [rt0,rt2,rt0,rt0,rt1,rt6,rt3,rt2,rt2,rt2,rt33,rt3,rt1,rt9,rt1,rt2,rt0,rt2,rt0,rt264,rt265,rt1,rt0,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt2,rt21,rt21,rt21,rt0,rt21,rt21,rt406,rt406,rt35,rt36],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt0,rt2,rt1,rt0,rt3,rt4,rt2,rt0,rt0,rt33,rt4,rt4,rt0,rt1,rt2,rt1,rt4,rt2,rt264,rt265,(379664393,622439),rt1,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt204,rt21,rt21,rt21,rt204,rt21,rt21,rt945,rt406,rt35,rt36],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt0,rt1,rt2,rt1,rt0,rt0,rt0,rt3,rt4,rt0,rt755,rt1,rt0,rt1,rt2,rt1,rt1,rt4,rt4,rt2,(108322036,2498286),rt4,(242878345,1035208),rt688,rt689] [rt47,rt47,rt47,rt47,rt47,rt47,rt185,rt185,rt305,rt305,rt185,rt175,rt175,rt175,(223165953,1146559),rt175,rt175,rt175,(223165953,1146559),rt175,rt175,(159697593,1652789),(164141203,1602029),rt688,rt689],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt2,rt0,rt2,rt2,rt0,rt1,rt116,rt1,rt0,rt33,rt2,rt1,rt4,rt4,rt0,rt0,rt14,rt1,rt264,rt265,rt1,rt946,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt1,rt21,rt21,rt21,rt204,rt21,rt21,rt945,rt406,rt35,rt36],
quote90 11901 110492195039 4246883623 202924386 1260898 0 0 [rt2,rt0,rt0,rt2,rt0,rt3,rt2,rt2,rt2,rt9,rt2,rt2,rt3,rt2,rt2,rt0,rt2,rt1,rt9,(153497057,1723618),(127188765,2104115),rt1,rt2,(146785178,1800871),(154550628,1711583)] [rt758,rt758,rt758,rt2,rt758,rt758,(103248921,2622822),(103248921,2622822),rt1,rt2,(103248921,2622822),rt407,rt407,rt407,rt0,rt407,rt407,rt407,rt1,rt407,rt407,(163646012,1607686),(165779155,1583319),(146785178,1800871),(154550628,1711583)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt1,rt2,rt868,rt304,rt488,rt1,rt0,rt3,rt0,rt33,rt1,rt4,rt0,rt2,rt1,rt2,rt4,rt2,rt264,rt265,rt4,rt946,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt204,rt21,rt21,rt21,rt204,rt21,rt21,rt945,rt406,rt35,rt36],
quote90 11901 106525434883 3986277981 209356980 1224562 0 0 [rt2,rt0,rt0,rt0,rt2,rt0,rt9,rt2,rt2,rt3,(160375858,1645041),rt1,rt2,rt3,rt3,rt12,rt1,rt1,rt4,(148953498,1775519),(118685203,2267432),rt4,(249097611,1000077),(145402676,1821696),(153604811,1722387)] [rt690,rt690,rt690,rt690,rt690,rt690,(85729814,3189095),(85729814,3189095),rt0,rt0,(85729814,3189095),rt408,rt408,rt408,rt3,rt408,rt408,rt408,rt1,rt408,rt408,(162634873,1619236),(164643265,1596294),(145402676,1821696),(153604811,1722387)],
quote90 0 130638405416 0 250671290 991188 0 0 [rt1,rt0,rt14,rt2,rt1,rt0,rt2,rt14,rt0,rt3,rt1,rt0,rt1,rt1,rt3,rt0,rt1,rt14,rt0,(173538558,1504355),(130511833,2046002),rt4,rt4,rt947,rt948] [rt87,rt87,rt87,rt87,rt87,rt87,rt245,rt245,rt646,rt646,rt245,rt409,rt409,rt409,rt4,rt409,rt409,rt409,rt4,rt409,rt409,(168781340,1549025),(170789530,1527130),rt947,rt948],
quote90 11901 106903803288 4736864586 210850487 1216126 0 0 [rt6,rt3,rt6,rt0,rt2,rt0,rt1,rt3,rt4,rt0,rt3,rt1,rt3,rt1,rt2,rt1,rt2,rt3,rt6,(149399504,1770424),(122274581,2198496),rt2,(249266308,999124),(145986234,1812905),rt109] [rt759,rt759,rt759,rt3,rt759,rt759,(93124678,2925282),(93124678,2925282),rt0,(185159689,1408076),(93124678,2925282),rt410,rt410,rt410,rt4,rt410,rt410,rt410,rt0,rt410,rt410,(162731320,1618134),(164754766,1595021),(145986234,1812905),rt109],
quote90 11901 94882424642 5560819130 142702900 1862363 0 0 [rt0,rt0,rt2,rt4,rt3,rt2,rt4,rt3,rt0,rt0,rt33,rt4,rt4,rt4,rt1,rt14,rt2,rt4,rt2,rt264,rt265,rt14,rt946,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt204,rt21,rt21,rt21,rt1,rt21,rt21,rt406,rt406,rt35,rt36],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt3,rt0,rt0,rt2,rt2,rt116,rt0,rt312,rt33,rt3,rt4,rt0,rt1,rt0,rt0,rt4,rt0,rt264,rt265,rt4,rt946,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt204,rt21,rt21,rt21,rt204,rt21,rt21,rt945,rt406,rt35,rt36]]
private theorem success : checkAll pk1_18_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164939387614964,35744823110939284,33758250216739820,46429490785954496,29430904920744168,41575717115186088,42854542099420216,49090711139752496⟩,⟨17164932808249560,30169306952089192,29232795229431268,39229490065020128,26241747302765168,35913150234455136,36603748995705344,43267472619144544⟩,⟨17164932528482248,26462596702581368,23953105140396956,32041178571317432,22316638052396512,30261813876235756,28560203100734120,35295788181394724⟩,⟨16891749314766958,24300348640104528,23953104560268748,30160230681672836,22316637472268304,28414097988237960,28560202520605912,33729372466229164⟩,⟨15925369814839794,23771154740636580,23168501299618364,29056222790534340,21887145444201524,27678028137994068,27530896013289652,32497472828219880⟩,⟨13324489737375018,23387074550608420,21250626485517196,28395582469543776,18363271899588032,27088607716251836,26240507899434576,31446387612105656⟩,⟨9364610559696258,19701279287667312,18986003159591068,26964567380533880,14892891347579942,25744979779210496,22812479026163908,29439711889552800⟩,⟨6113336645498632,17219509691248684,18009178011219336,25048962735686136,14892886037830354,23139461396132360,22812473716414320,27848552768779772⟩,⟨601222901736565,10689669306275236,15630008439046416,23483070827769868,9001584434022450,19749966618294680,20151911335010604,26248336586096192⟩,⟨601220328304553,9451820548237252,15630005865614404,22519502317071176,9001581860590438,18431144144951968,20151908761578592,25500306374494168⟩,⟨601220210155553,9451820430088252,15630005747465404,22519502198922176,9001581742441438,18431144026802968,20151908643429592,25500306256345168⟩,⟨12971438776,8183027370646499,7925408446623773,21531846393003200,8736281432381260,17079352909173864,16661676907566256,24733577207000276⟩,⟨12869212248,8183027268419971,7925408344397245,16108422743604972,8320268546300328,16655718257493654,16245664021485326,24581113732678648⟩]
private theorem credit : claim92 pk1_18_18_0_0 mn introIndices startCap (flat92 51113560771136120) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_18_0_0 lg 51113560771136120 ≤ 103375425129158281 := by decide +kernel
theorem cert : Cert pk1_18_18_0_0 vx1 103375425129158281 := approve _ lg mn tickets _ success 51113560771136120 qs92 credit amount
theorem total : totalFee pk1_18_18_0_0 103375425129158281 ≤ 106811890208088729 := by decide +kernel
end pk1_18_18_0_0_v
namespace pk1_18_18_18_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,13238272844,534748284],
vx0,
![0,135052331168,10314350566,0],
vx0,
![0,0,0,243724435],
![3857774176237,0,5521583531,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,0,1306143160],
![6912237627576,601634854160,173958494436,0],
![33092977566948,8499209629,0,0],
![0,440976095397,0,289609154],
![26838815956500,150437009527,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978309,81563293294,14241182371,515609250]
  | some i => match i.val with
    | 1 => ![720380383464,55813633368,13372966602,223247268]
    | 3 => ![1410649779100,71443653056,21177938308,148024640]
    | 4 => ![1106926128136,67020829092,16490827345,162804273]
    | 5 => ![1074685405939,87898972298,17860609481,501355270]
    | 7 => ![1001683585369,85269984522,15017519785,506135310]
    | 9 => ![1234870291909,95896699511,20522780781,490868090]
    | 10 => ![856901864939,81563293294,14241182371,515627938]
    | 12 => ![1893277168939,100428527766,23023940361,447761590]
    | 13 => ![860211695939,81563293294,14241182371,515608546]
    | 15 => ![1374847157960,97782827890,22022691914,481703670]
    | 16 => ![2385447400009,109220799324,26178897502,415537930]
    | 17 => ![1409117289939,90071503226,18888433421,482180264]
    | 18 => ![856901864939,81563293294,14241182256,515627938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt1,rt1,rt0,rt0,rt288,rt1,rt748,rt0,rt2,rt749,rt2,rt1,rt0,rt1,rt3,rt1,rt1,rt0,(116293570,2313365),(96361668,2822531),rt4,rt1,(134761449,1981988),(146856485,1799796)] [rt25,rt25,rt25,rt25,rt25,rt25,rt182,rt182,rt298,rt298,rt182,rt90,rt90,rt90,rt691,rt90,rt90,rt90,rt691,rt90,rt90,(148223003,1783864),(148223003,1783864),(134761449,1981988),(146856485,1799796)],
quote90 11901 71442851440 6368757524 202924386 1260898 178218116 1465586 [rt0,rt1,rt1,rt0,rt2,rt9,rt1,rt3,rt2,rt9,(147847456,1788153),rt3,rt1,rt3,rt3,rt4,rt1,rt2,rt6,(137677054,1938069),(109001183,2482088),rt1,(232342545,1094722),(136816372,1951034),(148262329,1783414)] [rt3,rt3,rt3,rt3,rt3,rt3,rt315,rt315,rt3,rt0,rt315,rt91,rt91,rt91,rt0,rt91,rt91,rt91,rt1,rt91,rt91,(151905237,1741801),(153568874,1722797),(136816372,1951034),(148262329,1783414)],
quote90 11901 67020043970 6538921597 216984513 1181476 163275457 1611919 [rt0,rt2,rt1,rt0,rt0,(185111129,1408478),rt1,rt1,rt0,rt0,(126413198,2119010),rt2,rt2,rt0,rt0,rt1,rt2,rt1,rt4,(124835654,2149308),(103439705,2617290),(276157208,901610),rt1,(135912191,1964654),(147643747,1790480)] [rt120,rt120,rt120,rt120,rt120,rt120,rt316,rt316,rt0,rt0,rt316,rt92,rt92,rt92,rt760,rt92,rt92,rt92,rt760,rt92,rt92,(150358524,1759469),(150358524,1759469),(135912191,1964654),(147643747,1790480)],
quote90 11901 87898185025 5620084816 144253066 1839013 0 0 [rt0,rt2,rt2,rt2,rt1,rt6,rt3,rt0,rt2,rt2,(118674619,2267636),rt3,rt0,rt9,rt1,rt0,rt2,rt3,rt2,(128588482,2077232),(101431800,2675513),rt4,rt1,(135585747,1969571),(147420416,1793032)] [rt121,rt121,rt121,rt121,rt121,rt121,rt317,rt317,(170411365,1530405),rt3,rt317,rt93,rt93,rt93,rt0,rt93,rt93,rt93,rt1,rt93,rt93,(149968778,1763921),(151296731,1748752),(135585747,1969571),(147420416,1793032)],
quote90 11901 85269127645 5619719043 134454158 1986617 0 0 [rt2,rt2,rt2,rt4,rt0,rt2,rt4,(196220724,1316437),rt1,(184263172,1415503),(113522758,2374247),rt1,rt4,rt0,rt2,rt1,rt1,rt14,rt1,(120799195,2226831),(100095064,2714274),(272141522,915724),rt1,(135368422,1972845),(147271736,1794730)] [rt122,rt122,rt122,rt122,rt122,rt122,rt318,rt318,rt692,rt692,rt318,rt94,rt94,rt94,rt0,rt94,rt94,rt94,(206216676,1242301),rt94,rt94,(149349409,1770997),(149349409,1770997),(135368422,1972845),(147271736,1794730)],
quote90 11901 95895867403 5274619952 165754379 1583602 0 0 [rt2,rt1,rt0,rt1,rt0,rt2,rt0,rt0,rt4,rt1,(129979120,2054026),rt0,rt1,rt4,rt1,rt0,rt4,rt3,rt1,(135882102,1965107),(104364943,2592664),rt1,rt1,(136062616,1962388),(147746658,1789305)] [rt117,rt117,rt117,rt117,rt117,rt117,rt313,rt313,rt0,(186644116,1395778),rt313,rt176,rt176,rt176,rt1,rt176,rt176,rt176,rt1,rt176,rt176,(151852920,1742399),(153120136,1727923),(136062616,1962388),(147746658,1789305)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt2,rt2,rt1,rt0,rt197,rt0,rt0,rt1,rt2,rt299,rt1,rt1,rt4,rt14,rt1,rt1,rt1,rt1,rt266,rt693,rt1,(225154197,1135327),rt949,rt950] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt118,rt118,rt68,rt37,rt37,rt37,rt267,rt37,rt37,rt37,rt267,rt37,rt37,rt951,rt952,rt949,rt950],
quote90 11901 100427718171 4688255670 202924386 1260898 0 0 [rt1,rt2,rt1,rt0,rt0,rt3,rt2,rt2,rt0,rt2,rt2,rt3,rt2,rt6,rt6,rt2,rt0,rt3,rt12,(142734594,1861886),(116421026,2310918),rt1,rt1,(138022685,1932863),(149087609,1773987)] [rt268,rt268,rt268,rt268,rt268,rt268,rt694,rt694,rt1,rt2,rt694,rt177,rt177,rt177,rt1,rt177,rt177,rt177,rt0,rt177,rt177,(152920561,1730203),(154833259,1708354),(138022685,1932863),(149087609,1773987)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt1,rt1,rt638,rt1,rt319,rt0,rt750,rt0,(168057903,1557289),rt751,rt4,rt1,rt0,rt2,rt14,rt0,rt3,rt2,rt266,(97504571,2789390),(269031290,926656),(225154197,1135327),(134947261,1979189),(146983606,1798021)] [rt10,rt10,rt10,rt10,rt10,rt10,rt183,rt183,rt300,rt300,rt183,rt95,rt95,rt95,rt695,rt95,rt95,rt95,rt695,rt95,rt95,rt951,rt952,(134947261,1979189),(146983606,1798021)],
quote90 11901 97782011750 4403893060 184543241 1413183 0 0 [rt1,rt2,rt2,rt1,rt3,rt1,rt12,rt0,rt9,rt3,(139857527,1905224),rt0,rt0,rt3,rt2,rt9,rt0,rt1,rt0,(139991448,1903207),(106928061,2531533),rt4,(233217937,1089777),(136479325,1956111),(148031743,1786048)] [rt269,rt269,rt269,rt269,rt269,rt269,rt205,rt205,rt2,rt0,rt205,rt178,rt178,rt178,rt0,rt178,rt178,rt178,rt0,rt178,rt178,(152297269,1737323),(154147472,1716188),(136479325,1956111),(148031743,1786048)],
quote90 11901 109219976441 632910947 240173302 1050488 0 0 [rt4,rt0,rt4,rt1,rt1,rt0,rt2,rt4,rt0,rt1,(211177233,1214280),rt4,rt0,rt0,rt1,rt4,rt0,rt0,rt2,(151378312,1747820),(125433156,2137833),(302563276,808799),(237524886,1065448),(139487870,1910792),(150089992,1762537)] [rt270,rt270,rt270,rt270,rt270,rt270,rt696,rt696,(303240920,806417),rt1,rt696,rt179,rt179,rt179,rt4,rt179,rt179,rt179,rt4,rt179,rt179,(154991894,1706542),(156994188,1683670),(139487870,1910792),(150089992,1762537)],
quote90 11901 90070685530 5424880379 173288304 1506428 0 0 [rt2,rt2,rt31,rt2,rt1,rt9,rt0,rt0,rt3,rt2,(142276016,1868794),rt2,rt3,rt0,rt6,rt1,rt3,rt3,rt3,(131404437,2032556),(107555579,2516566),rt0,rt3,(136581347,1954574),(148101540,1785251)] [rt6,rt6,rt6,rt6,rt6,rt6,(76054441,3612755),(76054441,3612755),rt2,rt0,(76054441,3612755),rt411,rt411,rt411,rt0,rt411,rt411,rt411,rt1,rt411,rt411,(150480589,1758075),(152000720,1740711),(136581347,1954574),(148101540,1785251)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt3,rt2,rt1,rt1,rt0,rt197,rt4,rt0,rt4,rt314,rt299,rt4,rt2,rt4,rt4,rt4,rt1,rt0,rt2,rt266,rt693,rt4,rt1,rt949,rt950] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt118,rt118,rt68,rt37,rt37,rt37,rt267,rt37,rt37,rt37,rt267,rt37,rt37,rt951,rt952,rt949,rt950],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt2,rt0,rt4,rt0,rt0,rt368,rt0,rt752,rt1,rt863,rt753,rt0,rt0,rt0,rt2,rt1,rt4,rt2,rt3,rt266,(97445488,2791104),rt1,(225154197,1135327),(134937656,1979334),(146977034,1798096)] [rt10,rt10,rt10,rt10,rt10,rt10,rt184,rt184,rt301,rt301,rt184,rt96,rt96,rt96,rt697,rt96,rt96,rt96,rt697,rt96,rt96,rt951,rt952,(134937656,1979334),(146977034,1798096)]]
private theorem success : checkAll pk1_18_18_18_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163307035317480,28743190758641800,26756617864442336,39427858433657016,22429272568446684,34574084762888604,35852909747122740,42089078787455016⟩,⟨10163302242355400,23167676386195032,22231164663537116,32227859499125964,19240116736871008,28911519668560980,29602118429811188,36265842053250376⟩,⟨10163301969002998,19460966143102120,16951474580917714,25039548011838184,15315007492917262,23260183316756512,21558572541254872,28294157621915472⟩,⟨10163301692946726,17298718384697216,16951474304861442,23158600426265528,15315007216860990,21412467732830648,21558572265198600,26727742210821848⟩,⟨10163301293401592,16789045364312762,16197232503992450,22056768485093884,14947027851321982,20677799505360900,20531441707849200,25496005272078392⟩,⟨7250962686800239,16789040642879570,15211774907441264,21398298373563052,12816594743943058,20179236560716408,19270513603950776,24445593232851352⟩,⟨5490472012954434,15041155854586598,12937255417249612,20081365880502128,11094273552095000,19298129755971116,16370233978248196,22486569743674376⟩,⟨2113236243667010,12748097462195204,12041100122581356,18366109488048040,9845617297754962,17328435574975698,16370230214500426,21018075108507256⟩,⟨10113972992,9550575149757110,10055526953301176,17242506689380162,6324752542512700,15532583160289736,14101887952201552,19695985246972200⟩,⟨8766416692,8378725331552452,10055525605744876,16360667337396992,6324751194956400,14402786644908036,14101886604645252,19009591593309072⟩,⟨8656402372,8378725221538132,10055525495730556,16360667227382672,6324751084942080,14402786534893716,14101886494630932,19009591483294752⟩,⟨4406606410,7177576289327604,5703902124009509,15456779023049168,5920628589941278,13244742238076714,11624526307344376,18306035119739288⟩,⟨3697358316,7177575580079510,5214530381499895,12392102264221088,5638693395772476,12955828864602472,10853220079914054,18170355548744048⟩]
private theorem credit : claim92 pk1_18_18_18_0 mn introIndices startCap (flat92 44111928407181056) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_18_18_0 lg 44111928407181056 ≤ 91001960918815178 := by decide +kernel
theorem cert : Cert pk1_18_18_18_0 vx1 91001960918815178 := approve _ lg mn tickets _ success 44111928407181056 qs92 credit amount
theorem total : totalFee pk1_18_18_18_0 91001960918815178 ≤ 94438425997745626 := by decide +kernel
end pk1_18_18_18_0_v
namespace pk1_18_18_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,3556482841,534748284],
![0,0,9681790004,0],
![0,0,0,243724435],
![0,0,15835934097,0],
vx0,
![3857774176237,135052331168,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,694732124356,189910599396,1123575767],
![12291322192056,0,0,0],
![30552689910708,5992555867,0,286316649],
![0,500822488490,0,0],
![26577749408260,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978309,81563304203,14241182256,515609688]
  | some i => match i.val with
    | 1 => ![720380383464,55813634530,13372966602,223247268]
    | 3 => ![1410649779100,71443653234,21177938308,148024640]
    | 4 => ![1106926128136,67020829092,16490827344,162804273]
    | 5 => ![1074685405939,87898988771,17860609480,501355708]
    | 7 => ![1001683585369,84907679404,15017519784,506135748]
    | 9 => ![1234870291909,95896714084,20522780780,490868528]
    | 10 => ![856901864939,81563304203,14241182645,515627938]
    | 12 => ![1893277168939,100428529982,23023940360,447762028]
    | 13 => ![860211695939,81563304203,14241182258,515608657]
    | 15 => ![1374847157960,97782855757,22022691913,481704108]
    | 16 => ![2309573726983,119670705214,27954874280,424587448]
    | 17 => ![1437897990919,89326652885,18536005502,482606817]
    | 18 => ![856901864939,81563304203,14241182645,515627938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt0,rt3,rt288,rt1,rt748,rt0,(160908281,1638959),rt749,rt1,rt2,rt2,rt2,rt2,rt0,rt1,rt2,(116293570,2313365),(96361668,2822531),rt1,(240785170,1047032),rt127,rt109] [rt25,rt25,rt25,rt25,rt25,rt25,rt182,rt182,rt298,rt298,rt182,rt90,rt90,rt90,rt691,rt90,rt90,rt90,rt691,rt90,rt90,rt940,rt940,rt127,rt109],
quote90 11901 71442851440 6368757524 202924386 1260898 178218116 1465586 [rt1,rt1,rt0,rt1,rt1,rt9,rt0,rt0,rt1,rt6,(147847456,1788153),rt6,rt0,rt3,rt6,rt2,rt0,rt2,rt6,(137677054,1938069),(109001183,2482088),rt1,rt1,(145267436,1823733),(153512289,1723444)] [rt3,rt3,rt3,rt3,rt3,rt3,rt315,rt315,rt0,rt3,rt315,rt91,rt91,rt91,rt0,rt91,rt91,rt91,rt2,rt91,rt91,(163133243,1613543),(164494954,1597988),(145267436,1823733),(153512289,1723444)],
quote90 11901 67020043970 6538921597 202924386 1260898 163275457 1611919 [rt0,rt2,rt2,rt0,rt2,(185111129,1408478),rt0,rt2,rt2,rt0,(126413198,2119010),rt0,rt3,rt3,rt1,rt2,rt0,rt0,rt0,(124835654,2149308),(103439705,2617290),rt14,rt1,rt941,rt942] [rt120,rt120,rt120,rt120,rt120,rt120,rt316,rt316,rt0,rt2,rt316,rt92,rt92,rt92,rt0,rt92,rt92,rt92,rt760,rt92,rt92,rt944,rt944,rt941,rt942],
quote90 11901 87898185025 5620084816 144253066 1839013 0 0 [rt0,rt0,rt0,rt0,rt0,rt3,rt3,rt1,rt2,rt6,(118674619,2267636),rt3,rt0,rt12,rt1,rt0,rt2,rt2,rt0,(128588482,2077232),(101431800,2675513),rt4,rt3,(144036811,1842270),(152670376,1733061)] [rt121,rt121,rt121,rt121,rt121,rt121,rt317,rt317,rt2,(170411365,1530405),rt317,rt93,rt93,rt93,rt1,rt93,rt93,rt93,rt2,rt93,rt93,(161038004,1637477),(162222811,1623943),(144036811,1842270),(152670376,1733061)],
quote90 11901 84906793458 5634534336 134454158 1986617 0 0 [rt0,rt1,rt0,rt4,(220845836,1159664),(156561970,1688607),rt1,(196220724,1316437),rt1,(184263172,1415503),(113522758,2374247),rt0,rt1,rt1,rt0,rt2,rt1,rt4,rt0,(120799195,2226831),(100095064,2714274),(381111205,619715),(242489370,1037405),(143819486,1845544),(152521696,1734759)] [rt122,rt122,rt122,rt122,rt122,rt122,rt318,rt318,rt692,rt692,rt318,rt94,rt94,rt94,rt1,rt94,rt94,rt94,rt1,rt94,rt94,(160275489,1646188),(160275489,1646188),(143819486,1845544),(152521696,1734759)],
quote90 11901 95895867403 5274619952 165754379 1583602 0 0 [rt1,rt0,rt0,rt3,rt0,rt2,rt1,rt0,rt4,rt2,(129979120,2054026),rt2,rt2,rt14,rt0,rt2,rt1,rt2,rt4,(135882102,1965107),(104364943,2592664),rt4,(248194304,1005180),(144513680,1835087),(152996618,1729334)] [rt117,rt117,rt117,rt117,rt117,rt117,rt313,rt313,(186644116,1395778),rt2,rt313,rt176,rt176,rt176,(215013516,1192610),rt176,rt176,rt176,rt1,rt176,rt176,(163076637,1614190),(164046216,1603114),(144513680,1835087),(152996618,1729334)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt2,rt1,rt1,rt0,rt197,rt1,rt0,rt4,rt314,rt299,rt0,rt2,rt4,rt1,rt2,rt2,rt0,rt0,rt266,rt693,rt4,(241684876,1041950),rt953,rt954] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt2,rt118,rt68,rt37,rt37,rt37,rt267,rt37,rt37,rt37,rt267,rt37,rt37,rt955,rt956,rt953,rt954],
quote90 11901 100427718171 4688255670 202924386 1260898 0 0 [rt1,rt3,rt1,rt0,rt3,rt6,rt1,rt0,rt0,rt6,(176443961,1480284),rt2,rt12,rt3,rt9,rt1,rt0,rt1,rt6,(142734594,1861886),(116421026,2310918),rt4,rt0,(146473749,1805562),(154337569,1714017)] [rt268,rt268,rt268,rt268,rt268,rt268,rt694,rt694,rt1,rt2,rt694,rt177,rt177,rt177,rt3,rt177,rt177,rt177,rt0,rt177,rt177,(164231819,1600994),(165759339,1583545),(146473749,1805562),(154337569,1714017)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt491,rt0,rt1,rt1,rt319,rt4,rt750,rt2,(168057903,1557289),rt751,rt4,rt1,rt2,rt0,rt1,rt2,rt1,rt0,rt266,(97504571,2789390),rt4,rt1,(143398325,1851888),rt769] [rt10,rt10,rt10,rt10,rt10,rt10,rt183,rt183,rt300,rt300,rt183,rt95,rt95,rt95,rt695,rt95,rt95,rt95,rt695,rt95,rt95,rt955,rt956,(143398325,1851888),rt769],
quote90 11901 97782011750 4403893060 184543241 1413183 0 0 [rt0,rt0,rt0,rt1,rt0,rt0,rt9,rt2,rt6,rt3,(139857527,1905224),rt2,rt1,rt3,rt1,rt9,rt0,rt0,rt0,(139991448,1903207),(106928061,2531533),rt1,(249748616,996400),(144930389,1828810),rt109] [rt269,rt269,rt269,rt269,rt269,rt269,rt205,rt205,rt0,(200829059,1278258),rt205,rt178,rt178,rt178,rt1,rt178,rt178,rt178,rt3,rt178,rt178,(163557420,1608698),(165073552,1591379),(144930389,1828810),rt109],
quote90 3222 119669835370 25936093 202924386 1260898 0 0 [rt4,rt1,rt1,rt0,rt4,rt4,rt3,rt0,rt0,rt3,(205822704,1244526),rt3,rt0,rt0,rt0,rt1,rt1,rt0,rt0,(156244002,1692239),(124043834,2164516),rt4,rt4,(147713059,1789689),(155185423,1704332)] [rt0,rt0,rt0,rt0,rt0,rt0,(110023680,2457701),(110023680,2457701),rt4,rt1,(110023680,2457701),rt412,rt412,rt412,rt4,rt412,rt412,rt412,rt1,rt412,rt412,(169136691,1544966),(169136691,1544966),(147713059,1789689),(155185423,1704332)],
quote90 11901 89325763276 5455327399 170055027 1534476 0 0 [rt6,rt2,rt6,rt0,rt2,rt6,rt2,rt2,rt1,rt1,rt31,rt0,rt6,rt0,rt2,rt2,rt9,rt2,rt31,(130438882,2047101),(108082583,2503997),rt0,rt1,(145118091,1825983),(153410116,1724611)] [rt698,rt698,rt698,rt698,rt698,rt698,(77140179,3561237),(77140179,3561237),rt2,rt0,(77140179,3561237),rt413,rt413,rt413,rt0,rt413,rt413,rt413,(222672629,1149345),rt413,rt413,(161401898,1633321),(162685411,1618659),(145118091,1825983),(153410116,1724611)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt0,rt3,rt757,rt0,rt197,rt1,(178560108,1462752),rt4,rt314,rt299,rt1,rt1,rt4,rt4,rt4,rt0,rt1,rt3,rt266,rt693,rt4,(241684876,1041950),rt953,rt954] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt118,rt118,rt68,rt37,rt37,rt37,rt267,rt37,rt37,rt37,rt267,rt37,rt37,rt955,rt956,rt953,rt954],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt2,rt1,rt0,rt1,rt0,rt368,rt1,rt752,rt0,rt863,rt753,rt2,rt0,rt2,rt1,rt2,rt3,rt2,rt1,rt266,(97445488,2791104),rt4,rt1,(143388720,1852033),(152226994,1738126)] [rt10,rt10,rt10,rt10,rt10,rt10,rt184,rt184,rt301,rt301,rt184,rt96,rt96,rt96,rt697,rt96,rt96,rt96,rt697,rt96,rt96,rt955,rt956,(143388720,1852033),(152226994,1738126)]]
private theorem success : checkAll pk1_18_18_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163319616803672,28743203340127988,26756630445928528,39427871015143200,22429285149932868,34574097344374788,35852922328608924,42089091368941200⟩,⟨10163314803449364,23167688947288996,22231177224631072,32227872060219924,19240129297964968,28911532229654936,29602130990905148,36265854614344336⟩,⟨10163314530364250,19460978704463368,16951487142278960,25039560573199440,15315020054278510,23260195878117752,21558585102616128,28294170183276720⟩,⟨10163314254424566,17298730946175052,16951486866339276,23158612987743360,15315019778338826,21412480294308480,21558584826676440,26727754772299688⟩,⟨10163313855023572,16789057925934740,16197245065614426,22056781046715864,14947040412943958,20677812066982876,20531454269471180,25496017833700368⟩,⟨7250973472650926,16789051428730212,15211785693291890,21398309159413692,12816605529793690,20179247346567048,19270524389801424,24445604018701988⟩,⟨5490481691000649,15041165532632814,12937265095295836,20081375558548348,11094283230141184,19298139434017336,16370243656294424,22486579421720592⟩,⟨2113245119227466,12748106337755646,12041108998141806,18366118363608488,9845626173315412,17328444450536134,16370239090060876,21018083984067704⟩,⟨949947878866332,9236525768827726,10055535728235722,17242515464314706,6795258203780370,15377039903416184,14101896727136096,19695994021906740⟩,⟨949945432070076,8219765298723324,10055533281439466,16360675013091580,6795255756984114,14324058106971362,14101894280339840,19009599269003660⟩,⟨949945320887568,8219765187540816,10055533170256958,16360674901909072,6795255645801606,14324057995788854,14101894169157332,19009599157821152⟩,⟨6924690906,7177578807412100,5703904642094005,15456781541133664,5920631108025774,13244744756161208,11624528825428872,18306037637823784⟩,⟨5609338772,7177577492059966,5214532293480351,12392104176201544,5638695307752932,12955830776582926,10853221991894510,18170357460724504⟩]
private theorem credit : claim92 pk1_18_18_2_0 mn introIndices startCap (flat92 44111941212877472) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_18_2_0 lg 44111941212877472 ≤ 93875714566689710 := by decide +kernel
theorem cert : Cert pk1_18_18_2_0 vx1 93875714566689710 := approve _ lg mn tickets _ success 44111941212877472 qs92 credit amount
theorem total : totalFee pk1_18_18_2_0 93875714566689710 ≤ 97312179645620158 := by decide +kernel
end pk1_18_18_2_0_v
namespace pk1_18_2_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,2243041425,498065172],
![0,0,10276947106,0],
vx0,
![0,143212504403,0,0],
vx0,
![4209110456290,0,19028140192,212304412],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,303273141,1087661234],
![16748927759819,767208556764,198971544098,0],
![556076292032,19036700121,0,299460459],
![27419340418197,428086080518,0,0],
![26360447061981,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1264476174327,93416157775,15554623699,470107866]
  | some i => match i.val with
    | 1 => ![720380386550,55813571190,13372966611,223247218]
    | 3 => ![1484190777097,71944205609,19752495621,162313826]
    | 4 => ![1106926128136,67020829092,16490827345,181045626]
    | 5 => ![1264476174327,94532029284,15554623677,470107866]
    | 7 => ![1264476174327,93416157775,15554623677,470107866]
    | 9 => ![1372746013707,95003176549,22723640590,464732146]
    | 10 => ![1264476174327,93416157775,15554623699,470107866]
    | 12 => ![2421332411097,110083786141,24322140852,412671466]
    | 13 => ![1264476174327,93416157775,15554623677,470107866]
    | 15 => ![2108685647905,104861381579,22103620311,428194186]
    | 16 => ![2719187526136,121579645852,28642593010,397883126]
    | 17 => ![2092405644087,104556241129,21972305610,429001566]
    | 18 => ![1264476174327,94532029284,15554623677,470107866]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt2,rt1,rt2,rt2,rt209,rt0,rt358,rt3,rt0,rt359,rt2,rt4,rt0,rt3,rt2,rt0,rt1,rt2,(126976771,2108186),(105213851,2572417),rt1,rt4,rt61,rt46] [rt17,rt17,rt17,rt17,rt17,rt17,rt84,rt84,rt152,rt152,rt84,rt172,rt172,rt172,(216762443,1182730),rt172,rt172,rt172,rt1,rt172,rt172,rt957,rt957,rt61,rt46],
quote90 11901 71943307600 6349502863 250671290 991188 179860217 1451981 [rt1,rt0,rt0,rt0,rt0,rt12,rt2,rt0,rt3,rt3,(162359830,1622378),rt2,rt1,rt6,rt9,rt2,rt1,rt2,rt31,(144454932,1835972),(119199978,2257546),rt4,(261140730,954390),(152523275,1734741),(158033687,1671796)] [rt3,rt3,rt3,rt3,rt3,rt3,rt686,rt686,rt2,rt0,rt686,rt173,rt173,rt173,rt1,rt173,rt173,rt173,rt1,rt173,rt173,(172420797,1513616),(172603255,1512104),(152523275,1734741),(158033687,1671796)],
quote90 11901 67020043970 6538921597 216984513 1181476 163275457 1611919 [rt2,rt1,rt2,rt2,rt3,rt1,rt2,rt1,rt2,rt0,(135735648,1967313),rt2,rt0,rt4,rt1,rt1,rt1,rt0,rt0,(135518855,1970579),(112291887,2403604),rt14,rt1,rt958,rt959] [rt263,rt263,rt263,rt263,rt263,rt263,rt687,rt687,rt943,rt943,rt687,rt174,rt174,rt174,(231344672,1100359),rt174,rt174,rt174,rt1,rt174,rt174,rt960,rt960,rt958,rt959],
quote90 11901 94531136621 5356604318 142702900 1862363 0 0 [rt1,rt0,rt0,rt0,rt2,rt3,rt3,rt0,rt2,rt0,rt33,rt3,rt1,rt3,rt2,rt1,rt2,rt0,rt0,rt264,rt265,rt14,rt3,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt1,rt21,rt21,rt21,rt0,rt21,rt21,(168693467,1550029),rt699,rt271,rt272],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt1,rt1,rt2,rt1,rt1,rt0,rt1,rt0,rt1,rt0,rt33,rt0,rt1,rt2,rt1,rt1,rt2,rt4,rt3,rt264,rt265,rt14,rt1,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt204,rt21,rt21,rt21,rt1,rt21,rt21,rt961,rt699,rt271,rt272],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt2,rt1,rt1,rt3,rt0,rt1,rt2,rt1,rt1,rt0,rt755,rt0,rt1,rt14,rt2,rt0,rt4,rt4,rt14,(148689722,1778532),(108322036,2498286),rt0,rt4,(150754748,1754943),(156823776,1685617)] [rt47,rt47,rt47,rt47,rt47,rt47,rt185,rt185,rt305,rt305,rt185,rt175,rt175,rt175,rt1,rt175,rt175,rt175,(223165953,1146559),rt175,rt175,(168822357,1548556),(173661953,1503333),(150754748,1754943),(156823776,1685617)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt0,rt2,rt304,rt0,rt0,rt116,rt1,rt312,rt33,rt2,rt4,rt4,rt14,rt2,rt1,rt4,rt2,rt264,rt265,rt1,(255313457,974871),rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt1,rt21,rt21,rt21,rt204,rt21,rt21,rt961,rt699,rt271,rt272],
quote90 11901 110082985017 4264829301 223138836 1146712 0 0 [rt3,rt0,rt0,rt2,rt1,rt3,rt3,rt2,rt1,rt6,(194436068,1331223),rt2,rt3,rt6,rt3,rt0,rt0,rt1,rt12,(153069176,1728506),(127522697,2097701),rt0,rt1,(153876377,1719285),(158959390,1661221)] [rt273,rt273,rt273,rt273,rt273,rt273,rt9,rt9,rt0,rt1,rt9,rt527,rt527,rt527,rt0,rt527,rt527,rt527,rt2,rt527,(124277624,2160026),(172691202,1511375),(174756816,1494262),(153876377,1719285),(158959390,1661221)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt1,rt0,rt4,rt1,rt0,rt4,rt0,rt0,rt0,rt33,rt14,rt1,rt0,rt2,rt14,rt1,rt1,rt0,rt264,rt265,rt1,rt4,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt204,rt21,rt21,rt21,rt204,rt21,rt21,rt961,rt699,rt271,rt272],
quote90 11901 104860584875 4065796775 202785434 1262049 0 0 [rt2,rt2,rt2,rt2,rt1,rt0,rt2,rt1,rt3,rt9,(172372084,1514019),rt2,rt2,rt6,rt2,rt9,rt1,rt2,rt0,(146991036,1797936),(121797825,2207652),rt4,(262099982,951018),(152945631,1729917),rt46] [rt700,rt700,rt700,rt700,rt700,rt700,(92142463,2959311),(92142463,2959311),rt0,rt2,(92142463,2959311),rt414,rt414,rt414,rt1,rt414,rt414,rt414,rt3,rt414,rt414,(171409700,1521992),(173237281,1506851),(152945631,1729917),rt46],
quote90 778 121578752491 1540168 202924386 1260898 0 0 [rt4,rt3,rt4,rt2,rt1,rt0,rt0,rt1,rt3,rt2,(215456181,1190109),rt2,rt4,rt1,rt0,rt0,rt0,rt4,rt0,(164906030,1593293),(132976718,2008872),rt4,rt1,(154763087,1709156),(159566020,1654292)] [rt701,rt701,rt701,rt701,rt701,rt701,rt6,rt6,(228998957,1113609),(228998957,1113609),rt6,rt415,rt415,rt415,rt4,rt415,rt415,rt415,rt4,rt415,rt415,(175512099,1488005),(177716030,1469745),(154763087,1709156),(159566020,1654292)],
quote90 11901 104555377603 4832851199 201580711 1272030 0 0 [rt9,rt2,rt3,rt1,rt1,rt2,rt0,rt12,rt2,rt1,rt2,rt4,rt12,rt1,rt6,rt1,rt6,rt6,rt6,(146631270,1803189),(121499720,2213377),rt3,rt1,(152897166,1730470),rt46] [rt702,rt702,rt702,rt702,rt702,rt702,(91528304,2980589),(91528304,2980589),rt2,rt0,(91528304,2980589),rt416,rt416,rt416,rt1,rt416,rt416,rt416,(250314725,993202),rt416,rt416,(171334806,1522613),(173147340,1507596),(152897166,1730470),rt46],
quote90 11901 94531136621 5574003315 142702900 1862363 0 0 [rt1,rt0,rt3,rt1,rt0,rt2,rt4,rt3,rt0,rt312,rt33,rt4,rt1,rt4,rt4,rt4,rt0,rt4,rt2,rt264,rt265,rt0,rt4,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt1,rt21,rt21,rt21,rt204,rt21,rt21,(168693467,1550029),rt699,rt271,rt272],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt4,rt0,rt1,rt1,rt0,rt1,rt116,rt1,rt312,rt33,rt0,rt1,rt1,rt2,rt1,rt0,rt1,rt0,rt264,rt265,rt4,rt4,rt271,rt272] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt21,rt21,rt21,rt204,rt21,rt21,rt21,rt1,rt21,rt21,rt961,rt699,rt271,rt272]]
private theorem success : checkAll pk1_18_2_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164916806171352,35744800529495668,33758227635296204,46429468204510880,29430882339300552,41575694533742472,42854519517976600,49090688558308880⟩,⟨17164902426601764,30169276570441392,29232764847783472,39229459683372320,26241716921117372,35913119852807336,36603718614057552,43267442237496736⟩,⟨17164902153249364,26462566327348480,23953074765164076,32041148196084544,22316607677163624,30261783501002880,28560172725501220,35295757806161832⟩,⟨16891718939536928,24300318264874496,23953074185038724,30160200306442804,22316607097038272,28414067613007932,28560172145375868,33729342090999124⟩,⟨15925344136905974,23771129062702764,23168475621684552,29056197112600524,21887119766267712,27678002460060252,27530870335355828,32497447150286064⟩,⟨10793278908018906,23359044037216324,22263083629287892,28395563049563972,18363252479608196,27097207094245056,26240488479454760,31446368192125856⟩,⟨6082583498433940,20770241782327172,18985995823601788,26956556874998248,14892884011590662,25744972443221224,22812471690174628,29439704553563536⟩,⟨6082580299553632,17243831116684622,18016860566305588,25042875847927180,14892880812710354,23139456171012364,22812468491294320,27848547543659792⟩,⟨849244233659533,10607664417167746,15630003930010902,23483066318734376,12006519965202278,18756492136779824,20151906825975088,26248332077060696⟩,⟨849242368664317,9410310382416922,15630002065015686,22519498516472472,12006518100207062,17928272827419264,20151904960979872,25500302573895460⟩,⟨849242087291509,9410310101044114,15630001783642878,22519498235099664,12006517818834254,17928272546046456,20151904679607064,25500302292522652⟩,⟨5388256924,8183019787464647,7925400863441921,21531838809821348,8736273849199408,17079345325992012,16661669324384404,24733569623818424⟩,⟨5286030408,8183019685238131,7925400761215405,16108415160423132,8320260963118488,16655710674311814,16245656438303486,24581106149496808⟩]
private theorem credit : claim92 pk1_18_2_0_0 mn introIndices startCap (flat92 51113525968112832) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_2_0_0 lg 51113525968112832 ≤ 105551969912171249 := by decide +kernel
theorem cert : Cert pk1_18_2_0_0 vx1 105551969912171249 := approve _ lg mn tickets _ success 51113525968112832 qs92 credit amount
theorem total : totalFee pk1_18_2_0_0 105551969912171249 ≤ 108988434991101697 := by decide +kernel
end pk1_18_2_0_0_v
namespace pk1_18_2_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,3556482841,778472719],
![0,0,25517724100,0],
vx0,
![0,135052331168,0,0],
vx0,
![3857774176237,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,766787021141,203174185530,0],
![17232363158816,0,0,971731331],
![157246284906,6079634520,0,301899664],
![27818170425323,284190021186,0,0],
![26360447061981,144490491866,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978308,81563311574,14241182257,515609309]
  | some i => match i.val with
    | 1 => ![720380383464,55813797063,13372966602,223247218]
    | 3 => ![1410649779098,71342434337,21177938308,151840007]
    | 4 => ![1106926128136,67020829092,16490827345,166920347]
    | 5 => ![1074685405937,88058724967,17860609481,504800929]
    | 7 => ![1001683585368,84606313307,15017519785,508424649]
    | 9 => ![1244894483937,93182527807,19971807441,496350449]
    | 10 => ![856901864937,81563311574,14241182256,515627938]
    | 12 => ![1893280185609,100230223935,22948861321,464157449]
    | 13 => ![860211695937,81563311574,14241182258,515608713]
    | 15 => ![1475280247135,96665198229,21599729341,484911349]
    | 16 => ![2385447394628,109220846207,26178897400,439722889]
    | 17 => ![1437210047238,89314850584,18530456229,486802049]
    | 18 => ![856901864937,81563311574,14241182256,515627938]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt3,rt3,rt4,rt2,rt0,rt288,rt1,rt748,rt3,rt2,rt749,rt1,rt4,rt0,rt0,rt3,rt0,rt0,rt2,(116293570,2313365),(96361668,2822531),rt1,rt4,rt61,rt46] [rt25,rt25,rt25,rt25,rt25,rt25,rt182,rt182,rt298,rt298,rt182,rt90,rt90,rt90,rt691,rt90,rt90,rt90,rt691,rt90,rt90,rt957,rt957,rt61,rt46],
quote90 11901 71341577198 6372653972 250671290 991188 177885814 1468339 [rt1,rt2,rt0,rt0,rt2,rt6,rt2,rt0,rt2,rt9,(147847456,1788153),rt9,rt1,rt3,rt6,rt0,rt2,rt0,rt6,(137677054,1938069),(109001183,2482088),rt1,rt4,(152304344,1737242),(157883909,1673507)] [rt3,rt3,rt3,rt3,rt3,rt3,rt315,rt315,rt0,rt0,rt315,rt91,rt91,rt91,rt2,rt91,rt91,rt91,rt1,rt91,rt91,(172273141,1514839),(173579586,1504015),(152304344,1737242),(157883909,1673507)],
quote90 11901 67020043970 6538921597 216984513 1181476 163275457 1611919 [rt0,rt1,rt4,rt1,rt2,(185111129,1408478),rt2,rt2,rt0,rt1,(126413198,2119010),rt2,rt2,rt2,rt0,rt2,rt3,rt1,rt4,(124835654,2149308),(103439705,2617290),rt14,rt1,rt958,rt959] [rt120,rt120,rt120,rt120,rt120,rt120,rt316,rt316,rt0,rt2,rt316,rt92,rt92,rt92,rt760,rt92,rt92,rt92,rt760,rt92,rt92,rt960,rt960,rt958,rt959],
quote90 11901 88057833915 5613743089 144253066 1839013 0 0 [rt0,rt0,rt3,rt1,rt2,rt9,rt9,rt0,rt6,rt2,(118674619,2267636),rt9,rt1,rt2,rt1,rt0,rt1,rt0,rt0,(128588482,2077232),(101431800,2675513),rt4,rt0,(151073719,1751300),(157041996,1683124)] [rt121,rt121,rt121,rt121,rt121,rt121,rt317,rt317,(170411365,1530405),rt2,rt317,rt93,rt93,rt93,rt1,rt93,rt93,rt93,rt2,rt93,rt93,(170304509,1531626),(171307443,1522840),(151073719,1751300),(157041996,1683124)],
quote90 11901 84605525964 5646852705 134454158 1986617 0 0 [rt2,rt2,rt0,rt1,rt0,rt3,rt0,(196220724,1316437),rt2,rt0,(113522758,2374247),rt3,rt14,rt0,rt0,rt2,rt0,rt1,rt1,(120799195,2226831),(100095064,2714274),rt4,(256234019,971636),(150856394,1753782),(156893316,1684822)] [rt122,rt122,rt122,rt122,rt122,rt122,rt318,rt318,rt692,rt692,rt318,rt94,rt94,rt94,(206216676,1242301),rt94,rt94,rt94,(206216676,1242301),rt94,rt94,(169360121,1542413),(169360121,1542413),(150856394,1753782),(156893316,1684822)],
quote90 11901 93181616856 5383187785 167099905 1568232 0 0 [rt1,rt1,rt0,rt2,rt1,rt0,rt2,rt1,rt4,rt2,(130686542,2043370),rt0,rt2,rt14,rt0,rt3,rt4,rt0,rt1,(134372585,1987846),(104548495,2588286),rt4,rt4,(151580429,1745512),(157388654,1679164)] [rt703,rt703,rt703,rt703,rt703,rt703,rt125,rt125,(187659941,1387362),rt0,rt125,rt417,rt417,rt417,rt1,rt417,rt417,rt417,(215391673,1190474),rt417,rt417,(171577461,1520603),(172753469,1510859),(151580429,1745512),(157388654,1679164)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt1,rt1,rt2,rt0,rt197,rt1,rt0,rt1,rt314,rt299,rt0,rt1,rt4,rt14,rt0,rt0,rt1,rt2,rt266,rt693,rt4,rt4,rt962,rt963] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt118,rt118,rt68,rt37,rt37,rt37,rt267,rt37,rt37,rt37,rt267,rt37,rt37,rt964,rt965,rt962,rt963],
quote90 11901 100229327690 4696955974 210539936 1217880 0 0 [rt0,rt0,rt2,rt1,rt2,rt9,rt1,rt0,rt2,rt12,rt2,rt2,rt6,rt3,rt3,rt1,rt1,rt0,rt3,(142528897,1864984),(116421085,2310916),rt14,rt4,(153510666,1723462),(158709195,1664079)] [rt274,rt274,rt274,rt274,rt274,rt274,rt704,rt704,rt1,rt1,rt704,rt418,rt418,rt418,rt1,rt418,rt418,rt418,rt2,rt418,rt418,(173306869,1506275),(174792547,1493966),(153510666,1723462),(158709195,1664079)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt0,rt491,rt0,rt1,rt859,rt319,rt4,rt750,rt2,rt2,rt751,rt4,rt2,rt0,rt0,rt14,rt1,rt2,rt1,rt266,(97504571,2789390),rt1,rt4,(150435233,1758593),rt787] [rt10,rt10,rt10,rt10,rt10,rt10,rt183,rt183,rt300,rt300,rt183,rt95,rt95,rt95,rt695,rt95,rt95,rt95,rt695,rt95,rt95,rt964,rt965,(150435233,1758593),rt787],
quote90 11901 96664371409 4457275294 198024190 1301496 0 0 [rt0,rt0,rt2,rt1,rt1,rt3,rt3,rt2,rt3,rt6,rt2,rt0,rt2,rt6,rt0,rt6,rt1,rt0,rt0,(138832645,1920662),(108767091,2487671),rt4,rt4,(152266285,1737677),(157857871,1673804)] [rt966,rt966,rt966,rt966,rt3,rt3,(78550408,3494322),(78550408,3494322),rt0,rt0,(78550408,3494322),rt419,rt419,rt419,rt0,rt419,rt419,rt419,rt0,rt419,rt419,(172432079,1513522),(173868484,1501622),(152266285,1737677),(157857871,1673804)],
quote90 11901 109219976441 632910947 170456489 1529890 0 0 [rt14,rt2,rt4,rt3,rt4,rt1,rt2,rt4,rt2,rt2,(211177233,1214280),rt0,rt0,rt2,rt0,rt1,rt2,rt2,rt1,(151378312,1747820),(125433156,2137833),rt14,rt4,(154975842,1706726),(159711572,1652629)] [rt270,rt270,rt270,rt270,rt270,rt270,rt696,rt696,rt1,(303240920,806417),rt696,rt179,rt179,rt179,rt1,rt179,rt179,rt179,rt4,rt179,rt179,(175513045,1487997),(177004900,1475637),(154975842,1706726),(159711572,1652629)],
quote90 11901 89314033773 5455806816 170004116 1535057 0 0 [rt9,rt0,rt3,rt2,rt2,rt2,rt1,rt1,rt2,rt1,rt3,rt0,rt3,rt2,rt9,rt0,rt2,rt9,rt3,(130423679,2047330),(108069985,2504297),rt0,rt1,(152152951,1738972),rt46] [rt705,rt705,rt705,rt705,rt705,rt705,(77114225,3562468),(77114225,3562468),rt0,rt2,(77114225,3562468),rt420,rt420,rt420,rt2,rt420,rt420,rt420,rt1,rt420,rt420,(170628412,1528465),(171766242,1519038),(152152951,1738972),rt46],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt6,rt0,rt3,rt757,rt3,rt197,rt4,rt0,rt1,rt314,rt299,rt1,rt0,rt0,rt4,rt1,rt0,rt3,rt0,rt266,rt693,rt1,(255429524,974463),rt962,rt963] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt118,rt118,rt68,rt37,rt37,rt37,rt267,rt37,rt37,rt37,rt267,rt37,rt37,rt964,rt965,rt962,rt963],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt2,rt1,(290636320,850719),rt3,rt0,rt368,rt0,rt752,rt2,rt2,rt753,rt3,rt1,rt3,rt0,rt2,rt0,rt0,rt0,rt266,(97445488,2791104),rt1,rt1,(150425628,1758703),(156598614,1688189)] [rt10,rt10,rt10,rt10,rt10,rt10,rt184,rt184,rt301,rt301,rt184,rt96,rt96,rt96,rt697,rt96,rt96,rt96,rt697,rt96,rt96,rt964,rt965,(150425628,1758703),(156598614,1688189)]]
private theorem success : checkAll pk1_18_2_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163316958255208,28743200681579528,26756627787380064,39427868356594744,22429282491384408,34574094685826328,35852919670060460,42089088710392744⟩,⟨10163304852340808,23167678996180440,22231167273522520,32227862109111368,19240119346856412,28911522278546384,29602121039796596,36265844663235784⟩,⟨10163304578988404,19460968753087524,16951477190903118,25039550621823592,15315010102902666,23260185926741912,21558575151240280,28294160231900872⟩,⟨10163304302937842,17298720994688330,16951476914852556,23158603036256640,15315009826852104,21412470342821760,21558574875189720,26727744820812968⟩,⟨10163303903395688,16789047974306856,16197235113986544,22056771095087984,14947030461316074,20677802115354992,20531444317843292,25496007882072464⟩,⟨6672940759686197,16789047400250856,15442993138606686,21398305130934344,12816601501314348,20179243318087692,19270520361322068,24445599990222620⟩,⟨2119833682252479,16106122430715712,12937263239524256,20081373702776772,11094281374369610,19298137578245752,16370241800522840,22486577565949000⟩,⟨2119826344582237,12748101710547304,12039457907792764,18366113736400216,9845621546107136,17328439823327860,16370234462852598,21018079356859416⟩,⟨14168649168,9550579204433286,10055531007977360,17242510744056336,6785491809130782,15380262512242260,14101892006877736,19695989301648372⟩,⟨12082122472,8378728647258232,10055528921450664,16360670653102768,6785489722604086,14325687333309248,14101889920351040,19009594909014852⟩,⟨11979470588,8378728544606348,10055528818798780,16360670550450884,6785489619952202,14325687230657364,14101889817699156,19009594806362968⟩,⟨6984483402,7177578867204596,5703904701886501,15456781600926160,5920631167818270,13244744815953704,11624528885221368,18306037697616280⟩,⟨5259601244,7177577142322438,5214531943742823,12392103826464016,5638694958015404,12955830426845398,10853221642156982,18170357110986976⟩]
private theorem credit : claim92 pk1_18_2_2_0 mn introIndices startCap (flat92 44111969650977024) qs92 = true := by decide +kernel
private theorem amount : price pk1_18_2_2_0 lg 44111969650977024 ≤ 96044027475900485 := by decide +kernel
theorem cert : Cert pk1_18_2_2_0 vx1 96044027475900485 := approve _ lg mn tickets _ success 44111969650977024 qs92 credit amount
theorem total : totalFee pk1_18_2_2_0 96044027475900485 ≤ 99480492554830933 := by decide +kernel
end pk1_18_2_2_0_v
namespace pk1_22_18_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![73816440972,45286882020,0,435066951],
vx0,
![0,0,7065888260,0],
![0,206342097226,0,0],
![0,0,0,1017208898],
![2316465423959,0,10328888649,0],
vx0,
vx0,
![0,0,3261780622,0],
![0,0,4946441622,570683679],
vx0,
vx0,
vx0,
![0,0,37628734594,0],
![0,0,147915773282,0],
![13476148660323,646150985002,0,0],
![2292173184595,9637359935,0,0],
![28744910246754,526769149464,0,210757018],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx27
  | some i => match i.val with
    | 1 => ![720380379439,55813598533,13372966632,223247344]
    | 3 => ![1583343808097,70932431072,17830622539,149428136]
    | 4 => ![1241530721097,61095111418,14366670635,190297478]
    | 5 => vx27
    | 7 => vx27
    | 9 => ![1406093951136,93416178502,18595262829,470108075]
    | 10 => vx27
    | 12 => ![2536990926837,108810857174,23802833520,404663575]
    | 13 => ![1264476174327,93416178502,15554623676,470108075]
    | 15 => ![2217878490136,104606234674,21618894002,422536895]
    | 16 => ![2735391215811,120489011012,28263307844,378212577]
    | 17 => ![2149212217219,105470781952,22365792369,418862075]
    | 18 => ![1264476174327,94883230492,15554623672,470107897]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt1,rt1,rt0,rt1,rt209,rt2,rt320,rt3,rt290,rt213,rt1,rt0,rt0,rt1,rt1,rt0,rt0,rt0,(179934074,1451369),(65796591,4194739),rt4,rt1,rt127,rt109] [rt17,rt17,rt17,rt17,rt17,rt17,rt48,rt48,rt82,rt82,rt48,rt421,rt421,rt421,rt0,rt421,rt421,rt421,rt0,rt421,rt421,(154757403,1709221),(154757403,1709221),rt127,rt109],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt0,rt2,rt0,rt0,rt1,rt2,rt1,rt3,rt1,rt9,(151007862,1752052),rt3,rt6,rt3,rt9,rt1,rt0,rt3,rt9,rt1,(81598308,3357646),rt1,rt0,rt967,rt968] [rt275,rt275,rt275,rt275,rt275,rt275,(92577153,2944251),(92577153,2944251),(160499655,1643627),(160499655,1643627),(103501083,2615510),rt422,rt422,rt422,rt6,rt422,rt422,rt422,rt3,rt422,rt422,(157810592,1674344),(157810592,1674344),rt967,rt968],
quote90 11901 61094326640 6766908957 189035082 1375969 142244203 1869273 [rt2,rt0,rt3,rt0,rt0,rt0,rt0,(109667421,2466198),rt3,rt2,(126885549,2109938),rt4,rt0,rt0,rt1,rt3,rt0,rt0,rt4,(206030728,1243351),(75339369,3646685),rt14,rt1,(144763971,1831317),(153167851,1727378)] [rt706,rt706,rt706,rt706,rt706,rt706,(75923539,3618966),(75923539,3618966),(134861103,1980487),(134861103,1980487),rt31,rt423,rt423,rt423,rt0,rt423,rt423,rt423,(199014881,1293288),rt423,rt423,(155438022,1701446),(155438022,1701446),(144763971,1831317),(153167851,1727378)],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt2,rt1,rt3,rt0,rt0,rt6,rt3,rt55,rt6,rt6,rt252,rt12,rt1,rt3,rt0,rt0,rt0,rt2,rt0,rt707,rt708,rt4,rt2,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt38,rt38,rt38,rt3,rt38,rt38,rt38,rt12,rt38,rt38,rt709,rt528,rt35,rt36],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt1,rt2,rt2,rt1,rt1,rt0,rt1,rt55,rt1,rt890,rt252,rt2,rt4,rt0,rt1,rt0,rt2,rt1,rt1,rt707,rt708,rt14,rt1,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt38,rt38,rt38,rt2,rt38,rt38,rt38,rt2,rt38,rt38,rt709,rt528,rt35,rt36],
quote90 11901 93415347954 5373838729 170598668 1528712 0 0 [rt0,rt1,rt0,rt3,rt0,rt0,rt0,rt3,rt4,(169520084,1540586),(104439685,2590881),rt2,rt3,rt14,rt1,rt1,rt4,rt0,rt4,(190103943,1367114),(69515413,3963198),(374173816,632777),(236637286,1070462),(143817116,1845580),(152520075,1734778)] [rt5,rt5,rt5,rt5,rt5,rt5,rt656,rt656,rt891,rt891,rt656,rt424,rt424,rt424,(183630441,1420745),rt424,rt424,rt424,(183630441,1420745),rt424,rt424,rt709,(157357985,1679514),(143817116,1845580),(152520075,1734778)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt0,rt3,rt0,rt0,rt1,rt55,rt1,rt890,rt252,rt2,rt1,rt1,rt4,rt1,rt2,rt0,rt0,rt707,rt708,rt4,(234924401,1080138),rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt38,rt38,rt38,rt0,rt38,rt38,rt38,rt3,rt38,rt38,rt709,rt528,rt35,rt36],
quote90 11901 108809966207 4320656835 218374550 1173624 0 0 [rt2,rt2,rt2,rt0,rt0,rt3,rt2,(165297397,1588822),rt2,rt3,rt2,rt9,rt3,rt12,rt9,rt2,rt2,rt0,rt3,rt1,(90223260,3025803),rt4,rt1,(147183783,1795735),(154823327,1708468)] [rt710,rt710,rt710,rt710,rt710,rt710,(114436599,2352452),(114436599,2352452),rt0,(188223831,1382690),(126284573,2121481),rt425,rt425,rt425,rt6,rt425,rt425,rt425,rt6,rt425,rt425,(158825527,1662751),(160924814,1638770),(147183783,1795735),(154823327,1708468)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt1,rt2,rt4,rt304,rt2,rt306,rt55,(293485185,840706),rt2,rt252,rt4,rt1,rt1,rt1,rt4,rt0,rt0,rt0,rt707,rt708,rt4,(234924401,1080138),rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt38,rt38,rt38,rt3,rt38,rt38,rt38,(176780393,1477497),rt38,rt38,rt709,rt528,rt35,rt36],
quote90 11901 104605418514 4077984373 198338407 1298892 0 0 [rt0,rt0,rt2,rt0,rt0,rt1,rt9,(150131150,1762067),rt3,rt2,(161728637,1629588),rt1,rt0,rt9,rt1,rt6,rt1,rt2,rt1,(230754141,1103695),(84379993,3244163),rt14,(241208619,1044640),(146233789,1809176),(154173404,1715892)] [rt711,rt711,rt711,rt711,rt711,rt711,rt9,rt9,rt2,rt2,(110849123,2438014),rt426,rt426,rt426,rt2,rt426,rt426,rt426,rt0,rt426,rt426,(157753775,1674993),(159428965,1655857),(146233789,1809176),(154173404,1715892)],
quote90 2175 120488200457 11811835 250671290 991188 0 0 [rt1,rt0,rt4,rt2,rt1,rt3,rt1,(196272911,1316005),rt3,rt0,(198250362,1299622),rt0,rt3,rt3,rt2,rt1,rt1,rt0,rt0,rt4,(93856167,2899939),rt4,(248094022,1005746),(147774418,1788988),(155227401,1703852)] [rt712,rt712,rt712,rt712,rt712,rt712,(135881185,1965121),(135881185,1965121),(210711644,1216910),rt1,(135881185,1965121),rt427,rt427,rt427,rt0,rt427,rt427,rt427,rt3,rt427,rt427,(161802343,1628746),(163979933,1603872),(147774418,1788988),(155227401,1703852)],
quote90 11901 105469936070 4795470681 205190684 1248096 0 0 [rt9,rt3,rt3,rt2,rt3,rt1,rt2,rt9,rt2,rt0,rt12,rt2,rt9,rt2,rt6,rt2,rt3,rt6,rt31,rt1,(83122647,3295459),rt0,(241982607,1040268),(146029370,1812256),rt109] [rt761,rt761,rt761,rt761,rt3,rt761,(107527746,2517230),(107527746,2517230),(166743822,1572300),rt2,(107527746,2517230),rt428,rt428,rt428,rt3,rt428,rt428,rt428,rt2,rt428,rt428,(157974143,1672476),(159940539,1650014),(146029370,1812256),rt109],
quote90 11901 94882424642 5560819130 142702900 1862363 0 0 [rt0,rt1,rt2,rt4,rt1,rt0,rt306,rt55,rt4,rt2,rt252,rt1,rt0,rt4,rt4,rt1,rt1,rt1,rt1,rt707,rt708,rt1,(234924401,1080138),rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt38,rt38,rt38,rt2,rt38,rt38,rt38,rt0,rt38,rt38,rt528,rt528,rt35,rt36],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt0,rt4,rt0,rt0,rt1,rt55,rt1,rt890,rt252,rt0,rt3,rt0,rt0,rt1,rt0,rt1,rt1,rt707,rt708,rt4,rt1,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt56,rt56,rt100,rt100,rt56,rt38,rt38,rt38,rt2,rt38,rt38,rt38,rt0,rt38,rt38,rt709,rt528,rt35,rt36]]
private theorem success : checkAll pk1_22_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164916440768380,35744800164092696,33758227269893232,46429467839107904,29430881973897580,41575694168339504,42854519152573632,49090688192905904⟩,⟨17164915836363080,30169289980202708,29232778257544788,39229473093133640,26241730330878688,35913133262568652,36603732023818864,43267455647258056⟩,⟨17164914988603660,26462579162702776,23953087600518372,32041161031438844,22316620512517924,30261796336357172,28560185560855520,35295770641516116⟩,⟨16891731775474188,24300331100811752,23953087020975980,30160213142380064,22316619932975532,28414080448945188,28560184981313128,33729354926936376⟩,⟨15925355322808840,23771140248605636,23168486807587428,29056208298503404,21887130952170584,27678013645963124,27530881521258700,32497458336188932⟩,⟨10793290314909660,23460035470440588,22263095036178604,28395574456454680,18363263886498920,27066147723802364,26240499886345468,31446379599016564⟩,⟨9364607593048472,19617883254823792,18986000192943268,26985412680435024,15384569656218128,25791755395639252,22812476059516108,29439708922905016⟩,⟨5843607349677951,17156132095701166,18076602034154456,25064798833552976,14892879397014300,23139454755316336,22812467075598280,27848546127963744⟩,⟨752656566678072,10639595251107322,15630002252985440,23483064641708900,8983080453425690,19756076029610848,20151905148949628,26248330400035228⟩,⟨752655003266188,9426472376722524,15630000689573556,22519497141030332,8983078890013806,18434234518200784,20151903585537744,25500301198453324⟩,⟨752654884790552,9426472258246888,15630000571097920,22519497022554696,8983078771538170,18434234399725148,20151903467062108,25500301079977688⟩,⟨8014243248,8183022413450971,7925403489428245,21531841435807672,8736276475185732,17079347951978336,16661671950370728,24733572249804748⟩,⟨7912060456,8183022311268179,7925403387245453,16108417786453180,8320263589148536,16655713300341862,16245659064333534,24581108775526856⟩]
private theorem credit : claim92 pk1_22_18_0_0 mn introIndices startCap (flat92 51113531462043088) qs92 = true := by decide +kernel
private theorem amount : price pk1_22_18_0_0 lg 51113531462043088 ≤ 98719488152805336 := by decide +kernel
theorem cert : Cert pk1_22_18_0_0 vx1 98719488152805336 := approve _ lg mn tickets _ success 51113531462043088 qs92 credit amount
theorem total : totalFee pk1_22_18_0_0 98719488152805336 ≤ 102155953231735784 := by decide +kernel
end pk1_22_18_0_0_v
namespace pk1_22_22_4_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,8451243265,0,309106369],
vx0,
![0,271872114078,13957844249,0],
vx0,
vx0,
![1848241981570,0,0,1499838711],
![0,0,155976775478,806281648],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,516103657809,0,0],
![10904696048193,0,0,0],
![3961558287998,71004499487,24357573512,0],
![30189017638841,566754959007,0,0],
vx35] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx28
  | some i => match i.val with
    | 1 => ![720380381581,55813629998,13372967289,223247337]
    | 3 => ![1583343808098,70932431072,17830622541,149428136]
    | 4 => ![1258109336098,60407897076,14105048561,197883790]
    | 5 => ![1264476174328,94438650719,15554623719,470107566]
    | 7 => vx28
    | 9 => ![1372746013708,95003165530,21160124630,455587695]
    | 10 => vx28
    | 12 => ![2525775563758,109425583943,24067352648,348585755]
    | 13 => vx28
    | 15 => ![2341250123458,103808472817,19834467031,383666635]
    | 16 => ![2637073799510,129689771540,30564625769,229281274]
    | 17 => ![2170116576702,103402587208,21475980759,386199735]
    | 18 => ![1264476174328,94438650719,15554623979,470107566]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt0,rt2,rt0,rt209,rt1,rt320,rt0,rt915,rt916,rt4,rt0,rt0,rt1,rt2,rt0,rt1,rt4,(152791366,1731679),(55871302,4965709),rt4,rt764,rt127,rt109] [rt17,rt17,rt17,rt17,rt17,rt17,rt922,rt922,rt17,rt17,(95446018,2849082),rt429,rt429,rt429,rt1,rt429,rt429,rt429,rt1,rt429,rt429,(126529398,2116779),rt768,rt127,rt109],
quote90 11901 70931649322 6388425628 234613394 1081895 176540755 1479482 [rt1,rt0,rt2,rt0,rt2,rt9,rt0,(133722641,1997636),rt0,rt3,(145798515,1815733),rt3,rt0,rt6,rt3,rt3,rt0,rt0,rt12,(196004353,1318230),(71673019,3842750),(308128082,789240),rt1,rt967,rt968] [rt275,rt275,rt275,rt275,rt275,rt275,(92577192,2944250),(92577192,2944250),(154962868,1706874),rt3,rt6,rt430,rt430,rt430,rt6,rt430,rt430,rt430,rt3,rt430,rt430,(129582587,2059999),(146265856,1808693),rt967,rt968],
quote90 11901 60407111715 6793349016 185592684 1404489 139653883 1908292 [rt0,rt0,rt1,rt0,rt0,(178511358,1463156),rt2,(107850599,2509530),rt0,(199396379,1290127),(122846181,2187518),rt0,rt0,rt2,rt3,rt0,rt1,rt1,rt1,(179718195,1453158),(65717650,4199654),rt4,rt1,(143713939,1847134),(153201616,1726993)] [rt12,rt12,rt12,rt12,rt12,rt12,(74665778,3679332),(74665778,3679332),(130567835,2045158),(130567835,2045158),(138109361,1931557),rt431,rt431,rt431,rt0,rt431,rt431,rt431,rt0,rt431,rt431,(127030824,2107148),(143714093,1847131),(143713939,1847134),(153201616,1726993)],
quote90 11901 94437804272 5360311756 142702900 1862363 0 0 [rt0,rt1,rt1,rt1,rt2,rt9,rt2,rt55,rt2,rt6,rt88,rt12,rt0,rt2,rt2,rt1,rt0,rt0,rt0,rt762,rt713,rt1,rt0,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt12,rt5,rt260,rt39,rt39,rt39,rt2,rt39,rt39,rt39,rt9,rt39,rt39,(127047350,2106831),rt276,rt35,rt36],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt1,rt0,rt4,rt0,rt0,rt1,rt55,rt0,rt119,rt88,rt0,rt1,rt0,rt0,rt1,rt1,rt1,rt0,rt2,rt713,(302099670,810428),rt529,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt39,rt39,rt39,rt2,rt39,rt39,rt39,rt0,rt39,rt39,rt969,rt276,rt35,rt36],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt0,rt2,rt1,rt1,rt1,rt0,rt1,rt2,rt3,(157244656,1680809),(96876912,2807591),rt0,rt1,rt1,rt2,rt1,rt4,rt1,rt4,(161291328,1634584),(58979488,4696958),rt1,(218767291,1171406),rt688,rt689] [rt47,rt47,rt47,rt47,rt47,rt47,(85686815,3190849),(85686815,3190849),rt47,rt47,(108913507,2484179),rt432,rt432,rt432,rt0,rt432,rt432,rt432,rt0,rt432,rt432,(127231548,2103293),(147570004,1791323),rt688,rt689],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt2,rt0,rt1,rt2,rt0,rt0,rt55,rt1,rt119,rt88,rt2,rt0,rt0,rt14,rt0,rt0,rt1,rt2,rt762,rt713,(302099670,810428),rt529,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt39,rt39,rt39,(246962708,1012137),rt39,rt39,rt39,rt1,rt39,rt39,rt969,rt276,rt35,rt36],
quote90 11901 109424772264 4293694856 220801331 1159916 0 0 [rt2,rt0,rt1,rt1,rt0,rt3,rt1,(167134335,1567839),rt0,rt6,rt0,rt3,rt2,rt12,rt3,rt0,rt0,rt0,rt3,rt1,(80092606,3421146),rt1,rt3,(147150395,1796116),(154800485,1708729)] [rt714,rt714,rt714,rt714,rt714,rt714,(115708364,2324605),(115708364,2324605),rt0,rt2,rt3,rt433,rt433,rt433,rt6,rt433,rt433,rt433,rt3,rt433,rt433,(131573840,2030004),(149561256,1768577),(147150395,1796116),(154800485,1708729)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt4,rt2,rt4,rt304,rt0,rt306,rt55,rt0,rt119,rt88,rt4,rt0,rt0,rt4,rt2,rt2,rt1,rt2,rt762,rt713,rt1,rt529,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt39,rt39,rt39,(246962708,1012137),rt39,rt39,rt39,rt2,rt39,rt39,rt969,rt276,rt35,rt36],
quote90 11901 103807594402 4116091116 181967513 1434523 0 0 [rt1,rt1,rt0,rt1,rt0,rt1,rt6,(137739292,1937132),rt6,rt6,rt2,rt0,rt1,rt6,rt0,rt6,rt0,rt2,rt1,rt2,(76713761,3581470),rt4,(221892825,1153750),(146601065,1803644),(154424670,1713022)] [rt715,rt715,rt715,rt715,rt715,rt715,(95357950,2851636),(95357950,2851636),rt2,rt12,rt6,rt205,rt205,rt205,rt6,rt205,rt205,rt205,rt9,rt205,rt205,(129978750,2054032),(146662019,1802726),(146601065,1803644),(154424670,1713022)],
quote90 0 129688907143 0 250671290 991188 0 0 [rt4,rt0,rt1,rt0,rt4,rt0,rt3,rt1,rt2,rt0,(186102596,1400264),rt1,rt0,rt1,rt4,rt0,rt0,rt1,rt2,(224602692,1138443),(82130589,3335931),rt1,(233012161,1090940),(147481728,1792331),(155027162,1706139)] [rt716,rt716,rt716,rt716,rt716,rt716,rt2,rt2,rt0,rt2,(209225149,1225307),rt434,rt434,rt434,rt4,rt434,rt434,rt434,rt0,rt434,rt434,(137328173,1943325),(154011443,1717742),(147481728,1792331),(155027162,1706139)],
quote90 11901 103401799283 4880001116 197027273 1309755 0 0 [rt9,rt3,rt2,rt0,rt0,rt1,rt0,rt9,rt0,rt0,rt12,rt3,rt6,rt2,rt6,rt1,rt2,rt9,rt3,rt2,(73580138,3738613),rt4,(223593876,1144141),(146091602,1811318),(154076129,1717003)] [rt970,rt970,rt3,rt970,rt970,rt3,(103249844,2622795),(103249844,2622795),(162775018,1617635),rt2,rt2,rt435,rt435,rt435,rt2,rt435,rt435,rt435,rt0,rt435,rt435,(129863517,2055767),(147786344,1788852),(146091602,1811318),(154076129,1717003)],
quote90 11901 94437804272 5577506170 142702900 1862363 0 0 [rt2,rt1,rt2,rt1,rt0,rt0,rt306,rt55,rt0,rt3,rt88,rt0,rt1,rt0,rt14,rt0,rt0,rt1,rt0,rt762,rt713,rt4,rt529,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt39,rt39,rt39,rt2,rt39,rt39,rt39,rt0,rt39,rt39,(127047350,2106831),rt276,rt35,rt36],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt1,rt1,rt3,rt0,rt0,rt55,rt0,rt119,rt88,rt4,rt2,rt0,rt4,rt1,rt0,rt1,rt0,rt762,rt713,rt4,rt529,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt89,rt89,rt5,rt5,rt260,rt39,rt39,rt39,(246962708,1012137),rt39,rt39,rt39,rt3,rt39,rt39,rt969,rt276,rt35,rt36]]
private theorem success : checkAll pk1_22_22_4_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164894308971238,35744778032295564,33758205138096100,46429445707310776,29430859842100448,41575672036542368,42854497020776496,49090666061108776⟩,⟨17164893704055450,30169267847895080,29232756125237164,39229450960826016,26241708198571056,35913111130261028,36603709891511232,43267433514950432⟩,⟨17164892699137126,26462556873236244,23953065311051836,32041138741972312,22316598223051388,30261774046890636,28560163271389008,35295748352049592⟩,⟨16891709480524972,24300308805862544,23953064726026764,30160190847430848,22316597638026316,28414058153995972,28560162686363936,33729332631987176⟩,⟨15925336049355950,23771120975152732,23168467534134520,29056189025050496,21887111678717680,27677994372510224,27530862247805812,32497439062736036⟩,⟨10793270883030964,23427818189293220,22263075604299892,28395555024575972,18363244454620224,27076035322467848,26240480454466772,31446360167137868⟩,⟨5867795168384328,20759485486187996,18985987719715664,26976200821702080,15388186825819608,25791742922411648,22812463586288504,29439696449677404⟩,⟨5867792392525408,17184088531462460,18070547941981728,25057801893151784,14892873131845610,23139448490147616,22812460810429584,27848539862795040⟩,⟨4289193492,10888423448955604,15629996344999486,23483058733722944,12077323775574982,18733073437376092,20151899240963676,26248324492049264⟩,⟨3966105328,9552420774976384,15629996021911322,22519492473368096,12077323452486818,17916416714066936,20151898917875512,25500296530791088⟩,⟨3848011596,9552420656882652,15629995903817590,22519492355274364,12077323334393086,17916416595973204,20151898799781780,25500296412697356⟩,⟨3073557776,8183017472765499,7925398548742773,21531836495122200,8736271534500260,17079343011292864,16661667009685256,24733567309119276⟩,⟨2968690256,8183017367897979,7925398443875253,16108412843082980,8320258645778336,16655708356971662,16245654120963334,24581103832156656⟩]
private theorem credit : claim92 pk1_22_22_4_0 mn introIndices startCap (flat92 51113515971493368) qs92 = true := by decide +kernel
private theorem amount : price pk1_22_22_4_0 lg 51113515971493368 ≤ 92132229124369920 := by decide +kernel
theorem cert : Cert pk1_22_22_4_0 vx1 92132229124369920 := approve _ lg mn tickets _ success 51113515971493368 qs92 credit amount
theorem total : totalFee pk1_22_22_4_0 92132229124369920 ≤ 95568694203300368 := by decide +kernel
end pk1_22_22_4_0_v
namespace pk1_26_10_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,2243041425,897532963],
![0,0,13021804150,0],
vx0,
![0,84495981043,0,0],
vx0,
![1675260808506,0,9966122229,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,63334615701,5659218852,1205680409],
![16795180948364,695696915653,172770718275,0],
![593098762755,17588023554,404247991,0],
![29754663685712,496428305856,0,0],
![26371851282980,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => vx29
  | some i => match i.val with
    | 1 => ![720380379204,55813561946,13372966611,223247466]
    | 3 => ![1388992434599,70679892457,21597716826,167040951]
    | 4 => ![1048628114099,69665670846,17410815221,183938991]
    | 5 => ![1264476174328,93419163851,15554623770,470107566]
    | 7 => vx29
    | 9 => ![1372746013708,95003099654,22723640476,464733251]
    | 10 => vx29
    | 12 => ![2421332411098,110083788858,24322141310,412671111]
    | 13 => vx29
    | 15 => ![1872419907665,107021749402,23033081546,439924931]
    | 16 => ![2578379171699,130420053114,31938492061,404874711]
    | 17 => ![2102322131138,103403045619,23774527771,428509191]
    | 18 => ![1264476174328,93419163851,15554623770,470107566]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt2,rt1,rt0,rt2,rt209,rt1,rt358,rt1,rt2,rt359,rt2,rt1,rt0,rt0,rt0,rt0,rt1,rt0,(109669481,2466149),(58816545,4709844),rt0,rt1,rt62,rt49] [rt17,rt17,rt17,rt17,rt17,rt17,rt84,rt84,rt152,rt152,rt84,rt153,rt153,rt153,rt845,rt153,rt153,rt153,rt845,rt153,rt153,(149629577,1767796),rt216,rt62,rt49],
quote90 11901 70678980056 6398146881 202924386 1260898 175711694 1486351 [rt1,rt2,rt0,rt3,rt2,rt2,rt0,rt0,rt2,rt31,rt846,rt3,rt0,rt3,rt3,rt4,rt0,rt0,rt2,(132203043,2020526),(71059496,3876252),rt1,rt1,(151896771,1741898),(157628300,1676426)] [rt98,rt98,rt3,rt98,rt98,rt98,rt233,rt233,rt621,rt2,rt233,rt195,rt195,rt195,rt847,rt195,rt195,rt195,rt847,rt195,(106994795,2529941),(154001503,1717856),(155539850,1700283),(151896771,1741898),(157628300,1676426)],
quote90 11901 69664889316 6437163232 229089618 1113097 172384249 1513918 [rt0,rt4,rt1,rt1,rt2,rt1,rt3,(227503775,1122055),rt2,rt2,(131621450,2029287),rt0,rt0,rt2,rt2,rt2,rt1,rt3,rt1,(120732080,2228120),(64827084,4261084),rt4,(230985835,1102386),(150883510,1753472),(156935094,1684345)] [rt115,rt115,rt115,rt115,rt115,rt115,rt311,rt311,rt848,rt848,rt311,rt196,rt196,rt196,rt849,rt196,rt196,rt196,rt849,rt196,(97610607,2786316),(152084462,1739754),(152672109,1733041),(150883510,1753472),(156935094,1684345)],
quote90 11901 93418380334 5400806296 142702900 1862363 0 0 [rt0,rt2,rt1,rt1,rt2,rt9,rt6,rt0,rt3,rt6,rt33,rt3,rt3,rt0,rt0,rt0,rt1,rt3,rt0,rt234,rt235,rt1,rt0,rt123,rt277] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt72,rt72,rt72,rt85,rt72,rt72,rt72,rt85,rt72,rt236,rt123,rt717,rt123,rt277],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt0,rt2,rt1,rt1,rt3,rt0,rt1,rt2,rt2,rt3,rt33,rt0,rt1,rt0,rt3,rt1,rt2,rt0,rt2,rt234,rt235,rt14,rt1,rt123,rt277] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt29,rt29,rt29,rt85,rt29,rt29,rt29,rt85,rt29,rt236,rt123,rt717,rt123,rt277],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt2,rt2,rt0,rt0,rt0,rt2,rt0,rt0,rt0,rt0,rt755,rt2,rt1,rt0,rt0,rt1,rt1,rt2,rt4,(131382432,2032887),(61924731,4465471),rt4,(235014207,1079631),(150411648,1758863),(156612276,1688033)] [rt47,rt47,rt47,rt47,rt47,rt47,rt185,rt185,rt305,rt305,rt185,rt436,rt436,rt436,(127577842,2096642),rt436,rt436,rt436,(127577842,2096642),rt436,rt436,(150523446,1757585),(155334697,1702626),(150411648,1758863),(156612276,1688033)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt2,rt0,rt0,rt2,rt0,rt3,rt116,rt14,rt312,rt33,rt1,(259312706,960815),rt14,rt1,rt2,rt2,rt2,rt0,rt234,rt235,rt1,rt1,rt123,rt277] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt29,rt29,rt29,rt85,rt29,rt29,rt29,rt85,rt29,rt236,rt123,rt717,rt123,rt277],
quote90 11901 110082985017 4264829301 223138836 1146712 0 0 [rt1,rt1,rt0,rt0,rt0,rt3,rt4,rt2,rt2,rt12,rt0,rt6,rt12,rt3,rt9,rt2,rt2,rt0,rt6,(135761885,1966918),(81125391,3376940),rt2,(236670684,1070274),(153533277,1723204),(158747890,1663637)] [rt273,rt273,rt273,rt273,rt273,rt273,rt9,rt9,rt0,rt0,rt9,rt530,rt530,rt530,(167135200,1567829),rt530,rt530,rt530,(167135200,1567829),rt530,(122151086,2200867),(154648807,1710461),(156429561,1690120),(153533277,1723204),(158747890,1663637)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt4,rt2,rt4,rt1,rt2,rt4,rt2,rt0,rt0,rt33,rt1,rt4,rt2,rt0,rt0,rt3,(235677725,1075883),rt2,rt234,rt235,rt0,(227585174,1121595),rt123,rt277] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt29,rt29,rt29,rt85,rt29,rt29,rt29,rt85,rt29,rt236,rt123,rt717,rt123,rt277],
quote90 11901 107020877129 3962614005 211312604 1213515 0 0 [rt0,rt0,rt0,rt0,rt0,rt0,rt3,rt0,rt3,rt3,(155698425,1698472),rt1,rt0,rt9,rt1,rt6,rt2,rt1,rt0,(132230216,2020117),(71074259,3875445),rt0,rt1,(151899171,1741871),rt49] [rt718,rt718,rt718,rt718,rt718,rt718,(83229465,3291101),(83229465,3291101),(165485050,1586679),(165485050,1586679),(83229465,3291101),rt531,rt531,rt531,rt3,rt531,rt531,rt531,(146427776,1806254),rt531,(107017024,2529411),(153811159,1720030),(155546643,1700205),(151899171,1741871),rt49],
quote90 0 130419261221 0 250671290 991188 0 0 [rt1,rt2,rt4,rt0,rt4,rt0,rt1,rt14,rt1,rt2,(205519121,1246241),rt1,rt14,rt2,rt0,rt2,rt1,rt4,rt2,(156628601,1687846),(84001075,3259622),rt1,(244563276,1025690),(154000803,1717864),(159067741,1659984)] [rt77,rt77,rt77,rt77,rt77,rt77,rt627,rt627,rt1,(218437290,1173270),rt627,rt154,rt154,rt154,rt850,rt154,rt154,rt154,rt850,rt154,rt154,(159915696,1650297),(161646239,1630529),(154000803,1717864),(159067741,1659984)],
quote90 11901 103402148647 4879986837 218114863 1175091 0 0 [rt12,rt6,rt3,rt1,rt0,rt1,rt3,rt6,rt2,rt1,rt3,rt0,rt9,rt1,rt9,rt2,rt2,rt3,rt9,(134261576,1989518),(75283997,3649312),rt1,(236103209,1073479),(152583587,1734052),(158098175,1671059)] [rt719,rt719,rt719,rt719,rt719,rt719,(91902402,2967628),(91902402,2967628),rt2,(182729439,1428210),(91902402,2967628),rt532,rt532,rt532,(155100712,1705299),rt532,rt532,rt532,(155100712,1705299),rt532,(113355656,2378233),(152821246,1731338),(156054483,1694404),(152583587,1734052),(158098175,1671059)],
quote90 11901 93418380334 5615766153 142702900 1862363 0 0 [rt1,rt1,rt3,rt4,rt2,rt488,rt4,rt0,rt1,rt312,rt33,rt4,rt4,rt1,rt4,rt1,rt0,rt2,rt2,rt234,rt235,rt4,rt1,rt123,rt277] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt72,rt72,rt72,rt85,rt72,rt72,rt72,rt85,rt72,rt236,rt123,rt717,rt123,rt277],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt0,rt0,rt1,rt3,rt488,rt0,rt0,rt0,rt312,rt33,rt0,rt1,rt1,rt1,rt2,rt0,rt1,rt1,rt234,rt235,rt4,rt1,rt123,rt277] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt29,rt29,rt29,rt85,rt29,rt29,rt29,rt85,rt29,rt236,rt123,rt717,rt123,rt277]]
private theorem success : checkAll pk1_26_10_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164920452515710,35744804175840036,33758231281640572,46429471850855248,29430885985644920,41575698180086840,42854523164320968,49090692204653248⟩,⟨17164902526491766,30169276670331396,29232764947673480,39229459783262336,26241717021007372,35913119952697344,36603718713947552,43267442337386752⟩,⟨17164901556947142,26462565731046260,23953074168861852,32041147599782328,22316607080861404,30261782904700652,28560172129199020,35295757209859620⟩,⟨16891718332388796,24300317657726368,23953073577890588,30160199699294672,22316606489890140,28414067005859796,28560171538227756,33729341483851000⟩,⟨15925344514116640,23771129439913420,23168475998895208,29056197489811184,21887120143478368,27678002837270912,27530870712566500,32497447527496724⟩,⟨10793279355107392,23359044484304776,22263084076376332,28395563496652408,18363252926696652,27097207541333488,26240488926543208,31446368639214312⟩,⟨6082584104355213,20770242388248364,18985996429523060,26956557480919512,14892884617511910,25744973049142516,22812472296095896,29439705159484808⟩,⟨6082581170749881,17243831987880806,18016861437501836,25042876719123420,14892881683906578,23139457042208620,22812469362490564,27848548414856032⟩,⟨600525475711960,10689895175770724,15630004900759300,23483067289482756,8982425858519499,19756295969862604,20151907796723484,26248333047809088⟩,⟨600521775743068,9451932003401984,15630001200790408,22519497652247184,8982422158550607,18434345016968176,20151904096754592,25500301709670176⟩,⟨600521662775436,9451931890434352,15630001087822776,22519497539279552,8982422045582975,18434344904000544,20151903983786960,25500301596702544⟩,⟨3710543092,8183018109750815,7925399185728089,21531837132107516,8736272171485576,17079343648278180,16661667646670572,24733567946104592⟩,⟨3607503276,8183018006710999,7925399082688273,16108413481896000,8320259284591356,16655708995784682,16245654759776354,24581104470969676⟩]
private theorem credit : claim92 pk1_26_10_0_0 mn introIndices startCap (flat92 51113529037663312) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_10_0_0 lg 51113529037663312 ≤ 93713325135504312 := by decide +kernel
theorem cert : Cert pk1_26_10_0_0 vx1 93713325135504312 := approve _ lg mn tickets _ success 51113529037663312 qs92 credit amount
theorem total : totalFee pk1_26_10_0_0 93713325135504312 ≤ 97149790214434760 := by decide +kernel
end pk1_26_10_0_0_v
namespace pk1_26_10_2_0_v
private def lg : Ledger := ⟨vx1,vx4,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![606934013800,97586973766,9032684833,1002654774],
![0,0,13724361188,0],
![0,74576428332,0,0],
vx0,
vx0,
![1494461502780,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,759834721292,4076136973,0],
![17109454706675,0,178268185700,1055171035],
![232519201580,4891980873,389230736,0],
![30113867913247,352344103554,0,0],
![26371851282981,144952265831,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![856984978308,81563337281,14241182622,515608954]
  | some i => match i.val with
    | 1 => ![720380380651,55813715017,13372966602,223247218]
    | 3 => ![1403411707259,71246348661,21318230402,152200272]
    | 4 => ![1046758386098,69754696789,17440318562,169907152]
    | 5 => ![1102744796148,88282298998,17173274624,503407734]
    | 7 => ![974645137937,84780050290,15576883633,509767494]
    | 9 => ![1260126455744,92585035818,19134579114,495593814]
    | 10 => ![856901864937,81563293294,14241182622,515650991]
    | 12 => ![1893280161800,100230180201,22948860656,464158554]
    | 13 => ![860211695937,81563337281,14241182622,515608954]
    | 15 => ![1462035475788,96800106883,21650786282,485569454]
    | 16 => ![2190864105528,122778244636,30733514902,449383354]
    | 17 => ![1312702654368,92228576970,19789787062,492983334]
    | 18 => ![856901864937,81563293294,14241182622,515650991]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt2,rt0,rt4,rt1,rt2,rt288,rt2,rt748,rt0,(160908281,1638959),rt749,rt2,rt0,rt0,rt1,rt0,rt0,rt1,rt2,(98986280,2746425),(53087064,5233212),rt14,rt309,rt62,rt49] [rt25,rt25,rt25,rt25,rt25,rt25,rt182,rt182,rt298,rt298,rt182,rt155,rt155,rt155,rt851,rt155,rt155,rt155,rt851,rt155,rt155,(149639863,1767679),rt216,rt62,rt49],
quote90 11901 71245450424 6376352375 250671290 991188 177570402 1470952 [rt0,rt2,rt0,rt1,rt0,rt2,rt2,rt0,rt1,rt6,rt2,rt3,rt2,rt3,rt3,rt0,rt2,rt3,rt6,(120754126,2227697),(65594045,4207350),rt2,(235034970,1079513),(151939697,1741408),(157657667,1676091)] [rt720,rt720,rt720,rt720,rt720,rt720,(78759639,3484394),(78759639,3484394),rt1,rt1,(78759639,3484394),rt533,rt533,rt533,(135137393,1976325),rt533,rt533,rt533,(135137393,1976325),rt533,(98765426,2752829),(154010206,1717756),(155348421,1702470),(151939697,1741408),(157657667,1676091)],
quote90 11901 69753914440 6433738060 229477817 1110904 172676360 1511498 [rt0,rt0,rt1,rt2,rt1,(175706979,1486390),rt1,rt2,rt0,rt3,(122167061,2200561),rt1,rt0,rt2,rt2,rt0,rt0,rt0,rt1,(110129709,2455172),(59063369,4690324),rt1,(231016408,1102213),(150877944,1753536),(156931286,1684388)] [rt237,rt237,rt237,rt237,rt237,rt237,rt633,rt633,rt2,(175426354,1488715),rt633,rt156,rt156,rt156,rt852,rt156,rt156,rt156,rt852,rt156,rt156,(152080766,1739796),(152692317,1732810),(150877944,1753536),(156931286,1684388)],
quote90 11901 88281427370 5604861294 148019432 1786189 0 0 [rt1,rt0,rt0,rt0,rt0,rt9,rt6,rt3,rt6,rt3,(120654819,2229604),rt2,rt2,rt9,rt0,rt0,rt2,rt1,rt0,(109398083,2472622),(58670992,4721355),rt1,rt1,(150814152,1754265),(156887643,1684887)] [rt238,rt238,rt238,rt238,rt238,rt238,rt635,rt635,rt0,rt0,rt635,rt157,rt157,rt157,rt853,rt157,rt157,rt157,rt853,rt157,rt157,(151920507,1741627),(152509410,1734900),(150814152,1754265),(156887643,1684887)],
quote90 11901 84779258160 5639749060 130824826 2041287 0 0 [rt2,rt2,rt1,rt1,rt2,(152335879,1736882),rt1,(192922538,1343762),rt0,rt0,(111614606,2419757),rt2,(243666070,1030758),rt0,rt1,rt3,rt0,rt1,rt1,(105024408,2576935),(56325357,4925640),rt1,(229085388,1113121),(150432800,1758621),(156626748,1687867)] [rt239,rt239,rt239,rt239,rt239,rt239,rt636,rt636,rt854,rt854,rt636,rt158,rt158,rt158,rt855,rt158,rt158,rt158,rt855,rt158,rt158,(150962479,1752570),(151415991,1747390),(150432800,1758621),(156626748,1687867)],
quote90 11901 92584144006 5407086217 169144488 1544877 0 0 [rt0,rt0,rt1,rt0,rt2,rt0,rt0,rt1,rt1,rt0,(131761499,2027177),rt1,rt1,rt4,rt1,rt1,rt1,rt0,rt0,(114771520,2344464),(61552807,4493453),rt4,(232772119,1092296),(151282675,1748913),(157208176,1681226)] [rt721,rt721,rt721,rt721,rt721,rt721,(70433848,3910415),(70433848,3910415),(189203531,1374573),(189203531,1374573),(70433848,3910415),rt437,rt437,rt437,(126811602,2111359),rt437,rt437,rt437,(126811602,2111359),rt437,rt437,(153097527,1728182),(153852769,1719555),(151282675,1748913),(157208176,1681226)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt0,rt0,rt2,rt1,rt0,rt197,rt0,rt0,rt4,rt314,rt299,rt2,rt0,rt1,rt4,rt0,rt1,rt3,rt0,rt363,rt856,rt4,(227701241,1120940),rt971,rt972] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt2,rt118,rt68,rt64,rt64,rt64,rt365,rt64,rt64,rt64,rt365,rt64,rt64,(150081906,1762629),rt973,rt971,rt972],
quote90 11901 100229327690 4696955974 210539936 1217880 0 0 [rt2,rt0,rt0,rt3,rt2,rt9,rt2,rt2,rt0,rt6,rt0,rt6,rt6,rt31,rt6,rt0,rt3,rt0,rt9,(125221606,2141896),(73146481,3762293),rt2,(236724742,1069968),(153167566,1727382),(158497695,1666495)] [rt274,rt274,rt274,rt274,rt274,rt274,rt704,rt704,rt3,rt0,rt704,rt534,rt534,rt534,(150696984,1755603),rt534,rt534,rt534,(150696984,1755603),rt534,(110137183,2454994),(155188888,1704292),(156465291,1689712),(153167566,1727382),(158497695,1666495)],
quote90 11901 81562503701 6060728871 115464628 2329286 0 0 [rt1,rt1,rt1,rt638,rt1,rt319,rt4,rt750,rt1,rt2,rt751,rt1,rt1,rt3,rt0,rt4,rt0,rt1,rt2,rt363,(54229967,5121308),rt4,rt1,(150092133,1762512),(156393686,1690530)] [rt10,rt10,rt10,rt10,rt10,rt10,rt183,rt183,rt300,rt300,rt183,rt159,rt159,rt159,rt860,rt159,rt159,rt159,rt860,rt159,rt159,rt974,rt973,(150092133,1762512),(156393686,1690530)],
quote90 11901 96799284853 4450831377 196246354 1316225 0 0 [rt1,rt1,rt0,rt2,rt3,rt3,rt2,rt1,rt6,rt9,(146010540,1812539),rt1,rt2,rt12,rt0,rt2,rt0,rt2,rt0,(121665237,2210198),(65249960,4231304),rt2,rt1,(151883756,1742047),(157619396,1676528)] [rt722,rt722,rt722,rt722,rt722,rt722,(78050752,3518031),(78050752,3518031),rt2,rt0,(78050752,3518031),rt438,rt438,rt438,(134428506,1987003),rt438,rt438,rt438,(134428506,1987003),rt438,rt438,(154250590,1715010),(155576199,1699868),(151883756,1742047),(157619396,1676528)],
quote90 0 122777460037 0 250671290 991188 0 0 [rt1,rt2,rt4,rt0,rt14,rt2,rt0,rt1,rt2,rt2,(197445168,1306293),rt0,rt1,rt0,rt3,rt4,rt0,rt0,rt3,(146549425,1804422),(78595537,3492181),rt1,rt1,(154053470,1717262),(159103772,1659572)] [rt240,rt240,rt240,rt240,rt240,rt240,rt640,rt640,rt1,(283522298,875724),rt640,rt160,rt160,rt160,rt861,rt160,rt160,rt160,rt861,rt160,rt160,(160058290,1648669),(161797246,1628804),(154053470,1717262),(159103772,1659572)],
quote90 11901 92227765342 5336714598 176201676 1482292 0 0 [rt12,rt0,rt6,rt1,rt0,rt6,rt2,rt1,rt0,rt0,rt3,rt0,rt2,rt0,rt12,rt0,rt3,rt2,rt3,(116566609,2308122),(62515527,4423866),rt0,rt1,(151439194,1747125),(157315256,1680002)] [rt723,rt723,rt723,rt723,rt723,rt723,(72417251,3802112),(72417251,3802112),rt0,rt2,(72417251,3802112),rt439,rt439,rt439,(128795005,2073266),rt439,rt439,rt439,(128795005,2073266),rt439,rt439,(153000039,1729295),(154301542,1714428),(151439194,1747125),(157315256,1680002)],
quote90 11901 81562503701 6060728871 115020370 2338529 0 0 [rt1,rt0,rt0,rt757,rt0,rt3,rt14,rt0,rt4,rt314,rt299,rt1,rt2,rt1,rt4,rt4,rt0,rt2,rt0,rt363,rt856,rt1,rt1,rt971,rt972] [rt10,rt10,rt10,rt10,rt10,rt10,rt68,rt68,rt118,rt118,rt68,rt64,rt64,rt64,rt365,rt64,rt64,rt64,rt365,rt64,rt64,(150081906,1762629),rt973,rt971,rt972],
quote90 11901 81562503701 6060728871 115031521 2338263 0 0 [rt0,rt0,rt1,rt2,rt1,rt368,rt0,rt752,rt1,rt863,rt753,rt0,rt2,rt2,rt0,rt0,rt2,rt0,rt0,rt363,(54170884,5127093),rt1,(227701241,1120940),rt974,(156387114,1690605)] [rt10,rt10,rt10,rt10,rt10,rt10,rt184,rt184,rt301,rt301,rt184,rt161,rt161,rt161,rt864,rt161,rt161,rt161,rt864,rt161,rt161,rt974,rt973,rt974,(156387114,1690605)]]
private theorem success : checkAll pk1_26_10_2_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨10163323782917420,28743207506241740,26756634612042280,39427875181256952,22429289316046620,34574101510488540,35852926494722676,42089095535054952⟩,⟨10163305471839776,23167679615679412,22231167893021488,32227862728610340,19240119966355384,28911522898045352,29602121659295560,36265845282734752⟩,⟨10163305125994162,19460969300093280,16951477737908876,25039551168829352,15315010649908426,23260186473747672,21558575698246040,28294160778906632⟩,⟨10163304977148330,17298721668898818,16951477589063044,23158603710467128,15315010501062594,21412471017032248,21558575549400208,26727745495023456⟩,⟨10163304285339308,16789048356250474,16197235495930166,22056771477031604,14947030843259696,20677802497298616,20531444699786916,25496008264016100⟩,⟨6672941582361878,16789048222926534,15442993961282368,21398305953610020,12816602323990034,20179244140763376,19270521183997752,24445600812898316⟩,⟨5490393147292485,15041189388387212,12937261964699080,20081372427951592,11094280099544496,19298136303420580,16370240525697668,22486576291123836⟩,⟨2119826174183248,12748101540148340,12039457737393726,18366113566001180,9845621375708104,17328439652928842,16370234292453568,21018079186460400⟩,⟨13554251440,9550578590035558,10055530393579626,17242510129658608,6117924280179398,15600967694084722,14101891392480000,19695988687250648⟩,⟨10778292064,8378727343427824,10055527617620250,16360669349272364,6117921504220022,14437401309057206,14101888616520624,19009593605184444⟩,⟨10606120180,8378727171255940,10055527445448366,16360669177100480,6117921332048138,14437401136885322,14101888444348740,19009593433012560⟩,⟨7285505058,7177579168226252,5703905002908157,15456781901947816,5920631468839926,13244745116975360,11624529186243024,18306037998637936⟩,⟨6576259700,7177578458980894,5214533260401279,12392105143122472,5638696274673860,12955831743503854,10853222958815438,18170358427645432⟩]
private theorem credit : claim92 pk1_26_10_2_0 mn introIndices startCap (flat92 44111960604619824) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_10_2_0 lg 44111960604619824 ≤ 84337615875019131 := by decide +kernel
theorem cert : Cert pk1_26_10_2_0 vx1 84337615875019131 := approve _ lg mn tickets _ success 44111960604619824 qs92 credit amount
theorem total : totalFee pk1_26_10_2_0 84337615875019131 ≤ 87774080953949579 := by decide +kernel
end pk1_26_10_2_0_v
namespace pk1_26_10_8_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,12519988531,1015001406],
vx0,
![0,0,9723046522,0],
vx0,
![0,52188848077,0,0],
![669266847556,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,761308798428,165979320606,1310147203],
![16350235109842,0,0,0],
![598737430681,8923278456,0,0],
![27554927812048,535122916845,0,0],
![26707074473191,0,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1264476174328,93416145112,15554623792,470108334]
  | some i => match i.val with
    | 1 => ![720380380892,55813531813,13372966924,223247495]
    | 3 => ![1388992434599,70934772855,21597716826,157434974]
    | 4 => ![1048628114098,69665670846,17410815459,179718954]
    | 5 => ![1264476174328,93547719437,15554624104,470108334]
    | 7 => ![1264476174328,93416145112,15554624104,470108334]
    | 9 => ![1367713745998,95242657052,22730261814,463348534]
    | 10 => ![1264476174328,93416145112,15554623792,470108334]
    | 12 => ![2441443678708,110069107794,24316545133,393050994]
    | 13 => ![1264476174328,93416145112,15554624104,470108334]
    | 15 => ![2184910295137,104315374992,21868706962,409845374]
    | 16 => ![2584575070505,130639187352,31793465579,383679254]
    | 17 => ![2113873662263,105616493969,23398571612,414496934]
    | 18 => ![1264476174328,93547719437,15554623792,470108334]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt0,rt0,rt1,rt3,rt0,rt2,rt1,rt358,rt0,(176039909,1483632),rt359,rt0,(174754060,1494285),rt0,rt2,rt0,rt2,(158826152,1662743),rt2,(101483364,2674018),(40395796,6919229),rt4,rt107,rt24,rt22] [rt17,rt17,rt17,rt17,rt17,rt17,rt84,rt84,rt152,rt152,rt84,rt162,rt162,rt162,rt865,rt162,rt162,rt162,rt865,rt162,rt162,(138778346,1921480),rt145,rt24,rt22],
quote90 11901 70933987900 6388335653 250671290 991188 176548428 1479419 [rt0,rt1,rt1,rt2,rt1,rt6,rt0,rt2,rt1,rt3,rt846,rt3,rt1,rt9,rt0,rt3,rt3,rt1,rt12,(124016926,2165033),(52638747,5277108),rt0,rt0,(141045540,1887329),rt866] [rt98,rt98,rt98,rt98,rt98,rt98,rt233,rt233,rt621,rt621,rt233,rt198,rt198,rt198,rt867,rt198,rt198,rt198,rt867,rt198,(106787045,2534896),(143778735,1846158),(144688619,1832452),(141045540,1887329),rt866],
quote90 11901 69664889316 6437163232 202924386 1260898 172384249 1513918 [rt0,rt0,rt1,rt0,rt1,(216508680,1184164),rt2,rt1,rt0,rt0,(131621450,2029287),rt2,rt0,rt3,rt1,rt1,rt2,rt0,rt1,(112545963,2397544),(46406335,6006663),rt4,(214568429,1195124),(140032279,1902592),(150194129,1761347)] [rt115,rt115,rt115,rt115,rt115,rt115,rt311,rt311,rt848,rt3,rt311,rt535,rt535,rt535,(95606714,2844422),rt535,rt535,rt535,(95606714,2844422),rt535,(94143491,2889984),(141233231,1884501),(141820878,1875650),(140032279,1902592),(150194129,1761347)],
quote90 11901 93546918820 5395700367 142702900 1862363 0 0 [rt2,rt1,rt0,rt0,rt0,rt6,rt3,rt0,rt3,rt9,rt33,rt6,rt0,rt9,rt2,rt1,rt1,rt302,rt2,rt241,rt242,rt0,rt163,rt124,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt73,rt73,rt73,rt86,rt73,rt73,rt73,rt86,rt73,rt243,rt124,rt724,rt124,rt34],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt1,rt2,rt4,rt1,rt2,rt4,rt116,rt4,rt3,rt33,rt0,rt303,rt0,rt3,rt0,rt0,rt302,rt0,rt241,rt242,rt1,rt163,rt124,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt30,rt30,rt30,rt86,rt30,rt30,rt30,rt86,rt30,rt243,rt124,rt724,rt124,rt34],
quote90 11901 95241779009 5300782960 183585717 1421116 0 0 [rt1,rt0,rt0,rt0,rt2,rt0,rt0,rt2,rt4,rt2,(120080479,2240635),rt1,(187801587,1386188),rt0,rt0,rt0,rt4,(170684466,1528001),rt1,(118718439,2266794),(43411836,6430180),rt0,(218603662,1172330),(139545436,1909925),rt869] [rt244,rt244,rt244,rt244,rt244,rt244,rt643,rt643,rt870,rt870,rt643,rt31,rt31,rt31,rt871,rt31,rt31,rt31,rt871,rt31,(88068619,3100452),(140010188,1902925),(144488001,1835474),(139545436,1909925),rt869],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt2,rt0,rt0,rt0,rt3,rt1,rt0,rt4,rt0,rt33,rt0,rt303,rt1,rt1,rt1,rt0,rt302,rt0,rt241,rt242,rt1,rt1,rt124,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt30,rt30,rt30,rt86,rt30,rt30,rt30,rt86,rt30,rt243,rt124,rt724,rt124,rt34],
quote90 11901 110068322446 4265472320 223087497 1147002 0 0 [rt2,rt1,rt2,rt2,rt1,rt12,rt1,rt0,rt0,rt2,rt0,rt3,rt6,rt12,rt6,rt0,rt2,rt1,rt9,(127560437,2096977),(63072900,4384615),rt1,rt2,(142741917,1861776),(152047885,1740172)] [rt725,rt725,rt725,rt725,rt725,rt725,(104695578,2584778),(104695578,2584778),rt0,rt0,(104695578,2584778),rt536,rt536,rt536,(129943309,2054565),rt536,rt536,rt536,(129943309,2054565),rt536,(127954577,2089407),(145574497,1819107),(145574497,1819107),(142741917,1861776),(152047885,1740172)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt1,rt0,rt4,rt1,rt2,rt1,rt0,rt1,rt2,rt33,rt14,rt303,rt1,rt2,rt4,rt0,rt3,rt2,rt241,rt242,rt4,rt163,rt124,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt30,rt30,rt30,rt86,rt30,rt30,rt30,rt86,rt30,rt243,rt124,rt724,rt124,rt34],
quote90 11901 104314590455 4091875292 200630269 1279905 0 0 [rt0,rt1,rt0,rt1,rt2,rt2,rt9,rt1,rt9,rt3,rt2,rt0,rt0,rt3,rt0,rt9,rt0,rt2,rt0,(120854032,2225778),rt7,rt0,rt1,(141978220,1873279),(151525414,1746140)] [rt726,rt726,rt726,rt726,rt726,rt726,rt645,rt645,(188924157,1376888),rt0,rt645,rt537,rt537,rt537,rt873,rt537,rt537,rt537,rt873,rt537,(118425100,2272428),(143897895,1844363),(143897895,1844363),(141978220,1873279),(151525414,1746140)],
quote90 0 130638405416 0 202924386 1260898 0 0 [rt0,rt2,rt0,rt0,rt4,rt1,rt0,rt1,rt2,rt4,rt1,rt1,rt4,rt0,rt2,rt1,rt0,rt0,rt0,(148045151,1785895),(65693778,4201140),rt4,(227995583,1119277),(143168017,1855357),rt874] [rt87,rt87,rt87,rt87,rt87,rt87,rt245,rt245,rt646,rt1,rt245,rt199,rt199,rt199,rt875,rt199,rt199,rt199,rt875,rt199,(133271495,2004432),(149110803,1773722),(150695675,1755618),(143168017,1855357),rt874],
quote90 11901 105615587428 4789517509 202924386 1260898 0 0 [rt2,rt12,rt2,rt2,rt0,rt1,rt2,rt9,rt0,rt1,rt6,rt1,rt3,rt2,rt3,rt1,rt12,rt2,rt6,(125045442,2145279),(57074768,4859507),rt1,(219296211,1168418),(141766745,1876465),rt22] [rt975,rt975,rt975,rt3,rt975,rt3,(92338178,2952530),(92338178,2952530),(183595893,1421032),(183595893,1421032),(92338178,2952530),rt538,rt538,rt538,(117585909,2288545),rt538,rt538,rt538,(117585909,2288545),rt538,(115786303,2323108),(144945748,1828579),(144945748,1828579),(141766745,1876465),rt22],
quote90 11901 93546918820 5610941977 142702900 1862363 0 0 [rt2,rt2,rt0,rt1,rt2,rt2,rt4,rt116,rt0,rt0,rt33,rt14,rt303,rt1,rt4,rt4,rt0,rt302,rt2,rt241,rt242,rt4,rt1,rt124,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt73,rt73,rt73,rt86,rt73,rt73,rt73,rt86,rt73,rt243,rt124,rt724,rt124,rt34],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt1,rt0,rt0,rt0,rt0,rt488,rt2,rt116,rt0,rt0,rt33,rt1,rt303,rt3,rt0,rt0,rt0,rt302,rt1,rt241,rt242,rt4,rt1,rt124,rt34] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt30,rt30,rt30,rt86,rt30,rt30,rt30,rt86,rt30,rt243,rt124,rt724,rt124,rt34]]
private theorem success : checkAll pk1_26_10_8_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164913152777572,35744796876101896,33758223981902432,46429464551117112,29430878685906780,41575690880348696,42854515864582832,49090684904915112⟩,⟨17164908907274324,30169283051113960,29232771328456028,39229466164044888,26241723401789932,35913126333479904,36603725094730112,43267448718169304⟩,⟨17164907874119376,26462572048218496,23953080486034084,32041153916954556,22316613398033640,30261789221872888,28560178446371228,35295763527031844⟩,⟨16891724610619306,24300323935956880,23953079856121096,30160205977525180,22316612768120652,28414073284090308,28560177816458240,33729347762081504⟩,⟨15925349748153690,23771134673950484,23168481232932268,29056202723848244,21887125377515428,27678008071307972,27530875946603536,32497452761533776⟩,⟨10793284494389852,23370926333578528,22263089215658852,28395568635934928,18363258065979160,27093558308311020,26240494065825712,31446373778496812⟩,⟨9364603779582800,19719711802892240,18985996379477588,26959950776585836,14892884567466456,25744972999097028,22812472246050428,29439705109439344⟩,⟨6034157991206786,17233517665849194,18028967461573468,25045455528817208,14892881867255284,23139457225557304,22812469545839256,27848548598204728⟩,⟨580887898691756,10696387736914620,15630005004261190,23483067392984664,8979610770058438,19757226810299188,20151907900225376,26248333151310984⟩,⟨580887393407016,9455221607308056,15630004498976450,22519500950433236,8979610264773698,18434819428911288,20151907394940636,25500305007856224⟩,⟨580887246257680,9455221460158720,15630004351827114,22519500803283900,8979610117624362,18434819281761952,20151907247791300,25500304860706888⟩,⟨5801519356,8183020200727079,7925401276704353,21531839223083780,8736274262461840,17079345739254444,16661669737646836,24733570037080856⟩,⟨5698287152,8183020097494875,7925401173472149,16108415572679876,8320261375375232,16655711086568558,16245656850560230,24581106561753552⟩]
private theorem credit : claim92 pk1_26_10_8_0 mn introIndices startCap (flat92 51113516375771432) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_10_8_0 lg 51113516375771432 ≤ 89451898948743939 := by decide +kernel
theorem cert : Cert pk1_26_10_8_0 vx1 89451898948743939 := approve _ lg mn tickets _ success 51113516375771432 qs92 credit amount
theorem total : totalFee pk1_26_10_8_0 89451898948743939 ≤ 92888364027674387 := by decide +kernel
end pk1_26_10_8_0_v
namespace pk1_26_18_0_0_v
private def lg : Ledger := ⟨vx1,vx2,fun i => ([vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![333826796545,76642631841,7719243417,498065172],
![0,0,19983240096,0],
![0,0,0,319883943],
vx0,
![0,108768006428,0,0],
![2600798836056,0,0,0],
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
vx0,
![0,0,112549744914,2415338268],
![7575909386473,554065457262,0,0],
![36392978937528,132156630198,54039964812,0],
![0,400794190303,0,0],
![26577749408261,161759557615,0,0]] : List Vec).getD i (fun _ => 0)⟩
private def mn : Menu
  | none => ![1264476174328,93416212851,15554623979,470108540]
  | some i => match i.val with
    | 1 => ![720380379204,55813734191,13372967289,223247218]
    | 3 => ![1434749238540,71754603473,20710816329,147170786]
    | 4 => ![1074197921098,68485859116,17007305409,156904459]
    | 5 => vx30
    | 7 => vx30
    | 9 => ![1372746013708,95003191072,22723640242,448458200]
    | 10 => vx30
    | 12 => ![2263760476137,113679078012,25694307031,276725162]
    | 13 => vx30
    | 15 => ![1971510450935,107428320108,23208042999,308369454]
    | 16 => ![2584575041999,130639187352,31793465731,219100482]
    | 17 => ![2012233332568,107202004308,23110672771,309836106]
    | 18 => ![1264476174328,93416212851,15554623979,470108540]
    | _ => fun _ => 0
private def tickets : List Ticket := [
quote90 11901 55812745217 6970113689 175960032 1484294 121656632 2210364 [rt1,rt0,rt0,rt0,rt0,rt2,rt3,rt358,rt0,rt2,rt359,rt1,rt4,rt0,rt0,rt2,rt3,rt1,rt3,(116440757,2310539),(75764066,3626533),rt4,rt764,rt127,rt109] [rt17,rt17,rt17,rt17,rt17,rt17,rt84,rt84,rt152,rt152,rt84,rt164,rt164,rt164,rt876,rt164,rt164,rt164,rt876,rt164,rt164,(106198993,2548921),rt768,rt127,rt109],
quote90 11901 71753820976 6356793214 250671290 991188 179238472 1457132 [rt2,rt0,rt1,rt0,rt0,rt2,rt1,rt2,rt0,rt2,(158870661,1662235),rt9,rt1,rt3,rt6,rt1,rt2,rt2,rt3,(136544454,1955130),(88844870,3073558),rt0,rt1,(145339180,1822652),(153561371,1722883)] [rt283,rt283,rt283,rt283,rt283,rt283,rt647,rt647,(168856680,1548164),rt2,rt647,rt165,rt165,rt165,rt0,rt165,rt165,rt165,(183038935,1425646),rt165,rt165,(111224917,2429051),(148238592,1783685),(145339180,1822652),(153561371,1722883)],
quote90 11901 68485077700 6482555565 202924386 1260898 168389101 1553505 [rt3,rt0,rt0,rt1,rt2,(211870634,1210363),rt0,(230622803,1104437),rt0,rt1,(133425952,2002105),rt1,rt0,rt0,rt2,rt1,rt0,rt0,rt14,(126397849,2119305),(82242813,3331353),rt4,(220440271,1161955),(144265823,1838821),(152827051,1731271)] [rt246,rt246,rt246,rt246,rt246,rt246,rt648,rt648,rt882,rt882,rt648,rt166,rt166,rt166,rt883,rt166,rt166,rt166,rt883,rt166,rt166,(108688266,2489551),(145701940,1817188),(144265823,1838821),(152827051,1731271)],
quote90 11901 93415347954 5400926751 142702900 1862363 0 0 [rt0,rt0,rt2,rt1,rt1,rt12,rt6,rt2,rt3,rt2,rt33,rt3,rt3,rt6,rt1,rt0,rt1,rt2,rt0,rt247,rt248,rt0,rt0,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt2,rt20,rt20,rt20,rt99,rt20,rt20,rt727,rt276,rt35,rt36],
quote90 11901 93415347954 5286632504 142702900 1862363 0 0 [rt2,rt2,rt3,rt1,rt0,rt3,rt4,rt116,rt0,rt2,rt33,rt3,rt4,rt1,rt0,rt0,rt2,rt1,rt2,rt247,rt248,rt4,rt1,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt727,rt276,rt35,rt36],
quote90 11901 95002305360 5310361713 184261188 1415520 0 0 [rt1,rt2,rt0,rt2,rt2,rt0,rt0,rt0,rt4,rt3,rt755,rt1,rt0,rt0,rt2,rt1,rt1,rt4,rt1,(138153708,1930889),(78872252,3479051),rt1,(224886787,1136838),rt688,rt689] [rt47,rt47,rt47,rt47,rt47,rt47,rt185,rt185,rt305,rt305,rt185,rt167,rt167,rt167,rt886,rt167,rt167,rt167,rt886,rt167,rt167,(107338706,2521739),(148640905,1779090),rt688,rt689],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt3,rt0,rt2,rt1,rt2,rt2,rt1,rt116,rt14,rt2,rt33,rt1,rt14,rt4,rt4,rt2,rt0,rt4,rt1,rt247,rt248,rt4,rt1,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt727,rt276,rt35,rt36],
quote90 11901 113678295205 4107158969 235727517 1075601 0 0 [rt0,rt2,rt2,rt1,rt0,rt3,rt2,rt2,rt2,rt2,rt3,rt12,rt9,rt2,rt6,rt1,rt0,rt0,rt6,(146292521,1808292),(95187612,2856575),rt2,rt0,(146370379,1807119),(154266850,1714824)] [rt728,rt728,rt728,rt728,rt728,rt728,(97992570,2775240),(97992570,2775240),rt0,rt0,(97992570,2775240),rt440,rt440,rt440,rt0,rt440,rt440,rt440,rt2,rt440,rt440,(113661934,2370928),(150675608,1755847),(146370379,1807119),(154266850,1714824)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt0,rt4,rt0,rt1,rt304,rt3,rt14,rt0,rt0,rt312,rt33,rt4,rt1,rt0,rt1,rt4,rt0,rt1,rt0,rt247,rt248,rt4,rt1,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt727,rt276,rt35,rt36],
quote90 11901 107427528278 3943190989 212917750 1204448 0 0 [rt2,rt2,rt3,rt3,rt0,rt2,rt3,rt3,rt3,rt9,rt3,rt2,rt2,rt3,rt4,rt6,rt0,rt3,rt0,(139480837,1910898),(89836227,3039212),rt1,(225388758,1134002),(145500354,1820224),(153671636,1721624)] [rt729,rt729,rt729,rt729,rt729,rt729,rt31,rt31,rt2,rt0,rt31,rt441,rt441,rt441,rt0,rt441,rt441,rt441,rt2,rt441,rt441,(111959013,2411543),(148972688,1775300),(145500354,1820224),(153671636,1721624)],
quote90 0 130638405416 0 250671290 991188 0 0 [rt4,rt3,rt4,rt2,rt1,rt1,rt3,rt4,rt1,rt2,rt1,rt0,rt4,rt0,rt0,rt0,rt3,rt1,rt1,(163002544,1615036),(101062049,2686234),(280204638,887384),rt1,rt947,rt948] [rt87,rt87,rt87,rt87,rt87,rt87,rt245,rt245,rt1,rt646,rt245,rt442,rt442,rt442,(208208866,1231047),rt442,rt442,rt442,rt1,rt442,rt442,(117839440,2283676),(154853114,1708128),rt947,rt948],
quote90 11901 107201217850 4724708436 202924386 1260898 0 0 [rt3,rt2,rt2,rt0,rt1,rt4,rt1,rt9,rt2,rt2,rt9,rt0,rt3,rt2,rt12,rt2,rt9,rt3,rt9,(139214071,1914917),(90581901,3013378),rt4,(225287857,1134572),(145621586,1818398),(153754574,1720676)] [rt730,rt730,rt730,rt730,rt730,rt730,(88503846,3085373),(88503846,3085373),rt0,rt0,(88503846,3085373),rt443,rt443,rt443,(186617579,1395998),rt443,rt443,rt443,(186617579,1395998),rt443,rt443,(111892321,2413133),(148905996,1776062),(145621586,1818398),(153754574,1720676)],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt2,rt3,rt4,rt0,rt3,rt4,rt2,rt2,rt2,rt33,rt4,rt4,rt4,rt1,rt4,rt1,rt4,rt0,rt247,rt248,rt4,rt529,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt727,rt276,rt35,rt36],
quote90 11901 93415347954 5615879962 142702900 1862363 0 0 [rt2,rt0,rt0,rt2,rt2,rt0,rt2,rt116,rt3,rt3,rt33,rt2,rt4,rt0,rt3,rt1,rt0,rt4,rt2,rt247,rt248,(253757013,980342),rt529,rt35,rt36] [rt5,rt5,rt5,rt5,rt5,rt5,rt13,rt13,rt19,rt19,rt13,rt20,rt20,rt20,rt99,rt20,rt20,rt20,rt99,rt20,rt20,rt727,rt276,rt35,rt36]]
private theorem success : checkAll pk1_26_18_0_0 lg mn introIndices startCap tickets = true := by decide +kernel
private def qs92 : List Price92.Fees := [⟨17164921725775988,35744805449100308,33758232554900844,46429473124115520,29430887258905192,41575699453347112,42854524437581240,49090693477913520⟩,⟨17164921188164444,30169295332004076,29232783609346156,39229478444935008,26241735682680052,35913138614370020,36603737375620224,43267460999059424⟩,⟨17164920103327896,26462584277427016,23953092715242608,32041166146163080,22316625627242160,30261801451081404,28560190675579772,35295775756240332⟩,⟨16891736877953410,24300336203290980,23953092123455204,30160218244859288,22316625035454756,28414085551424412,28560190083792368,33729360029415592⟩,⟨15925357469737180,23771142395533988,23168488954515776,29056210445431748,21887133099098932,27678015792891476,27530883668187064,32497460483117272⟩,⟨10793292182559448,23359057311756816,22263096903828388,28395576324104468,18363265754148704,27097220368785556,26240501753995268,31446381466666352⟩,⟨9364604558047782,19733285964204316,18985997157942588,26956558209339036,14892885345931464,25744973777562004,22812473024515424,29439705887904324⟩,⟨6346305204478881,17243834574148866,17950933661904662,25042879305391480,14892884270174668,23139459628476664,22812471948758628,27848551001124084⟩,⟨14603566680,10888433763328792,15630006659372676,23483069048096128,11844323095690628,18810120039646680,20151909555336864,26248334806422452⟩,⟨13950450688,9552430759321744,15630006006256684,22519502457713456,11844322442574636,17955420375002336,20151908902220872,25500306515136448⟩,⟨13819942596,9552430628813652,15630005875748592,22519502327205364,11844322312066544,17955420244494244,20151908771712780,25500306384628356⟩,⟨12924992600,8183027324200323,7925408400177597,21531846346557024,8736281385935084,17079352862727688,16661676861120080,24733577160554100⟩,⟨12820125080,8183027219332803,7925408295310077,16108422694517804,8320268497213160,16655718208406486,16245663972398158,24581113683591480⟩]
private theorem credit : claim92 pk1_26_18_0_0 mn introIndices startCap (flat92 51113562829360184) qs92 = true := by decide +kernel
private theorem amount : price pk1_26_18_0_0 lg 51113562829360184 ≤ 94311828546564938 := by decide +kernel
theorem cert : Cert pk1_26_18_0_0 vx1 94311828546564938 := approve _ lg mn tickets _ success 51113562829360184 qs92 credit amount
theorem total : totalFee pk1_26_18_0_0 94311828546564938 ≤ 97748293625495386 := by decide +kernel
end pk1_26_18_0_0_v

end
end Band78A1.Early80
